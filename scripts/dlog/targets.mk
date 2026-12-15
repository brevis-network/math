PYTHON ?= python3
LEAN_WORKERS ?= 4
MOMENT_WORKERS ?= 4

.PHONY: paper check-paper test check-results check-lean check-moments verify

paper:
	$(PYTHON) -B $(PROJECT_SCRIPTS)/build_paper.py

check-paper:
	$(PYTHON) -B $(PROJECT_SCRIPTS)/build_paper.py --check

test:
	cd $(PROJECT_EXPERIMENTS) && $(PYTHON) -B -m unittest discover
	cd $(PROJECT_EXPERIMENTS) && $(PYTHON) -B -m unittest discover -s benchmarks

# Run the long numerical replays independently of the unit tests.
check-moments:
	$(PYTHON) -B $(PROJECT_SCRIPTS)/check_moment_runs.py --jobs $(MOMENT_WORKERS)

check-results:
	$(PYTHON) -B $(PROJECT_SCRIPTS)/check_results.py

check-lean:
	cd $(PROJECT_LEAN) && sha256sum --check --quiet verification/lean.sha256
	cd $(PROJECT_LEAN) && lake exe cache get
	cd $(PROJECT_LEAN) && LEAN_NUM_THREADS=$(LEAN_WORKERS) lake build
	cd $(PROJECT_LEAN) && lake env lean -DwarningAsError=true Audit.lean
	cd $(PROJECT_LEAN) && lake env lean -DwarningAsError=true Route.lean
	cd $(PROJECT_LEAN) && lake env lean -DwarningAsError=true verification/PolynomialSpace.lean
	cd $(PROJECT_LEAN) && lake env lean -DwarningAsError=true verification/Arithmetic.lean
	cd $(PROJECT_LEAN) && lake env lean -DwarningAsError=true Examples.lean
	cd $(PROJECT_LEAN) && lake env lean -DwarningAsError=true RunSmall.lean
	cd $(PROJECT_LEAN) && lake env $(PYTHON) verification/check_lifted.py
	cd $(PROJECT_LEAN) && lake env $(PYTHON) ../../$(PROJECT_EXPERIMENTS)/benchmarks/run_lean.py check
	cd $(PROJECT_LEAN) && LEAN_NUM_THREADS=1 lake env leanchecker --verbose DLog

verify: check-paper check-results test check-lean
	cd $(PROJECT_LEAN) && lake env $(PYTHON) -B verification/check_moments.py
