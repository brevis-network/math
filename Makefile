PYTHON ?= python3
LEAN_WORKERS ?= 4

.PHONY: paper check-paper test check-results check-lean verify

paper:
	$(PYTHON) -B scripts/build_paper.py

check-paper:
	$(PYTHON) -B scripts/build_paper.py --check

test:
	cd experiments && $(PYTHON) -B -m unittest discover
	cd experiments && $(PYTHON) -B -m unittest discover -s benchmarks

check-results:
	$(PYTHON) -B scripts/check_results.py

check-lean:
	cd lean && sha256sum --check --quiet verification/lean.sha256
	cd lean && lake exe cache get
	cd lean && LEAN_NUM_THREADS=$(LEAN_WORKERS) lake build
	cd lean && lake env lean -DwarningAsError=true Audit.lean
	cd lean && lake env lean -DwarningAsError=true Route.lean
	cd lean && lake env lean -DwarningAsError=true verification/PrimeField.lean
	cd lean && lake env lean -DwarningAsError=true verification/Arithmetic.lean
	cd lean && lake env lean -DwarningAsError=true Examples.lean
	cd lean && lake env lean -DwarningAsError=true RunSmall.lean
	cd lean && lake env $(PYTHON) verification/check_lifted.py
	cd lean && lake env $(PYTHON) ../experiments/benchmarks/run_lean.py check
	cd lean && LEAN_NUM_THREADS=1 lake env leanchecker --verbose DLog

verify: check-paper check-results test check-lean
