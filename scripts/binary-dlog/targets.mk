PYTHON ?= python3
LEAN_WORKERS ?= 4
export LEAN_NUM_THREADS := $(LEAN_WORKERS)

.PHONY: paper check-paper source check-source check-results test test-singular check-lean check-fresh verify

paper:
	$(PYTHON) -BS $(PROJECT_SCRIPTS)/build_paper.py

check-paper:
	$(PYTHON) -BS $(PROJECT_SCRIPTS)/build_paper.py --check

source:
	$(PYTHON) -BS $(PROJECT_SCRIPTS)/assemble.py

check-source:
	$(PYTHON) -BS $(PROJECT_SCRIPTS)/assemble.py --check

check-results:
	$(PYTHON) -BS $(PROJECT_LEAN)/formal/verify-logs.py
	cd $(PROJECT_EXPERIMENTS) && $(PYTHON) -BS tests/check_published.py

test:
	$(PYTHON) -BS $(PROJECT_LEAN)/checks/replay_adaptive.py
	cd $(PROJECT_EXPERIMENTS) && $(PYTHON) -BS -m reference.check --extended

test-singular:
	cd $(PROJECT_EXPERIMENTS) && $(PYTHON) -B -Werror tests/check_singular.py

check-lean:
	cd $(PROJECT_LEAN)/formal && lake build BinaryPT.Solve
	cd $(PROJECT_LEAN)/formal && lake env bash ../checks/check.sh
	cd $(PROJECT_LEAN)/formal && lake env bash ../checks/abstract.sh
	cd $(PROJECT_LEAN)/formal && lake env bash ../bare/check.sh
	cd $(PROJECT_LEAN) && bash extra/deterministic.sh

check-fresh:
	cd $(PROJECT_LEAN)/formal && lake build BinaryPT.Solve
	cd $(PROJECT_LEAN)/formal && LEAN_NUM_THREADS=1 lake env leanchecker --fresh --verbose BinaryPT.Solve

verify: check-paper check-results check-source test check-lean
