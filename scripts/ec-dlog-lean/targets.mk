PYTHON ?= python3
JOBS ?= 2
PACKAGES ?= $(abspath $(PROJECT_LEAN)/certified/.lake/packages)
VERIFY_PAPER := $(PYTHON) -B $(PROJECT_SCRIPTS)/build_paper.py
VERIFY_LEAN := $(PYTHON) -BS $(PROJECT_LEAN)/certified/check.py "$(PACKAGES)" --jobs $(JOBS)

.PHONY: paper check-paper source check-source examples check-results check-lean check-all check-fresh verify
paper:
	$(VERIFY_PAPER)
source:
	$(VERIFY_PAPER) --source-only
check-source:
	$(VERIFY_PAPER) --source-only --check
check-paper:
	$(VERIFY_PAPER) --check
examples:
	$(PYTHON) -BS $(PROJECT_EXPERIMENTS)/check_examples.py
check-results: check-source
	$(PYTHON) -BS $(PROJECT_SCRIPTS)/check_results.py
check-lean:
	$(VERIFY_LEAN)
check-all:
	$(VERIFY_LEAN) --all
check-fresh:
	$(VERIFY_LEAN) --fresh
verify: check-results check-paper check-all
