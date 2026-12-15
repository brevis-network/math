PYTHON ?= python3
EC_PACKAGES_ARG := $(if $(strip $(PACKAGES)),--packages "$(PACKAGES)",)
EC_SCRIPT := $(PYTHON) -B $(PROJECT_SCRIPTS)
EC_REPLAY := $(EC_SCRIPT)/replay.py

.PHONY: paper check-paper source check-source assemble examples check-results test check-lean check-supplement verify
paper:
	$(EC_SCRIPT)/build_paper.py

check-paper:
	$(EC_SCRIPT)/build_paper.py --check

source:
	$(EC_SCRIPT)/build_paper.py --source-only

check-source:
	$(EC_SCRIPT)/build_paper.py --check --source-only

assemble:
	$(EC_SCRIPT)/assemble.py

examples:
	$(PYTHON) -B $(PROJECT_EXPERIMENTS)/paper_examples.py

check-results: check-source
	$(EC_SCRIPT)/check_results.py

test:
	$(EC_REPLAY) base

check-lean:
	$(EC_REPLAY) lean $(EC_PACKAGES_ARG)

check-supplement:
	$(EC_REPLAY) supplement $(EC_PACKAGES_ARG)

verify: check-results check-paper
	$(EC_REPLAY) all $(EC_PACKAGES_ARG)
