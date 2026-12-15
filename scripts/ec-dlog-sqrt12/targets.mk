PYTHON ?= python3
PACKAGES ?= $(abspath lean/ec-dlog-lean/certified/.lake/packages)
BUILD := $(PYTHON) -IBS $(PROJECT_SCRIPTS)/build_paper.py
CHECK := $(PYTHON) -IBS $(PROJECT_SCRIPTS)/reproduce.py
LEAN_CHECK := $(PYTHON) -IBS $(PROJECT_LEAN)/check_rate.py "$(PACKAGES)"

.PHONY: paper source check-source check-paper check-results examples check-lean check-interface check-fresh verify release
paper:
	$(BUILD)
source:
	$(BUILD) --source-only
check-source:
	$(BUILD) --check --source-only
check-paper:
	$(BUILD) --check
examples:
	$(CHECK) examples
check-results: check-source
	$(CHECK) check
check-lean:
	$(LEAN_CHECK) --audit-all
check-fresh:
	$(LEAN_CHECK) --fresh --audit-all
check-interface:
	@test -n "$(V1_OBJECTS)" || { echo 'Set V1_OBJECTS to the ec-dlog-lean-v1 build directory.'; exit 2; }
	$(LEAN_CHECK) --v1-objects "$(V1_OBJECTS)" --audit-all --fresh
verify: check-results check-paper check-lean
release: check-paper
	$(CHECK) package
