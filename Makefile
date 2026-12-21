AGDA ?= agda
RAMLIMIT ?= 2G
ifeq ($(RAMLIMIT),0)
AGDA_RTS :=
else
AGDA_RTS ?= +RTS -M$(RAMLIMIT) -c -RTS
endif

AGDA_FLAGS := --library-file=libraries -i src -i test -i exe
AGDA_FILES := $(shell find src test exe -name '*.agda')
TEST_FILES := test/Tests.agda test/MLIRTests.agda test/PillarTests.agda test/DeepTests.agda

.PHONY: check layout html htmlserve clean

# Full check: enforce module boundaries, then typecheck HEP.Everything, all tests, and exe/Main.
check: layout
	$(AGDA) $(AGDA_FLAGS) $(AGDA_RTS) --safe src/HEP/Everything.agda
	@for f in $(TEST_FILES); do \
	  $(AGDA) $(AGDA_FLAGS) $(AGDA_RTS) --safe $$f || exit 1; \
	done
	$(AGDA) $(AGDA_FLAGS) $(AGDA_RTS) exe/Main.agda

# Render browsable HTML docs from src/HEP/Everything.agda.
html: html/HEP.Everything.html
html/HEP.Everything.html: check $(AGDA_FILES)
	$(AGDA) --html --html-dir ./html $(AGDA_FLAGS) $(AGDA_RTS) src/HEP/Everything.agda

htmlserve: html
	python3 -m http.server 8888 --directory ./html

clean:
	find . -maxdepth 3 -name '_build' -type d -prune -exec rm -rf {} +
	rm -rf html

# Layout guard: core modules must not import submodule namespaces directly.
CORE_DIRS := src/HEP/Variation.agda src/HEP/ScaleFactor.agda \
             src/HEP/Category src/HEP/DSL src/HEP/Backend \
             src/HEP/Transform src/HEP/Physics src/HEP/Stats
layout:
	@if grep -rnE '^[[:space:]]*(open[[:space:]]+)?import[[:space:]]+(Syntax\.|Codegen\.|Data\.Real\.|Algebra\.OrderedHeytingField|Jet\.|QBS\.)' $(CORE_DIRS); then \
	  echo "layout: core modules must not import submodule namespaces directly (use HEP.MLIR/Reals/Jet/QBS)"; \
	  exit 1; \
	fi
