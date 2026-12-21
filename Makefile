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

.PHONY: check layout html htmlserve rt-test mlir-compile clean

# Build and run the C11 runtime equivalence test against the HEP.Backend.Eval oracle.
rt-test:
	clang -std=c11 -O2 -Wall -Wextra -I runtime runtime/hep_rt.c runtime/test_equiv.c -lm -o runtime/test_equiv
	./runtime/test_equiv

# Lower an emitted MLIR file to LLVM IR and link against runtime/hep_rt.c (requires mlir-opt & mlir-translate).
MLIR_IN ?= out.mlir
mlir-compile:
	@command -v mlir-opt >/dev/null 2>&1 || { echo "mlir-opt not found in PATH"; exit 1; }
	@command -v mlir-translate >/dev/null 2>&1 || { echo "mlir-translate not found in PATH"; exit 1; }
	mlir-opt $(MLIR_IN) --one-shot-bufferize --convert-linalg-to-loops --convert-scf-to-cf --convert-arith-to-llvm --convert-func-to-llvm --reconcile-unrealized-casts \
	  | mlir-translate --mlir-to-llvmir -o runtime/kernel.ll
	clang -O2 -I runtime runtime/kernel.ll runtime/hep_rt.c -lm -o runtime/kernel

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
