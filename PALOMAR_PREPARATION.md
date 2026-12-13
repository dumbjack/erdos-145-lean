# Palomar preparation — NOT SUBMISSION READY

The verified Round 17 proof on main (original proof commit ebdffe2aae9564471a0c9f4ee29d018c7772f972) uses Lean 4.34.1 and the OpenAI ABC dependency at 0a7d702ba75db81ba09de7600adeefcd637588c1. That upstream repository still pins Lean 4.34.1. Palomar's published minimum as checked on 2026-12-13 is v4.35.0-rc2; it requires the new module system for every submitted Lean file and a compatible pinned Mathlib revision.

The 76 existing downstream .lean files were inspected: none starts with module; maximum length 219 lines. The draft Challenge and Solution are not yet compiled. The Challenge deliberately contains a sorry, the Solution does not.

Remaining gates:
1. Obtain a real, public, pinned port of the upstream ABC proof and its dependencies to a supported Lean release, preferably a supported stable release. Do not substitute an axiom for ABC or change only lean-toolchain.
2. Port downstream Analysis modules to the new module system, including public imports, public declarations and definition exposure where needed.
3. Add an actual Lake project (lakefile.toml or lakefile.lean) with compatible pinned dependencies, regenerate the manifest, and rebuild Challenge and Solution.
4. Run lake comparator and strict axiom checks, including the independent kernels required by the registry.
5. Update formalization.yaml review status and any counts according to actual verification, then submit the full pinned commit through https://submit.palomar-registry.org/ using comparator.json. The current branch is not eligible and must not be submitted.
6. The submitter must make truthful authorship/AI-use declarations and review the eventual registry record.

The existing main branch and CI are intentionally untouched. No Palomar registration or verification run has been requested or received.
