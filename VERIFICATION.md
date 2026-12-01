# Verifying the general implication

Use Lean 4.33.1 with Lake, Git, Bash, Python 3 and GNU coreutils. The supplied toolchain file selects the Lean release when using elan. The Lake manifest pins Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474` and fixes its public dependencies. From the directory containing `lakefile.toml`, initialize the dependencies and obtain the Mathlib cache:

```bash
lake exe cache get
bash scripts/verify.sh
```

If the binary cache is unavailable, the source-build alternative is `lake build Mathlib` followed by the same verification script. The first dependency installation needs internet access. With the pinned libraries already installed the script runs locally. No GPU is required.

The verifier copies `Forcing.lean` to an empty temporary directory, compiles it with warnings treated as errors, and runs `leanchecker -v Forcing`. It then imports that object and type-checks an explicit statement of the implication. A successful run exits with status zero and prints the definitions of the forcing predicate, the density, the representation premise and the axiom list. The expected kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. The replay uses the kernel supplied with Lean.

Read the statement alongside the axiom list. The theorem `KovacsNagy.CGS.kovacs_nagy_of_source` takes an argument of type `KovacsNagy.CGS.SourceBoolean`. This argument expresses the Boolean specialization of the representation theorem in the paper. It remains visible in the signature even though it does not appear in the axiom list. The separate unconditional proofs for dimensions three and four are not needed to check this implication.

The manuscript can be rebuilt with Typst 0.13.1 and its bundled Libertinus fonts. In the repository root run `typst compile paper/preprint.typ paper/preprint.pdf`. The verification archive accompanying the manuscript contains the Lean source, verifier and dependency files.

To verify the distributed files, run `sha256sum -c SHA256SUMS` from the directory containing the manifest. The same command checks the contents of the extracted verification archive.
