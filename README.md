# Finite-time blowup for the defocusing energy-supercritical nonlinear wave equations in three dimensions

A Lean 4 formalization of the main theorem of the paper *Finite-time Blowup for Energy-Supercritical Defocusing Nonlinear Wave Equations in Three Spatial Dimensions* by Hyungjun Choi and Hans Lindblad.

## The theorem

There is a number $p_0$ such that for every odd integer $p\ge p_0$ there are real functions $u_0,u_1\in C_c^\infty(\mathbb R^3)$, a time $0\lt T\lt\infty$ and a smooth real solution of
$$u_{tt}-\Delta u+u^p=0\quad\text{on }[0,T)\times\mathbb R^3,\qquad u(0,\cdot)=u_0,\quad u_t(0,\cdot)=u_1,$$
which cannot be extended as a smooth solution beyond $T$ and which takes arbitrarily large values of $|u|$ arbitrarily close to the time $T$.

In Lean this is [`finite_time_blowup`](NLW/MainTheorem.lean#L24):

```lean
theorem finite_time_blowup :
    ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p → Odd p →
      ∃ (u₀ u₁ : Space → ℝ) (T : ℝ) (u : ℝ → Space → ℝ),
        ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧
        ContDiff ℝ ∞ u₁ ∧ HasCompactSupport u₁ ∧
        0 < T ∧ IsForwardSolution p u₀ u₁ T u ∧
        (¬ ∃ (S : ℝ) (v : ℝ → Space → ℝ),
          T < S ∧ IsForwardSolution p u₀ u₁ S v ∧
          ∀ t ∈ Set.Ico 0 T, ∀ x, v t x = u t x) ∧
        (∀ M δ : ℝ, 0 < δ →
          ∃ t ∈ Set.Ico 0 T, T - δ < t ∧ ∃ x, M < |u t x|)
```

The theorem has no hypotheses. The number $p_0$ is not computed.

## Status

The proof of the theorem is complete. On December 23, 2026, this version was checked with Lean 4.37.1 in a fresh copy, with the commands below:

* **The statement.** [MainTheorem.lean](NLW/MainTheorem.lean) contains the statement and nothing else, and [Statement.lean](NLW/Statement.lean) the definition of a smooth solution. Everything else that occurs in the statement is from Mathlib.
* **The axioms.** Only the three standard axioms of Lean, `propext`, `Classical.choice` and `Quot.sound`, are permitted. The audit below fails if a declaration of the project depends on any other axiom.
* The library was built from its sources.
* The 143,177 declarations of the project depend on no axiom other than the three above.
* The Lean kernel checked all 5,133 modules again.
* **0** `sorry`, **0** `admit`, **0** custom `axiom`, **0** `native_decide`

## Building and verifying

Use the Lean toolchain in [lean-toolchain](lean-toolchain) and the Mathlib revision pinned in [lake-manifest.json](lake-manifest.json). From a fresh checkout, run

```sh
lake exe cache get
lake build NLW
lake env lean --run scripts/CheckClosure.lean NLW
scripts/replay.sh 8
```

* The first command fetches the compiled Mathlib.
* The second compiles the library; its [root module](NLW.lean) imports all files.
* The third follows the dependencies of all declarations, including private and generated ones, and fails if an axiom other than the three above occurs ([CheckClosure](scripts/CheckClosure.lean)).
* The fourth checks all declarations again with the Lean kernel, module by module and each module against its imports ([replay.sh](scripts/replay.sh), [ReplayModules](scripts/ReplayModules.lean)). The number is the number of parallel processes. Lean's own `leanchecker NLW` does the same in a single process, for which 120 GB of memory were not enough.

With 24 cores the build took 20 minutes, the check of the axioms 2 minutes, and the check with the kernel (`scripts/replay.sh 24`) 52 minutes. The last one needed at most 36 GB of memory. With fewer processes it needs less memory and more time.

## The proof and the paper

* [docs/PROOF-MAP.md](docs/PROOF-MAP.md): a diagram of the proof, what each statement in it says and why it is needed. A reader who does not know the paper can start here.
* [docs/CORRESPONDENCE.md](docs/CORRESPONDENCE.md): every numbered statement of the paper, the Lean theorems behind it, and how the two are related. It also lists what the formal proof does not cover.
* [docs/CONVENTIONS.md](docs/CONVENTIONS.md): how to read the headers and comments of the Lean files, with a table of letters.
* [docs/GENERAL-THEOREMS.md](docs/GENERAL-THEOREMS.md): a selection of theorems which may be useful elsewhere.

The main theorem of the paper is covered completely. Some auxiliary statements of the paper are more general than their formal counterparts. Lean checks the formal proof and not the text of the paper.

## Directory structure

| File or folder | Content | Paper |
|---|---|---|
| [NLW/MainTheorem.lean](NLW/MainTheorem.lean) | The main theorem, [`finite_time_blowup`](NLW/MainTheorem.lean#L24) | Theorem 1<!-- thm:main --> |
| [NLW/Statement.lean](NLW/Statement.lean) | Definition of a smooth forward solution | Theorem 1<!-- thm:main --> |
| [NLW/Radial](NLW/Radial) | The radial phase, the linear problem inside the cone, commutators with multipliers | Section 3.2<!-- sec:radial -->, Section 5<!-- sec:interior -->, Appendix B.1<!-- sec:averages --> |
| [NLW/Angular](NLW/Angular) | Angular waves, packets, heat equation on the sphere, transition layer | Section 3<!-- sec:waves -->, Section 4<!-- sec:transition -->, Appendix B.3<!-- sec:heat-proof --> |
| [NLW/Acoustic](NLW/Acoustic) | The phase equation, the exact phase and the approximate wave, trajectories, transport of the limit measure, assembly of the proof | Section 3<!-- sec:waves --> to Section 9<!-- sec:inverse-solution --> |
| [NLW/Oscillator](NLW/Oscillator) | The nonlinear oscillator and Hill's equation | Section 3.1<!-- sec:phase -->, Appendix A<!-- sec:hill --> |
| [NLW/Scalar](NLW/Scalar) | Operators in the frequency variable, limit measures, weights, the inverse and the nonlinear correction | Section 8<!-- sec:transport -->, Section 9<!-- sec:inverse-solution -->, Appendix B.4<!-- sec:weyl -->, Appendix B.5<!-- sec:defect --> |
| [NLW/Cauchy](NLW/Cauchy) | Local existence and the continuation criterion for the wave equation | Proposition 2.3<!-- prop:cauchy --> |
| [NLW/Physical](NLW/Physical) | Finite propagation, uniqueness, cutoff of the data | Proposition 2.3<!-- prop:cauchy -->, proof of Theorem 1<!-- thm:main --> |
| [NLW/Analysis](NLW/Analysis) | General lemmas on Grönwall's inequality, reflection and difference quotients (three files) | |
| [docs](docs), [scripts](scripts) | Documents, checks of the axioms and with the kernel | |

Almost every Lean file begins with a short description of its content. The file of the main theorem imports, directly or indirectly, all but 316 of the other files below `NLW`. These 316 contain auxiliary or alternative results.

## How the formalization was made

The Lean files and the documents in this repository were written by the AI systems Claude and ChatGPT, directed by Hyungjun Choi. AI systems also compared the statements of the paper with the Lean theorems. The formal statement expresses Theorem 1<!-- thm:main --> of the paper is for the reader to judge; this needs only the two short files [MainTheorem.lean](NLW/MainTheorem.lean) and [Statement.lean](NLW/Statement.lean). The section on the use of AI in the paper describes how the proof was found.

## General theorems in the library

Some theorems do not refer to the construction and may be useful elsewhere, for example Seeley's extension theorem, Schur's test, Kirchhoff's formula and the instability intervals of Hill's equation for the odd power oscillator. [docs/GENERAL-THEOREMS.md](docs/GENERAL-THEOREMS.md) lists a selection by topic.

## Citation

Please cite the paper: H. Choi and H. Lindblad, *Finite-time Blowup for Energy-Supercritical Defocusing Nonlinear Wave Equations in Three Spatial Dimensions*, 2026.

## License

The Lean files, scripts and documents in this repository are available under the [Apache License 2.0](LICENSE), like Mathlib. The paper is not part of the repository.
