# How to read the module headers

A module header (`/-! ... -/`) is an informal overview of the file. Its claims are meant under the
hypotheses of the statements in the same file; technical hypotheses such as smoothness, periodicity,
measurability or ranges of parameters are often not repeated there. The statements of the theorems
and definitions are authoritative.

* A theorem which assumes an estimate is conditional. Its docstring usually says so; the hypotheses in the statement
  decide.
* A constant introduced after a parameter or after a structure of parameters may depend on it.
* The numbers of sections, statements and formulas in the headers and comments are those of the paper.

Some words occur often in the comments:

* *Actual* describes an object of the construction in the paper, in contrast to a general statement about arbitrary
  coefficients or functions.
* A *seam* is an interface at which two descriptions of the same function are joined.
* A *budget* is a bound which an argument may use up, often for a sum of error terms.
* *Class (i)* and *class (ii)* are the two classes of trajectories in Proposition 7.1<!-- prop:paths --> of the paper.

Endings of file names such as `Next` or `Further` only distinguish the files of one series.

## Letters

The comments use the letters of the paper, except where a letter is a name in the Lean code of the file or is explained there. The table lists the letters which differ. It holds only for the meaning which is named, since the same letter can have another meaning or be a bound variable in another statement.

| In the Lean files | In the paper | Where |
|---|---|---|
| `a` as a time, as in `G (a, κ, y)` | $\tau$ | phase graphs, trajectories, `Scalar` |
| `D_a`, `∂_a`, `Dₐ`, `∂ₐ` | $\partial_\tau$ | some comments, mainly where `a` is the time or `τ` is a name for something else |
| `D₀` | $\partial_\Omega=\varepsilon\partial_\tau$ | interior linear problem (`JoinedOuterCalculus.D₀`) and a few other comments |
| `H`; `h`, `h n` for the value at time zero | $h=h_0e^{-\delta\tau}$; $h_0$ | transport and inverse; some files write `h` for the scale itself |
| `K` as a value of `κ` (`radialCut ε`) | $\kappa_+=\varepsilon^{-1/32}$ | phase, interior linear problem |
| `K i`, `A i` with `i ≥ 0` | $K_{i+1}$, $A_{i+1}$ | frequencies and starting times of the levels |
| `x`; `x_-`, `x_c` (`left`, `right`) | $z=\frac{\kappa-1}{\varepsilon}$; $z_-$, $z_+$ | interior linear problem, inner solution |
| `y` in the charts; `y` on the unit sphere | $\omega$; $\frac{\omega}{J}$ | phase near the cone; elsewhere `y` is the point $y$ of the paper |
| `ℓ` | $L_0$, with $L=\varepsilon^2L_0$ | everywhere in the construction of the phase |
| `k` as the number `1 + 2 α` | $\ell=1+2\alpha$ | interior linear problem, linearized phase equation; elsewhere `k` is the frequency $k$ |
| `J` in the finite system | $\frac{J}{\varepsilon}$ | `FinitePhysical*`, `OuterDamping*`; in most other files `J` is the radius $J$ |
| `S`, `R_*` | $\frac{J}{\varepsilon}$ | interior linear problem (`JoinedParams.S`) |
| `r` | $\hat s=\frac{s}{\varepsilon^2}$ in the transition; $\rho_*$ up to a constant in the ball; $r_+$ on trajectories | `SeedTaper*`, `OuterChart*`; `Radial`; ray equations |
| `ξ` as a radius | $\rho$ | interior linear problem; elsewhere `ξ` is a covector |
| `ρ`, `ρ_c` as weights | $\varpi$, $\varpi_+$ | interior linear problem |
| `P_b`, `P₁`, `q_b` | $\Upsilon_b$, $\Upsilon_1$, $\frac{\varepsilon^2Q_b}{4\Upsilon_b}$ | interior linear problem |
| `τ` as the width of an average, `Π_τ` | $\varsigma$, $\Pi_\varsigma$ | interior linear problem |
| `λ`, `η` in the outer multiplier | $\varepsilon_1=\varepsilon^{3/64}$, $\vartheta$ | `Radial` |
| `t`, `a₁` in the ball multiplier | $\varphi$, $\varphi_1$ | `Radial` |
| `S₀` as an operator | $\mathcal Q$ | wave test, `Radial` |
| `ℋ_j`; `𝔅` | $\mathcal Y_j$; $\mathcal E$ up to numerical factors | norms and energy of the interior linear problem |
| `w` | $\hat t_\tau$; in the transition layer the relative correction in $\hat R=\hat R_0(1+\varepsilon w)$ | phase graphs; `SeedTaper*` |
| `ℋ` without index | $\hat W$ | scaled phase equation |
| `D = ε ^ (-1/256)`, `D₁ = ε ^ (-1/128)` | $d_1$, $d_1^2$ | wave packets |
| `H_*`, `Hs` | $B_1$ | surfaces $\kappa=B(s)$, `OuterChart*`, `OuterExact*` |
| `C₂` in the outgoing data | $\beta$ | `OuterChartData*` |
| `(τ, η)`; `(b, U, C)` | $(\zeta_+,\zeta_\omega)$; $(\mathbf b_r,\mathbf b_\omega,\vartheta)$ | ray equations near the cone |
| `n j`, `w j` | $k_j$, $w_j$ | instability intervals |
| `V₀`, `W₀` | $\mathcal V$, $\mathcal V_1$ | potentials of the adjoint equation |
| `F_J`, `φ`, `l` | $\chi_J^+$, $\chi_0$, $\hat k$ | sums over instability intervals (`*BandSum*`) |
