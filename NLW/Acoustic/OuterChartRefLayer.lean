module

public import NLW.Acoustic.OuterChartRefExact
public import NLW.Acoustic.OuterChartRefInitial
import NLW.Acoustic.OuterChartBootClose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The solutions from a transition layer as references

Section 4.2, (4.10), Section 4.4, Proposition 4.6 and Section 6.3. An exact outgoing solution on a
chart which starts from a transition layer, in the sense of `OuterChartLayerSolution`, gives a
smooth periodic potential on the whole chart with all properties used by the comparison on the
sphere. No bound of the solution on the initial graph is assumed: it follows from the layer and from
a bound of the mean of the inward potential at `κ = 1`, which is a hypothesis.
-/

public section

open Set Filter
open scoped ContDiff Topology

namespace NLW

variable {ι K : Type*} {S : SeedTaperAtlas ι K} {T : SeedTaperTraces S} {N Λ : ℕ} {lam : K → ℝ × ℝ → ℝ}

/-- The spatial words on the initial graph of a solution which starts from a layer are those of the
potential of the layer. -/
theorem OuterChartLayerSolution.outerChartRef_initial_word {ℓ : ℝ} {m J n : ℕ} {D : OuterChartLayer T J n} {k : K}
    {b B C Q ρ : ℝ} {o : ℝ × ℝ} {O : OuterProfile} {Gout G : OuterChartPoint → ℝ} {w₀ g₀ : InwardTraceParameters → ℝ}
    {W : Set OuterChartPoint} {w : OuterChartPoint → ℝ} {p : Fin 2 → OuterChartPoint → ℝ}
    (h : OuterChartLayerSolution N Λ lam ℓ m D k b B C Q ρ o O Gout G w₀ g₀ W w p)
    (hs : outerChartScale S k ^ 2 * outerChartStart n < 13 / 8) {Y : InwardTraceParameters} (hY : bootRadius o Y.1 < ρ)
    (hD : ∀ᶠ p in 𝓝 ((outerChartStart n, Y) : OuterChartPoint), ContDiffAt ℝ ∞ (D.potential k) p)
    (u : List BootLetter) :
    outerChartWord (outerChartLetter (outerChartScale S k)) (u.map some)
        (fun z ↦ G (O.graphPoint (outerChartScale S k) z)) (outerChartScale S k ^ 2 * outerChartStart n, Y) =
      outerChartWord (outerChartLetter (outerChartScale S k)) (u.map some) (D.potential k) (outerChartStart n, Y) := by
  have hε : 0 < outerChartScale S k := S.eps_pos _
  have hR := two_le_outerChartStart n
  have hε2 := sq_pos_of_pos hε
  have hmem : outerChartSlowPoint ((outerChartScale S k ^ 2 * outerChartStart n, Y) : OuterChartPoint) ∈
      slowCylinder o ρ (outerChartScale S k ^ 2) (13 / 8) :=
    ⟨⟨lt_mul_of_one_lt_right hε2 (by linarith only [hR]), hs⟩, hY⟩
  have hopen := (isOpen_slowCylinder o ρ (outerChartScale S k ^ 2) (13 / 8)).preimage
    contDiff_outerChartSlowPoint.continuous
  refine outerChartRef_word_eq_of_slices ?_ hD ?_ _ u
  · filter_upwards [hopen.mem_nhds hmem] with z hz
    exact ContDiffAt.comp (g := G) (f := O.graphPoint (outerChartScale S k)) z
      (h.exact.exact.smooth.contDiffAt (h.exact.exact.isOpen.mem_nhds (h.exact.mem z hz)))
      (OuterProfile.contDiff_graphPoint h.profile.smooth.Q).contDiffAt
  · have hc : Continuous fun y : InwardTraceParameters ↦ bootRadius o y.1 :=
      (continuous_bootRadius o).comp continuous_fst
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hY)] with y hy
    exact h.potential y hy

/-- Section 4.4 and Section 6.3: the exact solutions which start from a transition layer as
references. Fixed are the orders `M ≤ m - 7` of the comparison and `m` of the control, the numbers
`N`, `Λ`, the constant `B` of the solutions and the exponent `a` of the mean. Then there is a lower
bound `Rm` for the initial radius `R₀ = n + 2`, and, depending on `n`, a constant `C` and a power
`q`. They do not depend on the atlas, the traces and the layer; the bound `ε₁` does.

The hypotheses are the link of the traces to the outgoing profiles, a bound of `ε ^ a` times the
mean of the inward potential at `κ = 1` with `M + 2` derivatives, and an `OuterChartLayerSolution`
for the orders and constants above whose chart contains the points with radius coordinate at most
`r' < ρ`. The potential `g` is smooth and periodic on the whole chart. At all times in
`[ε² R₀, 3 / 2]` and all points of the shrinking disk with radius coordinate at most `r'` it is
equal to `G` near the graph and has the properties `OuterChartRefSolution` with `s = 2 t / 3`, and
for `ε² R₀ < t < 3 / 2` it solves the flat equation near the graph. -/
theorem exists_outerChartRef_layer {M m : ℕ} (hM : M + 7 ≤ m) {N Λ : ℕ} (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) {B : ℝ}
    (hB : 0 ≤ B) (a : ℕ) :
    ∃ Rm ≥ (1 : ℝ), ∀ n, Rm ≤ outerChartStart n → ∃ C ≥ (0 : ℝ), ∃ q : ℕ,
      ∀ {ι K P : Type*} {S : SeedTaperAtlas ι K} {T : SeedTaperTraces S} {lam mean heat : K → ℝ × ℝ → ℝ}
        {rest : K → InwardTraceParameters → ℝ}, OuterChartSeedLink T N Λ lam mean heat rest → ∀ {j : P → K},
      OuterChartJetBounded (M + 2) (fun i ↦ S.disk (j i)) (fun i ↦ S.disk (j i))
        (fun i y ↦ outerChartScale S (j i) ^ a * mean (j i) y) →
      ∀ {J : ℕ} (D : OuterChartLayer T J n), ∃ ε₁ > (0 : ℝ), ∀ i, outerChartScale S (j i) ≤ ε₁ →
      ∀ {ℓ b Cr Q ρ r' : ℝ} {o : ℝ × ℝ} {O : OuterProfile} {Gout G : OuterChartPoint → ℝ}
        {w₀ g₀ : InwardTraceParameters → ℝ} {W : Set OuterChartPoint} {w : OuterChartPoint → ℝ}
        {p : Fin 2 → OuterChartPoint → ℝ},
      OuterChartLayerSolution N Λ lam ℓ m D (j i) b B Cr Q ρ o O Gout G w₀ g₀ W w p → 0 ≤ Cr → Q ≤ B → r' < ρ →
      (∀ y, bootRadius o y ≤ r' → y ∈ S.disk (j i)) →
      ∃ g : OuterChartPoint → ℝ, ContDiff ℝ ∞ g ∧ OuterChartPeriodic g ∧
        ∀ ζ : OuterChartPoint, ζ.1 ∈ Icc (outerChartScale S (j i) ^ 2 * outerChartStart n) (3 / 2) →
          ζ.2.1 ∈ slowDisk Cr (outerChartScale S (j i)) (outerChartStart n) ρ o ζ.1 → bootRadius o ζ.2.1 ≤ r' →
            g =ᶠ[𝓝 (O.graphPoint (outerChartScale S (j i)) ζ)] G ∧
            OuterChartRefSolution (outerChartScale S (j i)) C (2 / 3 * ζ.1) M q O (outerChartActualFrame N Λ) g w p ζ ∧
              (ζ.1 ∈ Ioo (outerChartScale S (j i) ^ 2 * outerChartStart n) (3 / 2) → ∀ᶠ ζ in 𝓝 ζ,
                OuterProfile.flatResidual (outerChartActualFrame N Λ) (outerChartScale S (j i))
                  (outerChartScale S (j i) ^ 2 * ℓ) g (O.graphPoint (outerChartScale S (j i)) ζ) = 0) := by
  -- All profiles with the constant `B` as one family.
  let Fam := {x : ℝ × OuterProfile // (0 < x.1 ∧ x.1 ≤ 1) ∧
    OuterChartProfileLE m B x.1 (x.1 ^ 2) x.2 (outerChartActualFrame N Λ)}
  have hb := OuterChartProfileLE.bounds (P := Fam) (fun x ↦ x.2.2) fun x ↦ x.2.1
  obtain ⟨Rm, hRm, hmain⟩ := hb.exists_outerChartRef_solution hM
  refine ⟨Rm, hRm, fun n hn ↦ ?_⟩
  obtain ⟨C, hC, hmain⟩ := hmain B hB (outerChartStart n) hn
  obtain ⟨q, ε₁, hε₁, hmain⟩ := hmain (a + 1)
  refine ⟨C, hC, q, fun {ι K P S T lam mean heat rest} h {j} hmean {J} D ↦ ?_⟩
  obtain ⟨ε₂, hε₂, hpot⟩ := h.exists_outerChartRef_potential_word hN hΛ hmean D
  have hR := two_le_outerChartStart n
  refine ⟨min ε₁ (min ε₂ (1 / outerChartStart n)), by positivity, ?_⟩
  intro i hi ℓ b Cr Q ρ r' o O Gout G w₀ g₀ W w p hsol hCr hQB hr hdisk
  obtain ⟨hε, hε₁'⟩ := outerChartScale_mem S (j i)
  have hsmall : outerChartScale S (j i) * outerChartStart n ≤ 1 :=
    (le_div_iff₀ (by linarith only [hR])).mp (hi.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hs : outerChartScale S (j i) ^ 2 * outerChartStart n < 13 / 8 := by
    have h₁ := mul_le_mul_of_nonneg_left hsmall hε.le
    calc _ = outerChartScale S (j i) * (outerChartScale S (j i) * outerChartStart n) := by ring
      _ ≤ outerChartScale S (j i) * 1 := h₁
      _ < 13 / 8 := by linarith only [hε₁']
  exact hmain ⟨(outerChartScale S (j i), O), ⟨hε, hε₁'⟩, hsol.profile⟩ (hi.trans (min_le_left _ _)) (r' := r')
    hsol.profile.periodic hCr hr (by
      have h₁ := mul_le_mul_of_nonneg_left hR (sq_nonneg (outerChartScale S (j i)))
      change outerChartScale S (j i) ^ 2 ≤ outerChartScale S (j i) ^ 2 * outerChartStart n / 2
      linarith only [h₁]) hsol.exact
    (fun z hz ↦ ⟨hz.1, hsol.outgoing z hz.1⟩)
    (fun t ht ↦ (hsol.control t ht).outerChart_mono hQB hε.le (by linarith only [hR]))
    (fun Y hY u hu ↦ by
      obtain ⟨h₁, h₂⟩ := hpot i (hi.trans ((min_le_right _ _).trans (min_le_left _ _))) Y (hdisk _ hY)
      have h₃ := hsol.outerChartRef_initial_word hs (hY.trans_lt hr) h₁ u
      exact (congrArg abs h₃).le.trans (h₂ u hu))

end NLW
