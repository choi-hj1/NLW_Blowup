module

public import NLW.Acoustic.OuterChartDataLayerUniform
import all NLW.Acoustic.OuterChartDataLayerClose
import all NLW.Acoustic.OuterChartDataLayerPotential
import NLW.Acoustic.OuterChartDataLocal
import NLW.Acoustic.OuterChartDataLayer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The potential of the transition layer on the initial graph

Section 4.2, (4.10) and Section 4.3. For traces linked to the outgoing profiles at `κ = 1`, the
potential of a transition layer on its graphs is the mean of the inward potential at `κ = 1` up to a
function which is bounded with all derivatives. If the mean has derivatives of size `ε ^ (-a)`, then
the spatial words at `r = R₀` are at most `ε ^ (-a - 1)` for small `ε`. Spatial words depend only on
the values on a slice. -/

public section

namespace NLW

open Set Filter
open scoped Topology ContDiff

variable {ι K P : Type*} {S : SeedTaperAtlas ι K} {T : SeedTaperTraces S} {N Λ : ℕ}
  {lam mean heat : K → ℝ × ℝ → ℝ} {rest : K → InwardTraceParameters → ℝ}

/-- Along the graphs `κ = 1 + ε² A` with `|ε A| < 2` the potential of the transition approximation
minus the mean of the inward potential at `κ = 1` is bounded with all derivatives, if `A` and the
layer potential `pot` are. -/
private theorem sub_mean_bounded {ε : P → ℝ} {Y : P → Set (ℝ × ℝ)} {lam : P → ℝ × ℝ → ℝ} {E : OuterChartEntry P}
    (h : OuterChartEntryBounds N Λ ε lam Y E) (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) {R : ℝ}
    {A pot : P → OuterChartPoint → ℝ} (hA : OuterChartBandBounded R Y A) (hpot : OuterChartBandBounded R Y pot)
    (hm : ∀ i, ∀ q ∈ outerChartBand R (Y i), ε i * A i q ∈ Ioo (-2 : ℝ) 2) :
    OuterChartBandBounded R Y fun i q ↦ E.inward i (ε i * A i q, q.2) + ε i ^ 4 * pot i q - E.mean i q.2.1 := by
  have hY := h.isOpen
  have hε := h.small
  have hpow (k : ℕ) : ∀ i, |ε i ^ k| ≤ 1 := fun i ↦ by
    rw [abs_of_nonneg (pow_nonneg (hε i).1.le _)]
    exact pow_le_one₀ (hε i).1.le (hε i).2
  have h₂ : OuterChartSlabBounded Y fun i z ↦ outerChartPrimitiveSum N Λ (lam i) (ε i) 1 z :=
    fun n ↦ (outerChartPrimitiveSum_one_bounded h.envelopes hN hΛ hε n).mono_set
      (fun _ ↦ subset_univ _) fun _ ↦ subset_univ _
  refine ((((h₂.band hY).const_mul hY (hpow 2)).add hY ((h.rest.band hY).const_mul hY (hpow 3))).add hY
    ((h.increment_bounded hA hm).add hY (hpot.const_mul hY (hpow 4)))).congr hY fun i q hq ↦ ?_
  have h₃ := h.one i q.2 hq.2
  change E.inward i (ε i * A i q, q.2) + ε i ^ 4 * pot i q - E.mean i q.2.1 = _
  linear_combination h₃

/-- The potential of a layer on its graphs minus the mean of the inward potential at `κ = 1` is
bounded with all derivatives, uniformly over the charts with `ε ≤ D.ε₀`. -/
theorem OuterChartSeedLink.outerChartRef_potential_sub_mean (h : OuterChartSeedLink T N Λ lam mean heat rest)
    (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) (j : P → K) {J n : ℕ} (D : OuterChartLayer T J n) :
    OuterChartBandBounded (outerChartStart n) (fun i : {i // outerChartScale S (j i) ≤ D.ε₀} ↦ S.disk (j i.1))
      fun i q ↦ D.potential (j i.1) q - mean (j i.1) q.2.1 := by
  have hs := D.small
  have hR := two_le_outerChartStart n
  have hRhi := D.start_lt
  let Q := {i // outerChartScale S (j i) ≤ D.ε₀}
  let k : Q → {k // S.eps (S.base k) ≤ D.ε₀} := fun i ↦ ⟨j i.1, i.2⟩
  refine (sub_mean_bounded ((h.entry_bounds hN hΛ).reindex fun i : Q ↦ j i.1) hN hΛ
    (hs.rise_good.1.outerChart_layer_band hR hRhi k)
    ((hs.coeff.root_good.mul (SeedTaperCoeff.pot_good (C := hs.coeff) D.good)).1.outerChart_layer_band hR hRhi k)
      fun i q hq ↦ ?_).congr (fun i ↦ S.disk_open _) fun i q _ ↦ ?_
  · have h₁ := abs_le.mp (hs.inArg_le (k i) _ (outerChartBand_mem_layer (k := k i) hR hRhi hq))
    change S.eps (S.base (k i).1) * T.rise D.ε₀ (k i) (outerChartLiftPoint q) ∈ _
    change -1 ≤ S.eps (S.base (k i).1) * T.rise D.ε₀ (k i) (outerChartLiftPoint q) ∧
      S.eps (S.base (k i).1) * T.rise D.ε₀ (k i) (outerChartLiftPoint q) ≤ 1 at h₁
    exact ⟨by linarith only [h₁.1], by linarith only [h₁.2]⟩
  · unfold OuterChartLayer.potential OuterChartLayer.graph
    rw [outerChartSeedAt_eq (k i).2, outerChartSeedAt_eq (k i).2]
    rfl

/-- Spatial words of a function depend only on its values at the same value of the evolution
variable. -/
theorem outerChartRef_word_slice {g : OuterChartPoint → ℝ} (hg : ContDiff ℝ ∞ g) (ε : ℝ) (u : List BootLetter)
    (s : ℝ) (z : OuterChartPoint) : outerChartWord (outerChartLetter ε) (u.map some) (fun z ↦ g (s, z.2)) z =
      outerChartWord (outerChartLetter ε) (u.map some) g (s, z.2) := by
  induction u generalizing z with
  | nil => rfl
  | cons l u ih =>
    have hsm := contDiff_outerChartWord (δ := outerChartLetter ε) hg (u.map some)
    have e : outerChartWord (outerChartLetter ε) (u.map some) (fun z ↦ g (s, z.2)) =
        fun z ↦ outerChartWord (outerChartLetter ε) (u.map some) g (s, z.2) := funext ih
    rw [List.map_cons, outerChartWord_cons, outerChartWord_cons, e]
    have h := ((hsm.differentiable (by simp) (s, z.2)).hasFDerivAt.comp z
      ((hasFDerivAt_const s z).prodMk hasFDerivAt_snd)).fderiv
    refine Eq.trans (congrArg (fun L : OuterChartPoint →L[ℝ] ℝ ↦ L (outerChartLetter ε (some l))) h) ?_
    rfl

/-- Two functions which are smooth near points `(s, Y)` and `(s', Y)`, and agree on the two slices
near `Y`, have the same spatial words there. -/
theorem outerChartRef_word_eq_of_slices {f g : OuterChartPoint → ℝ} {s s' : ℝ} {Y : InwardTraceParameters}
    (hf : ∀ᶠ p in 𝓝 ((s, Y) : OuterChartPoint), ContDiffAt ℝ ∞ f p)
    (hg : ∀ᶠ p in 𝓝 ((s', Y) : OuterChartPoint), ContDiffAt ℝ ∞ g p)
    (h : ∀ᶠ y in 𝓝 Y, f (s, y) = g (s', y)) (ε : ℝ) (u : List BootLetter) :
    outerChartWord (outerChartLetter ε) (u.map some) f (s, Y) =
      outerChartWord (outerChartLetter ε) (u.map some) g (s', Y) := by
  obtain ⟨f₁, hf₁, hff⟩ := outerChart_exists_germ_of_eventually hf
  obtain ⟨g₁, hg₁, hgg⟩ := outerChart_exists_germ_of_eventually hg
  have hc (a : ℝ) : Tendsto (fun z : OuterChartPoint ↦ ((a, z.2) : OuterChartPoint)) (𝓝 (s, Y)) (𝓝 (a, Y)) :=
    (Continuous.prodMk_right a |>.comp continuous_snd).tendsto' _ _ rfl
  have hy : Tendsto (fun z : OuterChartPoint ↦ z.2) (𝓝 (s, Y)) (𝓝 Y) := continuous_snd.tendsto' _ _ rfl
  have h₁ : (fun z : OuterChartPoint ↦ f₁ (s, z.2)) =ᶠ[𝓝 (s, Y)] fun z ↦ g₁ (s', z.2) := by
    filter_upwards [(hc s).eventually hff, (hc s').eventually hgg, hy.eventually h] with z h₂ h₃ h₄
    exact h₂.trans (h₄.trans h₃.symm)
  have hgerm {a b : OuterChartPoint → ℝ} {q : OuterChartPoint} (hab : a =ᶠ[𝓝 q] b) :
      outerChartWord (outerChartLetter ε) (u.map some) a q = outerChartWord (outerChartLetter ε) (u.map some) b q := by
    obtain ⟨W, hW, hWo, hqW⟩ := eventually_nhds_iff.mp hab
    exact outerChartWord_congr_of_isOpen hWo hW _ hqW
  rw [← hgerm hff, ← hgerm hgg]
  refine (outerChartRef_word_slice hf₁ ε u s (s, Y)).symm.trans ((hgerm h₁).trans ?_)
  exact outerChartRef_word_slice hg₁ ε u s' (s, Y)

/-- The spatial words through order `M` of the potential of a layer on the graph `r = R₀` are at
most `ε ^ (-a - 1)`, if `ε ^ a` times the mean of the inward potential at `κ = 1` is bounded with
`M` derivatives over the charts. This is for `ε` below a number which depends on the traces, the
layer and `M`. -/
theorem OuterChartSeedLink.exists_outerChartRef_potential_word (h : OuterChartSeedLink T N Λ lam mean heat rest)
    (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) {j : P → K} {a M : ℕ}
    (hmean : OuterChartJetBounded M (fun i ↦ S.disk (j i)) (fun i ↦ S.disk (j i))
      fun i y ↦ outerChartScale S (j i) ^ a * mean (j i) y)
    {J n : ℕ} (D : OuterChartLayer T J n) : ∃ ε₁ > (0 : ℝ), ∀ i, outerChartScale S (j i) ≤ ε₁ →
      ∀ Y : InwardTraceParameters, Y.1 ∈ S.disk (j i) →
        (∀ᶠ p in 𝓝 ((outerChartStart n, Y) : OuterChartPoint), ContDiffAt ℝ ∞ (D.potential (j i)) p) ∧
        ∀ u : List BootLetter, u.length ≤ M → |outerChartWord (outerChartLetter (outerChartScale S (j i))) (u.map some)
          (D.potential (j i)) (outerChartStart n, Y)| ≤ (outerChartScale S (j i) ^ (a + 1))⁻¹ := by
  obtain ⟨hsm, C, hC⟩ : OuterChartJetBounded M
      (fun i : {i // outerChartScale S (j i) ≤ D.ε₀} ↦ outerChartBand (outerChartStart n) (S.disk (j i.1)))
      (fun i ↦ outerChartBand (outerChartStart n) (S.disk (j i.1)))
        fun i q ↦ outerChartScale S (j i.1) ^ a * D.potential (j i.1) q := by
    have hband (i : {i // outerChartScale S (j i) ≤ D.ε₀}) :=
      isOpen_outerChartBand (R := outerChartStart n) (S.disk_open (j i.1))
    have hbs (i : {i // outerChartScale S (j i) ≤ D.ε₀}) : outerChartBand (outerChartStart n) (S.disk (j i.1)) ⊆
      outerChartBand (outerChartStart n) (S.disk (j i.1)) := subset_rfl
    let L : OuterChartPoint →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ InwardTraceParameters)
    have h₁ : OuterChartJetBounded M
        (fun i : {i // outerChartScale S (j i) ≤ D.ε₀} ↦ S.disk (j i.1)) (fun i ↦ S.disk (j i.1))
          fun i y ↦ outerChartScale S (j i.1) ^ a * mean (j i.1) y :=
      ⟨fun i ↦ hmean.1 i.1, hmean.2.imp fun _ hC m hm i ↦ hC m hm i.1⟩
    have h₂ := h₁.comp_slope (OuterChartJetSlope.linear (fun _ : {i // outerChartScale S (j i) ≤ D.ε₀} ↦ L)
      fun _ ↦ le_rfl) (fun i ↦ S.disk_open _) (fun _ ↦ subset_rfl) hband hbs (fun i q hq ↦ hq.2) fun i q hq ↦ hq.2
    have h₃ := (h.outerChartRef_potential_sub_mean hN hΛ j D M).const_mul hband hbs
      (c := fun i ↦ outerChartScale S (j i.1) ^ a) (C := 1) fun i ↦ by
        have hε := outerChartScale_mem S (j i.1)
        rw [abs_of_nonneg (pow_nonneg hε.1.le _)]
        exact pow_le_one₀ hε.1.le hε.2
    refine (h₂.add h₃ hband hbs).congr hband hbs fun i q _ ↦ ?_
    change _ = outerChartScale S (j i.1) ^ a * mean (j i.1) q.2.1 +
      outerChartScale S (j i.1) ^ a * (D.potential (j i.1) q - mean (j i.1) q.2.1)
    ring
  have hC' : 0 ≤ |C| * 8 ^ M := by positivity
  refine ⟨min D.ε₀ (1 / (|C| * 8 ^ M + 1)), lt_min D.pos (by positivity), fun i hi Y hY ↦ ?_⟩
  have hε := S.eps_pos (S.base (j i))
  change 0 < outerChartScale S (j i) at hε
  have hsum : outerChartScale S (j i) * (|C| * 8 ^ M + 1) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (hi.trans (min_le_right _ _))
  set ε := outerChartScale S (j i)
  let i' : {i // outerChartScale S (j i) ≤ D.ε₀} := ⟨i, hi.trans (min_le_left _ _)⟩
  have hq : ((outerChartStart n, Y) : OuterChartPoint) ∈ outerChartBand (outerChartStart n) (S.disk (j i)) :=
    ⟨⟨by linarith only, by linarith only⟩, hY⟩
  have hopen := isOpen_outerChartBand (R := outerChartStart n) (S.disk_open (j i))
  have hpa : 0 < ε ^ a := pow_pos hε a
  have hat {p : OuterChartPoint} (hp : p ∈ outerChartBand (outerChartStart n) (S.disk (j i))) :
      ContDiffAt ℝ ∞ (D.potential (j i)) p := by
    have h₁ : ContDiffAt ℝ ∞ (fun q ↦ ε ^ a * D.potential (j i) q) p :=
      (hsm i').contDiffAt (hopen.mem_nhds hp)
    refine ((contDiffAt_const (c := (ε ^ a)⁻¹)).mul h₁).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ ?_)
    dsimp only
    rw [inv_mul_cancel_left₀ hpa.ne']
  refine ⟨mem_of_superset (hopen.mem_nhds hq) fun p hp ↦ hat hp, fun u hu ↦ ?_⟩
  obtain ⟨g, hg, hge⟩ := outerChart_exists_germ hopen (hsm i') hq
  have h₁ : D.potential (j i) =ᶠ[𝓝 ((outerChartStart n, Y) : OuterChartPoint)] fun q ↦ (ε ^ a)⁻¹ * g q :=
    hge.mono fun q hq ↦ by
      dsimp only
      rw [hq]
      exact (inv_mul_cancel_left₀ hpa.ne' _).symm
  obtain ⟨W, hW, hWo, hqW⟩ := eventually_nhds_iff.mp h₁
  rw [outerChartWord_congr_of_isOpen hWo hW _ hqW, outerChartWord_const_mul _ hg, abs_mul, abs_of_pos (inv_pos.mpr hpa)]
  have hmap : outerChartWord (outerChartLetter ε) (u.map some) g =
      outerChartWord (fun l ↦ outerChartLetter ε (some l)) u g := by
    clear hu
    induction u with
    | nil => rfl
    | cons l u ih => rw [List.map_cons, outerChartWord_cons, outerChartWord_cons, ih]
  have hl (l : BootLetter) : ‖outerChartLetter ε (some l)‖ ≤ 8 := by
    change ‖((0 : ℝ), outerChartDirection l)‖ ≤ 8
    exact max_le (by norm_num) (norm_outerChartDirection_le l)
  have h₂ : |outerChartWord (outerChartLetter ε) (u.map some) g (outerChartStart n, Y)| ≤ |C| * 8 ^ M := by
    rw [hmap]
    refine (abs_outerChartWord_le_iteratedFDeriv hg u hl _).trans ?_
    have h₃ : iteratedFDeriv ℝ u.length g (outerChartStart n, Y) = _ := (hge.iteratedFDeriv ℝ u.length).self_of_nhds
    rw [h₃]
    exact mul_le_mul ((hC u.length hu i' _ hq).trans (le_abs_self C)) (pow_le_pow_right₀ (by norm_num) hu)
      (by positivity) (abs_nonneg C)
  refine (mul_le_mul_of_nonneg_left h₂ (inv_pos.mpr hpa).le).trans ?_
  rw [pow_succ, mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hpa).le
  rw [← one_div, le_div_iff₀ hε]
  linarith only [hsum, hε]

end NLW
