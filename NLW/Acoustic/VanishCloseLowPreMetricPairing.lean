module

public import NLW.Acoustic.VanishCloseLowPreMetricSymbol
public import NLW.Scalar.GraphScalarFaceExtraction

import all NLW.Acoustic.VanishCloseLowPreMetricSymbol
import all NLW.Scalar.GraphScalarFaceExtraction
import all NLW.Scalar.WeylLpExtraction
import all NLW.Scalar.WeylSmoothJetApproximation
import all NLW.Scalar.WeylBound
import all NLW.Scalar.FreeFrequency
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Change of the metric in the low pairings

Lemma 8.11, with the Weyl calculus of Appendix B.4. On states escaping bounded frequencies, the
pairings in a metric with eight derivatives have the limits given by the pairings in a smooth
comparison metric with the rescaled tests. The high frequencies are controlled by the uniform
closeness of the symbols, and the bounded frequencies by the escape.

* `norm_sub_lowPre_pairing_le_order_neg_one`: amplitudes differing by a term of order minus one.
* `tendsto_lowPre_change_metric`: the change of the metric in the limit.
-/

public section

noncomputable section

open Filter MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace Topology FourierTransform ComplexConjugate

namespace NLW

local notation "Metric₃" => (WeylPhaseAmbient × Space → Space →L[ℝ] Space)
local notation "J" => japaneseBracket

section Shift

variable {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]

/-- Two amplitudes of order zero whose difference has order minus one have pairings differing by the
norm of order minus one of the state. -/
theorem norm_sub_lowPre_pairing_le_order_neg_one
    {a b : T × Space × Space → ℂ} {W Z : Space → ℝ} {u : T × Space → ℂ}
    (ha : Measurable a) (hb : Measurable b) (hu : Measurable u) (hu₂ : MemLp u 2 (τ.prod volume))
    (hW : Integrable W) (haW : ∀ t z ξ, ‖a (t, z, ξ)‖ ≤ W z) (hbW : ∀ t z ξ, ‖b (t, z, ξ)‖ ≤ W z)
    (hZ₀ : ∀ z, 0 ≤ Z z) (hZ : Integrable fun z ↦ Z z * (2 * J z))
    (hab : ∀ t z ξ, ‖(a - b) (t, z, ξ)‖ ≤ Z z * J ξ ^ (-1 : ℝ)) :
    ‖(∫ x, timeWeylShiftIntegral volume a u x * conj (u x) ∂(τ.prod volume)).re -
      (∫ x, timeWeylShiftIntegral volume b u x * conj (u x) ∂(τ.prod volume)).re‖ ≤
      (∫ z, Z z * (2 * J z)) * lpNorm (spatialFourierWeight (-1) u) 2 (τ.prod volume) *
        lpNorm u 2 (τ.prod volume) := by
  have hia := ae_integrable_timeWeylShiftKernel ha hu hu₂ hW haW
  have hib := ae_integrable_timeWeylShiftKernel hb hu hu₂ hW hbW
  have ha₂ := memLp_weyl_joint_order_zero ha hW haW hu hu₂
  have hb₂ := memLp_weyl_joint_order_zero hb hW hbW hu hu₂
  have he : ∀ᵐ x ∂(τ.prod volume), timeWeylShiftIntegral volume (a - b) u x =
      timeWeylShiftIntegral volume a u x - timeWeylShiftIntegral volume b u x := by
    filter_upwards [hia, hib] with x hia hib
    simpa only [timeWeylShiftIntegral, weylShiftIntegral, Pi.sub_apply, sub_mul] using
      integral_sub hia hib
  have hcu : MemLp (fun x ↦ conj (u x)) 2 (τ.prod volume) :=
    hu₂.mono (Complex.continuous_conj.comp_aestronglyMeasurable hu₂.aestronglyMeasurable)
      (.of_forall fun x ↦ (Complex.norm_conj (u x)).le)
  have heq :
      (∫ x, timeWeylShiftIntegral volume (a - b) u x * conj (u x) ∂(τ.prod volume)).re =
        (∫ x, timeWeylShiftIntegral volume a u x * conj (u x) ∂(τ.prod volume)).re -
        (∫ x, timeWeylShiftIntegral volume b u x * conj (u x) ∂(τ.prod volume)).re := by
    have hai : Integrable (fun x ↦ timeWeylShiftIntegral volume a u x * conj (u x))
        (τ.prod volume) := ha₂.integrable_mul hcu
    have hbi : Integrable (fun x ↦ timeWeylShiftIntegral volume b u x * conj (u x))
        (τ.prod volume) := hb₂.integrable_mul hcu
    rw [integral_congr_ae (he.mono fun x hx ↦ by rw [hx, sub_mul]),
      integral_sub hai hbi, Complex.sub_re]
  have hexp : |(-1 : ℝ) - -1| + |(-1 : ℝ)| = 1 := by norm_num
  have hh := memLp_timeWeylShiftIntegral (τ := τ) (ν := (volume : Measure Space)) (A := Z) (-1) (-1)
    (ha.sub hb) hu (.of_forall fun t ↦ .of_forall fun z ξ ↦ hab t z ξ)
    (by simpa only [hexp, Real.rpow_one] using hZ)
    (C := ∫ z, Z z * (2 * J z)) (integral_nonneg fun z ↦
      mul_nonneg (hZ₀ z) (mul_nonneg zero_le_two (japaneseBracket_pos z).le))
    (by simp only [hexp, Real.rpow_one, le_refl])
    (memLp_spatialFourierWeight_of_nonpos (by norm_num) hu₂).1
  simp only [sub_self, spatialFourierWeight_zero] at hh
  rw [← heq, Real.norm_eq_abs]
  exact (abs_re_integral_mul_conj_le hh.1 hu₂).trans (mul_le_mul_of_nonneg_right hh.2 lpNorm_nonneg)

end Shift

section Fourier

/-- The Fourier transforms of two functions with close jets on a common compact support. -/
private theorem norm_lowPre_fourier_sub_le {K : Set Space} (hK : IsCompact K) {f g : Space → ℂ}
    (hf : ContDiff ℝ (8 : ℕ) f) (hg : ContDiff ℝ (8 : ℕ) g) (hsf : tsupport f ⊆ K)
    (hsg : tsupport g ⊆ K) {ε : ℝ}
    (h : ∀ j ≤ 8, ∀ y, ‖iteratedFDeriv ℝ j f y - iteratedFDeriv ℝ j g y‖ ≤ ε) (z : Space) :
    ‖𝓕 f z - 𝓕 g z‖ ≤ compactFourierDecayConstant 4 K * ε * J z ^ (-8 : ℤ) := by
  have hfi : Integrable f :=
    hf.continuous.integrable_of_hasCompactSupport (hK.of_isClosed_subset isClosed_closure hsf)
  have hgi : Integrable g :=
    hg.continuous.integrable_of_hasCompactSupport (hK.of_isClosed_subset isClosed_closure hsg)
  have he : 𝓕 (f - g) z = 𝓕 f z - 𝓕 g z := by
    simp only [Real.fourier_eq, Pi.sub_apply, smul_sub]
    exact integral_sub ((Real.fourierIntegral_convergent_iff z).2 hfi)
      ((Real.fourierIntegral_convergent_iff z).2 hgi)
  have hs : tsupport (f - g) ⊆ K := by
    refine closure_minimal (fun y hy ↦ ?_) hK.isClosed
    by_contra hyK
    have h₁ := image_eq_zero_of_notMem_tsupport (f := f) (fun h ↦ hyK (hsf h))
    have h₂ := image_eq_zero_of_notMem_tsupport (f := g) (fun h ↦ hyK (hsg h))
    exact hy (by simp only [Pi.sub_apply, h₁, h₂, sub_self])
  rw [← he]
  refine norm_fourier_le_compact_derivative_bound (n := 4) hK (hf.sub hg) hs (fun j hj' y ↦ ?_) z
  change ‖iteratedFDeriv ℝ j (f - g) y‖ ≤ ε
  rw [iteratedFDeriv_sub_apply (hf.of_le (by exact_mod_cast hj')).contDiffAt
    (hg.of_le (by exact_mod_cast hj')).contDiffAt]
  exact h j hj' y

private theorem integrable_lowPre_bracket_neg_eight :
    Integrable fun z : Space ↦ J z ^ (-8 : ℤ) := by
  refine integrable_japaneseBracket_neg_four.mono' (lipschitzWith_japaneseBracket.continuous.zpow₀
    (-8) (fun z ↦ Or.inl (japaneseBracket_pos z).ne')).aestronglyMeasurable (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (zpow_nonneg (japaneseBracket_pos z).le _)]
  exact zpow_le_zpow_right₀ (one_le_japaneseBracket z) (by decide)

private theorem integrable_lowPre_bracket_neg_eight_mul :
    Integrable fun z : Space ↦ J z ^ (-8 : ℤ) * (2 * J z) := by
  have hc : Continuous fun z : Space ↦ J z ^ (-8 : ℤ) * (2 * J z) :=
    (lipschitzWith_japaneseBracket.continuous.zpow₀ (-8)
      (fun z ↦ Or.inl (japaneseBracket_pos z).ne')).mul
        (continuous_const.mul lipschitzWith_japaneseBracket.continuous)
  refine (integrable_japaneseBracket_neg_four.const_mul 2).mono' hc.aestronglyMeasurable
    (.of_forall fun z ↦ ?_)
  have hj := japaneseBracket_pos z
  rw [Real.norm_of_nonneg (by positivity)]
  calc J z ^ (-8 : ℤ) * (2 * J z) = 2 * J z ^ (-7 : ℤ) := by
        rw [show (-7 : ℤ) = -8 + 1 by norm_num, zpow_add₀ hj.ne', zpow_one]
        ring
    _ ≤ 2 * J z ^ (-4 : ℤ) := mul_le_mul_of_nonneg_left
        (zpow_le_zpow_right₀ (one_le_japaneseBracket z) (by decide)) zero_le_two

end Fourier

section Change

variable {T : Type*} [MeasurableSpace T]

/-- The shift amplitude of the pairing with a fast angle. -/
private def lowPreAmplitude (B : Metric₃) (χ ρ : Space → ℝ) (q : FastWeylTestAmbient → ℝ)
    (θ : T → Circle) (p : T → WeylPhaseAmbient) (H N : T → ℝ) (w : T × Space × Space) : ℂ :=
  𝓕 (lowPreSymbol B χ ρ q (θ w.1) (p w.1) (H w.1) (N w.1) w.2.2) w.2.1

private theorem evaluatedFastWeylPairing_eq_lowPre (τ : Measure T) (B : Metric₃) (χ ρ : Space → ℝ)
    (q : FastWeylTestAmbient → ℝ) (θ : T → Circle) (p : T → WeylPhaseAmbient) (H N : T → ℝ)
    (u : T × Space → ℂ) : evaluatedFastWeylPairing τ B χ ρ q θ p H N u =
      (∫ x, timeWeylShiftIntegral volume (lowPreAmplitude B χ ρ q θ p H N) u x *
        conj (u x) ∂(τ.prod volume)).re := rfl

private theorem measurable_lowPreAmplitude {B : Metric₃} {χ ρ : Space → ℝ}
    {q : FastWeylTestAmbient → ℝ} {θ : T → Circle} {p : T → WeylPhaseAmbient} {H N : T → ℝ}
    (hB : Continuous B) (hχ : Measurable χ) (hρ : Measurable ρ) (hq : Measurable q)
    (hθ : Measurable θ) (hp : Measurable p) (hH : Measurable H) (hN : Measurable N) :
    Measurable (lowPreAmplitude B χ ρ q θ p H N) := by
  let f (t : T) (ξ : Space) := lowPreSymbol B χ ρ q (θ t) (p t) (H t) (N t) ξ
  have hf : Measurable (fun w : (T × Space) × Space ↦ f w.1.1 w.1.2 w.2) := by
    have hχm := Complex.continuous_ofReal.measurable.comp hχ
    have hρm := (Complex.continuous_ofReal.measurable.comp hρ).pow_const 2
    have hqm := Complex.continuous_ofReal.measurable.comp hq
    have hbe : Continuous (fun w : (WeylPhaseAmbient × Space) × Space ↦ B w.1 w.2) :=
      (hB.comp continuous_fst).clm_apply continuous_snd
    have hb := hbe.measurable.comp
      (((hp.comp measurable_fst.fst).prodMk measurable_snd).prodMk measurable_fst.snd)
    have hlen : Measurable (fun w : (T × Space) × Space ↦
        Real.sqrt (1 + ⟪w.1.2, B (p w.1.1, w.2) w.1.2⟫_ℝ)) :=
      Real.continuous_sqrt.measurable.comp (measurable_const.add
        (continuous_inner.measurable.comp (measurable_fst.snd.prodMk hb)))
    have hk := (hH.comp measurable_fst.fst).mul hlen
    have hk' := hk.div (hN.comp (measurable_fst.fst : Measurable fun w : (T × Space) × Space ↦ w.1.1))
    have h1 : Measurable fun _ : (T × Space) × Space ↦ (1 : ℝ) := measurable_const
    have hs := (hk.div (h1.add hk)).prodMk (hk'.div (h1.add hk'))
    have hd : Measurable fun w : (T × Space) × Space ↦ ‖w.1.2‖⁻¹ • w.1.2 := by fun_prop
    exact (hρm.comp measurable_fst.snd).mul ((hχm.comp measurable_snd).mul
      (hqm.comp ((hθ.comp measurable_fst.fst).prodMk ((hp.comp measurable_fst.fst).prodMk
        (measurable_snd.prodMk (hd.prodMk hs))))))
  change Measurable ((spatialFourierSlices (fun w ↦ f w.1.1 w.1.2 w.2)) ∘
    (fun w : T × Space × Space ↦ ((w.1, w.2.2), w.2.1)))
  exact (measurable_spatialFourierSlices (T := T × Space) hf).comp
    ((measurable_fst.prodMk measurable_snd.snd).prodMk measurable_snd.fst)

variable {τ : Measure T} [SFinite τ]

/-- Lemma 8.11: on states escaping bounded frequencies the limits of the pairings in a metric with
eight derivatives are the limits of the pairings in the comparison metric with the rescaled tests,
along any sequence of smooth metrics approximating the first one. -/
theorem tendsto_lowPre_change_metric {B Bc : Metric₃} {B' : ℕ → Metric₃}
    {q : FastWeylTestAmbient → ℝ} {χ ρ : Space → ℝ} {r c : ℝ}
    (hc : 0 < c) (hB : ContDiff ℝ 8 B) (hBc : ContDiff ℝ 8 Bc) (hB' : ∀ i, ContDiff ℝ 8 (B' i))
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hEllc : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, Bc (p, y) v⟫_ℝ)
    (hEll' : ∀ i, ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B' i (p, y) v⟫_ℝ)
    (hclose : ∀ j ≤ 8, ∀ ε > 0, ∀ᶠ i in atTop, ∀ p ∈ weylPhaseTorus,
      ∀ y ∈ closedBall (0 : Space) r, ‖iteratedFDeriv ℝ j (fun x ↦ B' i (p, x)) y -
        iteratedFDeriv ℝ j (fun x ↦ B (p, x)) y‖ ≤ ε)
    {Ψ : ℕ → WeylTestAmbient → WeylTestAmbient} (hΨ : ∀ i, ContDiff ℝ ∞ (Ψ i))
    (hΨe : ∀ i, ∀ x : WeylTestAmbient, x.1 ∈ weylPhaseTorus → x.2.1 ∈ closedBall (0 : Space) r →
      ‖x.2.2.1‖ = 1 → x.2.2.2 ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 →
        Ψ i =ᶠ[𝓝 x] lowPreRescale (B' i) Bc)
    (hqc : Continuous q) (hq : ∀ z, ContDiff ℝ ∞ fun x ↦ q (z, x))
    (hjet : ∀ k ≤ 8, Continuous fun w : FastWeylTestAmbient ↦
      iteratedFDeriv ℝ k (fun x ↦ q (w.1, x)) w.2)
    (hχ : ContDiff ℝ ∞ χ) (hχr : tsupport χ ⊆ closedBall (0 : Space) r) (hρm : Measurable ρ)
    (hρ : ∀ ξ, |ρ ξ| ≤ 1) {θ : ℕ → T → Circle} {p : ℕ → T → WeylPhaseAmbient} {H N : ℕ → T → ℝ}
    {u : ℕ → T × Space → ℂ} (hθ : ∀ n, Measurable (θ n)) (hp : ∀ n, Measurable (p n))
    (hpT : ∀ n t, p n t ∈ weylPhaseTorus) (hHm : ∀ n, Measurable (H n)) (hH : ∀ n t, 0 ≤ H n t)
    (hNm : ∀ n, Measurable (N n)) (hN : ∀ n t, 0 < N n t) (hu : ∀ n, Measurable (u n))
    (hfree : free_of_bounded_frequencies (τ.prod volume) u) {l : ℕ → ℝ} {l₀ : ℝ}
    (hlim : ∀ i, Tendsto (fun n ↦ evaluatedFastWeylPairing τ Bc χ ρ (fun w ↦ q (w.1, Ψ i w.2))
      (θ n) (p n) (H n) (N n) (u n)) atTop (𝓝 (l i)))
    (hl : Tendsto l atTop (𝓝 l₀)) :
    Tendsto (fun n ↦ evaluatedFastWeylPairing τ B χ ρ q (θ n) (p n) (H n) (N n) (u n))
      atTop (𝓝 l₀) := by
  let K := closedBall (0 : Space) r
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨M₀, hM₀⟩ := hfree.2.1
  let M := max M₀ 0
  have hM (n : ℕ) : lpNorm (u n) 2 (τ.prod volume) ≤ M := (hM₀ n).trans (le_max_left _ _)
  have hM' : 0 ≤ M := le_max_right _ _
  let C := compactFourierDecayConstant 4 K
  have hC : 0 ≤ C := by unfold C compactFourierDecayConstant; positivity
  let I₀ := ∫ z : Space, J z ^ (-8 : ℤ)
  have hI₀ : 0 ≤ I₀ := integral_nonneg fun z ↦ zpow_nonneg (japaneseBracket_pos z).le _
  let I₁ := ∫ z : Space, J z ^ (-8 : ℤ) * (2 * J z)
  have hneg := (free_of_bounded_frequencies_iff_tendsto_spatialFourierWeight
    (neg_lt_zero.mpr zero_lt_one) hfree.1 hfree.2.1).1 hfree
  have hqΨc (i : ℕ) : Continuous fun w : FastWeylTestAmbient ↦ q (w.1, Ψ i w.2) :=
    hqc.comp (continuous_fst.prodMk ((hΨ i).continuous.comp continuous_snd))
  have hqΨ (i : ℕ) (z : Circle) : ContDiff ℝ ∞ fun x ↦ q (z, Ψ i x) := (hq z).comp (hΨ i)
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  let e := ε / (4 * (1 + C * I₀ * M ^ 2))
  have he : 0 < e := div_pos hε (by positivity)
  obtain ⟨k, hk, hkl⟩ := ((eventually_lowPreSymbol_sub_le hc hB hBc hB' hEll hEllc hEll' hclose hΨ
    hΨe hq hjet hχ hχr hρ he).and (Metric.tendsto_nhds.1 hl (ε / 4) (by positivity))).exists
  obtain ⟨D₁, hD₁, hb₁⟩ := exists_lowPreSymbol_bound hc hB hEll hq hjet hχ hχr hρ
  obtain ⟨D₂, hD₂, hb₂⟩ := exists_lowPreSymbol_bound (q := fun w ↦ q (w.1, Ψ k w.2)) hc hBc hEllc
    (hqΨ k) (fun j hj ↦ continuous_lowPre_family_jet_comp
      (fun s ↦ (hq s).of_le (by simp)) ((hΨ k).of_le (by simp)) hjet hj) hχ hχr hρ
  let D := D₁ + D₂
  have hD : 0 ≤ D := add_nonneg hD₁ hD₂
  let R := japaneseBracket (0 : Space) + k
  have hR : 0 < R := add_pos_of_pos_of_nonneg (japaneseBracket_pos _) k.cast_nonneg
  have hsmall : Tendsto (fun n ↦ (C * D * R * I₁) *
      lpNorm (spatialFourierWeight (-1) (u n)) 2 (τ.prod volume) * M) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (hneg.const_mul (C * D * R * I₁)).mul_const M
  filter_upwards [hsmall.eventually_lt_const (show 0 < ε / 4 by positivity),
    Metric.tendsto_nhds.1 (hlim k) (ε / 4) (by positivity)] with n hn₁ hn₂
  let a := lowPreAmplitude B χ ρ q (θ n) (p n) (H n) (N n)
  let b := lowPreAmplitude Bc χ ρ (fun w ↦ q (w.1, Ψ k w.2)) (θ n) (p n) (H n) (N n)
  have ha : Measurable a := measurable_lowPreAmplitude hB.continuous hχ.continuous.measurable hρm
    hqc.measurable (hθ n) (hp n) (hHm n) (hNm n)
  have hb : Measurable b := measurable_lowPreAmplitude hBc.continuous hχ.continuous.measurable hρm
    (hqΨc k).measurable (hθ n) (hp n) (hHm n) (hNm n)
  let Q : Set (T × Space × Space) := {w | (k : ℝ) ≤ ‖w.2.2‖}
  have hQ : MeasurableSet Q := measurableSet_le measurable_const measurable_snd.snd.norm
  classical
  let m (w : T × Space × Space) : ℂ := if w ∈ Q then b w else a w
  have hm : Measurable m := hb.ite hQ ha
  have hsa (t : T) (ξ : Space) := contDiff_lowPreSymbol (z := θ n t) (ρ := ρ) hc hB hEll hq hχ
    (hpT n t) (hH n t) (hN n t) ξ
  have hsb (t : T) (ξ : Space) := contDiff_lowPreSymbol (q := fun w ↦ q (w.1, Ψ k w.2))
    (z := θ n t) (ρ := ρ) hc hBc hEllc (hqΨ k) hχ (hpT n t) (hH n t) (hN n t) ξ
  have haW (t : T) (z ξ : Space) : ‖a (t, z, ξ)‖ ≤ C * D * J z ^ (-8 : ℤ) :=
    norm_fourier_le_compact_derivative_bound (n := 4) hK (hsa t ξ)
      ((tsupport_lowPreSymbol_subset _ _ _ _ _ _ _ _ _).trans hχr) (fun j hj y ↦
        (hb₁ _ _ (hpT n t) _ (hH n t) _ (hN n t) ξ j hj y).trans (le_add_of_nonneg_right hD₂)) z
  have hbW (t : T) (z ξ : Space) : ‖b (t, z, ξ)‖ ≤ C * D * J z ^ (-8 : ℤ) :=
    norm_fourier_le_compact_derivative_bound (n := 4) hK (hsb t ξ)
      ((tsupport_lowPreSymbol_subset _ _ _ _ _ _ _ _ _).trans hχr) (fun j hj y ↦
        (hb₂ _ _ (hpT n t) _ (hH n t) _ (hN n t) ξ j hj y).trans (le_add_of_nonneg_left hD₁)) z
  have hmW (t : T) (z ξ : Space) : ‖m (t, z, ξ)‖ ≤ C * D * J z ^ (-8 : ℤ) := by
    dsimp only [m]
    split_ifs
    exacts [hbW t z ξ, haW t z ξ]
  have hW : Integrable fun z : Space ↦ C * D * J z ^ (-8 : ℤ) :=
    integrable_lowPre_bracket_neg_eight.const_mul _
  have ham (t : T) (z ξ : Space) : ‖(a - m) (t, z, ξ)‖ ≤ C * e * J z ^ (-8 : ℤ) := by
    have h₀ : 0 ≤ C * e * J z ^ (-8 : ℤ) :=
      mul_nonneg (mul_nonneg hC he.le) (zpow_nonneg (japaneseBracket_pos z).le _)
    by_cases hw : (t, z, ξ) ∈ Q
    · have hmb : m (t, z, ξ) = b (t, z, ξ) := ite_eq_left hw
      rw [Pi.sub_apply, hmb]
      exact norm_lowPre_fourier_sub_le hK (hsa t ξ) (hsb t ξ)
        ((tsupport_lowPreSymbol_subset _ _ _ _ _ _ _ _ _).trans hχr)
        ((tsupport_lowPreSymbol_subset _ _ _ _ _ _ _ _ _).trans hχr)
        (fun j hj y ↦ hk j hj k le_rfl _ _ (hpT n t) _ (hH n t) _ (hN n t) ξ hw y) z
    · have hma : m (t, z, ξ) = a (t, z, ξ) := ite_eq_right hw
      rw [Pi.sub_apply, hma, sub_self, norm_zero]
      exact h₀
  have hmb (t : T) (z ξ : Space) :
      ‖(m - b) (t, z, ξ)‖ ≤ (C * D * R) * J z ^ (-8 : ℤ) * J ξ ^ (-1 : ℝ) := by
    have h₀ : 0 ≤ (C * D * R) * J z ^ (-8 : ℤ) := mul_nonneg
      (mul_nonneg (mul_nonneg hC hD) hR.le) (zpow_nonneg (japaneseBracket_pos z).le _)
    by_cases hw : (t, z, ξ) ∈ Q
    · have hmb : m (t, z, ξ) = b (t, z, ξ) := ite_eq_left hw
      rw [Pi.sub_apply, hmb, sub_self, norm_zero]
      exact mul_nonneg h₀ (Real.rpow_nonneg (japaneseBracket_pos ξ).le _)
    · have hma : m (t, z, ξ) = a (t, z, ξ) := ite_eq_right hw
      rw [Pi.sub_apply, hma]
      have hξ : J ξ ≤ R := by
        have h₁ : J ξ ≤ J (0 : Space) + ‖ξ‖ := by
          simpa only [zero_add] using japaneseBracket_add_le (0 : Space) ξ
        exact h₁.trans (add_le_add_right (not_le.1 hw).le _)
      have hone : 1 ≤ R * J ξ ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, ← div_eq_mul_inv]
        exact (one_le_div (japaneseBracket_pos ξ)).2 hξ
      have hdiff := norm_lowPre_fourier_sub_le hK (hsa t ξ) (hsb t ξ)
        ((tsupport_lowPreSymbol_subset _ _ _ _ _ _ _ _ _).trans hχr)
        ((tsupport_lowPreSymbol_subset _ _ _ _ _ _ _ _ _).trans hχr)
        (ε := D) (fun j hj y ↦ (norm_sub_le _ _).trans (add_le_add
          (hb₁ _ _ (hpT n t) _ (hH n t) _ (hN n t) ξ j hj y)
          (hb₂ _ _ (hpT n t) _ (hH n t) _ (hN n t) ξ j hj y))) z
      refine hdiff.trans ?_
      have h₂ : 0 ≤ C * D * J z ^ (-8 : ℤ) :=
        mul_nonneg (mul_nonneg hC hD) (zpow_nonneg (japaneseBracket_pos z).le _)
      calc C * D * J z ^ (-8 : ℤ) ≤ C * D * J z ^ (-8 : ℤ) * (R * J ξ ^ (-1 : ℝ)) :=
            le_mul_of_one_le_right h₂ hone
        _ = _ := by ring
  have hP₁ := norm_sub_joint_weyl_pairing_le ha hm (hu n) (hfree.1 n) hW
    (integrable_lowPre_bracket_neg_eight.const_mul (C * e))
    (fun z ↦ mul_nonneg (mul_nonneg hC he.le) (zpow_nonneg (japaneseBracket_pos z).le _)) haW ham
  have hP₂ := norm_sub_lowPre_pairing_le_order_neg_one hm hb (hu n) (hfree.1 n) hW hmW hbW
    (fun z ↦ mul_nonneg (mul_nonneg (mul_nonneg hC hD) hR.le)
      (zpow_nonneg (japaneseBracket_pos z).le _))
    ((integrable_lowPre_bracket_neg_eight_mul.const_mul (C * D * R)).congr
      (.of_forall fun z ↦ by ring)) hmb
  have hi₁ : (∫ z : Space, C * e * J z ^ (-8 : ℤ)) = C * e * I₀ := integral_const_mul _ _
  have hi₂ : (∫ z : Space, C * D * R * J z ^ (-8 : ℤ) * (2 * J z)) = C * D * R * I₁ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun z ↦ by ring)
  rw [hi₁] at hP₁
  rw [hi₂] at hP₂
  have hI₁ : 0 ≤ I₁ := integral_nonneg fun z ↦ mul_nonneg
    (zpow_nonneg (japaneseBracket_pos z).le _) (mul_nonneg zero_le_two (japaneseBracket_pos z).le)
  have hB₁ : C * e * I₀ * lpNorm (u n) 2 (τ.prod volume) ^ 2 ≤ ε / 4 := by
    have h₁ : C * e * I₀ * lpNorm (u n) 2 (τ.prod volume) ^ 2 ≤ C * e * I₀ * M ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lpNorm_nonneg (hM n) 2)
        (mul_nonneg (mul_nonneg hC he.le) hI₀)
    have h₂ : e * (4 * (1 + C * I₀ * M ^ 2)) = ε := div_mul_cancel₀ _ (by positivity)
    have h₃ : C * e * I₀ * M ^ 2 = e * (C * I₀ * M ^ 2) := by ring
    linarith only [h₁, h₂, h₃, he]
  have hB₂ : C * D * R * I₁ * lpNorm (spatialFourierWeight (-1) (u n)) 2 (τ.prod volume) *
      lpNorm (u n) 2 (τ.prod volume) < ε / 4 :=
    (mul_le_mul_of_nonneg_left (hM n) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC hD) hR.le)
      hI₁) lpNorm_nonneg)).trans_lt hn₁
  rw [Real.norm_eq_abs] at hP₁ hP₂
  rw [Real.dist_eq] at hn₂ hkl ⊢
  rw [evaluatedFastWeylPairing_eq_lowPre] at hn₂ ⊢
  have h₁ := abs_le.1 (hP₁.trans hB₁)
  have h₂ := abs_lt.1 (hP₂.trans_lt hB₂)
  have h₃ := abs_lt.1 hn₂
  have h₄ := abs_lt.1 hkl
  rw [abs_lt]
  constructor
  · linarith only [h₁.1, h₂.1, h₃.1, h₄.1]
  · linarith only [h₁.2, h₂.2, h₃.2, h₄.2]

end Change

end NLW
