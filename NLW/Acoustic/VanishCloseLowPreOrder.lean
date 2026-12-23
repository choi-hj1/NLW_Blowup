module

public import NLW.Acoustic.VanishCloseSlotCovAmplitude
public import NLW.Scalar.HighSignedReconstruction

import all NLW.Scalar.HighSignedReconstruction
import all NLW.Acoustic.VanishCloseSlotCovSwap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Order minus one for the divided tests of the low system

Step 1 of the proof of Lemma 8.11, orthogonality of the low fields: the harmonic test carries the
factor `H`, the constant cross test the factor `λ⁻¹`. On the low window `H λ` is bounded, so `H Q =
λ⁻¹ (H λ) Q` and both tests have the form `λ⁻¹ G(p, y, ξ / |ξ|, H λ)` with a smooth `G`.

These symbols have order `-1`, uniformly in `H`. Near a covector `ξ₀` the product `⟨ξ₀⟩ λ⁻¹ G` is an
evaluated compact test of order zero with the two scales `⟨ξ₀⟩⁻¹` and `(H ⟨ξ₀⟩)⁻¹`, so its bounds
are those of Appendix B.4, (B.19). The symbol `G` may also depend on `λ⁻¹`, which makes the class
stable under time derivatives.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "J" => japaneseBracket

variable {P : Type*}

/-- The metric frequency `(1 + ⟨ξ, B ξ⟩)^{1/2}`. -/
@[expose] def vanishCloseLowRoot (B : P × Space → Space →L[ℝ] Space) (p : P) (ξ y : Space) : ℝ :=
  Real.sqrt (1 + ⟪ξ, B (p, y) ξ⟫_ℝ)

/-- The test `λ⁻¹ G`, where `G` depends on the compactified frequency `H λ` and on `λ⁻¹`. -/
@[expose] def vanishCloseLowOrderTest (B : P × Space → Space →L[ℝ] Space) (χ ρ : Space → ℂ)
    (G : P × Space × Space × (ℝ × ℝ) → ℂ) (p : P) (H : ℝ) (ξ y : Space) : ℂ :=
  let r := vanishCloseLowRoot B p ξ y
  ρ ξ * (χ y * (((r⁻¹ : ℝ) : ℂ) * G (p, y, ‖ξ‖⁻¹ • ξ, (H * r / (1 + H * r), r⁻¹))))

/-- The order-zero test which represents `⟨ξ₀⟩ λ⁻¹ G` near `ξ₀`. The added parameter is
`⟨ξ₀⟩⁻¹`. -/
private def lowOrderLift (b : ℝ) (G : P × Space × Space × (ℝ × ℝ) → ℂ)
    (x : (P × ℝ) × Space × Space × (ℝ × ℝ)) : ℂ :=
  let m := (1 - x.2.2.2.1) / x.2.2.2.1
  ((Real.smoothTransition ((x.2.2.2.1 - b / 2) / (b / 2)) * m : ℝ) : ℂ) *
    G (x.1.1, x.2.1, x.2.2.1, (x.2.2.2.2, x.1.2 * m))

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

private theorem contDiff_lowOrderLift {b : ℝ} (hb : 0 < b)
    {G : P × Space × Space × (ℝ × ℝ) → ℂ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (lowOrderLift b G) := by
  have hu : ContDiff ℝ ∞ fun x : (P × ℝ) × Space × Space × (ℝ × ℝ) ↦ x.2.2.2.1 := by fun_prop
  refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
  rcases le_or_gt x.2.2.2.1 0 with hx | hx
  · have hz : lowOrderLift b G =ᶠ[𝓝 x] fun _ ↦ 0 := by
      have ho : ∀ᶠ y : (P × ℝ) × Space × Space × (ℝ × ℝ) in 𝓝 x, y.2.2.2.1 < b / 2 :=
        hu.continuous.continuousAt.eventually_lt_const (hx.trans_lt (half_pos hb))
      filter_upwards [ho] with y hy
      have hs : Real.smoothTransition ((y.2.2.2.1 - b / 2) / (b / 2)) = 0 :=
        Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith only [hy]) (half_pos hb).le)
      simp only [lowOrderLift, hs, zero_mul, Complex.ofReal_zero]
    exact contDiffAt_const.congr_of_eventuallyEq hz
  · have hm : ContDiffAt ℝ ∞ (fun x : (P × ℝ) × Space × Space × (ℝ × ℝ) ↦
        (1 - x.2.2.2.1) / x.2.2.2.1) x :=
      (contDiffAt_const.sub hu.contDiffAt).div hu.contDiffAt hx.ne'
    have hs : ContDiffAt ℝ ∞ (fun x : (P × ℝ) × Space × Space × (ℝ × ℝ) ↦
        Real.smoothTransition ((x.2.2.2.1 - b / 2) / (b / 2))) x :=
      (Real.smoothTransition.contDiff.comp
        ((hu.sub contDiff_const).div_const (b / 2))).contDiffAt
    have h₁ : ContDiff ℝ ∞ fun x : (P × ℝ) × Space × Space × (ℝ × ℝ) ↦ x.1.1 := by fun_prop
    have h₂ : ContDiff ℝ ∞ fun x : (P × ℝ) × Space × Space × (ℝ × ℝ) ↦ x.2.1 := by fun_prop
    have h₃ : ContDiff ℝ ∞ fun x : (P × ℝ) × Space × Space × (ℝ × ℝ) ↦ x.2.2.1 := by fun_prop
    have h₄ : ContDiff ℝ ∞ fun x : (P × ℝ) × Space × Space × (ℝ × ℝ) ↦ x.2.2.2.2 := by fun_prop
    have h₅ : ContDiff ℝ ∞ fun x : (P × ℝ) × Space × Space × (ℝ × ℝ) ↦ x.1.2 := by fun_prop
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x (hs.mul hm)).mul
      (hG.contDiffAt.comp x (h₁.contDiffAt.prodMk (h₂.contDiffAt.prodMk
        (h₃.contDiffAt.prodMk (h₄.contDiffAt.prodMk (h₅.contDiffAt.mul hm))))))

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
private theorem lowOrder_root_lower {B : P × Space → Space →L[ℝ] Space} {c : ℝ} (hc : 0 < c)
    {p : P} (hEll : ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ) (ξ y : Space) :
    Real.sqrt (min 1 c) * J ξ ≤ vanishCloseLowRoot B p ξ y := by
  rw [vanishCloseLowRoot, japaneseBracket, ← Real.sqrt_mul (le_min zero_le_one hc.le)]
  refine Real.sqrt_le_sqrt ?_
  have h₁ := min_le_left 1 c
  have h₂ := mul_le_mul_of_nonneg_right (min_le_right 1 c) (sq_nonneg ‖ξ‖)
  linarith only [h₁, h₂, hEll y ξ, mul_add (min 1 c) 1 (‖ξ‖ ^ 2), mul_one (min 1 c)]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- Near each covector the divided test is a compact test at the scales of that covector. -/
private theorem lowOrder_eventually_eq {B : P × Space → Space →L[ℝ] Space} {χ ρ : Space → ℂ}
    (G : P × Space × Space × (ℝ × ℝ) → ℂ) {c : ℝ} (hc : 0 < c) {p : P}
    (hEll : ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ) {H : ℝ} (hH : 0 < H) (ξ₀ : Space) :
    let a := Real.sqrt (min 1 c) / 2
    ∀ᶠ ξ in 𝓝 ξ₀, vanishCloseLowOrderTest B χ ρ G p H ξ =
      (J ξ₀)⁻¹ • compactWeylTestWithDirection (fun w : (P × ℝ) × Space ↦ B (w.1.1, w.2)) χ ρ
        (lowOrderLift (a / (1 + a)) G) (p, (J ξ₀)⁻¹) (J ξ₀)⁻¹ (H * J ξ₀)⁻¹ ξ := by
  intro a
  have hJ₀ := japaneseBracket_pos ξ₀
  have hm : 0 < Real.sqrt (min 1 c) := Real.sqrt_pos.mpr (lt_min one_pos hc)
  have ha : 0 < a := half_pos hm
  have hJc : Continuous (J : Space → ℝ) := (lipschitzWith_japaneseBracket (E := Space)).continuous
  filter_upwards [hJc.continuousAt.eventually_const_lt (half_lt_self hJ₀)] with ξ hξ
  funext y
  let r := vanishCloseLowRoot B p ξ y
  have hr : a * J ξ₀ ≤ r := by
    refine le_trans ?_ (lowOrder_root_lower hc hEll ξ y)
    have h := mul_le_mul_of_nonneg_left hξ.le hm.le
    dsimp only [a]
    linarith only [h]
  have hr₀ : 0 < r := (mul_pos ha hJ₀).trans_le hr
  let k := (J ξ₀)⁻¹ * r
  have hk : 0 < k := mul_pos (inv_pos.mpr hJ₀) hr₀
  have hak : a ≤ k := by
    rw [show k = r / J ξ₀ from inv_mul_eq_div _ _, le_div_iff₀ hJ₀]
    exact hr
  have h1k : 0 < 1 + k := by linarith only [hk]
  have hu : a / (1 + a) ≤ k / (1 + k) := by
    rw [div_le_div_iff₀ (by linarith only [ha]) h1k]
    linarith only [hak]
  have hb : 0 < a / (1 + a) := div_pos ha (by linarith only [ha])
  have hs : Real.smoothTransition ((k / (1 + k) - a / (1 + a) / 2) / (a / (1 + a) / 2)) = 1 := by
    refine Real.smoothTransition.one_of_one_le ?_
    rw [one_le_div (half_pos hb)]
    linarith only [hu]
  have hmk : (1 - k / (1 + k)) / (k / (1 + k)) = J ξ₀ * r⁻¹ := by
    rw [show J ξ₀ * r⁻¹ = k⁻¹ by dsimp only [k]; rw [mul_inv, inv_inv]]
    field_simp
    ring
  have hN : k / (H * J ξ₀)⁻¹ = H * r := by
    dsimp only [k]
    field_simp
  have hinv : (J ξ₀)⁻¹ * (J ξ₀ * r⁻¹) = r⁻¹ := inv_mul_cancel_left₀ hJ₀.ne' _
  change ρ ξ * (χ y * (((r⁻¹ : ℝ) : ℂ) *
      G (p, y, ‖ξ‖⁻¹ • ξ, (H * r / (1 + H * r), r⁻¹)))) =
    (J ξ₀)⁻¹ • (ρ ξ * (χ y * (((Real.smoothTransition
      ((k / (1 + k) - a / (1 + a) / 2) / (a / (1 + a) / 2)) *
        ((1 - k / (1 + k)) / (k / (1 + k))) : ℝ) : ℂ) *
      G (p, y, ‖ξ‖⁻¹ • ξ, (k / (H * J ξ₀)⁻¹ / (1 + k / (H * J ξ₀)⁻¹),
        (J ξ₀)⁻¹ * ((1 - k / (1 + k)) / (k / (1 + k))))))))
  rw [hs, hmk, hN, hinv, one_mul, Complex.real_smul]
  have he : ((r⁻¹ : ℝ) : ℂ) = (((J ξ₀)⁻¹ : ℝ) : ℂ) * ((J ξ₀ * r⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, hinv]
  rw [he]
  ring

/-- Joint smoothness of the divided test. -/
theorem contDiff_uncurry_vanishCloseLowOrderTest {B : P × Space → Space →L[ℝ] Space}
    {χ ρ : Space → ℂ} {G : P × Space × Space × (ℝ × ℝ) → ℂ} {c ε R : ℝ} (hc : 0 < c)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hG : ContDiff ℝ ∞ G) (hρ : ContDiff ℝ ∞ ρ)
    (hε : 0 < ε) (hlo : ∀ ξ, ‖ξ‖ < ε → ρ ξ = 0) (hhi : ∀ ξ, R ≤ ‖ξ‖ → ρ ξ = 1)
    {p : P} (hEll : ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ) {H : ℝ} (hH : 0 < H) :
    ContDiff ℝ ∞ (uncurry (vanishCloseLowOrderTest B χ ρ G p H)) := by
  refine contDiff_iff_contDiffAt.mpr fun w ↦ ?_
  have hm : 0 < Real.sqrt (min 1 c) / 2 :=
    half_pos (Real.sqrt_pos.mpr (lt_min one_pos hc))
  have hb := div_pos hm (by linarith only [hm] : 0 < 1 + Real.sqrt (min 1 c) / 2)
  have hJ₀ := japaneseBracket_pos w.1
  have hT := contDiff_uncurry_slotCov_test (p := (p, (J w.1)⁻¹)) (N := (H * J w.1)⁻¹)
    (hB.comp (contDiff_fst.fst.prodMk contDiff_snd) :
      ContDiff ℝ ∞ (fun w : (P × ℝ) × Space ↦ B (w.1.1, w.2)))
    hχ (contDiff_lowOrderLift hb hG) hρ hε hlo hhi (inv_pos.mpr hJ₀).le
    (inv_pos.mpr (mul_pos hH hJ₀))
    (fun y v ↦ (mul_nonneg hc.le (sq_nonneg _)).trans (hEll y v))
  refine (hT.const_smul (J w.1)⁻¹).contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [continuous_fst.continuousAt.eventually
    (lowOrder_eventually_eq (χ := χ) (ρ := ρ) G hc hEll hH w.1)] with v hv
  exact congrFun hv v.2

/-- The divided tests satisfy `|∂_ξ^i ∂_y^j (λ⁻¹ G)| ≤ D ⟨ξ⟩^{-1-i}`, uniformly in the parameter
and in `H > 0`. -/
theorem exists_uniform_mixed_jet_vanishCloseLowOrderTest {A : Set P} {K : Set Space}
    {B : P × Space → Space →L[ℝ] Space} {χ ρ : Space → ℂ}
    {G : P × Space × Space × (ℝ × ℝ) → ℂ} {c ε R : ℝ} (hA : IsCompact A) (hK : IsCompact K)
    (hc : 0 < c) (hEll : ∀ p ∈ A, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K)
    (hG : ContDiff ℝ ∞ G) (hρ : ContDiff ℝ ∞ ρ) (hε : 0 < ε)
    (hlo : ∀ ξ, ‖ξ‖ < ε → ρ ξ = 0) (hhi : ∀ ξ, R ≤ ‖ξ‖ → ρ ξ = 1) (i j : ℕ) :
    ∃ D ≥ 0, ∀ p ∈ A, ∀ H > 0, ∀ ξ y,
      ‖iteratedFDeriv ℝ i (fun η ↦
        iteratedFDeriv ℝ j (vanishCloseLowOrderTest B χ ρ G p H η) y) ξ‖ ≤
          D * (J ξ)⁻¹ * (J ξ)⁻¹ ^ i := by
  have hm : 0 < Real.sqrt (min 1 c) / 2 :=
    half_pos (Real.sqrt_pos.mpr (lt_min one_pos hc))
  have hb := div_pos hm (by linarith only [hm] : 0 < 1 + Real.sqrt (min 1 c) / 2)
  let Q := lowOrderLift (Real.sqrt (min 1 c) / 2 / (1 + Real.sqrt (min 1 c) / 2)) G
  have hB' : ContDiff ℝ ∞ (fun w : (P × ℝ) × Space ↦ B (w.1.1, w.2)) :=
    hB.comp (contDiff_fst.fst.prodMk contDiff_snd)
  have hQ : ContDiff ℝ ∞ Q := contDiff_lowOrderLift hb hG
  obtain ⟨D, hD, h⟩ := exists_uniform_mixed_jet_compactWeylTestWithDirection
    (A := A ×ˢ Icc (0 : ℝ) 1) (hA.prod isCompact_Icc) hK hc (fun w hw ↦ hEll w.1 hw.1)
    hB' hχ hχK hQ hρ hε hlo hhi i j
  refine ⟨D, hD, fun p hp H hH ξ y ↦ ?_⟩
  have hJ₀ := japaneseBracket_pos ξ
  let T := compactWeylTestWithDirection (fun w : (P × ℝ) × Space ↦ B (w.1.1, w.2)) χ ρ Q
    (p, (J ξ)⁻¹) (J ξ)⁻¹ (H * J ξ)⁻¹
  have hT : ContDiff ℝ ∞ (uncurry T) :=
    contDiff_uncurry_slotCov_test hB' hχ hQ hρ hε hlo hhi (inv_pos.mpr hJ₀).le
      (inv_pos.mpr (mul_pos hH hJ₀))
      (fun y v ↦ (mul_nonneg hc.le (sq_nonneg _)).trans (hEll p hp y v))
  have he : (fun η ↦ iteratedFDeriv ℝ j (vanishCloseLowOrderTest B χ ρ G p H η) y) =ᶠ[𝓝 ξ]
      (J ξ)⁻¹ • fun η ↦ iteratedFDeriv ℝ j (T η) y := by
    filter_upwards [lowOrder_eventually_eq (χ := χ) (ρ := ρ) G hc (hEll p hp) hH ξ] with η hη
    have hη' : vanishCloseLowOrderTest B χ ρ G p H η = (J ξ)⁻¹ • T η := hη
    have hs : ContDiff ℝ ∞ (T η) := hT.comp (contDiff_const.prodMk contDiff_id)
    rw [hη', iteratedFDeriv_const_smul_apply (hs.contDiffAt.of_le (by simp)), Pi.smul_apply]
  have hj : ContDiff ℝ ∞ (fun η ↦ iteratedFDeriv ℝ j (T η) y) := slotCov_contDiff_jet hT j y
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ he i).eq_of_nhds,iteratedFDeriv_const_smul_apply (hj.contDiffAt.of_le (by simp)),
    norm_smul, Real.norm_of_nonneg (inv_pos.mpr hJ₀).le]
  refine (mul_le_mul_of_nonneg_left (h (p, (J ξ)⁻¹) ⟨hp, (inv_pos.mpr hJ₀).le,
    inv_le_one_of_one_le₀ (one_le_japaneseBracket ξ)⟩ _ (inv_pos.mpr hJ₀).le _
      (inv_pos.mpr (mul_pos hH hJ₀)) ξ y) (inv_pos.mpr hJ₀).le).trans_eq ?_
  ring

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem tsupport_vanishCloseLowOrderTest_subset {B : P × Space → Space →L[ℝ] Space}
    {χ ρ : Space → ℂ} {G : P × Space × Space × (ℝ × ℝ) → ℂ} {K : Set Space}
    (hχK : tsupport χ ⊆ K) (p : P) (H : ℝ) (ξ : Space) :
    tsupport (vanishCloseLowOrderTest B χ ρ G p H ξ) ⊆ K :=
  tsupport_mul_subset_right.trans (tsupport_mul_subset_left.trans hχK)

/-- Mixed jets of order `m` with spatial support in `K` give amplitudes of order `m` over the
common shift measure. The symbol is written with the covector first. -/
theorem exists_lowPre_amplitude_bounds {K : Set Space} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : Space → Space → ℂ} {L m : ℝ}, 0 ≤ L →
      ContDiff ℝ ∞ (uncurry a) → (∀ ξ, tsupport (a ξ) ⊆ K) →
      (∀ i ≤ 2, ∀ j ≤ 12, ∀ ξ y, ‖iteratedFDeriv ℝ i (fun η ↦ iteratedFDeriv ℝ j (a η) y) ξ‖ ≤
        L * J ξ ^ m * (J ξ)⁻¹ ^ i) →
      ∃ b : WeylAmplitudeBounds (highSignedShiftAmplitude 0 (fun y ξ ↦ a ξ y)) m,
        b.C₀ = C * L ∧ b.C₁ = C * L ∧ b.C₂ = C * L := by
  obtain ⟨C, hC, h⟩ := exists_highSignedShiftAmplitude_bounds hK
  refine ⟨C, hC, fun {a L m} hL ha hs hj ↦ ?_⟩
  have hpow (i : ℕ) (ξ : Space) : J ξ ^ m * (J ξ)⁻¹ ^ i = J ξ ^ (m - i) := by
    rw [Real.rpow_sub (japaneseBracket_pos ξ), Real.rpow_natCast, inv_pow, div_eq_mul_inv]
  have hz (r : ℝ) (ξ : Space) : 0 ≤ L * J ξ ^ r :=
    mul_nonneg hL (Real.rpow_nonneg (japaneseBracket_pos ξ).le _)
  have ha' : ContDiff ℝ ∞ (uncurry fun y ξ ↦ a ξ y) :=
    ha.comp (contDiff_snd.prodMk contDiff_fst)
  refine h hL ha' hs (fun n hn y ξ ↦ ?_)
    (fun n hn y ξ ↦ ?_) (fun n hn y ξ ↦ ?_) contDiff_const (fun ξ ↦ ?_) (fun ξ ↦ ?_) (fun ξ ↦ ?_)
  · have h' := hj 0 (by norm_num) n hn ξ y
    rwa [norm_iteratedFDeriv_zero, pow_zero, mul_one] at h'
  · have h' := (norm_slotCov_iteratedFDeriv_fderiv_le ha n ξ y).trans (hj 1 (by norm_num) n hn ξ y)
    rwa [mul_assoc, hpow, Nat.cast_one] at h'
  · have h' := (norm_slotCov_iteratedFDeriv_fderiv_fderiv_le ha n ξ y).trans
      (hj 2 le_rfl n hn ξ y)
    rwa [mul_assoc, hpow, Nat.cast_ofNat] at h'
  · simpa only [Pi.zero_apply, norm_zero] using hz m ξ
  · simpa only [fderiv_zero, Pi.zero_apply, norm_zero] using hz (m - 1) ξ
  · have h₀ : fderiv ℝ (0 : Space → ℂ) = 0 := fderiv_zero
    have h₁ : fderiv ℝ (fderiv ℝ (0 : Space → ℂ)) ξ = 0 := by
      rw [h₀]
      exact congrFun fderiv_zero ξ
    refine (congrArg norm h₁).trans_le ?_
    refine (ContinuousLinearMap.opNorm_le_bound _ le_rfl fun v ↦ ?_).trans (hz (m - 2) ξ)
    change ‖(0 : Space →L[ℝ] ℂ)‖ ≤ _
    rw [zero_mul, norm_zero]

/-- The divided tests of the low system have amplitudes of order `-1`, with one constant for all
parameters in a compact set and all `H > 0`. -/
theorem exists_vanishCloseLowOrderTest_amplitude_bounds {A : Set P} {K : Set Space}
    {B : P × Space → Space →L[ℝ] Space} {χ ρ : Space → ℂ}
    {G : P × Space × Space × (ℝ × ℝ) → ℂ} {c ε R : ℝ} (hA : IsCompact A) (hK : IsCompact K)
    (hc : 0 < c) (hEll : ∀ p ∈ A, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K)
    (hG : ContDiff ℝ ∞ G) (hρ : ContDiff ℝ ∞ ρ) (hε : 0 < ε)
    (hlo : ∀ ξ, ‖ξ‖ < ε → ρ ξ = 0) (hhi : ∀ ξ, R ≤ ‖ξ‖ → ρ ξ = 1) :
    ∃ C ≥ 0, ∀ p ∈ A, ∀ H > 0, ∃ b : WeylAmplitudeBounds
      (highSignedShiftAmplitude 0 (fun y ξ ↦ vanishCloseLowOrderTest B χ ρ G p H ξ y)) (-1),
        b.C₀ = C ∧ b.C₁ = C ∧ b.C₂ = C := by
  obtain ⟨C, hC, hamp⟩ := exists_lowPre_amplitude_bounds hK
  choose D hD hjet using fun k : Fin 3 × Fin 13 ↦
    exists_uniform_mixed_jet_vanishCloseLowOrderTest hA hK hc hEll hB hχ hχK hG hρ hε hlo hhi
      (k.1 : ℕ) (k.2 : ℕ)
  have hL : 0 ≤ ∑ k, D k := Finset.sum_nonneg fun k _ ↦ hD k
  refine ⟨C * ∑ k, D k, mul_nonneg hC hL, fun p hp H hH ↦ hamp hL
    (contDiff_uncurry_vanishCloseLowOrderTest hc hB hχ hG hρ hε hlo hhi (hEll p hp) hH)
    (tsupport_vanishCloseLowOrderTest_subset hχK p H) fun i hi j hj ξ y ↦ ?_⟩
  let k : Fin 3 × Fin 13 := (⟨i, Nat.lt_succ_of_le hi⟩, ⟨j, Nat.lt_succ_of_le hj⟩)
  have hJ := (inv_pos.mpr (japaneseBracket_pos ξ)).le
  rw [Real.rpow_neg_one]
  exact (hjet k p hp H hH ξ y).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun k _ ↦ hD k) (Finset.mem_univ k)) hJ) (pow_nonneg hJ _))

/-- The undivided tests have amplitudes of order zero over the same shift measure. -/
theorem exists_lowPre_compact_amplitude_bounds {A : Set P} {K : Set Space}
    {B : P × Space → Space →L[ℝ] Space} {χ ρ : Space → ℂ}
    {Q : P × Space × Space × (ℝ × ℝ) → ℂ} {c ε R : ℝ} (hA : IsCompact A) (hK : IsCompact K)
    (hc : 0 < c) (hEll : ∀ p ∈ A, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K)
    (hQ : ContDiff ℝ ∞ Q) (hρ : ContDiff ℝ ∞ ρ) (hε : 0 < ε)
    (hlo : ∀ ξ, ‖ξ‖ < ε → ρ ξ = 0) (hhi : ∀ ξ, R ≤ ‖ξ‖ → ρ ξ = 1) :
    ∃ C ≥ 0, ∀ p ∈ A, ∀ H ≥ 0, ∀ N > 0, ∃ b : WeylAmplitudeBounds
      (highSignedShiftAmplitude 0 (fun y ξ ↦ compactWeylTestWithDirection B χ ρ Q p H N ξ y)) 0,
        b.C₀ = C ∧ b.C₁ = C ∧ b.C₂ = C := by
  obtain ⟨C, hC, hamp⟩ := exists_lowPre_amplitude_bounds hK
  choose D hD hjet using fun k : Fin 3 × Fin 13 ↦
    exists_uniform_mixed_jet_compactWeylTestWithDirection hA hK hc hEll hB hχ hχK hQ hρ hε hlo hhi
      (k.1 : ℕ) (k.2 : ℕ)
  have hL : 0 ≤ ∑ k, D k := Finset.sum_nonneg fun k _ ↦ hD k
  refine ⟨C * ∑ k, D k, mul_nonneg hC hL, fun p hp H hH N hN ↦ hamp hL
    (contDiff_uncurry_slotCov_test hB hχ hQ hρ hε hlo hhi hH hN
      fun y v ↦ (mul_nonneg hc.le (sq_nonneg _)).trans (hEll p hp y v))
    (fun ξ ↦ tsupport_mul_subset_right.trans (tsupport_mul_subset_left.trans hχK))
    fun i hi j hj ξ y ↦ ?_⟩
  let k : Fin 3 × Fin 13 := (⟨i, Nat.lt_succ_of_le hi⟩, ⟨j, Nat.lt_succ_of_le hj⟩)
  rw [Real.rpow_zero, mul_one]
  exact (hjet k p hp H hH N hN ξ y).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun k _ ↦ hD k) (Finset.mem_univ k))
    (pow_nonneg (inv_nonneg.mpr (japaneseBracket_pos ξ).le) _))

end NLW
