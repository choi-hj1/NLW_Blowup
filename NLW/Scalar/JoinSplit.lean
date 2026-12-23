module

public import NLW.Scalar.JoinNear
public import NLW.Scalar.JoinFar

import NLW.Scalar.WindowMultiplier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact spatial splitting of the logarithmic joining commutator

At a fixed time the coefficient is given by its normalized Fourier profile.
A finite absolute moment controls the shifted integrals on the spatial weak
input classes. The near band includes both factor-two endpoints.
-/

public section

namespace NLW

open MeasureTheory Set
open scoped BigOperators

local notation "lam" => japaneseBracket
local notation "ST" => ℝ × Space

private theorem measurable_bracket : Measurable (lam : Space → ℝ) :=
  lipschitzWith_japaneseBracket.continuous.measurable

private theorem measurable_join_slice (h δ a : ℝ) :
    Measurable (fun ξ : Space ↦ (joinSymbol h δ (a, ξ) : ℂ)) := by
  apply Complex.continuous_ofReal.measurable.comp
  unfold joinSymbol
  exact contDiff_joinCutoff.continuous.measurable.comp
    ((measurable_bracket.log.div_const (Real.log (sourceScheduleScale h δ a)⁻¹)).sub_const 4)

private theorem norm_join_slice_le_one (h δ a : ℝ) (ξ : Space) :
    ‖(joinSymbol h δ (a, ξ) : ℂ)‖ ≤ 1 := by
  obtain ⟨h₀, h₁⟩ := joinSymbol_mem_Icc (h := h) (δ := δ) (a, ξ)
  rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h₀]

private theorem joinFar_iff_not_near (ξ η : Space) :
    JoinFar ξ η ↔ ¬ (lam η / 2 ≤ lam ξ ∧ lam ξ ≤ 2 * lam η) := by
  rw [JoinFar, not_and_or, not_le, not_le, or_comm]
  exact or_congr (by constructor <;> intro h <;> linarith only [h]) Iff.rfl

private theorem measurableSet_near_slice (ξ : Space) :
    MeasurableSet {η : Space | lam η / 2 ≤ lam ξ ∧ lam ξ ≤ 2 * lam η} :=
  (measurableSet_le (measurable_bracket.div_const 2) measurable_const).inter
    (measurableSet_le measurable_const (measurable_bracket.const_mul 2))

/-- A shift symbol of order `d`, including an output-dependent symbol,
has absolutely integrable shift sections almost everywhere on spatial
`H⁻ˢ` Fourier data with an absolute coefficient moment of degree `d+s`. -/
theorem ae_integrable_join_spatial_shift {c u : Space → ℂ} {r : Space → Space → ℂ}
    {d s : ℕ} {D : ℝ} (hD : 0 ≤ D) (hc : AEStronglyMeasurable c volume)
    (hr : ∀ ξ, Measurable (r ξ))
    (horder : ∀ ξ η, ‖r ξ η‖ ≤ D * max (lam ξ) (lam η) ^ d)
    (hm : Integrable (fun z ↦ lam z ^ (d + s) * ‖c z‖))
    (hu : MemLp (fun η ↦ (lam η ^ s)⁻¹ • u η) 2 volume) :
    ∀ᵐ ξ : Space, Integrable (fun z ↦ r ξ (ξ - z) * (c z * u (ξ - z))) := by
  let q (z : Space) : ℂ := lam z ^ (d + s) • c z
  let g (η : Space) : ℂ := (lam η ^ s)⁻¹ • u η
  have hpow (x : Space) (k : ℕ) : 0 ≤ lam x ^ k := pow_nonneg (japaneseBracket_pos x).le _
  have hpow' (x : Space) : lam x ^ s ≠ 0 := pow_ne_zero _ (japaneseBracket_pos x).ne'
  have hq : Integrable q := by
    apply (integrable_norm_iff ((measurable_bracket.pow_const (d + s)).aestronglyMeasurable.smul hc)).mp
    change Integrable (fun z ↦ ‖lam z ^ (d + s) • c z‖)
    simpa only [norm_smul, Real.norm_of_nonneg (hpow _ _)] using hm
  have hum : AEStronglyMeasurable u volume := by
    refine ((measurable_bracket.pow_const s).aestronglyMeasurable.smul hu.aestronglyMeasurable).congr ?_
    exact .of_forall fun η ↦ smul_inv_smul₀ (hpow' η) (u η)
  filter_upwards [ae_integrable_complexConvolution_two hq (show MemLp g 2 volume from hu)]
    with ξ hξ
  have hsub := (volume : Measure Space).measurePreserving_sub_left ξ
  have hsubm : Measurable (fun z : Space ↦ ξ - z) := measurable_const.sub measurable_id
  have hK := ((hr ξ).comp hsubm).aestronglyMeasurable.mul
    (hc.mul (hum.comp_measurePreserving hsub))
  apply (hξ.norm.const_mul (D * (2 * lam ξ) ^ (d + s))).mono' hK
  refine .of_forall fun z ↦ ?_
  have hξ₀ := (japaneseBracket_pos ξ).le
  have hz₀ := (japaneseBracket_pos z).le
  have hη₀ := (japaneseBracket_pos (ξ - z)).le
  have hη : lam (ξ - z) ≤ (2 * lam ξ) * lam z := by
    simpa only [sub_eq_add_neg, japaneseBracket_neg, mul_right_comm 2 (lam z)] using
      japaneseBracket_add_le_mul ξ (-z)
  have hmax : max (lam ξ) (lam (ξ - z)) ≤ (2 * lam ξ) * lam z := by
    refine max_le (?_ : lam ξ ≤ (2 * lam ξ) * lam z) hη
    calc
      lam ξ ≤ 2 * lam ξ := by linarith only [(japaneseBracket_pos ξ).le]
      _ ≤ (2 * lam ξ) * lam z :=
        le_mul_of_one_le_right (by positivity) (one_le_japaneseBracket z)
  have hu_eq : ‖u (ξ - z)‖ = lam (ξ - z) ^ s * ‖g (ξ - z)‖ := by
    dsimp only [g]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hpow _ _)),
      ← mul_assoc, mul_inv_cancel₀ (hpow' _), one_mul]
  change ‖r ξ (ξ - z) * (c z * u (ξ - z))‖ ≤
    (D * (2 * lam ξ) ^ (d + s)) * ‖q z * g (ξ - z)‖
  dsimp only [q]
  simp only [norm_mul, hu_eq, norm_smul, Real.norm_of_nonneg (hpow _ _)]
  calc
    _ ≤ (D * ((2 * lam ξ) * lam z) ^ d) *
        (‖c z‖ * (((2 * lam ξ) * lam z) ^ s * ‖g (ξ - z)‖)) := by
      have hrd := (horder ξ (ξ - z)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ ((japaneseBracket_pos ξ).le.trans (le_max_left _ _)) hmax d) hD)
      have hsd := pow_le_pow_left₀ (japaneseBracket_pos _).le hη s
      have hcd := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hsd (norm_nonneg (g (ξ - z)))) (norm_nonneg (c z))
      exact mul_le_mul hrd hcd (by positivity) (by positivity)
    _ = _ := by simp only [mul_pow, pow_add]; ring

/-- Any finite higher absolute coefficient moment supplies the moments of
all lower orders. -/
theorem integrable_join_slice_moment_of_le {c : Space → ℂ} {j k : ℕ}
    (hc : AEStronglyMeasurable c volume) (hjk : j ≤ k)
    (hm : Integrable (fun z ↦ lam z ^ k * ‖c z‖)) :
    Integrable (fun z ↦ lam z ^ j * ‖c z‖) := by
  refine hm.mono' ((measurable_bracket.pow_const j).aestronglyMeasurable.mul hc.norm)
    (.of_forall fun z ↦ ?_)
  change ‖lam z ^ j * ‖c z‖‖ ≤ lam z ^ k * ‖c z‖
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (japaneseBracket_pos z).le _) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_japaneseBracket z) hjk) (norm_nonneg _)

/-- On a spatial slice, a Fourier decay bound of order `k+5` outside a null
set supplies an absolute coefficient moment of order `k`. -/
theorem integrable_join_slice_moment_of_decay {c : Space → ℂ} {A : ℝ} (k : ℕ)
    (hc : AEStronglyMeasurable c volume)
    (hdec : ∀ᵐ z : Space, ‖c z‖ ≤ A * lam z ^ (-((k + 5 : ℕ) : ℤ))) :
    Integrable (fun z ↦ lam z ^ k * ‖c z‖) := by
  apply (integrable_weyl_moment_majorant.const_mul A).mono'
    ((measurable_bracket.pow_const k).aestronglyMeasurable.mul hc.norm)
  filter_upwards [hdec] with z hz
  change ‖lam z ^ k * ‖c z‖‖ ≤ A * lam z ^ (-5 : ℤ)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (japaneseBracket_pos z).le _) (norm_nonneg _))]
  calc
    _ ≤ lam z ^ k * (A * lam z ^ (-((k + 5 : ℕ) : ℤ))) :=
      mul_le_mul_of_nonneg_left hz (pow_nonneg (japaneseBracket_pos z).le _)
    _ = _ := by
      rw [mul_left_comm, ← zpow_natCast, ← zpow_add₀ (japaneseBracket_pos z).ne']
      congr 2
      omega

/-- With a fixed symbol, a Fourier shift depends only on the almost-everywhere
classes of the coefficient and the input. This includes changes on null sets. -/
theorem backwardFourierShift_congr_ae {c c' u u' : Space → ℂ}
    (hc : c =ᵐ[volume] c') (hu : u =ᵐ[volume] u')
    (r : Space → Space → ℂ) (ξ : Space) :
    backwardFourierShift volume c r u ξ = backwardFourierShift volume c' r u' ξ := by
  apply integral_congr_ae
  have hs := ((volume : Measure Space).measurePreserving_sub_left ξ).quasiMeasurePreserving.ae hu
  filter_upwards [hc, hs] with z hz hz'
  change u (ξ - z) = u' (ξ - z) at hz'
  rw [hz, hz']

/-- The frequency-space commutator of one coefficient term with the actual
join multiplier. The coefficient profile is in the convolution normalization. -/
@[expose] noncomputable def joinSpatialCommutator (h δ a : ℝ)
    (c u : ST → ℂ) (p : Space → ℂ) (ξ : Space) : ℂ :=
  complexConvolution (fun z ↦ c (a, z))
      (fun η ↦ p η * ((joinSymbol h δ (a, η) : ℂ) * u (a, η))) ξ -
    (joinSymbol h δ (a, ξ) : ℂ) *
      complexConvolution (fun z ↦ c (a, z)) (fun η ↦ p η * u (a, η)) ξ

/-- For an input-only differential symbol, the Fourier representation of
`[c p(D), J]` splits into the existing near and far commutators. The two
convolutions represent coefficient multiplication before and after applying
the actual joining multiplier. The coefficient already includes the
normalization for convolution. -/
theorem ae_join_spatial_commutator_split {h δ a D : ℝ} {d s : ℕ}
    {c u : ST → ℂ} {p : Space → ℂ} (hD : 0 ≤ D) (hp : Measurable p)
    (hc : AEStronglyMeasurable (fun z ↦ c (a, z)) volume)
    (hp_le : ∀ η, ‖p η‖ ≤ D * lam η ^ d)
    (hm : Integrable (fun z ↦ lam z ^ (d + s) * ‖c (a, z)‖))
    (hu : MemLp (fun η ↦ (lam η ^ s)⁻¹ • u (a, η)) 2 volume) :
    ∀ᵐ ξ : Space,
      joinSpatialCommutator h δ a c u p ξ =
      backwardFourierShift volume (fun z ↦ c (a, z)) (joinNearShift h δ a p)
          (fun η ↦ u (a, η)) ξ +
        joinFarCommutator h δ c u (fun _ _ η ↦ p η) (a, ξ) := by
  let m (η : Space) : ℂ := joinSymbol h δ (a, η)
  have hbase := ae_integrable_join_spatial_shift (r := fun _ η ↦ p η)
    hD hc (fun _ ↦ hp) (fun ξ η ↦ (hp_le η).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (japaneseBracket_pos η).le (le_max_right (lam ξ) _) d) hD)) hm hu
  filter_upwards [hbase] with ξ hξ
  classical
  let K (z : Space) := p (ξ - z) * (c (a, z) * u (a, ξ - z))
  let E : Set Space := {z | lam (ξ - z) / 2 ≤ lam ξ ∧ lam ξ ≤ 2 * lam (ξ - z)}
  have hsub : Measurable (fun z : Space ↦ ξ - z) := measurable_const.sub measurable_id
  have hE : MeasurableSet E := hsub (measurableSet_near_slice ξ)
  have hJ : Integrable (fun z ↦ m (ξ - z) * K z) :=
    hξ.bdd_mul ((measurable_join_slice h δ a).comp hsub).aestronglyMeasurable
      (.of_forall fun z ↦ norm_join_slice_le_one h δ a (ξ - z))
  have hJ' : Integrable (fun z ↦ m ξ * K z) := hξ.const_mul _
  let F (z : Space) := (m (ξ - z) - m ξ) * K z
  have hF : Integrable F := (hJ.sub hJ').congr (.of_forall fun z ↦ (sub_mul _ _ _).symm)
  have hsplit (z : Space) :
      F z = E.indicator F z + Eᶜ.indicator F z := by
    by_cases hz : z ∈ E
    · rw [indicator_of_mem hz, indicator_of_notMem (show z ∉ Eᶜ from not_not_intro hz), add_zero]
    · rw [indicator_of_notMem hz, indicator_of_mem (show z ∈ Eᶜ from hz), zero_add]
  have hnear :
      backwardFourierShift volume (fun z ↦ c (a, z)) (joinNearShift h δ a p)
        (fun η ↦ u (a, η)) ξ = ∫ z, E.indicator F z := by
    apply integral_congr_ae
    refine .of_forall fun z ↦ ?_
    change joinNearShift h δ a p ξ (ξ - z) * (c (a, z) * u (a, ξ - z)) = _
    by_cases hz : z ∈ E
    · have hb : lam (ξ - z) / 2 ≤ lam ξ ∧ lam ξ ≤ 2 * lam (ξ - z) := hz
      rw [indicator_of_mem hz, joinNearShift, ite_eq_left hb, Complex.ofReal_sub]
      dsimp only [F, K, m]
      ring
    · have hb : ¬ (lam (ξ - z) / 2 ≤ lam ξ ∧ lam ξ ≤ 2 * lam (ξ - z)) := hz
      rw [indicator_of_notMem hz, joinNearShift, ite_eq_right hb, zero_mul]
  have hfar : joinFarCommutator h δ c u (fun _ _ η ↦ p η) (a, ξ) =
      ∫ z, Eᶜ.indicator F z := by
    apply integral_congr_ae
    refine .of_forall fun z ↦ ?_
    change {y : Space × Space | JoinFar y.1 y.2}.indicator
      (fun y ↦ p y.2 * ((joinSymbol h δ (a, y.2) - joinSymbol h δ (a, y.1) : ℝ) : ℂ))
      (ξ, ξ - z) * (c (a, z) * u (a, ξ - z)) = _
    by_cases hz : z ∈ E
    · have hz' : (ξ, ξ - z) ∉ {y : Space × Space | JoinFar y.1 y.2} :=
        fun hf ↦ (joinFar_iff_not_near ξ (ξ - z)).mp hf hz
      rw [indicator_of_notMem hz', indicator_of_notMem (show z ∉ Eᶜ from not_not_intro hz), zero_mul]
    · have hz' : (ξ, ξ - z) ∈ {y : Space × Space | JoinFar y.1 y.2} :=
        (joinFar_iff_not_near ξ (ξ - z)).mpr hz
      rw [indicator_of_mem hz', indicator_of_mem (show z ∈ Eᶜ from hz), Complex.ofReal_sub]
      dsimp only [F, K, m]
      ring
  rw [joinSpatialCommutator, hnear, hfar, ← integral_add (hF.indicator hE) (hF.indicator hE.compl)]
  calc
    _ = (∫ z, m (ξ - z) * K z) - (∫ z, m ξ * K z) := by
      rw [integral_const_mul, complexConvolution, complexConvolution]
      congr 1
      · apply integral_congr_ae
        exact .of_forall fun z ↦ by dsimp only [m, K]; ring
      · congr 1
        apply integral_congr_ae
        exact .of_forall fun z ↦ by dsimp only [K]; ring
    _ = ∫ z, F z := by
      rw [← integral_sub hJ hJ']
      exact integral_congr_ae (.of_forall fun z ↦ (sub_mul _ _ _).symm)
    _ = _ := integral_congr_ae (.of_forall hsplit)

/-- The two split integrals are invariant at every output frequency under
almost-everywhere changes in the coefficient or input on the slice. In
particular, a coefficient or input supported on a null set contributes zero. -/
theorem join_spatial_parts_congr_ae {h δ a : ℝ} {c c' u u' : ST → ℂ}
    (hc : (fun z ↦ c (a, z)) =ᵐ[volume] fun z ↦ c' (a, z))
    (hu : (fun z ↦ u (a, z)) =ᵐ[volume] fun z ↦ u' (a, z))
    (p : Space → ℂ) (ξ : Space) :
    backwardFourierShift volume (fun z ↦ c (a, z)) (joinNearShift h δ a p) (fun η ↦ u (a, η)) ξ =
      backwardFourierShift volume (fun z ↦ c' (a, z)) (joinNearShift h δ a p) (fun η ↦ u' (a, η)) ξ ∧
    joinFarCommutator h δ c u (fun _ _ η ↦ p η) (a, ξ) =
      joinFarCommutator h δ c' u' (fun _ _ η ↦ p η) (a, ξ) := by
  exact ⟨backwardFourierShift_congr_ae hc hu _ ξ, backwardFourierShift_congr_ae hc hu _ ξ⟩

/-- Both split integrals vanish at every output frequency if either the
coefficient or the input vanishes outside a null set on the slice. -/
theorem join_spatial_parts_eq_zero_of_ae_zero {h δ a : ℝ} {c u : ST → ℂ}
    (hz : ((fun z ↦ c (a, z)) =ᵐ[volume] fun _ ↦ 0) ∨
      ((fun η ↦ u (a, η)) =ᵐ[volume] fun _ ↦ 0))
    (p : Space → ℂ) (ξ : Space) :
    backwardFourierShift volume (fun z ↦ c (a, z)) (joinNearShift h δ a p)
        (fun η ↦ u (a, η)) ξ = 0 ∧
      joinFarCommutator h δ c u (fun _ _ η ↦ p η) (a, ξ) = 0 := by
  rcases hz with hc | hu
  · obtain ⟨hn, hf⟩ := join_spatial_parts_congr_ae (h := h) (δ := δ)
      (c' := fun _ ↦ 0) hc (Filter.EventuallyEq.rfl (f := fun η ↦ u (a, η))) p ξ
    rw [hn, hf]
    simp only [joinFarCommutator, backwardFourierShift, zero_mul, mul_zero, integral_zero, and_self]
  · obtain ⟨hn, hf⟩ := join_spatial_parts_congr_ae (h := h) (δ := δ)
      (u' := fun _ ↦ 0) (Filter.EventuallyEq.rfl (f := fun z ↦ c (a, z))) hu p ξ
    rw [hn, hf]
    simp only [joinFarCommutator, backwardFourierShift, mul_zero, integral_zero, and_self]

/-- The exact splitting can use different almost-everywhere representatives
in the convolution commutator and in its two shift integrals. -/
theorem ae_join_spatial_commutator_split_of_ae_eq {h δ a D : ℝ} {d s : ℕ}
    {c c' u u' : ST → ℂ} {p : Space → ℂ} (hD : 0 ≤ D) (hp : Measurable p)
    (hc : AEStronglyMeasurable (fun z ↦ c (a, z)) volume)
    (hp_le : ∀ η, ‖p η‖ ≤ D * lam η ^ d)
    (hm : Integrable (fun z ↦ lam z ^ (d + s) * ‖c (a, z)‖))
    (hu : MemLp (fun η ↦ (lam η ^ s)⁻¹ • u (a, η)) 2 volume)
    (hcc' : (fun z ↦ c (a, z)) =ᵐ[volume] fun z ↦ c' (a, z))
    (huu' : (fun z ↦ u (a, z)) =ᵐ[volume] fun z ↦ u' (a, z)) :
    ∀ᵐ ξ : Space, joinSpatialCommutator h δ a c u p ξ =
      backwardFourierShift volume (fun z ↦ c' (a, z)) (joinNearShift h δ a p)
          (fun η ↦ u' (a, η)) ξ +
        joinFarCommutator h δ c' u' (fun _ _ η ↦ p η) (a, ξ) := by
  filter_upwards [ae_join_spatial_commutator_split (h := h) (δ := δ) hD hp hc hp_le hm hu] with ξ hξ
  obtain ⟨hn, hf⟩ := join_spatial_parts_congr_ae (h := h) (δ := δ) hcc' huu' p ξ
  exact hξ.trans (congrArg₂ (· + ·) hn hf)

/-- The coordinate symbols used in the first- and second-order commutators
are measurable, including the mixed product for distinct indices. Their
growth bounds are given by `norm_join_spatial_derivative_symbols_le`. -/
theorem measurable_join_spatial_derivative_symbols (i k : Fin 3) :
    Measurable (fun η : Space ↦ Complex.I * (η i : ℂ)) ∧
      Measurable (fun η : Space ↦ (Complex.I * (η i : ℂ)) * (Complex.I * (η k : ℂ))) := by
  have h (j : Fin 3) : Measurable (fun η : Space ↦ Complex.I * (η j : ℂ)) :=
    (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j)).measurable.const_mul _
  exact ⟨h i, (h i).mul (h k)⟩

/-- The exact near and far decomposition for the spatial terms
`[T₁,J] wₐ + [T₂,J] w`. The finite families can include lower-order terms
and mixed second derivatives. Both use an absolute second coefficient
moment, since the order-one family acts on spatial `H⁻¹` data and the
order-two family acts on spatial `L²` data. -/
theorem ae_join_T1_T2_commutator_split {ι κ : Type*} {h δ a : ℝ}
    (I : Finset ι) (K : Finset κ) {c₁ : ι → ST → ℂ} {c₂ : κ → ST → ℂ}
    {p₁ : ι → Space → ℂ} {p₂ : κ → Space → ℂ}
    {D₁ : ι → ℝ} {D₂ : κ → ℝ} {wₐ w : ST → ℂ}
    (h₁ : ∀ i ∈ I, 0 ≤ D₁ i) (h₂ : ∀ k ∈ K, 0 ≤ D₂ k)
    (hp₁ : ∀ i ∈ I, Measurable (p₁ i)) (hp₂ : ∀ k ∈ K, Measurable (p₂ k))
    (hc₁ : ∀ i ∈ I, AEStronglyMeasurable (fun z ↦ c₁ i (a, z)) volume)
    (hc₂ : ∀ k ∈ K, AEStronglyMeasurable (fun z ↦ c₂ k (a, z)) volume)
    (ho₁ : ∀ i ∈ I, ∀ η, ‖p₁ i η‖ ≤ D₁ i * lam η)
    (ho₂ : ∀ k ∈ K, ∀ η, ‖p₂ k η‖ ≤ D₂ k * lam η ^ (2 : ℕ))
    (hm₁ : ∀ i ∈ I, Integrable (fun z ↦ lam z ^ (2 : ℕ) * ‖c₁ i (a, z)‖))
    (hm₂ : ∀ k ∈ K, Integrable (fun z ↦ lam z ^ (2 : ℕ) * ‖c₂ k (a, z)‖))
    (hwₐ : MemLp (fun η ↦ (lam η)⁻¹ • wₐ (a, η)) 2 volume)
    (hw : MemLp (fun η ↦ w (a, η)) 2 volume) :
    ∀ᵐ ξ : Space,
      (∑ i ∈ I, joinSpatialCommutator h δ a (c₁ i) wₐ (p₁ i) ξ) +
        (∑ k ∈ K, joinSpatialCommutator h δ a (c₂ k) w (p₂ k) ξ) =
      ((∑ i ∈ I, backwardFourierShift volume (fun z ↦ c₁ i (a, z)) (joinNearShift h δ a (p₁ i))
          (fun η ↦ wₐ (a, η)) ξ) +
        (∑ k ∈ K, backwardFourierShift volume (fun z ↦ c₂ k (a, z)) (joinNearShift h δ a (p₂ k))
          (fun η ↦ w (a, η)) ξ)) +
      ((∑ i ∈ I, joinFarCommutator h δ (c₁ i) wₐ (fun _ _ η ↦ p₁ i η) (a, ξ)) +
        (∑ k ∈ K, joinFarCommutator h δ (c₂ k) w (fun _ _ η ↦ p₂ k η) (a, ξ))) := by
  have hb₁ (i : ι) (hi : i ∈ I) :=
    ae_join_spatial_commutator_split (h := h) (δ := δ) (d := 1) (s := 1)
      (h₁ i hi) (hp₁ i hi) (hc₁ i hi) (by simpa only [pow_one] using ho₁ i hi)
      (hm₁ i hi) (by simpa only [pow_one] using hwₐ)
  have hb₂ (k : κ) (hk : k ∈ K) :=
    ae_join_spatial_commutator_split (h := h) (δ := δ) (d := 2) (s := 0)
      (h₂ k hk) (hp₂ k hk) (hc₂ k hk) (ho₂ k hk)
      (hm₂ k hk) (by simpa only [pow_zero, inv_one, one_smul] using hw)
  filter_upwards [I.eventually_all.mpr hb₁, K.eventually_all.mpr hb₂] with ξ hξ₁ hξ₂
  rw [Finset.sum_congr rfl hξ₁, Finset.sum_congr rfl hξ₂, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  exact add_add_add_comm _ _ _ _

end NLW
