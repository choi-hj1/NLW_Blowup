module

public import NLW.Scalar.OuterGraphRayEquations
public import NLW.Scalar.RaySubarc
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Bounded-momentum tangency exclusion on the outer slab -/

public section

open Filter MeasureTheory Set
open scoped RealInnerProductSpace

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem ac_inner_left {f : ℝ → E} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (u : E) :
    AbsolutelyContinuousOnInterval (fun s ↦ ⟪u, f s⟫) a b :=
  (innerSL ℝ u).lipschitzWith.comp_absolutelyContinuousOnInterval hf

private theorem ac_restrict_Icc {X : Type*} [PseudoMetricSpace X] {f : ℝ → X}
    {a b c e : ℝ} (hab : a ≤ b) (hce : c ≤ e) (hf : AbsolutelyContinuousOnInterval f a b)
    (h : Icc c e ⊆ Icc a b) : AbsolutelyContinuousOnInterval f c e := by
  apply hf.mono
  rwa [uIcc_of_le hce, uIcc_of_le hab]

/-- Integrating a bound on the derivative in an inner product space controls the
norm of the increment. Scalar projection suffices for the absolutely continuous FTC. -/
theorem ray_norm_sub_le_of_ae_hasDerivAt {f df : ℝ → E} {a b rate : ℝ}
    (hab : a ≤ b) (hrate : 0 ≤ rate) (hf : AbsolutelyContinuousOnInterval f a b)
    (h : ∀ᵐ s ∂volume.restrict (Icc a b), HasDerivAt f (df s) s ∧ ‖df s‖ ≤ rate) :
    ‖f b - f a‖ ≤ rate * (b - a) := by
  let u := f b - f a
  have hproj := sub_le_mul_of_ae_deriv_le hab (ac_inner_left hf u)
      (rate := ‖u‖ * rate) (by
    filter_upwards [h] with s hs
    change deriv (⇑(innerSL ℝ u) ∘ f) s ≤ _
    rw [((innerSL ℝ u).hasFDerivAt.comp_hasDerivAt s hs.1).deriv]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hs.2 (norm_nonneg _)))
  by_cases hu : u = 0
  · change ‖u‖ ≤ _
    rw [hu, norm_zero]
    exact mul_nonneg hrate (sub_nonneg.mpr hab)
  · have he : ⟪u, f b⟫ - ⟪u, f a⟫ = ‖u‖ ^ 2 := by
      rw [← inner_sub_right, real_inner_self_eq_norm_sq]
    rw [he] at hproj
    change ‖u‖ ≤ _
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hu)
    simpa only [sq, mul_assoc] using hproj

/-- An initial direction with radial cosine at most one half has a uniformly
positive angular component as soon as the magnitude is bounded below. -/
theorem packet_ray_initial_angular {α b C c₅ c₁ B n₀ : ℝ} (U : E) (p : ℝ × E)
    (hC : 0 < C) (hCB : C ≤ B) (hc₁ : 0 < c₁) (hc₅ : 0 < c₅)
    (hn₀ : n₀ ≤ 1 / 2) (hstart : c₅ ≤ rayFiberK α b C U p)
    (hn : |rayFiberRho α b U p / rayFiberK α b C U p| ≤ n₀)
    (hsize : B * (2 * c₁) ^ 2 ≤ 3 * c₅ ^ 2 / 4) :
    2 * c₁ ≤ ‖p.2‖ := by
  let k := rayFiberK α b C U p
  let ρ := rayFiberRho α b U p
  have hk : 0 < k := hc₅.trans_le hstart
  have hsq : k ^ 2 = ρ ^ 2 + C * ‖p.2‖ ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hr : |ρ| ≤ k / 2 := by
    have h := hn.trans hn₀
    change |ρ / k| ≤ 1 / 2 at h
    rw [abs_div, abs_of_pos hk] at h
    have := (div_le_iff₀ hk).1 h
    linarith only [this]
  have hr₂ := (sq_le_sq₀ (abs_nonneg ρ) (by positivity : 0 ≤ k / 2)).2 hr
  rw [sq_abs] at hr₂
  have hk₂ := (sq_le_sq₀ hc₅.le hk.le).2 hstart
  apply (sq_le_sq₀ (by positivity) (norm_nonneg p.2)).mp
  apply le_of_mul_le_mul_left _ hC
  calc
    C * (2 * c₁) ^ 2 ≤ B * (2 * c₁) ^ 2 :=
      mul_le_mul_of_nonneg_right hCB (sq_nonneg _)
    _ ≤ 3 * c₅ ^ 2 / 4 := hsize
    _ ≤ C * ‖p.2‖ ^ 2 := by linarith only [hr₂, hk₂, hsq]

/-- The radial error, angular force, and angular speed estimates in a round frame.
The single constant `B` bounds the fixed-slab coefficients. The angular
gradient of `C` gains `1 / Λ`, and that of `b` gains `α`. -/
theorem packet_ray_pointwise_bounds {α δ Λ B v b C br : ℝ} {U Ur Cy byy : E}
    (Uy : E →L[ℝ] E) (p : ℝ × E)
    (hα : 0 < α) (hα₁ : α ≤ 1) (hΛ : 0 < Λ) (hB : 1 ≤ B)
    (hδ : |δ| ≤ 1) (hv : |v| ≤ 2) (hb : b ≤ 3 / 2) (hb₁ : |b - 1| ≤ B * α)
    (hC : 1 / B ≤ C) (hCB : C ≤ B) (hU : ‖U‖ ≤ B)
    (hCy : ‖Cy‖ ≤ B / Λ) (hby : ‖byy‖ ≤ B * α) (hUy : ‖Uy‖ ≤ B)
    (hbr : |br| ≤ B) (hUr : ‖Ur‖ ≤ B / α)
    (hk : 0 < rayFiberK α b C U p) :
    let k := rayFiberK α b C U p
    let n := rayFiberRho α b U p / k
    let Z := 2 * (1 + B ^ 2)
    let q := C / (√α * k)
    let drift := (n + v) • U
    let F := (-‖p.2‖ ^ 2 / (2 * √α * k)) • Cy +
      (n + v) • ((p.1 / √α) • byy + Uy p.2) + (δ * v) • p.2
    let err := (n + v) * (br * p.1 + √α * ⟪Ur, p.2⟫) + δ * v * p.1
    ‖p.2‖ ≤ B * k ∧ |p.1| ≤ Z * k ∧ ‖drift‖ ≤ 3 * B ∧
    ‖q • p.2 - drift‖ ≤ (B ^ 2 + 3 * B) / √α ∧
    ‖F‖ ≤ (B ^ 3 / (2 * Λ) + (3 * (B * Z + B ^ 2) + 2 * B) * √α) * k / √α ∧
    |err| ≤ (3 * (B * Z + B ^ 2) + 2 * Z) * k / √α := by
  dsimp only
  let k := rayFiberK α b C U p
  let Z := 2 * (1 + B ^ 2)
  let a := √α
  have ha : 0 < a := Real.sqrt_pos.mpr hα
  have ha₁ : a ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hα₁
  have ha₂ : a ^ 2 = α := Real.sq_sqrt hα.le
  have hBp : 0 < B := by linarith only [hB]
  have hCp : 0 < C := (div_pos (by norm_num) hBp).trans_le hC
  have hb₂ : b < 2 := by linarith only [hb]
  have hCY : 1 ≤ C * B ^ 2 := by
    calc
      1 ≤ B := hB
      _ = (1 / B) * B ^ 2 := by field_simp
      _ ≤ C * B ^ 2 := mul_le_mul_of_nonneg_right hC (sq_nonneg _)
  obtain ⟨hη, hτ, _⟩ := outer_ray_momentum_bounds U p hCp hb₂ hb₁ hU hBp.le hCY
  have hZ : (1 + a * B * B) / (2 - b) ≤ Z := by
    apply (div_le_iff₀ (sub_pos.mpr hb₂)).2
    have h := mul_le_mul_of_nonneg_right ha₁ (sq_nonneg B)
    have hb' : 1 / 2 ≤ 2 - b := by linarith only [hb]
    have hz := mul_le_mul_of_nonneg_left hb' (show 0 ≤ Z by dsimp [Z]; positivity)
    dsimp [Z] at hz ⊢
    linarith only [h, hz]
  have hτ' : |p.1| ≤ Z * k := hτ.trans (mul_le_mul_of_nonneg_right hZ hk.le)
  let n := rayFiberRho α b U p / k
  have hn : |n| ≤ 1 := by
    have hs : k ^ 2 = rayFiberRho α b U p ^ 2 + C * ‖p.2‖ ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hr : |rayFiberRho α b U p| ≤ k := by
      apply (sq_le_sq₀ (abs_nonneg _) hk.le).mp
      rw [sq_abs, hs]
      exact le_add_of_nonneg_right (by positivity)
    dsimp [n]
    rw [abs_div, abs_of_pos hk, div_le_one hk]
    exact hr
  have hnv : |n + v| ≤ 3 := (abs_add_le _ _).trans (by linarith only [hn, hv])
  have hdv : |δ * v| ≤ 2 := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul hδ hv (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  have hDrift : ‖(n + v) • U‖ ≤ 3 * B := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hnv hU (norm_nonneg _) (by norm_num)
  have hVel : ‖(C / (a * k)) • p.2 - (n + v) • U‖ ≤ (B ^ 2 + 3 * B) / a := by
    have hq : 0 ≤ C / (a * k) := by positivity
    have hmain : ‖(C / (a * k)) • p.2‖ ≤ B ^ 2 / a := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hq]
      calc
        _ ≤ (B / (a * k)) * (B * k) :=
          mul_le_mul (div_le_div_of_nonneg_right hCB (by positivity)) hη
            (norm_nonneg _) (by positivity)
        _ = _ := by field_simp [(show k ≠ 0 from hk.ne'), ha.ne']
    have hd : 3 * B ≤ 3 * B / a :=
      (le_div_iff₀ ha).2 (mul_le_of_le_one_right (by positivity) ha₁)
    exact (norm_sub_le _ _).trans (by linarith only [hmain, hDrift, hd, add_div (B ^ 2) (3 * B) a])
  have hCy' : ‖(-‖p.2‖ ^ 2 / (2 * a * k)) • Cy‖ ≤ B ^ 3 / (2 * Λ) * k / a := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_neg,
      abs_of_nonneg (sq_nonneg _), abs_of_pos (show 0 < 2 * a * k by positivity)]
    calc
      _ ≤ ((B * k) ^ 2 / (2 * a * k)) * (B / Λ) :=
        mul_le_mul (div_le_div_of_nonneg_right
          ((sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hη) (by positivity)) hCy
          (by positivity) (by positivity)
      _ = _ := by field_simp [(show k ≠ 0 from hk.ne'), ha.ne']
  have hby' : ‖(p.1 / a) • byy‖ ≤ B * Z * k * a := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos ha]
    calc
      _ ≤ (Z * k / a) * (B * α) :=
        mul_le_mul (div_le_div_of_nonneg_right hτ' ha.le) hby (norm_nonneg _) (by positivity)
      _ = _ := by rw [← ha₂]; field_simp
  have hUy' : ‖Uy p.2‖ ≤ B ^ 2 * k := calc
    _ ≤ ‖Uy‖ * ‖p.2‖ := Uy.le_opNorm _
    _ ≤ B * (B * k) := mul_le_mul hUy hη (norm_nonneg _) hBp.le
    _ = _ := by ring
  have hmid : ‖(n + v) • ((p.1 / a) • byy + Uy p.2)‖ ≤ 3 * (B * Z + B ^ 2) * k := by
    rw [norm_smul, Real.norm_eq_abs]
    rw [mul_assoc (3 : ℝ)]
    apply mul_le_mul hnv _ (norm_nonneg _) (by norm_num)
    have hsmall := mul_le_of_le_one_right (show 0 ≤ B * Z * k by dsimp [Z]; positivity) ha₁
    exact (norm_add_le _ _).trans (by linarith only [hby', hUy', hsmall])
  have hdη : ‖(δ * v) • p.2‖ ≤ 2 * B * k := by
    rw [norm_smul, Real.norm_eq_abs]
    simpa only [mul_assoc] using mul_le_mul hdv hη (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
  have hF := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hCy' hmid)) hdη)
  have hbr' : |br * p.1| ≤ B * Z * k := by
    rw [abs_mul, mul_assoc B Z k]
    exact mul_le_mul hbr hτ' (abs_nonneg _) hBp.le
  have hUr' : |a * ⟪Ur, p.2⟫| ≤ B ^ 2 * k / a := by
    rw [abs_mul, abs_of_pos ha]
    calc
      _ ≤ a * (B / α * (B * k)) :=
        mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul hUr hη (norm_nonneg _) (by positivity))) ha.le
      _ = _ := by rw [← ha₂]; field_simp
  have hrad : |(n + v) * (br * p.1 + a * ⟪Ur, p.2⟫)| ≤ 3 * (B * Z + B ^ 2) * k / a := by
    rw [abs_mul]
    have hbrSmall : B * Z * k ≤ B * Z * k / a :=
      (le_div_iff₀ ha).2 (mul_le_of_le_one_right (by dsimp [Z]; positivity) ha₁)
    have h := mul_le_mul hnv ((abs_add_le _ _).trans
      (add_le_add (hbr'.trans hbrSmall) hUr')) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 3)
    convert h using 1
    ring
  have hdτ : |δ * v * p.1| ≤ 2 * Z * k / a := by
    rw [abs_mul]
    have h := mul_le_mul hdv hτ' (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
    apply h.trans
    apply (le_div_iff₀ ha).2
    rw [← mul_assoc]
    exact mul_le_of_le_one_right (by dsimp [Z]; positivity) ha₁
  refine ⟨hη, hτ', hDrift, hVel, ?_, (abs_add_le _ _).trans ?_⟩
  · convert hF using 1
    field_simp
    ring
  · convert add_le_add hrad hdτ using 1
    ring

end NLW

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The direction of a velocity with a small additive drift stays aligned
with the initial angular momentum when the ambient angular impulse is small. -/
theorem packet_ray_projected_tangent {η₀ η drift : E} {q c : ℝ}
    (hc : 0 < c) (hq : 0 < q) (hη₀ : c ≤ ‖η₀‖)
    (hη : ‖η - η₀‖ ≤ c / 100) (hDrift : ‖drift‖ ≤ q * c / 100) :
    19 / 20 * ‖q • η - drift‖ ≤ ⟪‖η₀‖⁻¹ • η₀, q • η - drift⟫ := by
  let e := ‖η₀‖⁻¹ • η₀
  let w := q • (η - η₀) - drift
  have hηp : 0 < ‖η₀‖ := hc.trans_le hη₀
  have he : ‖e‖ = 1 := by
    dsimp [e]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hηp), inv_mul_cancel₀ hηp.ne']
  have hdec : q • η - drift = q • η₀ + w := by
    dsimp [w]
    rw [smul_sub]
    abel
  have hw : ‖w‖ ≤ q * c / 50 := by
    apply (norm_sub_le _ _).trans
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hq]
    have hh := mul_le_mul_of_nonneg_left hη hq.le
    linarith only [hh, hDrift]
  have hi : ⟪e, q • η₀⟫ = q * ‖η₀‖ := by
    dsimp [e]
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have hlow : -‖w‖ ≤ ⟪e, w⟫ := by
    have h := (abs_real_inner_le_norm e w)
    rw [he, one_mul] at h
    exact (abs_le.mp h).1
  have hvel := norm_add_le (q • η₀) w
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hq] at hvel
  have hqη := mul_le_mul_of_nonneg_left hη₀ hq.le
  change 19 / 20 * _ ≤ ⟪e, _⟫
  rw [hdec, inner_add_right, hi]
  have hqη₀ : 0 ≤ q * ‖η₀‖ := mul_nonneg hq.le (norm_nonneg _)
  linarith only [hvel, hw, hlow, hqη, hqη₀]

/-- A projected tangent bound on a two-`d) arc gives an outside subarc between
separated intrinsic packet balls. The map into the ambient space is
distance-nonincreasing and the intrinsic distance is bounded by arclength. -/
theorem exists_packet_ray_outside_subarc {X ι : Type*} [PseudoMetricSpace X]
    {embed : X → E} {y : ℝ → X} {arc : ℝ → ℝ} {e : E} {T d : ℝ}
    (center : ι → X) (hd : 0 < d) (hT : 0 ≤ T) (he : ‖e‖ = 1)
    (hembed : ∀ x z, ‖embed x - embed z‖ ≤ dist x z)
    (hcenters : ∀ ⦃i j⦄, i ≠ j → d ≤ dist (center i) (center j))
    (hArc : ContinuousOn arc (Icc 0 T)) (hzero : arc 0 = 0) (hend : arc T = 2 * d)
    (htravel : ∀ ⦃s t⦄, s ∈ Icc 0 T → t ∈ Icc 0 T → s ≤ t →
      dist (y s) (y t) ≤ arc t - arc s)
    (hprojection : ∀ ⦃s t⦄, s ∈ Icc 0 T → t ∈ Icc 0 T → s ≤ t →
      19 / 20 * (arc t - arc s) ≤ ⟪e, embed (y t) - embed (y s)⟫) :
    ∃ a b, a ∈ Icc 0 T ∧ b ∈ Icc 0 T ∧ a ≤ b ∧ arc b - arc a = d / 10 ∧
      ∀ s ∈ Icc a b, ∀ i, d / 4 ≤ dist (y s) (center i) := by
  let bad (i : ι) := arc '' {s ∈ Icc 0 T | dist (y s) (center i) < d / 4}
  have hmono : MonotoneOn arc (Icc 0 T) := fun s hs t ht hst ↦
    sub_nonneg.mp ((dist_nonneg (x := y s) (y := y t)).trans (htravel hs ht hst))
  have hdiamOrdered {i : ι} {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
      (hsi : dist (y s) (center i) < d / 4) (hti : dist (y t) (center i) < d / 4)
      (hst : s ≤ t) : |arc t - arc s| ≤ 3 * d / 5 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hmono hs ht hst))]
    have hi := (hprojection hs ht hst).trans (real_inner_le_norm _ _)
    rw [he, one_mul] at hi
    have hh := (hi.trans (hembed _ _)).trans (dist_triangle (y t) (center i) (y s))
    rw [dist_comm (center i) (y s)] at hh
    linarith only [hh, hsi, hti, hd]
  have hdiam (i : ι) : ∀ ⦃u w⦄, u ∈ bad i → w ∈ bad i → |u - w| ≤ 3 * d / 5 := by
    rintro _ _ ⟨s, ⟨hs, hsi⟩, rfl⟩ ⟨t, ⟨ht, hti⟩, rfl⟩
    rcases le_total s t with hst | hts
    · rw [abs_sub_comm]
      exact hdiamOrdered hs ht hsi hti hst
    · exact hdiamOrdered ht hs hti hsi hts
  have hsep : ∀ ⦃i j⦄, i ≠ j → ∀ ⦃u w⦄, u ∈ bad i → w ∈ bad j → d / 2 ≤ |u - w| := by
    rintro i j hij _ _ ⟨s, ⟨hs, hsi⟩, rfl⟩ ⟨t, ⟨ht, htj⟩, rfl⟩
    have hdist := (hcenters hij).trans (dist_triangle4 (center i) (y s) (y t) (center j))
    rw [dist_comm (center i) (y s)] at hdist
    have hh : d / 2 ≤ dist (y s) (y t) := by linarith only [hdist, hsi, htj]
    rcases le_total s t with hst | hts
    · rw [abs_sub_comm]
      exact hh.trans ((htravel hs ht hst).trans (le_abs_self _))
    · rw [dist_comm] at hh
      exact hh.trans ((htravel ht hs hts).trans (le_abs_self _))
  obtain ⟨u, hu, hout⟩ := exists_ray_subarc_disjoint_iUnion bad hd hdiam hsep
  have hIVT := intermediate_value_Icc hT hArc
  rw [hzero, hend] at hIVT
  have huu : u ≤ u + d / 10 := by linarith only [hd]
  obtain ⟨a, ha, har⟩ := hIVT (hu ⟨le_rfl, huu⟩)
  obtain ⟨b, hb, hbr⟩ := hIVT (hu ⟨huu, le_rfl⟩)
  have hab : a ≤ b := by
    by_contra! hh
    have hh' := hmono hb ha hh.le
    linarith only [hh', har, hbr, hd]
  refine ⟨a, b, ha, hb, hab, by linarith only [har, hbr], ?_⟩
  intro s hs i
  have hsT : s ∈ Icc 0 T := ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩
  by_contra! hsi
  have hsArc : arc s ∈ Icc u (u + d / 10) := by
    rw [← hbr, ← har]
    exact ⟨hmono ha hsT hs.1, hmono hsT hb hs.2⟩
  exact Set.disjoint_left.mp hout hsArc (Set.mem_iUnion.mpr ⟨i, s, ⟨hsT, hsi⟩, rfl⟩)

end NLW

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Spatial values and first derivatives of the outer coefficients along a
controlled ray. The angular entries are in the round tangent plane, viewed
inside the ambient inner product space. -/
structure PacketRayJet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  b : ℝ
  C : ℝ
  U : E
  br : ℝ
  Cr : ℝ
  Ur : E
  byy : E
  Cy : E
  Uy : E →L[ℝ] E

variable [CompleteSpace E]

/-- The norm symbol at the given outer coefficient jet. -/
@[expose] noncomputable def PacketRayJet.magnitude (j : PacketRayJet E) (α : ℝ) (p : ℝ × E) : ℝ :=
  rayFiberK α j.b j.C j.U p

/-- The radial direction cosine at positive magnitude. -/
@[expose] noncomputable def PacketRayJet.cosine (j : PacketRayJet E) (α : ℝ) (p : ℝ × E) : ℝ :=
  rayFiberRho α j.b j.U p / j.magnitude α p

/-- The angular velocity in the round tangent plane. -/
@[expose] noncomputable def PacketRayJet.velocity (j : PacketRayJet E) (α v : ℝ) (p : ℝ × E) : E :=
  (j.C / (√α * j.magnitude α p)) • p.2 - (j.cosine α p + v) • j.U

/-- The covariant angular force in the momentum equation. -/
@[expose] noncomputable def PacketRayJet.angularForce
    (j : PacketRayJet E) (α δ v : ℝ) (p : ℝ × E) : E :=
  (-‖p.2‖ ^ 2 / (2 * √α * j.magnitude α p)) • j.Cy +
    (j.cosine α p + v) • ((p.1 / √α) • j.byy + j.Uy.adjoint p.2) + (δ * v) • p.2

/-- The lower-order terms in the radial momentum equation. -/
@[expose] noncomputable def PacketRayJet.radialError
    (j : PacketRayJet E) (α δ v : ℝ) (p : ℝ × E) : ℝ :=
  (j.cosine α p + v) * (j.br * p.1 + √α * ⟪j.Ur, p.2⟫) + δ * v * p.1

/-- The Hamiltonian evaluated on the affine spatial jet with the control
and fiber momentum fixed. Its derivative at zero is the base differential. -/
@[expose] noncomputable def PacketRayJet.baseHamiltonian
    (j : PacketRayJet E) (α v : ℝ) (p : ℝ × E) (r : ℝ) (w : E) (t : ℝ) : ℝ :=
  rayFiberHamiltonian α (j.b + t * (j.br * r + ⟪j.byy, w⟫))
    (j.C + t * (j.Cr * r + ⟪j.Cy, w⟫)) v (j.U + t • (r • j.Ur + j.Uy w)) p

/-- The affine jet in a base direction supplies the Hamiltonian differential.
Fiber Hamilton's equations recover the angular velocity and both momentum
forces from these pairings. -/
theorem PacketRayJet.eq_of_hamiltonian_pairings {j : PacketRayJet E}
    {α δ v drad : ℝ} {p : ℝ × E} {vel force : E}
    (hα : 0 < α) (hk : 0 < j.magnitude α p)
    (hmotion : ∀ w : E, ⟪vel, w⟫ =
      fderiv ℝ (rayFiberHamiltonian α j.b j.C v j.U) p (0, (√α)⁻¹ • w))
    (hforce : ∀ (r : ℝ) (w : E),
      drad * r + √α * ⟪force, w⟫ =
        -deriv (j.baseHamiltonian α v p r w) 0 +
        δ * v * (p.1 * r + √α * ⟪p.2, w⟫)) :
    vel = j.velocity α v p ∧ force = j.angularForce α δ v p ∧
      drad = -j.Cr * ‖p.2‖ ^ 2 / (2 * j.magnitude α p) + j.radialError α δ v p := by
  have hs := Real.sqrt_pos.mpr hα
  have hforce' (r : ℝ) (w : E) :
      drad * r + √α * ⟪force, w⟫ =
      -(j.Cr * r + ⟪j.Cy, w⟫) * ‖p.2‖ ^ 2 / (2 * j.magnitude α p) +
        (j.cosine α p + v) * ((j.br * r + ⟪j.byy, w⟫) * p.1 +
          √α * ⟪r • j.Ur + j.Uy w, p.2⟫) +
        δ * v * (p.1 * r + √α * ⟪p.2, w⟫) := by
    have h0 := hasDerivAt_id (0 : ℝ)
    have hb := (h0.mul_const (j.br * r + ⟪j.byy, w⟫)).const_add j.b
    have hC := (h0.mul_const (j.Cr * r + ⟪j.Cy, w⟫)).const_add j.C
    have hU := (h0.smul_const (r • j.Ur + j.Uy w)).const_add j.U
    have hh : 0 < rayFiberK α (j.b + 0 * (j.br * r + ⟪j.byy, w⟫))
        (j.C + 0 * (j.Cr * r + ⟪j.Cy, w⟫)) (j.U + (0 : ℝ) • (r • j.Ur + j.Uy w)) p := by
      simpa only [zero_mul, zero_smul, add_zero, PacketRayJet.magnitude] using hk
    have eq := outer_ray_covariant_force (δ := δ) (v := v) (dr := r) (dy := w) hb hC hU hh
    dsimp only [id_eq] at eq
    rw [hforce r w]
    unfold PacketRayJet.baseHamiltonian
    simpa only [zero_mul, zero_smul, add_zero, one_mul, one_smul, PacketRayJet.magnitude,
      PacketRayJet.cosine] using eq
  refine ⟨?_, ?_, ?_⟩
  · apply ext_inner_right ℝ
    intro w
    exact (hmotion w).trans ((ray_motion (v := v) hα hk).2 w)
  · apply ext_inner_right ℝ
    intro w
    have h := hforce' 0 w
    simp only [mul_zero, zero_smul, zero_add] at h
    simp only [PacketRayJet.angularForce, inner_add_left, real_inner_smul_left,
      ContinuousLinearMap.adjoint_inner_left]
    rw [real_inner_comm p.2 (j.Uy w)] at h
    apply mul_left_cancel₀ hs.ne'
    rw [h]
    field_simp [hs.ne', hk.ne']
  · have h := hforce' 1 (0 : E)
    simpa only [mul_one, inner_zero_right, inner_zero_left, map_zero, one_smul,
      add_zero, mul_zero, PacketRayJet.radialError, add_assoc] using h

end NLW

namespace NLW

variable {E X ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [PseudoMetricSpace X]

/-- Bounded-momentum tangency exclusion on a fixed outer slab. Time zero is the
point being tested. The complete ray is used on the finite forward window
`[0,T]`. The sphere is represented by an ambient embedding `embed` and
its intrinsic distance on `X`. The covariant angular derivative is the ambient
derivative plus the normal term `⟪velocity, η⟫ / J² • embed y`.

The smallness conditions express the angular impulse, angular drift, and
radial force comparisons. Taking `T = 4 * d * B * kMax * √α / c₁` gives the
required time window and an impulse proportional to `d * (1 / Λ + √α + 1 / J)`.
The velocity projection is in the ambient space of the round sphere. -/
theorem packet_ray_cosine_gt_of_bounded_momentum
    {α δ Λ J B Cnear Cgrowth c₁ c₅ n₀ A kMax ε cA d T : ℝ}
    (jet : ℝ → PacketRayJet E) (τ κ v arc : ℝ → ℝ) (η : ℝ → E)
    (y : ℝ → X) (embed : X → E) (center : ι → X)
    (hα : 0 < α) (hα₁ : α ≤ 1) (hΛ : 0 < Λ) (hJ : 0 < J) (hB : 1 ≤ B)
    (hδ : |δ| ≤ 1) (hc₁ : 0 < c₁) (hc₅ : 0 < c₅) (hkMax : 0 < kMax)
    (hcA : 0 < cA) (hd : 0 < d) (hT : 0 ≤ T) (hA : 2 < A)
    (hn₀ : n₀ ≤ 1 / 2) (hκ₀ : κ 0 ≤ 2)
    (hCnear : (jet 0).C ≤ Cnear) (hsize : Cnear * (2 * c₁) ^ 2 ≤ 3 * c₅ ^ 2 / 4)
    (hκ : ContinuousOn κ (Icc 0 T))
    (hτ : AbsolutelyContinuousOnInterval τ 0 T)
    (hη : AbsolutelyContinuousOnInterval η 0 T)
    (harc : AbsolutelyContinuousOnInterval arc 0 T) (harc₀ : arc 0 = 0)
    (hembed : ∀ x z, ‖embed x - embed z‖ ≤ dist x z)
    (hsphere : ∀ s ∈ Icc 0 T, ‖embed (y s)‖ = J)
    (hcenters : ∀ ⦃i j⦄, i ≠ j → d ≤ dist (center i) (center j))
    (htravel : ∀ ⦃s t⦄, s ∈ Icc 0 T → t ∈ Icc 0 T → s ≤ t →
      dist (y s) (y t) ≤ arc t - arc s)
    (hcoeff : ∀ s ∈ Icc 0 T, κ s ≤ A →
      let j := jet s
      |v s| ≤ 2 ∧ j.b ≤ 3 / 2 ∧ |j.b - 1| ≤ B * α ∧
        1 / B ≤ j.C ∧ j.C ≤ B ∧ ‖j.U‖ ≤ B ∧
        ‖j.Cy‖ ≤ B / Λ ∧ ‖j.byy‖ ≤ B * α ∧ ‖j.Uy‖ ≤ B ∧
        |j.br| ≤ B ∧ ‖j.Ur‖ ≤ B / α)
    (hCgrowth : ∀ s ∈ Icc 0 T, κ s ≤ A →
      Cgrowth * (1 + max (κ s) 0) ≤ (jet s).C)
    (hAforce : kMax ^ 2 < Cgrowth * (1 + A) * c₁ ^ 2)
    (houtside : ∀ s ∈ Icc 0 T, κ s ≤ A →
      (∀ i, d / 4 ≤ dist (y s) (center i)) → (jet s).Cr ≤ -(cA * ε ^ 2 / α))
    (hmagnitude : ∀ s ∈ Icc 0 T, κ s ≤ A →
      0 < (jet s).magnitude α (τ s, η s) ∧ (jet s).magnitude α (τ s, η s) ≤ kMax)
    (hstart : c₅ ≤ (jet 0).magnitude α (τ 0, η 0))
    (hHamilton : ∀ᵐ s ∂volume.restrict (Icc 0 T), κ s ≤ A →
      let j := jet s
      let p := (τ s, η s)
      ∃ (dy dη : E) (dτ : ℝ),
        HasDerivAt (embed ∘ y) dy s ∧ HasDerivAt arc ‖dy‖ s ∧
        HasDerivAt τ dτ s ∧ HasDerivAt η dη s ∧
        (∀ w : E, ⟪dy, w⟫ =
          fderiv ℝ (rayFiberHamiltonian α j.b j.C (v s) j.U) p (0, (√α)⁻¹ • w)) ∧
        (∀ (r : ℝ) (w : E),
          dτ * r + √α * ⟪dη + (⟪dy, η s⟫ / J ^ 2) • embed (y s), w⟫ =
            -deriv (j.baseHamiltonian α (v s) p r w) 0 +
            δ * v s * (τ s * r + √α * ⟪η s, w⟫)))
    (hposition : AbsolutelyContinuousOnInterval (embed ∘ y) 0 T) :
    let Z := 2 * (1 + B ^ 2)
    let speedMax := B ^ 2 + 3 * B
    let errorBound := (3 * (B * Z + B ^ 2) + 2 * Z) * kMax
    let angularBound := (B ^ 3 / (2 * Λ) + (3 * (B * Z + B ^ 2) + 2 * B) * √α +
        speedMax * B / J) * kMax / √α
    2 * d ≤ c₁ / (2 * B * kMax * √α) * T →
    angularBound * T ≤ c₁ / 100 →
    3 * B ≤ c₁ / (100 * B * kMax * √α) →
    errorBound * √α ≤ cA * ε ^ 2 * c₁ ^ 2 / (4 * kMax) →
    80 * kMax * speedMax * (Z * kMax) * √α < cA * ε ^ 2 * c₁ ^ 2 * d →
    n₀ < |(jet 0).cosine α (τ 0, η 0)| := by
  dsimp only
  intro htime himpulse hdriftSmall herrorSmall hseparation
  by_contra! hn
  let k (s : ℝ) := (jet s).magnitude α (τ s, η s)
  let vel (s : ℝ) := (jet s).velocity α (v s) (τ s, η s)
  let F (s : ℝ) := (jet s).angularForce α δ (v s) (τ s, η s)
  let err (s : ℝ) := (jet s).radialError α δ (v s) (τ s, η s)
  let Dη (s : ℝ) := F s - (⟪vel s, η s⟫ / J ^ 2) • embed (y s)
  let Z := 2 * (1 + B ^ 2)
  let speedMax := B ^ 2 + 3 * B
  let errorBound := (3 * (B * Z + B ^ 2) + 2 * Z) * kMax
  let rate := (B ^ 3 / (2 * Λ) + (3 * (B * Z + B ^ 2) + 2 * B) * √α +
        speedMax * B / J) * kMax / √α
  have hBp : 0 < B := by linarith only [hB]
  have hsqrt := Real.sqrt_pos.mpr hα
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hS : 0 < speedMax := by dsimp [speedMax]; positivity
  have hr : 0 ≤ rate := by dsimp [rate]; positivity
  have h0 : 0 ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  have hκ0A : κ 0 ≤ A := hκ₀.trans hA.le
  have hinitial : 2 * c₁ ≤ ‖η 0‖ := by
    obtain ⟨_, _, _, hC, _⟩ := hcoeff 0 h0 hκ0A
    exact packet_ray_initial_angular (jet 0).U (τ 0, η 0)
      ((div_pos (by norm_num) hBp).trans_le hC) hCnear hc₁ hc₅ hn₀ hstart hn hsize
  have hequations : ∀ᵐ s ∂volume.restrict (Icc 0 T), κ s ≤ A →
      HasDerivAt (embed ∘ y) (vel s) s ∧ HasDerivAt arc ‖vel s‖ s ∧
      HasDerivAt τ (-(jet s).Cr * ‖η s‖ ^ 2 / (2 * k s) + err s) s ∧
      HasDerivAt η (Dη s) s := by
    filter_upwards [hHamilton, ae_restrict_mem (μ := volume)
      (measurableSet_Icc (a := 0) (b := T))] with s heq hs hslab
    obtain ⟨dy, dη, dτ, hy, ha, ht, hη', hm, hf⟩ := heq hslab
    obtain ⟨hvel, hforce, hrad⟩ := PacketRayJet.eq_of_hamiltonian_pairings hα
      (hmagnitude s hs hslab).1 hm hf
    change dy = vel s at hvel
    subst dy
    have hηeq : dη = Dη s := by
      change dη + (⟪vel s, η s⟫ / J ^ 2) • embed (y s) = F s at hforce
      exact eq_sub_of_add_eq hforce
    exact ⟨hy, ha, ht.congr_deriv hrad, hη'.congr_deriv hηeq⟩
  have hbounds (s : ℝ) (hs : s ∈ Icc 0 T) (hslab : κ s ≤ A) :
      ‖η s‖ ≤ B * k s ∧ |τ s| ≤ Z * kMax ∧
      ‖((jet s).cosine α (τ s, η s) + v s) • (jet s).U‖ ≤ 3 * B ∧
      ‖vel s‖ ≤ speedMax / √α ∧ ‖Dη s‖ ≤ rate ∧ |err s| ≤ errorBound / √α := by
    obtain ⟨hv, hb, hb₁, hC, hCB, hU, hCy, hby, hUy, hbr, hUr⟩ := hcoeff s hs hslab
    obtain ⟨hk, hkMax'⟩ := hmagnitude s hs hslab
    have hAdj : ‖(jet s).Uy.adjoint‖ ≤ B := by rwa [ContinuousLinearMap.adjoint.norm_map]
    obtain ⟨hηb, hτb, hdb, hvb, hFb, heb⟩ := packet_ray_pointwise_bounds
      (jet s).Uy.adjoint (τ s, η s) hα hα₁ hΛ hB hδ hv hb hb₁
      hC hCB hU hCy hby hAdj hbr hUr hk
    have hein : ‖η s‖ ≤ B * kMax :=
      hηb.trans (mul_le_mul_of_nonneg_left hkMax' hBp.le)
    have hgeom : ‖(⟪vel s, η s⟫ / J ^ 2) • embed (y s)‖ ≤
        (speedMax * B / J) * kMax / √α := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hJ), hsphere s hs]
      calc
        _ ≤ ((speedMax / √α) * (B * kMax) / J ^ 2) * J :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
            ((abs_real_inner_le_norm _ _).trans (mul_le_mul hvb hein (norm_nonneg _) (by positivity)))
            (sq_nonneg _)) hJ.le
        _ = _ := by field_simp
    refine ⟨hηb, hτb.trans (mul_le_mul_of_nonneg_left hkMax' hZ), hdb, hvb, ?_, ?_⟩
    · have hF : ‖F s‖ ≤ (B ^ 3 / (2 * Λ) + (3 * (B * Z + B ^ 2) + 2 * B) * √α) * kMax / √α :=
        hFb.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hkMax' (by positivity)) hsqrt.le)
      apply (norm_sub_le _ _).trans
      have hsum := add_le_add hF hgeom
      convert hsum using 1
      dsimp [rate]
      ring
    · exact heb.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hkMax' (by positivity)) hsqrt.le)
  have hchange (t : ℝ) (ht : t ∈ Icc 0 T) (hstaying : ∀ s ∈ Icc 0 t, κ s ≤ A) :
      ‖η t - η 0‖ ≤ c₁ / 100 := by
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
    have hh := ray_norm_sub_le_of_ae_hasDerivAt ht.1 hr
        (ac_restrict_Icc hT ht.1 hη hsub) (df := Dη) (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hequations,
        ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := t))] with s he hs
      exact ⟨(he (hstaying s hs)).2.2.2, (hbounds s (hsub hs) (hstaying s hs)).2.2.2.2.1⟩)
    rw [sub_zero] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left ht.2 hr).trans himpulse)
  have hetaLower (t : ℝ) (hh : ‖η t - η 0‖ ≤ c₁ / 100) : c₁ ≤ ‖η t‖ := by
    have h := norm_sub_le (η t) (η t - η 0)
    rw [sub_sub_cancel] at h
    linarith only [h, hinitial, hh, hc₁]
  have hstay : ∀ s ∈ Icc 0 T, κ s ≤ A := by
    by_contra! hex
    obtain ⟨t, ht, hAt⟩ := hex
    let reached := Icc (0 : ℝ) T ∩ κ ⁻¹' Ici A
    have hcompact : IsCompact reached :=
      hκ.upperSemicontinuousOn.isCompact_inter_preimage_Ici isCompact_Icc A
    obtain ⟨s, hs, hsfirst⟩ := hcompact.exists_isLeast
      (show reached.Nonempty from ⟨t, ht, hAt.le⟩)
    have hsT : s ∈ Icc 0 T := hs.1
    have hsA : κ s = A := by
      have hIVT := intermediate_value_Icc hsT.1 (hκ.mono (Icc_subset_Icc le_rfl hsT.2))
      obtain ⟨z, hz, hzA⟩ := hIVT ⟨hκ0A, hs.2⟩
      have hzs := hsfirst (show z ∈ reached from ⟨⟨hz.1, hz.2.trans hsT.2⟩, hzA.ge⟩)
      rwa [le_antisymm hz.2 hzs] at hzA
    have hbefore : ∀ z ∈ Icc 0 s, κ z ≤ A := by
      intro z hz
      by_contra! hzA
      have hsz := hsfirst (show z ∈ reached from ⟨⟨hz.1, hz.2.trans hsT.2⟩, hzA.le⟩)
      rw [le_antisymm hz.2 hsz, hsA] at hzA
      exact (lt_irrefl A) hzA
    have hlower := hetaLower s (hchange s hsT hbefore)
    have hk := hmagnitude s hsT hsA.le
    obtain ⟨_, _, _, hCs, _⟩ := hcoeff s hsT hsA.le
    have hCs₀ : 0 ≤ (jet s).C := (div_pos (by norm_num) hBp).le.trans hCs
    have hksq : k s ^ 2 = (rayFiberRho α (jet s).b (jet s).U (τ s, η s)) ^ 2 +
        (jet s).C * ‖η s‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hle := mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ hc₁.le (norm_nonneg _)).2 hlower) hCs₀
    have hk' := (sq_le_sq₀ hk.1.le hkMax.le).2 hk.2
    have hCgrow := hCgrowth s hsT hsA.le
    rw [hsA, max_eq_left (show 0 ≤ A by linarith only [hA])] at hCgrow
    have hCg := mul_le_mul_of_nonneg_right hCgrow (sq_nonneg c₁)
    linarith only [hAforce, hCg, hksq, hle, hk', sq_nonneg
      (rayFiberRho α (jet s).b (jet s).U (τ s, η s))]
  have hclose (s : ℝ) (hs : s ∈ Icc 0 T) : ‖η s - η 0‖ ≤ c₁ / 100 :=
    hchange s hs fun t ht ↦ hstay t ⟨ht.1, ht.2.trans hs.2⟩
  have hnormalized (s : ℝ) (hs : s ∈ Icc 0 T) :
      c₁ / (B * kMax * √α) ≤ (jet s).C / (√α * k s) * c₁ := by
    have hC := (hcoeff s hs (hstay s hs)).2.2.2.1
    have hk := hmagnitude s hs (hstay s hs)
    calc
      _ = (1 / B) / (√α * kMax) * c₁ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div₀ ((div_nonneg (by norm_num) hBp.le).trans hC) hC
        (mul_pos hsqrt hk.1) (mul_le_mul_of_nonneg_left hk.2 hsqrt.le)) hc₁.le
  have hspeedLower (s : ℝ) (hs : s ∈ Icc 0 T) : c₁ / (2 * B * kMax * √α) ≤ ‖vel s‖ := by
    let q := (jet s).C / (√α * k s)
    let drift := ((jet s).cosine α (τ s, η s) + v s) • (jet s).U
    have hq : 0 < q := div_pos ((div_pos (by norm_num) hBp).trans_le
      (hcoeff s hs (hstay s hs)).2.2.2.1) (mul_pos hsqrt (hmagnitude s hs (hstay s hs)).1)
    have hd := (hbounds s hs (hstay s hs)).2.2.1
    have hv := norm_add_le (vel s) drift
    change ‖q • η s - drift + drift‖ ≤ _ at hv
    rw [sub_add_cancel, norm_smul, Real.norm_eq_abs, abs_of_pos hq] at hv
    have hηq := mul_le_mul_of_nonneg_left (hetaLower s (hclose s hs)) hq.le
    have hnormal := hnormalized s hs
    have hden : 0 < B * kMax * √α := by positivity
    have hd' : 3 * B ≤ c₁ / (B * kMax * √α) / 100 := by
      convert hdriftSmall using 1
      ring
    have hhalf : c₁ / (2 * B * kMax * √α) = c₁ / (B * kMax * √α) / 2 := by ring
    change c₁ / (B * kMax * √α) ≤ q * c₁ at hnormal
    change ‖drift‖ ≤ 3 * B at hd
    rw [hhalf]
    linarith only [hd, hd', hv, hηq, hnormal, div_nonneg hc₁.le hden.le]
  have hArcC : ContinuousOn arc (Icc 0 T) := by
    simpa only [uIcc_of_le hT] using harc.continuousOn
  have hArcEnd : 2 * d ≤ arc T := by
    have hh := sub_ge_mul_of_ae_deriv_ge hT harc (rate := c₁ / (2 * B * kMax * √α)) (by
      filter_upwards [hequations, ae_restrict_mem (μ := volume)
        (measurableSet_Icc (a := 0) (b := T))] with s he hs
      rw [(he (hstay s hs)).2.1.deriv]
      exact hspeedLower s hs)
    exact htime.trans (by simpa only [harc₀, sub_zero] using hh)
  have hIVT := intermediate_value_Icc hT hArcC
  rw [harc₀] at hIVT
  obtain ⟨tEnd, hEnd, hArcEnd'⟩ := hIVT ⟨by positivity, hArcEnd⟩
  let e := ‖η 0‖⁻¹ • η 0
  have he : ‖e‖ = 1 := by
    have hp : 0 < ‖η 0‖ := by linarith only [hinitial, hc₁]
    dsimp [e]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  have hprojDeriv : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      0 ≤ deriv (fun t ↦ ⟪e, embed (y t)⟫ - 19 / 20 * arc t) s := by
    filter_upwards [hequations, ae_restrict_mem (μ := volume)
      (measurableSet_Icc (a := 0) (b := T))] with s heq hs
    obtain ⟨hy, ha, _, _⟩ := heq (hstay s hs)
    have hh := (((innerSL ℝ e).hasFDerivAt.comp_hasDerivAt s hy).sub
      (ha.const_mul (19 / 20))).deriv
    change 0 ≤ deriv (⇑(innerSL ℝ e) ∘ (embed ∘ y) - fun t ↦ 19 / 20 * arc t) s
    rw [hh]
    apply sub_nonneg.mpr
    apply packet_ray_projected_tangent hc₁
    · exact div_pos ((div_pos (by norm_num) hBp).trans_le
        (hcoeff s hs (hstay s hs)).2.2.2.1) (mul_pos hsqrt (hmagnitude s hs (hstay s hs)).1)
    · linarith only [hinitial, hc₁]
    · exact hclose s hs
    · refine (hbounds s hs (hstay s hs)).2.2.1.trans (hdriftSmall.trans ?_)
      have hh' := div_le_div_of_nonneg_right (hnormalized s hs) (by norm_num : (0 : ℝ) ≤ 100)
      convert hh' using 1
      ring
  have hEndSub : Icc 0 tEnd ⊆ Icc 0 T := Icc_subset_Icc le_rfl hEnd.2
  have hprojection ⦃s t⦄ (hs : s ∈ Icc 0 tEnd) (ht : t ∈ Icc 0 tEnd) (hst : s ≤ t) :
      19 / 20 * (arc t - arc s) ≤ ⟪e, embed (y t) - embed (y s)⟫ := by
    have hsub := Icc_subset_Icc hs.1 (ht.2.trans hEnd.2)
    have hAC := (ac_inner_left hposition e).fun_sub (harc.const_mul (19 / 20))
    have hh := sub_ge_mul_of_ae_deriv_ge hst (ac_restrict_Icc hT hst hAC hsub)
      (ae_restrict_of_ae_restrict_of_subset hsub hprojDeriv)
    dsimp only [Function.comp_apply] at hh
    rw [inner_sub_right]
    linarith only [hh]
  obtain ⟨a, b, ha, hb, hab, hlen, hout⟩ := exists_packet_ray_outside_subarc center
    hd hEnd.1 he hembed hcenters (hArcC.mono hEndSub) harc₀ hArcEnd'
    (fun _ _ hs ht hst ↦ htravel (hEndSub hs) (hEndSub ht) hst) hprojection
  have hsub := (Icc_subset_Icc ha.1 hb.2).trans hEndSub
  apply ray_tangency_outside_subarc_false (Cr := fun s ↦ (jet s).Cr)
    (etaNorm := fun s ↦ ‖η s‖) (k := k) (err := err) hab
    (ac_restrict_Icc hT hab hτ hsub) (ac_restrict_Icc hT hab harc hsub)
    hα hcA hc₁ hkMax hS herrorSmall hseparation
    (hbounds a (hEndSub ha) (hstay a (hEndSub ha))).2.1
    (hbounds b (hEndSub hb) (hstay b (hEndSub hb))).2.1 hlen.ge
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hequations,
      ae_restrict_mem (μ := volume) (measurableSet_Icc (a := a) (b := b))] with s heq hs
    have hst := hstay s (hsub hs)
    rw [(heq hst).2.1.deriv]
    exact (hbounds s (hsub hs) hst).2.2.2.1
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hequations,
      ae_restrict_mem (μ := volume) (measurableSet_Icc (a := a) (b := b))] with s heq hs
    have hst := hstay s (hsub hs)
    have hk := hmagnitude s (hsub hs) hst
    exact ⟨(heq hst).2.2.1, houtside s (hsub hs) hst (hout s hs),
      hetaLower s (hclose s (hsub hs)), hk.1, hk.2, (hbounds s (hsub hs) hst).2.2.2.2.2⟩

end NLW
