module

public import NLW.Scalar.PacketRayTangency
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Intrinsic arclength for the large-momentum packet argument -/

public section

open Filter MeasureTheory Set
open scoped RealInnerProductSpace

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The central angle between points of the sphere of radius `J`. -/
@[expose] noncomputable def packetRoundAngle {J : ℝ}
    (x y : Metric.sphere (0 : E) J) : ℝ :=
  Real.arccos (⟪(x : E), (y : E)⟫ / J ^ 2)

omit [InnerProductSpace ℝ E] in
private theorem packet_sphere_norm {J : ℝ} (x : Metric.sphere (0 : E) J) :
    ‖(x : E)‖ = J := by
  simpa only [Metric.mem_sphere, dist_zero_right] using x.property

private theorem cos_packet_round_angle {J : ℝ} (hJ : 0 < J)
    (x y : Metric.sphere (0 : E) J) :
    Real.cos (packetRoundAngle x y) = ⟪(x : E), (y : E)⟫ / J ^ 2 := by
  have h := abs_real_inner_le_norm (x : E) (y : E)
  rw [packet_sphere_norm x, packet_sphere_norm y, ← sq] at h
  have h' : |⟪(x : E), (y : E)⟫ / J ^ 2| ≤ 1 := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos hJ), div_le_one (sq_pos_of_pos hJ)]
    exact h
  exact Real.cos_arccos (abs_le.mp h').1 (abs_le.mp h').2

private theorem packet_round_angle_nonneg {J : ℝ} (x y : Metric.sphere (0 : E) J) :
    0 ≤ packetRoundAngle x y := Real.arccos_nonneg _

private theorem packet_round_angle_le_pi {J : ℝ} (x y : Metric.sphere (0 : E) J) :
    packetRoundAngle x y ≤ Real.pi := Real.arccos_le_pi _

private theorem packet_round_angle_self {J : ℝ} (hJ : 0 < J)
    (x : Metric.sphere (0 : E) J) : packetRoundAngle x x = 0 := by
  rw [packetRoundAngle, real_inner_self_eq_norm_sq, packet_sphere_norm,
    div_self (pow_ne_zero _ hJ.ne'), Real.arccos_one]

private theorem packet_round_angle_comm {J : ℝ} (x y : Metric.sphere (0 : E) J) :
    packetRoundAngle x y = packetRoundAngle y x := by
  rw [packetRoundAngle, packetRoundAngle, real_inner_comm]

private theorem packet_inner_eq {J : ℝ} (hJ : 0 < J) (x y : Metric.sphere (0 : E) J) :
    ⟪(x : E), (y : E)⟫ = Real.cos (packetRoundAngle x y) * J ^ 2 := by
  rw [cos_packet_round_angle hJ, div_mul_cancel₀ _ (pow_ne_zero _ hJ.ne')]

private theorem packet_norm_sub_proj {J : ℝ} (hJ : 0 < J)
    (x y : Metric.sphere (0 : E) J) :
    ‖(x : E) - Real.cos (packetRoundAngle x y) • (y : E)‖ =
      J * Real.sin (packetRoundAngle x y) := by
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi
    (packet_round_angle_nonneg x y) (packet_round_angle_le_pi x y)
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hJ.le hs)).mp
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_right, packet_sphere_norm, packet_sphere_norm, packet_inner_eq hJ]
  linear_combination -J ^ 2 * Real.sin_sq_add_cos_sq (packetRoundAngle x y)

private theorem packet_round_angle_triangle {J : ℝ} (hJ : 0 < J)
    (x y z : Metric.sphere (0 : E) J) :
    packetRoundAngle x z ≤ packetRoundAngle x y + packetRoundAngle y z := by
  let a := packetRoundAngle x y
  let b := packetRoundAngle y z
  by_cases h : a + b ≤ Real.pi
  · apply Real.strictAntiOn_cos.le_iff_ge
      ⟨add_nonneg (packet_round_angle_nonneg x y) (packet_round_angle_nonneg y z), h⟩
      ⟨packet_round_angle_nonneg x z, packet_round_angle_le_pi x z⟩ |>.mp
    have hu := abs_real_inner_le_norm
      ((x : E) - Real.cos a • (y : E)) ((z : E) - Real.cos b • (y : E))
    have hu' := (abs_le.mp hu).1
    have hpz : ‖(z : E) - Real.cos b • (y : E)‖ = J * Real.sin b := by
      dsimp [b]
      rw [packet_round_angle_comm y z]
      exact packet_norm_sub_proj hJ z y
    rw [packet_norm_sub_proj hJ x y, hpz, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_left, real_inner_self_eq_norm_sq, packet_sphere_norm, packet_inner_eq hJ x z,
      packet_inner_eq hJ x y, packet_inner_eq hJ y z] at hu'
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hJ)
    rw [Real.cos_add]
    dsimp [a, b] at hu' ⊢
    linear_combination hu'
  · exact (packet_round_angle_le_pi x z).trans (le_of_not_ge h)

private theorem packet_chord_eq {J : ℝ} (hJ : 0 < J) (x y : Metric.sphere (0 : E) J) :
    ‖(x : E) - (y : E)‖ = 2 * J * Real.sin (packetRoundAngle x y / 2) := by
  let a := packetRoundAngle x y / 2
  have h₀ : 0 ≤ a := div_nonneg (packet_round_angle_nonneg x y) (by norm_num)
  have hπ : a ≤ Real.pi := by
    dsimp [a]
    linarith only [packet_round_angle_le_pi x y, Real.pi_pos]
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity [Real.sin_nonneg_of_nonneg_of_le_pi h₀ hπ])).mp
  have ha : packetRoundAngle x y = 2 * a := by dsimp [a]; ring
  rw [norm_sub_sq_real, packet_sphere_norm, packet_sphere_norm, packet_inner_eq hJ,
    ha, Real.cos_two_mul, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  linear_combination -4 * J ^ 2 * Real.sin_sq_add_cos_sq a

/-- The great-circle metric on the round sphere. Use it locally when distances
are measured along the sphere. -/
@[expose, instance_reducible] noncomputable def packetRoundMetric {J : ℝ} (hJ : 0 < J) :
    MetricSpace (Metric.sphere (0 : E) J) where
  dist x y := J * packetRoundAngle x y
  dist_self x := by rw [packet_round_angle_self hJ, mul_zero]
  dist_comm x y := by rw [packet_round_angle_comm x y]
  dist_triangle x y z := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (packet_round_angle_triangle hJ x y z) hJ.le
  eq_of_dist_eq_zero {x y} h := by
    have ha := (mul_eq_zero.mp h).resolve_left hJ.ne'
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    rw [packet_chord_eq hJ, ha, zero_div, Real.sin_zero, mul_zero]

/-- The ambient chord is no longer than the great-circle distance. -/
theorem norm_sub_le_packet_round_dist {J : ℝ} (hJ : 0 < J)
    (x y : Metric.sphere (0 : E) J) :
    ‖(x : E) - (y : E)‖ ≤ J * packetRoundAngle x y := by
  rw [packet_chord_eq hJ]
  have h := mul_le_mul_of_nonneg_left
    (Real.sin_le (div_nonneg (packet_round_angle_nonneg x y) (by norm_num : (0 : ℝ) ≤ 2)))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hJ.le)
  linarith only [h]

private theorem packet_half_angle_eq_of_chord {J : ℝ} (hJ : 0 < J)
    (x y : Metric.sphere (0 : E) J) :
    packetRoundAngle x y / 2 =
      Real.arccos (1 - ‖(x : E) - (y : E)‖ ^ 2 / (2 * J ^ 2)) / 2 := by
  unfold packetRoundAngle
  congr 2
  rw [norm_sub_sq_real, packet_sphere_norm, packet_sphere_norm]
  field_simp [hJ.ne']
  ring

private theorem exists_packet_round_dist_mul_le_chord {J : ℝ} (hJ : 0 < J)
    {q : ℝ} (hq : q < 1) :
    ∃ r > (0 : ℝ), ∀ x y : Metric.sphere (0 : E) J,
      ‖(x : E) - (y : E)‖ < r →
      q * (J * packetRoundAngle x y) ≤ ‖(x : E) - (y : E)‖ := by
  let f (r : ℝ) := Real.arccos (1 - r ^ 2 / (2 * J ^ 2)) / 2
  have hf : ContinuousAt f 0 := by
    apply Continuous.continuousAt
    exact (Real.continuous_arccos.comp
      (continuous_const.sub ((continuous_id.pow 2).div_const _))).div_const _
  have hf₀ : f 0 = 0 := by simp [f, Real.arccos_one]
  have he : 0 < min 1 (1 - q) := lt_min (by norm_num) (sub_pos.mpr hq)
  obtain ⟨r, hr, hclose⟩ := Metric.continuousAt_iff.mp hf _ he
  refine ⟨r, hr, ?_⟩
  intro x y hxy
  let a := packetRoundAngle x y / 2
  have ha : 0 ≤ a := div_nonneg (packet_round_angle_nonneg x y) (by norm_num)
  have ht := hclose (x := ‖(x : E) - (y : E)‖)
    (by rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)])
  rw [hf₀, Real.dist_eq, sub_zero, ← show a = f ‖(x : E) - (y : E)‖ from
    packet_half_angle_eq_of_chord hJ x y, abs_of_nonneg ha] at ht
  have hsquare : a ^ 2 ≤ 1 - q :=
    (by simpa only [pow_two, mul_one] using
      mul_le_mul_of_nonneg_left (lt_of_lt_of_le ht (min_le_left _ _)).le ha :
      a ^ 2 ≤ a).trans (ht.le.trans (min_le_right _ _))
  have hcube := mul_le_mul_of_nonneg_right hsquare ha
  have hsin : q * a ≤ Real.sin a := by
    nlinarith only [hcube, pow_nonneg ha 3, Real.sin_ge_sub_cube ha]
  rw [packet_chord_eq hJ]
  have h := mul_le_mul_of_nonneg_left hsin (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hJ.le)
  dsimp [a] at h
  linarith only [h]

/-- An accumulated arclength that controls the chords of a spherical path
also controls its great-circle distances. Subdivision allows the local ratio
of great-circle distance to chord to approach one. -/
theorem packet_round_dist_le_of_chord_le {J a b : ℝ} (hJ : 0 < J) (hab : a ≤ b)
    (y : ℝ → Metric.sphere (0 : E) J) {arc : ℝ → ℝ}
    (harc : ContinuousOn arc (Icc a b))
    (hchord : ∀ ⦃s t⦄, s ∈ Icc a b → t ∈ Icc a b → s ≤ t →
      ‖(y t : E) - (y s : E)‖ ≤ arc t - arc s) :
    J * packetRoundAngle (y a) (y b) ≤ arc b - arc a := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hall (q : ℝ) (hq : q < 1) (hq₀ : 0 ≤ q) :
      q * (J * packetRoundAngle (y a) (y b)) ≤ arc b - arc a := by
    obtain ⟨r, hr, hlocal⟩ := exists_packet_round_dist_mul_le_chord (E := E) hJ hq
    have hsmall {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
        (hr' : arc t - arc s ≤ r / 2) :
        q * (J * packetRoundAngle (y s) (y t)) ≤ arc t - arc s := by
      rw [packet_round_angle_comm (y s) (y t)]
      exact (hlocal (y t) (y s) ((hchord hs ht hst).trans_lt
        (hr'.trans_lt (by linarith only [hr])))).trans (hchord hs ht hst)
    obtain ⟨n, hn⟩ := exists_nat_gt ((arc b - arc a) / (r / 2))
    have hbound (n : ℕ) (s : ℝ) (hs : s ∈ Icc a b)
        (hsn : arc b - arc s ≤ n * (r / 2)) :
        q * (J * packetRoundAngle (y s) (y b)) ≤ arc b - arc s := by
      induction n generalizing s with
      | zero =>
        apply hsmall hs hb hs.2
        push_cast at hsn
        linarith only [hsn, hr]
      | succ n ih =>
        by_cases hshort : arc b - arc s ≤ r / 2
        · exact hsmall hs hb hs.2 hshort
        · obtain ⟨t, ht, heq⟩ := intermediate_value_Icc hs.2
            (harc.mono (Icc_subset_Icc hs.1 le_rfl))
            (show arc s + r / 2 ∈ Icc (arc s) (arc b) by
              constructor <;> linarith only [hr, lt_of_not_ge hshort])
          have ht' : t ∈ Icc a b := ⟨hs.1.trans ht.1, ht.2⟩
          have hleft := hsmall hs ht' ht.1 (by linarith only [heq])
          have hright := ih t ht' (by
            rw [Nat.cast_succ, add_mul, one_mul] at hsn
            linarith only [hsn, heq])
          have htriangle := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (packet_round_angle_triangle hJ (y s) (y t) (y b))
              hJ.le) hq₀
          rw [mul_add, mul_add] at htriangle
          linarith only [hleft, hright, htriangle]
    exact hbound n a ha ((div_lt_iff₀ (by positivity)).mp hn).le
  by_contra! h
  let D := J * packetRoundAngle (y a) (y b)
  let W := arc b - arc a
  have hW : 0 ≤ W := (norm_nonneg _).trans (hchord ha hb hab)
  have hD : 0 < D := hW.trans_lt h
  let q := (D + W) / (2 * D)
  have hden : 0 < 2 * D := mul_pos (by norm_num) hD
  have hq : q < 1 := (div_lt_one hden).mpr (by linarith only [h])
  have h' : q * D ≤ W := hall q hq (div_nonneg (add_nonneg hD.le hW) hden.le)
  have heq : q * D = (D + W) / 2 := by dsimp [q]; field_simp
  linarith only [h, h', heq]

/-- The increment of an arclength clock bounds ambient displacement. -/
theorem norm_sub_le_of_ae_arclength {f : ℝ → E} {arc : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : AbsolutelyContinuousOnInterval f a b)
    (harc : AbsolutelyContinuousOnInterval arc a b)
    (hspeed : ∀ᵐ t ∂volume.restrict (Icc a b), ∃ v : E,
      HasDerivAt f v t ∧ HasDerivAt arc ‖v‖ t) :
    ‖f b - f a‖ ≤ arc b - arc a := by
  let e : E := f b - f a
  let e₀ : E := ‖e‖⁻¹ • e
  have he₀ : ‖e₀‖ ≤ 1 := by
    dsimp [e₀]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    by_cases he : ‖e‖ = 0
    · simp [he]
    · rw [inv_mul_cancel₀ he]
  have hp : ⟪e₀, e⟫ = ‖e‖ := by
    dsimp [e₀]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc]
    by_cases he : ‖e‖ = 0
    · simp [he]
    · rw [inv_mul_cancel₀ he, one_mul]
  let P : E →L[ℝ] ℝ := innerSL ℝ e₀
  let g : ℝ → ℝ := P ∘ f
  have hproj : AbsolutelyContinuousOnInterval g a b :=
    P.lipschitzWith.comp_absolutelyContinuousOnInterval hf
  have hAC : AbsolutelyContinuousOnInterval (fun t ↦ arc t - g t) a b := harc.fun_sub hproj
  have hd : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ deriv (fun s ↦ arc s - g s) t := by
    filter_upwards [hspeed] with t ht
    obtain ⟨v, hv, ha⟩ := ht
    have hv' : HasDerivAt g (P v) t := P.hasFDerivAt.comp_hasDerivAt t hv
    change 0 ≤ deriv (arc - g) t
    rw [(ha.sub hv').deriv]
    apply sub_nonneg.mpr
    change ⟪e₀, v⟫ ≤ ‖v‖
    exact (real_inner_le_norm _ _).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right he₀ (norm_nonneg v))
  have h := sub_ge_mul_of_ae_deriv_ge hab hAC hd
  have hP : g b - g a = ‖e‖ := by
    change P (f b) - P (f a) = _
    rw [← map_sub]
    exact hp
  change ‖e‖ ≤ _
  linarith only [h, hP]

private theorem packet_ac_restrict {F : Type*} [PseudoMetricSpace F] {f : ℝ → F}
    {a b s t : ℝ} (hf : AbsolutelyContinuousOnInterval f a b) (hab : a ≤ b)
    (hs : a ≤ s) (ht : t ≤ b) (hst : s ≤ t) :
    AbsolutelyContinuousOnInterval f s t := by
  apply hf.mono
  rw [uIcc_of_le hst, uIcc_of_le hab]
  exact Icc_subset_Icc hs ht

/-- The angular speed of an absolutely continuous spherical ray bounds its
great-circle displacement on every subinterval. -/
theorem packet_round_dist_le_arclength {J a b : ℝ} (hJ : 0 < J) (hab : a ≤ b)
    (y : ℝ → Metric.sphere (0 : E) J) {arc : ℝ → ℝ}
    (hy : AbsolutelyContinuousOnInterval (fun t ↦ (y t : E)) a b)
    (harc : AbsolutelyContinuousOnInterval arc a b)
    (hspeed : ∀ᵐ t ∂volume.restrict (Icc a b), ∃ v : E,
      HasDerivAt (fun u ↦ (y u : E)) v t ∧ HasDerivAt arc ‖v‖ t) :
    ∀ ⦃s t⦄, s ∈ Icc a b → t ∈ Icc a b → s ≤ t →
      J * packetRoundAngle (y s) (y t) ≤ arc t - arc s := by
  intro s t hs ht hst
  apply packet_round_dist_le_of_chord_le hJ hst y
  · simpa only [uIcc_of_le hst] using (packet_ac_restrict harc hab hs.1 ht.2 hst).continuousOn
  · intro u v hu hv huv
    have ha : a ≤ u := hs.1.trans hu.1
    have hb : v ≤ b := hv.2.trans ht.2
    have hy' : AbsolutelyContinuousOnInterval (fun t ↦ (y t : E)) u v :=
      packet_ac_restrict hy hab ha hb huv
    exact norm_sub_le_of_ae_arclength huv hy' (packet_ac_restrict harc hab ha hb huv)
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc ha hb) hspeed)

/-- A finite-dimensional absolutely continuous path has an absolutely continuous
arclength clock. Its speed is the norm of the ambient derivative. -/
theorem exists_absolutelyContinuousOnInterval_arclength [FiniteDimensional ℝ E]
    {f : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hf : AbsolutelyContinuousOnInterval f a b) :
    ∃ arc : ℝ → ℝ, AbsolutelyContinuousOnInterval arc a b ∧ arc a = 0 ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), ∃ v : E,
        HasDerivAt f v t ∧ HasDerivAt arc ‖v‖ t := by
  let basis := stdOrthonormalBasis ℝ E
  let proj (i : Fin (Module.finrank ℝ E)) : ℝ → ℝ := (innerSL ℝ (basis i)) ∘ f
  let velocity (t : ℝ) : E := ∑ i, deriv (proj i) t • basis i
  have hac (i : Fin (Module.finrank ℝ E)) : AbsolutelyContinuousOnInterval (proj i) a b :=
    (innerSL ℝ (basis i)).lipschitzWith.comp_absolutelyContinuousOnInterval hf
  have hproj (i : Fin (Module.finrank ℝ E)) :
      IntervalIntegrable (fun t ↦ deriv (proj i) t • basis i) volume a b := by
    rw [intervalIntegrable_iff]
    exact ((intervalIntegrable_iff.mp (hac i).intervalIntegrable_deriv).smul_const (basis i))
  have hv : IntervalIntegrable velocity volume a b := by
    apply intervalIntegrable_iff.mpr
    exact integrable_finsetSum Finset.univ
      (f := fun (i : Fin (Module.finrank ℝ E)) t ↦ deriv (proj i) t • basis i)
      (fun i _ ↦ intervalIntegrable_iff.mp (hproj i))
  have hnorm : IntervalIntegrable (fun t ↦ ‖velocity t‖) volume a b :=
    intervalIntegrable_iff.mpr (intervalIntegrable_iff.mp hv).norm
  have ha : a ∈ uIcc a b := left_mem_uIcc
  refine ⟨fun x ↦ ∫ t in a..x, ‖velocity t‖,
    hnorm.absolutelyContinuousOnInterval_intervalIntegral ha, intervalIntegral.integral_same, ?_⟩
  rw [ae_restrict_iff' measurableSet_Icc]
  have hdiff : ∀ᵐ t ∂volume, ∀ i, t ∈ uIcc a b → DifferentiableAt ℝ (proj i) t :=
    ae_all_iff.mpr fun i ↦ (hac i).ae_differentiableAt
  filter_upwards [hdiff, hnorm.ae_hasDerivAt_integral] with t ht hara ht'
  have ht'' : t ∈ uIcc a b := by rwa [uIcc_of_le hab]
  refine ⟨velocity t, ?_, hara ht'' a ha⟩
  have hsum := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ ↦ ((ht i ht'').hasDerivAt).smul_const (basis i))
  simpa only [proj, Function.comp_apply, innerSL_apply_apply, basis.sum_repr', velocity] using hsum

variable [CompleteSpace E] [FiniteDimensional ℝ E] {ι : Type*}

/-- The positive-magnitude branch of packet tangency exclusion on the round
sphere with its great-circle distance. The arclength clock is constructed
from the angular speed of the ambient trajectory. The force and coefficient
bounds are needed only in the controlled slab. -/
theorem packet_ray_cosine_gt_of_round_bounded_momentum
    {α δ Λ J B Cnear Cgrowth c₁ c₅ n₀ A kMax ε cA d T : ℝ}
    (jet : ℝ → PacketRayJet E) (τ κ v : ℝ → ℝ) (η : ℝ → E)
    (y : ℝ → Metric.sphere (0 : E) J) (center : ι → Metric.sphere (0 : E) J)
    (hα : 0 < α) (hα₁ : α ≤ 1) (hΛ : 0 < Λ) (hJ : 0 < J) (hB : 1 ≤ B)
    (hδ : |δ| ≤ 1) (hc₁ : 0 < c₁) (hc₅ : 0 < c₅) (hkMax : 0 < kMax)
    (hcA : 0 < cA) (hd : 0 < d) (hT : 0 ≤ T) (hA : 2 < A)
    (hn₀ : n₀ ≤ 1 / 2) (hκ₀ : κ 0 ≤ 2)
    (hCnear : (jet 0).C ≤ Cnear) (hsize : Cnear * (2 * c₁) ^ 2 ≤ 3 * c₅ ^ 2 / 4)
    (hκ : ContinuousOn κ (Icc 0 T))
    (hτ : AbsolutelyContinuousOnInterval τ 0 T)
    (hη : AbsolutelyContinuousOnInterval η 0 T)
    (hcenters : ∀ ⦃i j⦄, i ≠ j → d ≤ J * packetRoundAngle (center i) (center j))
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
      (∀ i, d / 4 ≤ J * packetRoundAngle (y s) (center i)) → (jet s).Cr ≤ -(cA * ε ^ 2 / α))
    (hmagnitude : ∀ s ∈ Icc 0 T, κ s ≤ A →
      0 < (jet s).magnitude α (τ s, η s) ∧ (jet s).magnitude α (τ s, η s) ≤ kMax)
    (hstart : c₅ ≤ (jet 0).magnitude α (τ 0, η 0))
    (hHamilton : ∀ᵐ s ∂volume.restrict (Icc 0 T), κ s ≤ A →
      let j := jet s
      let p := (τ s, η s)
      ∃ (dy dη : E) (dτ : ℝ),
        HasDerivAt (fun t ↦ (y t : E)) dy s ∧
        HasDerivAt τ dτ s ∧ HasDerivAt η dη s ∧
        (∀ w : E, ⟪dy, w⟫ =
          fderiv ℝ (rayFiberHamiltonian α j.b j.C (v s) j.U) p (0, (√α)⁻¹ • w)) ∧
        (∀ (r : ℝ) (w : E),
          dτ * r + √α * ⟪dη + (⟪dy, η s⟫ / J ^ 2) • (y s : E), w⟫ =
            -deriv (j.baseHamiltonian α (v s) p r w) 0 +
            δ * v s * (τ s * r + √α * ⟪η s, w⟫)))
    (hposition : AbsolutelyContinuousOnInterval (fun t ↦ (y t : E)) 0 T) :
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
  let M := packetRoundMetric (E := E) hJ
  obtain ⟨arc, harc, harc₀, hspeed⟩ :=
    exists_absolutelyContinuousOnInterval_arclength hT hposition
  have heq : ∀ᵐ s ∂volume.restrict (Icc 0 T), κ s ≤ A →
      let j := jet s
      let p := (τ s, η s)
      ∃ (dy dη : E) (dτ : ℝ),
        HasDerivAt (fun t ↦ (y t : E)) dy s ∧ HasDerivAt arc ‖dy‖ s ∧
        HasDerivAt τ dτ s ∧ HasDerivAt η dη s ∧
        (∀ w : E, ⟪dy, w⟫ =
          fderiv ℝ (rayFiberHamiltonian α j.b j.C (v s) j.U) p (0, (√α)⁻¹ • w)) ∧
        (∀ (r : ℝ) (w : E),
          dτ * r + √α * ⟪dη + (⟪dy, η s⟫ / J ^ 2) • (y s : E), w⟫ =
            -deriv (j.baseHamiltonian α (v s) p r w) 0 +
            δ * v s * (τ s * r + √α * ⟪η s, w⟫)) := by
    filter_upwards [hHamilton, hspeed] with s hham hs hslab
    obtain ⟨dy, dη, dτ, hy, hτ', hη', hmotion, hforce⟩ := hham hslab
    obtain ⟨speed, hy', harc'⟩ := hs
    rw [hy'.unique hy] at harc'
    exact ⟨dy, dη, dτ, hy, harc', hτ', hη', hmotion, hforce⟩
  exact @packet_ray_cosine_gt_of_bounded_momentum E (Metric.sphere (0 : E) J) ι
    _ _ _ M.toPseudoMetricSpace α δ Λ J B Cnear Cgrowth c₁ c₅ n₀ A kMax ε cA d T
    jet τ κ v arc η y
    (fun x ↦ (x : E)) center hα hα₁ hΛ hJ hB hδ hc₁ hc₅ hkMax hcA hd hT hA hn₀ hκ₀
    hCnear hsize hκ hτ hη harc harc₀ (norm_sub_le_packet_round_dist hJ)
    (fun s _ ↦ packet_sphere_norm (y s)) hcenters
    (packet_round_dist_le_arclength hJ hT y hposition harc hspeed)
    hcoeff hCgrowth hAforce houtside hmagnitude hstart heq hposition

end NLW
