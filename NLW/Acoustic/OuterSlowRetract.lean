module

public import NLW.Acoustic.OuterSlowEntries
import all NLW.Acoustic.OuterSlowEntries
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.OuterSlowShift
import all NLW.Acoustic.FiniteFlowCharts
import all NLW.Acoustic.BaseFamilyOuterPrefixSource
import NLW.Acoustic.ShiftedOuterSystemRealization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Words of functions read at a smooth retraction of the sphere

Section 6.3, (6.9). The coefficients are read in finitely many caps at a smooth retraction of the
sphere to the cap. The weighted words of a function read at the retraction are bounded by its
weighted words at the retracted point, with a constant independent of the radius `J ≥ 1`.
-/

public section

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "MixedLetter" => AcousticMixedLetter
local notation "ω" => mixedWordWeight

/-- The retraction of the lifted slab. -/
@[expose] def outerSlowRetract (ρ : Space → UnitSphere) (z : ℝ × E) : ℝ × E :=
  (z.1, (z.2.1, (ρ z.2.2 : Space)))

theorem contDiff_outerSlowRetract {ρ : Space → UnitSphere}
    (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) : ContDiff ℝ ∞ (outerSlowRetract ρ) :=
  contDiff_fst.prodMk (contDiff_snd.fst.prodMk (hρ.comp contDiff_snd.snd))

/-- The coefficient of the rotation `k` in the image of the rotation `i`. -/
private noncomputable def coeff (ρ : Space → UnitSphere) (i k : Fin 3) (y : Space) : ℝ :=
  ⟪acousticOuterRotationVector (ρ y : Space) k,
    fderiv ℝ (fun y ↦ (ρ y : Space)) y (acousticOuterRotationVector y i)⟫_ℝ

private theorem contDiff_rotation (i : Fin 3) :
    ContDiff ℝ ∞ (fun y : Space ↦ acousticOuterRotationVector y i) :=
  (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).smul contDiff_const).sub
    (((EuclideanSpace.proj (𝕜 := ℝ) (i + 1)).contDiff).smul contDiff_const)

private theorem contDiff_coeff {ρ : Space → UnitSphere}
    (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) (i k : Fin 3) : ContDiff ℝ ∞ (coeff ρ i k) :=
  ((contDiff_rotation k).comp hρ).inner ℝ
    ((hρ.fderiv_right (by simp)).clm_apply (contDiff_rotation i))

/-- The image of a rotation is resolved by the rotations at the retracted point. -/
private theorem image_rotation {ρ : Space → UnitSphere}
    (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) (i : Fin 3) (y : Space) :
    fderiv ℝ (fun y ↦ (ρ y : Space)) y (acousticOuterRotationVector y i) =
      ∑ k, coeff ρ i k y • acousticOuterRotationVector (ρ y : Space) k := by
  have hn (y : Space) : ‖(ρ y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp (ρ y).2
  set v := fderiv ℝ (fun y ↦ (ρ y : Space)) y (acousticOuterRotationVector y i) with hv
  have horth : ⟪(ρ y : Space), v⟫_ℝ = 0 := by
    have hd := (hρ.differentiable (by simp) y).hasFDerivAt
    have h₁ := (hd.norm_sq).fderiv
    have h₂ : (fun y ↦ ‖(ρ y : Space)‖ ^ 2) = fun _ ↦ (1 : ℝ) := funext fun y ↦ by rw [hn, one_pow]
    rw [h₂, fderiv_fun_const] at h₁
    have h₃ := congrFun (congrArg DFunLike.coe h₁) (acousticOuterRotationVector y i)
    simp at h₃
    exact h₃
  have h := acoustic_outer_rotation_resolution (ρ y : Space) v
  rw [hn, one_pow, one_smul, horth, zero_smul, sub_zero] at h
  exact h.symm

/-- One letter of a function read at the retraction. -/
private theorem letter_retract {ρ : Space → UnitSphere} {J : ℝ}
    (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) {F : ℝ × E → ℝ} (hF : ContDiff ℝ ∞ F) (j : MixedLetter) :
    dampingAmbientWord J (fun z ↦ F (outerSlowRetract ρ z)) [j] = fun z ↦
      match j with
      | some (.inr i) => ∑ k, coeff ρ i k z.2.2 *
          dampingAmbientWord J F [some (.inr k)] (outerSlowRetract ρ z)
      | j => dampingAmbientWord J F [j] (outerSlowRetract ρ z) := by
  funext z
  let S : ℝ × E →L[ℝ] Space := (ContinuousLinearMap.snd ℝ (ℝ × ℝ) Space).comp
    (ContinuousLinearMap.snd ℝ ℝ E)
  let T : ℝ × E →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) Space).comp
    (ContinuousLinearMap.snd ℝ ℝ E)
  let D := fderiv ℝ (fun y ↦ (ρ y : Space)) z.2.2
  have h₀ : HasFDerivAt ((fun y ↦ (ρ y : Space)) ∘ S) (D.comp S) z :=
    ((hρ.differentiable (by simp) (S z)).hasFDerivAt).comp z S.hasFDerivAt
  have h₁ : HasFDerivAt (outerSlowRetract ρ)
      ((ContinuousLinearMap.fst ℝ ℝ E).prod (T.prod (D.comp S))) z :=
    (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.prodMk (T.hasFDerivAt.prodMk h₀)
  have h₂ := ((hF.differentiable (by simp) (outerSlowRetract ρ z)).hasFDerivAt.comp z h₁).fderiv
  refine (congrFun (congrArg DFunLike.coe h₂) (dampingVelocity J j z)).trans ?_
  change fderiv ℝ F (outerSlowRetract ρ z) ((dampingVelocity J j z).1,
    ((dampingVelocity J j z).2.1, D (dampingVelocity J j z).2.2)) = _
  rcases j with _ | (i | i)
  · change fderiv ℝ F _ (1, ((0, 0), D 0)) = fderiv ℝ F _ (1, ((0, 0), 0))
    rw [map_zero]
  · change fderiv ℝ F _ (0, (tracePhaseVelocity i, D 0)) = fderiv ℝ F _ (0, (tracePhaseVelocity i, 0))
    rw [map_zero]
  · change fderiv ℝ F _ (0, ((0 : ℝ × ℝ), D (J⁻¹ • acousticOuterRotationVector z.2.2 i))) =
      ∑ k, coeff ρ i k z.2.2 * fderiv ℝ F _
        (0, ((0 : ℝ × ℝ), J⁻¹ • acousticOuterRotationVector (ρ z.2.2 : Space) k))
    let ι : Space →L[ℝ] ℝ × E := (ContinuousLinearMap.inr ℝ ℝ E).comp
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) Space)
    have h₃ : D (J⁻¹ • acousticOuterRotationVector z.2.2 i) =
        ∑ k, coeff ρ i k z.2.2 • J⁻¹ • acousticOuterRotationVector (ρ z.2.2 : Space) k := by
      rw [map_smul, image_rotation hρ, Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ smul_comm _ _ _
    let Φ : Space →L[ℝ] ℝ := (fderiv ℝ F (outerSlowRetract ρ z)).comp ι
    refine (congrArg Φ h₃).trans ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    rfl

/-- The words of the coefficients are bounded for `J ≥ 1`. -/
private theorem exists_coeff_bound {c : Space → ℝ} (hc : ContDiff ℝ ∞ c) (n : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ {J : ℝ}, 1 ≤ J → ∀ (t : ℝ) (θ : ℝ × ℝ) (y : UnitSphere) (w : List MixedLetter),
      w.length ≤ n → |dampingAmbientWord J (fun z : ℝ × E ↦ c z.2.2) w (t, (θ, (y : Space)))| ≤ K := by
  have hb (r : List (Fin 3)) : ∃ K, ∀ x ∈ Metric.sphere (0 : Space) 1,
      ‖scaledAngularWord 1 (outerSlowRotationPlanes r) c x‖ ≤ K :=
    (isCompact_sphere (0 : Space) 1).exists_bound_of_continuousOn
      (contDiff_scaledAngularWord 1 _ hc).continuous.continuousOn
  choose K hK using hb
  let Kt := ∑ r ∈ graphWordsThrough (Fin 3) n, |K r|
  have hKt : 0 ≤ Kt := Finset.sum_nonneg fun r _ ↦ abs_nonneg _
  refine ⟨Kt, hKt, ?_⟩
  intro J hJ t θ y w hw
  have hJ₀ : 0 < J := zero_lt_one.trans_le hJ
  rcases outerSlowWord_eq (J := J) (g := fun p : ℝ × Space ↦ c p.2) (hc.comp contDiff_snd) w with
    h₀ | ⟨m, r, h₁, -, h₃⟩
  · rw [h₀, abs_zero]
    exact hKt
  rw [h₃]
  have hr : |scaledSphereWord J (outerSlowRotationPlanes r) (fun x ↦ c x) y| ≤ Kt := by
    rw [word_scale (inv_ne_zero hJ₀.ne') J, inv_mul_cancel₀ hJ₀.ne', abs_mul,
      congrFun (scaledSphereWord_restrict 1 (outerSlowRotationPlanes r) hc) y]
    have h₄ := (hK r (y : Space) y.2).trans (le_abs_self _)
    have h₅ : |J⁻¹ ^ (outerSlowRotationPlanes r).length| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hJ)
    refine (mul_le_mul h₅ h₄ (abs_nonneg _) zero_le_one).trans ?_
    rw [one_mul]
    exact Finset.single_le_sum (f := fun r ↦ |K r|) (fun r _ ↦ abs_nonneg _)
      (mem_graphWordsThrough.mpr (by omega))
  rcases m with _ | m
  · simpa using hr
  · have h₆ : (fun s : ℝ ↦ scaledSphereWord J (outerSlowRotationPlanes r)
        (fun x ↦ (fun p : ℝ × Space ↦ c p.2) (s, (x : Space))) y) =
          fun _ ↦ scaledSphereWord J (outerSlowRotationPlanes r) (fun x ↦ c x) y := rfl
    rw [h₆, iteratedDeriv_const]
    simpa using hKt

/-- Weighted words of a function read at a smooth retraction of the sphere, for weights in
`(0, 1]` and `J ≥ 1`. If the weighted words of `F` through order `n` at the retracted point are at
most `a`, those of `F` read at the retraction are at most `C a`, with `C` depending only on the
retraction and on `n`. -/
theorem exists_outerSlowWord_retract {ρ : Space → UnitSphere}
    (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) (n : ℕ) : ∃ C ≥ (1 : ℝ), ∀ {J lam tau a : ℝ},
      1 ≤ J → 0 < lam → lam ≤ 1 → 0 < tau → tau ≤ 1 → ∀ {F : ℝ × E → ℝ}, ContDiff ℝ ∞ F →
      ∀ (t : ℝ) (θ : ℝ × ℝ) (y : UnitSphere), let q : ℝ × E := (t, (θ, (y : Space)))
      (∀ w, w.length ≤ n → ω lam tau w * |dampingAmbientWord J F w (outerSlowRetract ρ q)| ≤ a) →
      ∀ w, w.length ≤ n →
        ω lam tau w * |dampingAmbientWord J (fun z ↦ F (outerSlowRetract ρ z)) w q| ≤ C * a := by
  induction n with
  | zero =>
    refine ⟨1, le_rfl, ?_⟩
    intro J lam tau a _ _ _ _ _ F _ t θ y q h w hw
    obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp hw)
    rw [one_mul]
    exact h [] le_rfl
  | succ n ih =>
    obtain ⟨C, hC, ih⟩ := ih
    choose K hK hcoeff using fun p : Fin 3 × Fin 3 ↦ exists_coeff_bound (contDiff_coeff hρ p.1 p.2) n
    let Kt := ∑ p : Fin 3 × Fin 3, K p
    have hKt : 0 ≤ Kt := Finset.sum_nonneg fun p _ ↦ hK p
    have hC₀ := zero_le_one.trans hC
    refine ⟨C + 3 * (2 ^ n * (Kt * C)), by
      linarith only [hC, show 0 ≤ 3 * (2 ^ n * (Kt * C)) by positivity], ?_⟩
    intro J lam tau a hJ hl hl₁ hτ hτ₁ F hF t θ y q h w hw
    have ha : 0 ≤ a := (mul_nonneg (mixedWordWeight_pos hl hτ []).le (abs_nonneg _)).trans
      (h [] (Nat.zero_le _))
    have hbig : C * a ≤ (C + 3 * (2 ^ n * (Kt * C))) * a := mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) ha
    rcases List.eq_nil_or_concat w with rfl | ⟨v, j, rfl⟩
    · refine (h [] (Nat.zero_le _)).trans (le_trans ?_ hbig)
      exact le_mul_of_one_le_left ha hC
    rw [List.concat_eq_append] at hw ⊢
    have hv : v.length ≤ n := by
      simp only [List.length_append, List.length_singleton] at hw
      omega
    have hωj : 0 < ω lam tau [j] := mixedWordWeight_pos hl hτ [j]
    -- One letter of `F` read at the retraction.
    have hstep (i : MixedLetter) (hi : ω lam tau [i] = ω lam tau [j]) (u : List MixedLetter)
        (hu : u.length ≤ n) : ω lam tau u * |dampingAmbientWord J
          (fun z ↦ dampingAmbientWord J F [i] (outerSlowRetract ρ z)) u q| ≤
            C * (a / ω lam tau [j]) := by
      refine ih hJ hl hl₁ hτ hτ₁ (contDiff_outerExactWord hF [i]) t θ y (fun p hp ↦ ?_) u hu
      rw [← word_append, le_div_iff₀ hωj, mul_right_comm, ← hi, ← mixedWordWeight_append]
      exact h _ (by simp only [List.length_append, List.length_singleton]; omega)
    have hmul (x : ℝ) {A : ℝ} (hx : ω lam tau v * |x| ≤ A * (a / ω lam tau [j])) :
        ω lam tau (v ++ [j]) * |x| ≤ A * a := by
      rw [mixedWordWeight_append, mul_right_comm]
      calc _ ≤ A * (a / ω lam tau [j]) * ω lam tau [j] := mul_le_mul_of_nonneg_right hx hωj.le
        _ = _ := by field_simp
    rw [word_append (fun z ↦ F (outerSlowRetract ρ z)), letter_retract hρ hF]
    rcases j with _ | (i | i)
    · exact (hmul _ (hstep none rfl v hv)).trans hbig
    · exact (hmul _ (hstep (some (.inl i)) rfl v hv)).trans hbig
    refine (hmul (A := 3 * (2 ^ n * (Kt * C))) _ ?_).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₀) ha)
    let f := fun (k : Fin 3) (z : ℝ × E) ↦ dampingAmbientWord J F [some (.inr k)] (outerSlowRetract ρ z)
    have hf (k : Fin 3) : ContDiff ℝ ∞ (f k) :=
      (contDiff_outerExactWord hF [some (.inr k)]).comp (contDiff_outerSlowRetract hρ)
    have hcf (k : Fin 3) : ContDiff ℝ ∞ (fun z : ℝ × E ↦ coeff ρ i k z.2.2) :=
      (contDiff_coeff hρ i k).comp contDiff_snd.snd
    change ω lam tau v * |dampingAmbientWord J (fun z ↦ ∑ k, coeff ρ i k z.2.2 * f k z) v q| ≤ _
    rw [congrFun (outerExactWord_sum (J := J) Finset.univ (F := fun k z ↦ coeff ρ i k z.2.2 * f k z)
      (fun k _ ↦ (hcf k).mul (hf k)) v) q]
    have hterm (k : Fin 3) : ω lam tau v *
        |dampingAmbientWord J (fun z ↦ coeff ρ i k z.2.2 * f k z) v q| ≤
          2 ^ n * (Kt * (C * (a / ω lam tau [some (.inr i)]))) := by
      refine outerSlowWord_mul_le (Eventually.of_forall fun z ↦ ⟨(hcf k).contDiffAt,
        (hf k).contDiffAt⟩) hl hτ (fun u hu ↦ ?_) (fun u hu ↦ hstep (some (.inr k)) rfl u hu) v hv
      refine (mul_le_of_le_one_left (abs_nonneg _) (mixedWordWeight_le_one hl hτ hl₁ hτ₁ u)).trans ?_
      exact (hcoeff (i, k) hJ t θ y u hu).trans
        (Finset.single_le_sum (fun p _ ↦ hK p) (Finset.mem_univ (i, k)))
    calc _ ≤ ω lam tau v * ∑ k, |dampingAmbientWord J (fun z ↦ coeff ρ i k z.2.2 * f k z) v q| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (mixedWordWeight_pos hl hτ v).le
      _ ≤ ∑ _k : Fin 3, 2 ^ n * (Kt * (C * (a / ω lam tau [some (.inr i)]))) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun k _ ↦ hterm k
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring

/-- The weighted word bounds of a function of the time and the sphere at the retracted point give
those of the function read at the retraction, for `0 < ε ≤ 1` and `J ≥ 1`. -/
theorem exists_outerSlowWordsAt_retract {ρ : Space → UnitSphere}
    (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) (n : ℕ) : ∃ C ≥ (1 : ℝ), ∀ {ε C₀ J s : ℝ}
      {v : ℝ × Space → ℝ} {y : UnitSphere}, 0 < ε → ε ≤ 1 → 0 ≤ C₀ → 1 ≤ J → ContDiff ℝ ∞ v →
      OuterSlowWordsAt ε C₀ J n v s (ρ (y : Space)) →
      OuterSlowWordsAt ε (C * C₀) J n (fun p ↦ v (p.1, (ρ p.2 : Space))) s y := by
  obtain ⟨C, hC, h⟩ := exists_outerSlowWord_retract hρ n
  refine ⟨C, hC, ?_⟩
  intro ε C₀ J s v y hε hε₁ hC₀ hJ hv hw θ w hw₀ hwn
  have hl : 0 < ε ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hε _
  have hτ : 0 < ε ^ (9 / 4 : ℝ) := Real.rpow_pos_of_pos hε _
  let G : ℝ × E → ℝ := fun z ↦ v (z.1, z.2.2)
  have hG : ContDiff ℝ ∞ G := hv.comp (contDiff_fst.prodMk contDiff_snd.snd)
  let c := v (s, (ρ (y : Space) : Space))
  have hsub {F : ℝ × E → ℝ} (hF : ContDiff ℝ ∞ F) (u : List MixedLetter) (hu : u ≠ [])
      (q : ℝ × E) : dampingAmbientWord J (fun z ↦ -c + F z • (1 : ℝ)) u q =
        dampingAmbientWord J F u q := by
    rw [outerSlowWord_affine (Eventually.of_forall fun z ↦ hF.contDiffAt), ite_eq_right hu, zero_add,
      smul_eq_mul, mul_one]
  have hF₀ : ContDiff ℝ ∞ (fun z ↦ -c + G z • (1 : ℝ)) :=
    contDiff_const.add (hG.smul contDiff_const)
  have h₁ := h (a := C₀ * ε ^ (9 / 4 : ℝ)) hJ hl (Real.rpow_le_one hε.le hε₁ (by norm_num)) hτ
    (Real.rpow_le_one hε.le hε₁ (by norm_num)) hF₀ s θ y (fun u hu ↦ ?_) w hwn
  · rw [hsub (F := fun z ↦ G (outerSlowRetract ρ z)) (hG.comp (contDiff_outerSlowRetract hρ)) w
      (List.ne_nil_of_length_pos hw₀)] at h₁
    rw [mul_assoc]
    exact h₁
  · by_cases hu₀ : u = []
    · subst hu₀
      have h₂ : -c + G (outerSlowRetract ρ (s, (θ, (y : Space)))) • (1 : ℝ) = 0 := by
        rw [smul_eq_mul, mul_one]
        exact neg_add_cancel c
      change _ * |-c + G (outerSlowRetract ρ (s, (θ, (y : Space)))) • (1 : ℝ)| ≤ _
      rw [h₂, abs_zero, mul_zero]
      positivity
    · rw [hsub hG u hu₀]
      exact hw θ u (List.length_pos_iff.mpr hu₀) hu

end NLW
