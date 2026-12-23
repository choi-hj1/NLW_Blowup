module

public import NLW.Acoustic.OuterExactSmall
import all NLW.Acoustic.FiniteFlowCharts
import all NLW.Acoustic.FiniteNonlinearCauchy
import all NLW.Acoustic.FiniteNonlinearTrace
import all NLW.Acoustic.ShiftedTorusContinuation
import NLW.Angular.InverseEquation

/-! # Words of sections read at a retraction

Section 6.2. In every cap the Cauchy data are read at a smooth retraction of the unit sphere. In the
units of the scaled rotations the retraction has bounded derivatives, because the rotations are
divided by the radius `J`. Hence the words of the data in a cap are bounded by the words of the
global data, with a constant which depends on the retraction and on the order, and not on `J ≥ 1`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "L'" => ShiftedAcousticTangentialLetter
local notation "flow" => finiteAcousticTangentialFlow

local instance instCompactSpaceUnitSphereOuterExactRetract : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

/-- A continuous pointwise derivative along a tangential flow is a derivative
in the supremum norm. -/
theorem outerExact_hasDerivAt_comp_tangentialFlow {J : ℝ} {j : L'} {u w : C(X, Vec)}
    (h : ∀ r x, HasDerivAt (fun s ↦ u (flow J j s x)) (w (flow J j r x)) r) (s : ℝ) :
    HasDerivAt (fun r ↦ u.comp (flow J j r)) (w.comp (flow J j s)) s := by
  let W : C(ℝ, C(X, Vec)) := ContinuousMap.curry
    ⟨fun p : ℝ × X ↦ w (flow J j p.1 p.2),
      w.continuous.comp (continuous_finiteAcousticTangentialFlow J j)⟩
  have hW : HasDerivAt (fun r : ℝ ↦ u + ∫ s in (0 : ℝ)..r, W s) (W s) s :=
    (intervalIntegral.integral_hasDerivAt_right (W.continuous.intervalIntegrable _ _)
      W.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
      W.continuous.continuousAt).const_add u
  have he : (fun r : ℝ ↦ u + ∫ s in (0 : ℝ)..r, W s) = fun r ↦ u.comp (flow J j r) := by
    funext r
    ext x : 1
    let ev : C(X, Vec) →L[ℝ] Vec := ContinuousMap.evalCLM ℝ x
    have hi : (∫ s in (0 : ℝ)..r, W s) x = ∫ s in (0 : ℝ)..r, w (flow J j s x) :=
      (ev.intervalIntegral_comp_comm (W.continuous.intervalIntegrable 0 r)).symm
    have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := r)
      (fun s _ ↦ h s x)
      ((w.continuous.comp ((continuous_finiteAcousticTangentialFlow J j).comp
        (continuous_id.prodMk continuous_const))).intervalIntegrable _ _)
    change u x + (∫ s in (0 : ℝ)..r, W s) x = u (flow J j r x)
    rw [hi, hf, finiteAcousticTangentialFlow_zero, ContinuousMap.id_apply]
    abel
  rw [he] at hW
  exact hW

section Data

variable {J σ σ' : ℝ} {n : ℕ} {g h : C(X, Vec)} {g₀ h₀ : List L' → C(X, Vec)}

theorem OuterExactData.nonneg (hg : OuterExactData J σ n g g₀) : 0 ≤ σ :=
  (norm_nonneg _).trans (hg.small [] (Nat.zero_le n))

theorem OuterExactData.mono (hg : OuterExactData J σ n g g₀) (hσ : σ ≤ σ') :
    OuterExactData J σ' n g g₀ :=
  ⟨hg.nil, hg.words, fun q hq ↦ (hg.small q hq).trans hσ⟩

theorem OuterExactData.add (hg : OuterExactData J σ n g g₀) (hh : OuterExactData J σ' n h h₀) :
    OuterExactData J (σ + σ') n (g + h) (fun q ↦ g₀ q + h₀ q) where
  nil := by rw [hg.nil, hh.nil]
  words q hq j s := (hg.words q hq j s).add (hh.words q hq j s)
  small q hq := (norm_add_le _ _).trans (add_le_add (hg.small q hq) (hh.small q hq))

/-- A fixed linear map of norm at most one on the values acts on the data. -/
theorem OuterExactData.clm (hg : OuterExactData J σ n g g₀) (T : Vec →L[ℝ] Vec) (hT : ‖T‖ ≤ 1) :
    OuterExactData J σ n (ContinuousLinearMap.compLeftContinuous ℝ X T g)
      (fun q ↦ ContinuousLinearMap.compLeftContinuous ℝ X T (g₀ q)) where
  nil := by rw [hg.nil]
  words q hq j s := (ContinuousLinearMap.compLeftContinuous ℝ X T).hasFDerivAt.comp_hasDerivAt s
    (hg.words q hq j s)
  small q hq := by
    refine (ContinuousMap.norm_le _ hg.nonneg).mpr fun x ↦ ?_
    exact ((T.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hT)).trans
      (((g₀ q).norm_coe_le_norm x).trans (hg.small q hq))

/-- The data of one tangential derivative. -/
theorem OuterExactData.deriv (hg : OuterExactData J σ (n + 1) g g₀) (j : L') :
    OuterExactData J σ n (g₀ [j]) (fun q ↦ g₀ (q ++ [j])) where
  nil := rfl
  words q hq i s := hg.words (q ++ [j]) (by simpa using hq) i s
  small q hq := hg.small (q ++ [j]) (by simpa using hq)

/-- Data from the section and the data of its five tangential derivatives. -/
theorem exists_outerExactData_succ {d : L' → C(X, Vec)} {d₀ : L' → List L' → C(X, Vec)}
    (hσ : ‖g‖ ≤ σ)
    (hd : ∀ (j : L') (s : ℝ), HasDerivAt (fun r ↦ g.comp (flow J j r)) ((d j).comp (flow J j s)) s)
    (hd₀ : ∀ j, OuterExactData J σ n (d j) (d₀ j)) :
    ∃ g₀ : List L' → C(X, Vec), OuterExactData J σ (n + 1) g g₀ := by
  classical
  let g₀ : List L' → C(X, Vec) := fun q ↦ if h : q = [] then g else d₀ (q.getLast h) q.dropLast
  have hcons (j : L') (q : List L') (hq : q ≠ []) :
      g₀ (j :: q) = d₀ (q.getLast hq) (j :: q.dropLast) := by
    simp only [g₀, List.cons_ne_nil, dite_false, List.getLast_cons hq, List.dropLast_cons_of_ne_nil hq]
  have hval (q : List L') (hq : q ≠ []) : g₀ q = d₀ (q.getLast hq) q.dropLast := by
    simp only [g₀, hq, dite_false]
  have hlen (q : List L') (hq : q ≠ []) : q.dropLast.length + 1 = q.length := by
    have := List.length_pos_iff.mpr hq
    rw [List.length_dropLast]
    omega
  refine ⟨g₀, ⟨by simp only [g₀, dite_true], fun q hq j s ↦ ?_, fun q hq ↦ ?_⟩⟩
  · by_cases h : q = []
    · subst q
      have h₁ : g₀ [j] = d j := by
        rw [hval [j] (List.cons_ne_nil _ _)]
        exact (hd₀ j).nil
      rw [h₁, show g₀ [] = g by simp only [g₀, dite_true]]
      exact hd j s
    · rw [hcons j q h, hval q h]
      exact (hd₀ _).words _ (by have := hlen q h; omega) j s
  · by_cases h : q = []
    · subst q
      rw [show g₀ [] = g by simp only [g₀, dite_true]]
      exact hσ
    · rw [hval q h]
      exact (hd₀ _).small _ (by have := hlen q h; omega)

end Data

/-- A smooth coefficient times a section read at the retraction. -/
private noncomputable def readAt (ρ : Space → UnitSphere)
    (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) (b : Space → ℝ) (hb : ContDiff ℝ ∞ b)
    (u : C(X, Vec)) : C(X, Vec) where
  toFun x := b x.2 • u (x.1, ρ x.2)
  continuous_toFun := by
    have h₁ : Continuous (fun x : X ↦ ρ x.2) :=
      Continuous.subtype_mk (hρ.continuous.comp (continuous_subtypeVal.comp continuous_snd)) _
    exact (hb.continuous.comp (continuous_subtypeVal.comp continuous_snd)).smul
      (u.continuous.comp (continuous_fst.prodMk h₁))

/-- The coefficient of the rotation `j` at the retracted point in the image of
the rotation `i`, at unit radius. -/
private noncomputable def retractCoeff (ρ : Space → UnitSphere) (i j : Fin 3) (y : Space) : ℝ :=
  let v := fderiv ℝ (fun y ↦ (ρ y : Space)) y (acousticOuterRotationVector y i)
  (ρ y : Space) j * v (j + 1) - (ρ y : Space) (j + 1) * v j

private theorem contDiff_rotationVector (i : Fin 3) :
    ContDiff ℝ ∞ (fun y : Space ↦ acousticOuterRotationVector y i) :=
  (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).smul contDiff_const).sub
    (((EuclideanSpace.proj (𝕜 := ℝ) (i + 1)).contDiff).smul contDiff_const)

private theorem contDiff_retractCoeff {ρ : Space → UnitSphere}
    (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) (i j : Fin 3) :
    ContDiff ℝ ∞ (retractCoeff ρ i j) := by
  have hv : ContDiff ℝ ∞ (fun y ↦ fderiv ℝ (fun y ↦ (ρ y : Space)) y
      (acousticOuterRotationVector y i)) :=
    (hρ.fderiv_right (by simp)).clm_apply (contDiff_rotationVector i)
  have hp (l : Fin 3) {f : Space → Space} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fun y ↦ f y l) :=
    (EuclideanSpace.proj (𝕜 := ℝ) l).contDiff.comp hf
  exact ((hp j hρ).mul (hp (j + 1) hv)).sub ((hp (j + 1) hρ).mul (hp j hv))

section Read

variable {ρ : Space → UnitSphere} (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) {b : Space → ℝ}
  (hb : ContDiff ℝ ∞ b) {J : ℝ} {u : C(X, Vec)}

private theorem hasDerivAt_readAt_torus {i : Fin 2} {u₁ : C(X, Vec)}
    (hu : ∀ s, HasDerivAt (fun r ↦ u.comp (flow J (.inl i) r)) (u₁.comp (flow J (.inl i) s)) s)
    (r : ℝ) (x : X) : HasDerivAt (fun s ↦ readAt ρ hρ b hb u (flow J (.inl i) s x))
      (readAt ρ hρ b hb u₁ (flow J (.inl i) r x)) r := by
  have he (v : C(X, Vec)) (s : ℝ) : readAt ρ hρ b hb v (flow J (.inl i) s x) =
      b x.2 • v (flow J (.inl i) s (x.1, ρ x.2)) := by
    have h₁ (y : UnitSphere) (q : OuterTorus) : (flow J (.inl i) s (q, y)).2 = y := Subtype.ext rfl
    have h₂ : flow J (.inl i) s (x.1, ρ x.2) = ((flow J (.inl i) s x).1, ρ x.2) :=
      Prod.ext rfl (h₁ _ _)
    change b (flow J (.inl i) s x).2 • v ((flow J (.inl i) s x).1, ρ (flow J (.inl i) s x).2) = _
    rw [show (flow J (.inl i) s x).2 = x.2 from h₁ x.2 x.1, h₂]
  simp only [he]
  exact ((ContinuousMap.evalCLM ℝ (x.1, ρ x.2) : C(X, Vec) →L[ℝ] Vec).hasFDerivAt.comp_hasDerivAt r
    (hu r)).const_smul (b x.2)

/-- The coefficient of the undifferentiated section under the rotation `i`. -/
private noncomputable def rotDeriv (b : Space → ℝ) (i : Fin 3) (y : Space) : ℝ :=
  fderiv ℝ b y (acousticOuterRotationVector y i)

include hb in
private theorem contDiff_rotDeriv (i : Fin 3) : ContDiff ℝ ∞ (rotDeriv b i) :=
  (hb.fderiv_right (by simp)).clm_apply (contDiff_rotationVector i)

private theorem hasDerivAt_readAt_rotation (hJ : J ≠ 0) (i : Fin 3) {d : L' → C(X, Vec)}
    (hu : ∀ j, HasDerivAt (fun r ↦ u.comp (flow J j r)) (d j) 0) (r : ℝ) (x : X) :
    HasDerivAt (fun s ↦ readAt ρ hρ b hb u (flow J (.inr i) s x))
      ((J⁻¹ • readAt ρ hρ (rotDeriv b i) (contDiff_rotDeriv hb i) u +
        ∑ j : Fin 3, readAt ρ hρ (fun y ↦ b y * retractCoeff ρ i j y)
          (hb.mul (contDiff_retractCoeff hρ i j)) (d (.inr j))) (flow J (.inr i) r x)) r := by
  obtain ⟨⟨θ, y⟩, rfl⟩ := isOpenQuotientMap_traceCoverMap.surjective x
  let yy (s : ℝ) : Space := (flow J (.inr i) s (traceCoverMap (θ, y))).2
  have hyy (s : ℝ) : yy s = rotPlane i (i + 1) (ne_fin_three_succ i) (J⁻¹ * s) (y : Space) := rfl
  have hfst (s : ℝ) : (flow J (.inr i) s (traceCoverMap (θ, y))).1 =
      ((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)) := add_zero _
  have hy' : HasDerivAt yy (J⁻¹ • acousticOuterRotationVector (yy r) i) r := by
    have hs : HasDerivAt (fun s : ℝ ↦ J⁻¹ * s) J⁻¹ r := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id r).const_mul J⁻¹
    exact (hasDerivAt_rot_plane i (i + 1) (ne_fin_three_succ i) (J⁻¹ * r) (y : Space)).scomp r hs
  let v := fderiv ℝ (fun y ↦ (ρ y : Space)) (yy r) (acousticOuterRotationVector (yy r) i)
  have hc : HasDerivAt (fun s ↦ ((θ, (ρ (yy s) : Space)) : (ℝ × ℝ) × Space)) (0, J⁻¹ • v) r := by
    have h := ((hρ.differentiable (by simp) (yy r)).hasFDerivAt.comp_hasDerivAt r hy')
    rw [map_smul] at h
    exact (hasDerivAt_const r θ).prodMk h
  have hread (w : C(X, Vec)) (s : ℝ) : w ((flow J (.inr i) s (traceCoverMap (θ, y))).1, ρ (yy s)) =
      finiteAcousticAmbientLift w (θ, (ρ (yy s) : Space)) := by
    rw [hfst, finiteAcousticAmbientLift_unit]
  have hn : ‖(ρ (yy r) : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp (ρ (yy r)).property
  have hne : (ρ (yy r) : Space) ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  have hl := (hasFDerivAt_finiteAcousticAmbientLift hJ (p := (θ, (ρ (yy r) : Space))) hne
    hu).comp_hasDerivAt r hc
  have hbd : HasDerivAt (fun s ↦ b (yy s)) (J⁻¹ * rotDeriv b i (yy r)) r := by
    have h := (hb.differentiable (by simp) (yy r)).hasFDerivAt.comp_hasDerivAt r hy'
    rw [map_smul, smul_eq_mul] at h
    exact h
  have h := hbd.smul hl
  have hcoef (j : Fin 3) : finiteAcousticFlowCoeff J (θ, (ρ (yy r) : Space)) (.inr j)
      ((0, J⁻¹ • v) : (ℝ × ℝ) × Space) = retractCoeff ρ i j (yy r) := by
    rw [finiteAcousticFlowCoeff_rotation]
    change J / ‖(ρ (yy r) : Space)‖ ^ 2 * ((ρ (yy r) : Space) j * (J⁻¹ * v (j + 1)) -
      (ρ (yy r) : Space) (j + 1) * (J⁻¹ * v j)) =
        (ρ (yy r) : Space) j * v (j + 1) - (ρ (yy r) : Space) (j + 1) * v j
    rw [hn]
    field_simp
  have hphase (j : Fin 2) : finiteAcousticFlowCoeff J (θ, (ρ (yy r) : Space)) (.inl j)
      ((0, J⁻¹ • v) : (ℝ × ℝ) × Space) = 0 := by
    rw [finiteAcousticFlowCoeff_phase]
    split_ifs <;> rfl
  have hfun : (fun s ↦ readAt ρ hρ b hb u (flow J (.inr i) s (traceCoverMap (θ, y)))) =
      fun s ↦ b (yy s) • (finiteAcousticAmbientLift u ∘
        fun s ↦ ((θ, (ρ (yy s) : Space)) : (ℝ × ℝ) × Space)) s := by
    funext s
    change b (yy s) • u ((flow J (.inr i) s (traceCoverMap (θ, y))).1, ρ (yy s)) = _
    rw [hread]
    rfl
  rw [hfun]
  refine h.congr_deriv ?_
  rw [FunLike.coe_sum, Finset.sum_apply, Fintype.sum_sum_type]
  simp only [ContinuousLinearMap.smulRight_apply, hphase, hcoef, zero_smul,
    Finset.sum_const_zero, zero_add]
  change b (yy r) • (∑ j : Fin 3, retractCoeff ρ i j (yy r) •
      finiteAcousticAmbientLift (d (.inr j)) (θ, (ρ (yy r) : Space))) +
    (J⁻¹ * rotDeriv b i (yy r)) • finiteAcousticAmbientLift u (θ, (ρ (yy r) : Space)) = _
  rw [add_apply, smul_apply, sum_apply]
  change _ = J⁻¹ • (rotDeriv b i (yy r) • u ((flow J (.inr i) r (traceCoverMap (θ, y))).1,
      ρ (yy r))) + ∑ j : Fin 3, (b (yy r) * retractCoeff ρ i j (yy r)) •
        d (.inr j) ((flow J (.inr i) r (traceCoverMap (θ, y))).1, ρ (yy r))
  simp only [hread, smul_smul, Finset.smul_sum]
  exact add_comm _ _

end Read

/-- Words of a smooth multiple of a section read at a retraction. -/
private theorem exists_outerExactData_readAt {ρ : Space → UnitSphere}
    (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) (n : ℕ) :
    ∀ (b : Space → ℝ) (hb : ContDiff ℝ ∞ b), ∃ C ≥ (0 : ℝ), ∀ {J : ℝ}, 1 ≤ J →
      ∀ {σ : ℝ} {u : C(X, Vec)} {u₀ : List L' → C(X, Vec)}, OuterExactData J σ n u u₀ →
        ∃ w₀, OuterExactData J (C * σ) n (readAt ρ hρ b hb u) w₀ := by
  have hsup (b : Space → ℝ) (hb : ContDiff ℝ ∞ b) : ∃ C ≥ (0 : ℝ), ∀ (u : C(X, Vec)) {σ : ℝ},
      ‖u‖ ≤ σ → ‖readAt ρ hρ b hb u‖ ≤ C * σ := by
    obtain ⟨C, hC⟩ := (isCompact_sphere (0 : Space) 1).exists_bound_of_continuousOn
      hb.continuous.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun u σ hu ↦ ?_⟩
    have hσ : 0 ≤ σ := (norm_nonneg _).trans hu
    refine (ContinuousMap.norm_le _ (mul_nonneg (le_max_right _ _) hσ)).mpr fun x ↦ ?_
    change ‖b x.2 • u (x.1, ρ x.2)‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul ((hC _ x.2.property).trans (le_max_left _ _))
      ((u.norm_coe_le_norm _).trans hu) (norm_nonneg _) (le_max_right _ _)
  induction n with
  | zero =>
    intro b hb
    obtain ⟨C, hC, h⟩ := hsup b hb
    refine ⟨C, hC, fun {J} _ {σ u u₀} hu ↦
      ⟨fun _ ↦ readAt ρ hρ b hb u, ⟨rfl, fun q hq ↦ ?_, fun q _ ↦ ?_⟩⟩⟩
    · exact absurd hq (Nat.not_lt_zero _)
    · exact h u (by simpa only [hu.nil] using hu.small [] (Nat.zero_le _))
  | succ n ih =>
    intro b hb
    obtain ⟨C, hC, h⟩ := hsup b hb
    obtain ⟨T, hT, ht⟩ := ih b hb
    choose D hD hd using fun i : Fin 3 ↦ ih (rotDeriv b i) (contDiff_rotDeriv hb i)
    choose E hE he using fun i j : Fin 3 ↦ ih (fun y ↦ b y * retractCoeff ρ i j y)
      (hb.mul (contDiff_retractCoeff hρ i j))
    let S := C + T + ∑ i, (D i + (E i 0 + E i 1 + E i 2))
    have hS₀ (i : Fin 3) : 0 ≤ D i + (E i 0 + E i 1 + E i 2) := by
      have := hD i
      have := hE i 0
      have := hE i 1
      have := hE i 2
      positivity
    have hsum : 0 ≤ ∑ i, (D i + (E i 0 + E i 1 + E i 2)) := Finset.sum_nonneg fun i _ ↦ hS₀ i
    have hS (i : Fin 3) : D i + (E i 0 + E i 1 + E i 2) ≤ S := by
      have h₁ := Finset.single_le_sum (f := fun i ↦ D i + (E i 0 + E i 1 + E i 2))
        (fun i _ ↦ hS₀ i) (Finset.mem_univ i)
      dsimp only [S]
      linarith only [h₁, hC, hT]
    refine ⟨S, by positivity, fun {J} hJ {σ u u₀} hu ↦ ?_⟩
    have hσ := hu.nonneg
    have hJ₀ : 0 < J := zero_lt_one.trans_le hJ
    have hu₁ (j : L') (s : ℝ) := hu.words [] (Nat.succ_pos n) j s
    rw [hu.nil] at hu₁
    have hu₂ (j : L') : HasDerivAt (fun r ↦ u.comp (flow J j r)) (u₀ [j]) 0 := by
      simpa only [finiteAcousticTangentialFlow_zero, ContinuousMap.comp_id] using hu₁ j 0
    let d : L' → C(X, Vec)
      | .inl i => readAt ρ hρ b hb (u₀ [.inl i])
      | .inr i => J⁻¹ • readAt ρ hρ (rotDeriv b i) (contDiff_rotDeriv hb i) u +
          ∑ j : Fin 3, readAt ρ hρ (fun y ↦ b y * retractCoeff ρ i j y)
            (hb.mul (contDiff_retractCoeff hρ i j)) (u₀ [.inr j])
    have hdata (j : L') : ∃ d₀, OuterExactData J (S * σ) n (d j) d₀ := by
      rcases j with i | i
      · obtain ⟨w₀, hw⟩ := ht hJ (hu.deriv (.inl i))
        refine ⟨w₀, hw.mono (mul_le_mul_of_nonneg_right ?_ hσ)⟩
        dsimp only [S]
        linarith only [hC, hsum]
      · have hu' : OuterExactData J σ n u u₀ :=
          ⟨hu.nil, fun q hq ↦ hu.words q (by omega), fun q hq ↦ hu.small q (by omega)⟩
        obtain ⟨w₀, hw⟩ := hd i hJ hu'
        obtain ⟨z₀, hz₀⟩ := he i 0 hJ (hu.deriv (.inr 0))
        obtain ⟨z₁, hz₁⟩ := he i 1 hJ (hu.deriv (.inr 1))
        obtain ⟨z₂, hz₂⟩ := he i 2 hJ (hu.deriv (.inr 2))
        have hT' : ‖J⁻¹ • ContinuousLinearMap.id ℝ Vec‖ ≤ 1 := by
          refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
          change ‖J⁻¹ • z‖ ≤ _
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hJ₀)]
          exact mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hJ) (norm_nonneg z)
        have hsum' := (hw.clm _ hT').add ((hz₀.add hz₁).add hz₂)
        have hdi : d (.inr i) = ContinuousLinearMap.compLeftContinuous ℝ X
            (J⁻¹ • ContinuousLinearMap.id ℝ Vec) (readAt ρ hρ (rotDeriv b i)
              (contDiff_rotDeriv hb i) u) + (readAt ρ hρ (fun y ↦ b y * retractCoeff ρ i 0 y)
            (hb.mul (contDiff_retractCoeff hρ i 0)) (u₀ [.inr 0]) +
              readAt ρ hρ (fun y ↦ b y * retractCoeff ρ i 1 y)
            (hb.mul (contDiff_retractCoeff hρ i 1)) (u₀ [.inr 1]) +
              readAt ρ hρ (fun y ↦ b y * retractCoeff ρ i 2 y)
            (hb.mul (contDiff_retractCoeff hρ i 2)) (u₀ [.inr 2])) := by
          simp only [d, Fin.sum_univ_three]
          rfl
        rw [hdi]
        refine ⟨_, hsum'.mono ?_⟩
        have h₁ := mul_le_mul_of_nonneg_right (hS i) hσ
        linarith only [h₁]
    choose d₀ hd₀ using hdata
    refine exists_outerExactData_succ (d := d) (d₀ := d₀) ?_ (fun j s ↦ ?_) hd₀
    · have h₁ := h u (by simpa only [hu.nil] using hu.small [] (Nat.zero_le _))
      refine h₁.trans (mul_le_mul_of_nonneg_right ?_ hσ)
      dsimp only [S]
      linarith only [hT, hsum]
    · refine outerExact_hasDerivAt_comp_tangentialFlow (fun r x ↦ ?_) s
      rcases j with i | i
      · exact hasDerivAt_readAt_torus hρ hb (hu₁ (.inl i)) r x
      · exact hasDerivAt_readAt_rotation hρ hb hJ₀.ne' i hu₂ r x

/-- Section 6.2: the words of Cauchy data read at a smooth retraction of the sphere are bounded by
the words of the data, through every finite order. The constant depends on the retraction and on the
order only. -/
theorem exists_outerExactData_retract {ρ : Space → UnitSphere}
    (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {J : ℝ}, 1 ≤ J → ∀ {σ : ℝ} {u : C(X, Vec)} {u₀ : List L' → C(X, Vec)},
      OuterExactData J σ n u u₀ → ∃ (w : C(X, Vec)) (w₀ : List L' → C(X, Vec)),
        (∀ x : X, w x = u (x.1, ρ x.2)) ∧ OuterExactData J (C * σ) n w w₀ := by
  obtain ⟨C, hC, h⟩ := exists_outerExactData_readAt hρ n (fun _ ↦ 1) contDiff_const
  refine ⟨C, hC, fun {J} hJ {σ u u₀} hu ↦ ?_⟩
  obtain ⟨w₀, hw⟩ := h hJ hu
  exact ⟨_, w₀, fun x ↦ one_smul ℝ _, hw⟩

end NLW
