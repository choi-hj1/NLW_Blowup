module

public import NLW.Acoustic.BaseFamilySeedInputsPointwise
public import NLW.Acoustic.SeedTrialOpJet
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Frame jets of a field from its derivatives in a chart

Sections 5.1 and 6.1. In the hyperbolic chart centered at the origin, the first jet and the
covariant second jet of a field along the clock orbits are linear in the first and the second
derivative of the field. Their derivatives through order `m` at the center are bounded by the
derivatives of the field through order `m + 1` and `m + 2`. The constants may depend on `m`; they
multiply powers of a bound of the rescaled clock.
-/

public section

open scoped ContDiff

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "ST" => ℝ × Space
local notation "Slow" => Angles × Space

section Linear

variable {D X Y : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup X]
  [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The derivatives of a linear map applied to a vector field. -/
theorem norm_iteratedFDeriv_clm_apply_le_two_pow {m : ℕ} {F : D → X →L[ℝ] Y} {A : D → X} {x : D}
    {S R : ℝ} (hF : ContDiff ℝ m F) (hA : ContDiff ℝ m A)
    (hS : ∀ i ≤ m, ‖iteratedFDeriv ℝ i F x‖ ≤ S) (hR : ∀ i ≤ m, ‖iteratedFDeriv ℝ i A x‖ ≤ R) :
    ∀ i ≤ m, ‖iteratedFDeriv ℝ i (fun y => F y (A y)) x‖ ≤ 2 ^ m * (S * R) := by
  intro n hn
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0 (Nat.zero_le m))
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0 (Nat.zero_le m))
  have h := norm_iteratedFDeriv_clm_apply hF hA x (n := n) (by exact_mod_cast hn)
  calc _ ≤ _ := h
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (S * R) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hS i (hi'.trans hn))
        (hR (n - i) ((Nat.sub_le _ _).trans hn)) (norm_nonneg _) hS0) (Nat.cast_nonneg _)
    _ = 2 ^ n * (S * R) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ 2 ^ m * (S * R) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hn) (mul_nonneg hS0 hR0)

theorem norm_iteratedFDeriv_const_le {c : X} {R : ℝ} (hc : ‖c‖ ≤ R) (i : ℕ) (x : D) :
    ‖iteratedFDeriv ℝ i (fun _ : D => c) x‖ ≤ R := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rwa [norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_const_of_ne (Nat.pos_iff_ne_zero.mp hi)]
    exact norm_zero.le.trans ((norm_nonneg c).trans hc)

/-- The second derivative along an affine map. -/
theorem fderiv_fderiv_comp_affine {g : X → ℝ} (L : D →L[ℝ] X) (c : X) {x : D}
    (hg : ContDiff ℝ 2 g) (u w : D) :
    fderiv ℝ (fderiv ℝ fun q => g (L q + c)) x u w =
      fderiv ℝ (fderiv ℝ g) (L x + c) (L u) (L w) := by
  have hL (q : D) : HasFDerivAt (fun q => L q + c) L q := L.hasFDerivAt.add_const c
  have h1 : (fderiv ℝ fun q => g (L q + c)) = fun q => (fderiv ℝ g (L q + c)).comp L :=
    funext fun q => ((hg.differentiable (by simp) _).hasFDerivAt.comp q (hL q)).fderiv
  have hd : DifferentiableAt ℝ (fderiv ℝ g) (L x + c) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero _
  have h2 : HasFDerivAt (fun q => (fderiv ℝ g (L q + c)).comp L) _ x :=
    (hd.hasFDerivAt.comp x (hL x)).clm_comp (hasFDerivAt_const L x)
  rw [h1, h2.fderiv]
  simp

theorem fderiv_comp_affine {g : X → ℝ} (L : D →L[ℝ] X) (c : X) {x : D}
    (hg : ContDiff ℝ 1 g) (u : D) :
    fderiv ℝ (fun q => g (L q + c)) x u = fderiv ℝ g (L x + c) (L u) := by
  have h : HasFDerivAt (fun q => g (L q + c)) _ x :=
    (hg.differentiable one_ne_zero _).hasFDerivAt.comp x (L.hasFDerivAt.add_const c)
  rw [h.fderiv]
  rfl

end Linear

/-- The affine clock orbit is linear in the variables of space-time. -/
private noncomputable def orbitMap (ε : ℝ) (Ω : Angles) : ST →L[ℝ] Slow :=
  ((ContinuousLinearMap.fst ℝ ℝ Space).smulRight (ε⁻¹ • Ω)).prod (ContinuousLinearMap.snd ℝ ℝ Space)

private theorem orbit_eq (ε : ℝ) (Ω : Angles) (V : Slow → ℝ) (θ : Angles) :
    seedInputsOrbit ε Ω V θ = fun q => V (orbitMap ε Ω q + (θ, 0)) := by
  funext q
  change V (q.1 • (ε⁻¹ • Ω) + θ, q.2) = V (q.1 • (ε⁻¹ • Ω) + θ, q.2 + 0)
  rw [add_zero]

/-- The first jet along the orbit is the first derivative in the frame. -/
theorem acousticInteriorCartesianFirst_seedInputsOrbit (b : OrthonormalBasis (Fin 3) ℝ Space)
    (ε : ℝ) (Ω : Angles) {V : Slow → ℝ} (hV : ContDiff ℝ 1 V) (w : Slow) :
    acousticInteriorCartesianFirst b (seedInputsOrbit ε Ω V w.1) (0, w.2) =
      (fderiv ℝ V w (ε⁻¹ • Ω, 0),
        fun i => fderiv ℝ V w (0, interiorHyperbolicFrameMap w.2 (b i))) := by
  have hw : orbitMap ε Ω (0, w.2) + (w.1, 0) = w :=
    Prod.ext (by simp [orbitMap]) (by simp [orbitMap])
  rw [orbit_eq]
  refine Prod.ext ?_ (funext fun i => ?_)
  · change fderiv ℝ _ (0, w.2) ((1 : ℝ), (0 : Space)) = _
    rw [fderiv_comp_affine _ _ hV, hw]
    exact congrArg _ (Prod.ext (by simp [orbitMap]) (by simp [orbitMap]))
  · change fderiv ℝ _ (0, w.2) ((0 : ℝ), _) = _
    rw [fderiv_comp_affine _ _ hV, hw]
    exact congrArg _ (Prod.ext (by simp [orbitMap]) (by simp [orbitMap]))

/-- The covariant second jet along the orbit is the second derivative in the frame
plus the first derivative along the position vector, times the metric. -/
theorem acousticInteriorCartesianSecond_seedInputsOrbit (b : OrthonormalBasis (Fin 3) ℝ Space)
    (ε : ℝ) (Ω : Angles) {V : Slow → ℝ} (hV : ContDiff ℝ 2 V) (w : Slow) :
    acousticInteriorCartesianSecond b (seedInputsOrbit ε Ω V w.1) (0, w.2) =
      (fun i j => fderiv ℝ (fderiv ℝ V) w (0, interiorHyperbolicFrameMap w.2 (b i))
          (0, interiorHyperbolicFrameMap w.2 (b j)) +
            (if i = j then 1 else 0) * fderiv ℝ V w (0, w.2),
        fun i => fderiv ℝ (fderiv ℝ V) w (ε⁻¹ • Ω, 0) (0, interiorHyperbolicFrameMap w.2 (b i)),
        fderiv ℝ (fderiv ℝ V) w (ε⁻¹ • Ω, 0) (ε⁻¹ • Ω, 0)) := by
  have hw : orbitMap ε Ω (0, w.2) + (w.1, 0) = w :=
    Prod.ext (by simp [orbitMap]) (by simp [orbitMap])
  have hspace (u : Space) : orbitMap ε Ω ((0 : ℝ), u) = (0, u) :=
    Prod.ext (by simp [orbitMap]) (by simp [orbitMap])
  have htime : orbitMap ε Ω ((1 : ℝ), (0 : Space)) = (ε⁻¹ • Ω, 0) :=
    Prod.ext (by simp [orbitMap]) (by simp [orbitMap])
  have hV1 : ContDiff ℝ 1 V := hV.of_le (by norm_num)
  rw [orbit_eq]
  refine Prod.ext (funext fun i => funext fun j => ?_) (Prod.ext (funext fun i => ?_) ?_)
  · change fderiv ℝ (fderiv ℝ _) (0, w.2) ((0 : ℝ), interiorHyperbolicFrameMap w.2 (b i))
      ((0 : ℝ), interiorHyperbolicFrameMap w.2 (b j)) - fderiv ℝ _ (0, w.2) ((0 : ℝ),
        interiorHyperbolicConnection w.2 (interiorHyperbolicFrameMap w.2 (b i))
          (interiorHyperbolicFrameMap w.2 (b j))) = _
    rw [fderiv_fderiv_comp_affine _ _ hV, fderiv_comp_affine _ _ hV1, hw, hspace, hspace, hspace,
      interiorHyperbolicConnection, interiorHyperbolicMetric_frameMap, b.inner_eq_ite,
      show ((0 : Angles), -(if i = j then (1 : ℝ) else 0) • w.2) =
        -(if i = j then (1 : ℝ) else 0) • ((0 : Angles), w.2) by
          rw [Prod.smul_mk, smul_zero], map_smul, smul_eq_mul, neg_mul, sub_neg_eq_add]
  · change fderiv ℝ (fderiv ℝ _) (0, w.2) ((1 : ℝ), (0 : Space))
      ((0 : ℝ), interiorHyperbolicFrameMap w.2 (b i)) = _
    rw [fderiv_fderiv_comp_affine _ _ hV, hw, hspace, htime]
  · change fderiv ℝ (fderiv ℝ _) (0, w.2) ((1 : ℝ), (0 : Space)) ((1 : ℝ), (0 : Space)) = _
    rw [fderiv_fderiv_comp_affine _ _ hV, hw, htime]

/-- The frame map as a family of maps into the space of the angles and the
hyperboloid coordinate. -/
private noncomputable def frameField (w : Slow) : Space →L[ℝ] Slow :=
  (ContinuousLinearMap.inr ℝ Angles Space).comp (interiorHyperbolicFrameMap w.2)

private theorem contDiff_frameField : ContDiff ℝ ∞ frameField := by
  have h : ContDiff ℝ ∞ (fun x : Space => interiorHyperbolicFrameMap x) := by
    have hs : ContDiff ℝ ∞ (fun x : Space => Real.sqrt (1 + ‖x‖ ^ 2)) :=
      (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun x => by positivity
    have h1 : ContDiff ℝ ∞ (fun x : Space => (1 + Real.sqrt (1 + ‖x‖ ^ 2))⁻¹) :=
      (contDiff_const.add hs).inv fun x => by positivity
    have he : (fun x : Space => InnerProductSpace.rankOne ℝ x x) =
        fun x : Space => (innerSL ℝ x).smulRight x := by
      funext x
      ext u
      simp
    have h2 : ContDiff ℝ ∞ (fun x : Space => InnerProductSpace.rankOne ℝ x x) := by
      rw [he]
      exact (innerSL ℝ).contDiff.smulRight contDiff_id
    exact contDiff_const.add (h1.smul h2)
  exact contDiff_const.clm_comp (h.comp contDiff_snd)

private theorem iteratedFDeriv_translate {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : Slow → Y} (hF : ∀ (θ : Angles) (w : Slow), F (w + (θ, 0)) = F w) (i : ℕ) (θ : Angles) :
    iteratedFDeriv ℝ i F (θ, 0) = iteratedFDeriv ℝ i F 0 := by
  have h := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := F) i ((θ, 0) : Slow) 0
  rw [zero_add] at h
  rw [← h]
  exact congrArg (fun G => iteratedFDeriv ℝ i G 0) (funext (hF θ))

/-- The frame fields and the position field have bounded derivatives at the center,
uniformly in the frame and in the angles. -/
private theorem exists_fields_bound (m : ℕ) : ∃ C ≥ (1 : ℝ), ∀ (b : OrthonormalBasis (Fin 3) ℝ Space)
    (θ : Angles), ∀ i ≤ m,
      (∀ j, ‖iteratedFDeriv ℝ i (fun w : Slow =>
        ((0 : Angles), interiorHyperbolicFrameMap w.2 (b j))) (θ, 0)‖ ≤ C) ∧
      ‖iteratedFDeriv ℝ i (fun w : Slow => ((0 : Angles), w.2)) (θ, 0)‖ ≤ C := by
  let C₁ := ∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i frameField 0‖
  let C₂ := ∑ i ∈ Finset.range (m + 1),
    ‖iteratedFDeriv ℝ i (fun w : Slow => ((0 : Angles), w.2)) 0‖
  have h₁ : 0 ≤ C₁ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h₂ : 0 ≤ C₂ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hC₁ (θ : Angles) (i : ℕ) (hi : i ≤ m) : ‖iteratedFDeriv ℝ i frameField (θ, 0)‖ ≤ C₁ := by
    rw [iteratedFDeriv_translate (F := frameField) (fun θ w => by
      change (ContinuousLinearMap.inr ℝ Angles Space).comp
        (interiorHyperbolicFrameMap (w.2 + 0)) = _
      rw [add_zero]
      rfl)]
    exact Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i frameField 0‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  refine ⟨C₁ + C₂ + 1, by linarith, fun b θ i hi => ⟨fun j => ?_, ?_⟩⟩
  · change ‖iteratedFDeriv ℝ i (fun w : Slow => frameField w (b j)) (θ, 0)‖ ≤ _
    have h := norm_iteratedFDeriv_clm_apply_const (c := b j) (n := i)
      (contDiff_frameField.contDiffAt (x := ((θ, 0) : Slow))) (by exact_mod_cast le_top)
    rw [b.norm_eq_one, one_mul] at h
    linarith [h.trans (hC₁ θ i hi)]
  · rw [iteratedFDeriv_translate (F := fun w : Slow => ((0 : Angles), w.2)) (fun θ w => by
      change ((0 : Angles), w.2 + 0) = _
      rw [add_zero])]
    have h := Finset.single_le_sum
      (f := fun i => ‖iteratedFDeriv ℝ i (fun w : Slow => ((0 : Angles), w.2)) 0‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    linarith

/-- The derivatives of the first jet along the orbit at the center of the chart. -/
theorem exists_iteratedFDeriv_orbitFirst_le (m : ℕ) : ∃ C ≥ (1 : ℝ),
    ∀ (b : OrthonormalBasis (Fin 3) ℝ Space) (ε : ℝ) (Ω : Angles) {V : Slow → ℝ} (θ : Angles)
      {S R : ℝ}, ContDiff ℝ (m + 1 : ℕ) V → 1 ≤ R → ‖ε⁻¹ • Ω‖ ≤ R →
      (∀ i ≤ m + 1, ‖iteratedFDeriv ℝ i V (θ, 0)‖ ≤ S) →
      let P := fun w : Slow => acousticInteriorCartesianFirst b (seedInputsOrbit ε Ω V w.1) (0, w.2)
      (ContDiff ℝ m (fun w => (P w).1) ∧ ∀ i, ContDiff ℝ m (fun w => (P w).2 i)) ∧
      ∀ i ≤ m, ‖iteratedFDeriv ℝ i (fun w => (P w).1) (θ, 0)‖ ≤ C * R * S ∧
        ∀ j, ‖iteratedFDeriv ℝ i (fun w => (P w).2 j) (θ, 0)‖ ≤ C * R * S := by
  obtain ⟨C, hC, hfield⟩ := exists_fields_bound m
  refine ⟨2 ^ m * C, one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hC, ?_⟩
  intro b ε Ω V θ S R hV hR hΩ hS P
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0 (Nat.zero_le _))
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hV1 : ContDiff ℝ 1 V := hV.of_le (by exact_mod_cast Nat.le_add_left 1 m)
  have hP (w : Slow) : P w = _ := acousticInteriorCartesianFirst_seedInputsOrbit b ε Ω hV1 w
  have hD : ContDiff ℝ m (fderiv ℝ V) := hV.fderiv_right (by push_cast; exact le_rfl)
  have hDS : ∀ i ≤ m, ‖iteratedFDeriv ℝ i (fderiv ℝ V) (θ, 0)‖ ≤ S := fun i hi => by
    rw [norm_iteratedFDeriv_fderiv]
    exact hS (i + 1) (by omega)
  have hE (j : Fin 3) : ContDiff ℝ m
      (fun w : Slow => ((0 : Angles), interiorHyperbolicFrameMap w.2 (b j))) :=
    (contDiff_frameField.clm_apply contDiff_const).of_le (by exact_mod_cast le_top)
  have hc : ‖((ε⁻¹ • Ω, 0) : Slow)‖ ≤ R := by
    rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
    exact hΩ
  have ht : (fun w => (P w).1) = fun w => fderiv ℝ V w (ε⁻¹ • Ω, 0) := by
    funext w
    rw [hP]
  have hs (j : Fin 3) : (fun w => (P w).2 j) =
      fun w => fderiv ℝ V w (0, interiorHyperbolicFrameMap w.2 (b j)) := by
    funext w
    rw [hP]
  rw [ht]
  simp only [hs]
  refine ⟨⟨hD.clm_apply contDiff_const, fun j => hD.clm_apply (hE j)⟩, fun i hi => ⟨?_, fun j => ?_⟩⟩
  · refine (norm_iteratedFDeriv_clm_apply_le_two_pow hD contDiff_const hDS
      (fun i _ => norm_iteratedFDeriv_const_le hc i _) i hi).trans ?_
    calc (2 : ℝ) ^ m * (S * R) = 2 ^ m * 1 * R * S := by ring
      _ ≤ 2 ^ m * C * R * S := by gcongr
  · refine (norm_iteratedFDeriv_clm_apply_le_two_pow hD (hE j) hDS
      (fun i hi => (hfield b θ i hi).1 j) i hi).trans ?_
    calc (2 : ℝ) ^ m * (S * C) = 2 ^ m * C * 1 * S := by ring
      _ ≤ 2 ^ m * C * R * S := by gcongr

/-- The derivatives of the covariant second jet along the orbit at the center of
the chart. -/
theorem exists_iteratedFDeriv_orbitSecond_le (m : ℕ) : ∃ C ≥ (1 : ℝ),
    ∀ (b : OrthonormalBasis (Fin 3) ℝ Space) (ε : ℝ) (Ω : Angles) {V : Slow → ℝ} (θ : Angles)
      {S R : ℝ}, ContDiff ℝ (m + 2 : ℕ) V → 1 ≤ R → ‖ε⁻¹ • Ω‖ ≤ R →
      (∀ i ≤ m + 2, ‖iteratedFDeriv ℝ i V (θ, 0)‖ ≤ S) →
      let Q := fun w : Slow => acousticInteriorCartesianSecond b (seedInputsOrbit ε Ω V w.1) (0, w.2)
      ((∀ i j, ContDiff ℝ m (fun w => (Q w).1 i j)) ∧ (∀ i, ContDiff ℝ m (fun w => (Q w).2.1 i)) ∧
        ContDiff ℝ m (fun w => (Q w).2.2)) ∧
      ∀ i ≤ m, (∀ j l, ‖iteratedFDeriv ℝ i (fun w => (Q w).1 j l) (θ, 0)‖ ≤ C * R ^ 2 * S) ∧
        (∀ j, ‖iteratedFDeriv ℝ i (fun w => (Q w).2.1 j) (θ, 0)‖ ≤ C * R ^ 2 * S) ∧
          ‖iteratedFDeriv ℝ i (fun w => (Q w).2.2) (θ, 0)‖ ≤ C * R ^ 2 * S := by
  obtain ⟨C, hC, hfield⟩ := exists_fields_bound m
  refine ⟨2 * (2 ^ m * (2 ^ m * C ^ 2)), ?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
    exact one_le_mul_of_one_le_of_one_le one_le_two
      (one_le_mul_of_one_le_of_one_le h1 (one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ hC)))
  intro b ε Ω V θ S R hV hR hΩ hS Q
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0 (Nat.zero_le _))
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have h2m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
  have hV2 : ContDiff ℝ 2 V := hV.of_le (by exact_mod_cast Nat.le_add_left 2 m)
  have hQ (w : Slow) : Q w = _ := acousticInteriorCartesianSecond_seedInputsOrbit b ε Ω hV2 w
  have hD : ContDiff ℝ (m + 1 : ℕ) (fderiv ℝ V) := hV.fderiv_right (by push_cast; norm_cast)
  have hD2 : ContDiff ℝ m (fderiv ℝ (fderiv ℝ V)) := hD.fderiv_right (by push_cast; exact le_rfl)
  have hD1 : ContDiff ℝ m (fderiv ℝ V) := hD.of_le (by exact_mod_cast Nat.le_succ m)
  have hDS1 : ∀ i ≤ m, ‖iteratedFDeriv ℝ i (fderiv ℝ V) (θ, 0)‖ ≤ S := fun i hi => by
    rw [norm_iteratedFDeriv_fderiv]
    exact hS (i + 1) (by omega)
  have hDS2 : ∀ i ≤ m, ‖iteratedFDeriv ℝ i (fderiv ℝ (fderiv ℝ V)) (θ, 0)‖ ≤ S := fun i hi => by
    rw [norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
    exact hS (i + 1 + 1) (by omega)
  have hE (j : Fin 3) : ContDiff ℝ m
      (fun w : Slow => ((0 : Angles), interiorHyperbolicFrameMap w.2 (b j))) :=
    (contDiff_frameField.clm_apply contDiff_const).of_le (by exact_mod_cast le_top)
  have hX : ContDiff ℝ m (fun w : Slow => ((0 : Angles), w.2)) := contDiff_const.prodMk contDiff_snd
  have hc : ‖((ε⁻¹ • Ω, 0) : Slow)‖ ≤ R := by
    rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
    exact hΩ
  have hcR : ∀ i ≤ m, ‖iteratedFDeriv ℝ i (fun _ : Slow => ((ε⁻¹ • Ω, 0) : Slow)) (θ, 0)‖ ≤ C * R :=
    fun i _ => (norm_iteratedFDeriv_const_le hc i _).trans (le_mul_of_one_le_left hR0 hC)
  have hER (j : Fin 3) : ∀ i ≤ m, ‖iteratedFDeriv ℝ i (fun w : Slow =>
      ((0 : Angles), interiorHyperbolicFrameMap w.2 (b j))) (θ, 0)‖ ≤ C * R :=
    fun i hi => ((hfield b θ i hi).1 j).trans (le_mul_of_one_le_right hC0 hR)
  have two {A B : Slow → Slow} (hA : ContDiff ℝ m A) (hB : ContDiff ℝ m B)
      (hA' : ∀ i ≤ m, ‖iteratedFDeriv ℝ i A (θ, 0)‖ ≤ C * R)
      (hB' : ∀ i ≤ m, ‖iteratedFDeriv ℝ i B (θ, 0)‖ ≤ C * R) (i : ℕ) (hi : i ≤ m) :
      ‖iteratedFDeriv ℝ i (fun w => fderiv ℝ (fderiv ℝ V) w (A w) (B w)) (θ, 0)‖ ≤
        2 ^ m * (2 ^ m * C ^ 2) * R ^ 2 * S := by
    refine (norm_iteratedFDeriv_clm_apply_le_two_pow (hD2.clm_apply hA) hB
      (norm_iteratedFDeriv_clm_apply_le_two_pow hD2 hA hDS2 hA') hB' i hi).trans (le_of_eq ?_)
    ring
  have hle : 2 ^ m * (2 ^ m * C ^ 2) * R ^ 2 * S ≤ 2 * (2 ^ m * (2 ^ m * C ^ 2)) * R ^ 2 * S := by
    have : 0 ≤ 2 ^ m * (2 ^ m * C ^ 2) * R ^ 2 * S := by positivity
    linarith
  have hh (j l : Fin 3) : (fun w => (Q w).1 j l) = fun w =>
      fderiv ℝ (fderiv ℝ V) w (0, interiorHyperbolicFrameMap w.2 (b j))
          (0, interiorHyperbolicFrameMap w.2 (b l)) +
        (if j = l then 1 else 0) * fderiv ℝ V w (0, w.2) := by
    funext w
    rw [hQ]
  have hm (j : Fin 3) : (fun w => (Q w).2.1 j) = fun w =>
      fderiv ℝ (fderiv ℝ V) w (ε⁻¹ • Ω, 0) (0, interiorHyperbolicFrameMap w.2 (b j)) := by
    funext w
    rw [hQ]
  have ht : (fun w => (Q w).2.2) = fun w =>
      fderiv ℝ (fderiv ℝ V) w (ε⁻¹ • Ω, 0) (ε⁻¹ • Ω, 0) := by
    funext w
    rw [hQ]
  have h1 := hD1.clm_apply hX
  have h1' : ∀ i ≤ m, ‖iteratedFDeriv ℝ i (fun w : Slow => fderiv ℝ V w (0, w.2)) (θ, 0)‖ ≤
      2 ^ m * (2 ^ m * C ^ 2) * R ^ 2 * S := by
    intro i hi
    refine (norm_iteratedFDeriv_clm_apply_le_two_pow hD1 hX hDS1
      (fun i hi => (hfield b θ i hi).2) i hi).trans ?_
    calc (2 : ℝ) ^ m * (S * C) = 2 ^ m * (1 * (C * 1)) * 1 ^ 2 * S := by ring
      _ ≤ 2 ^ m * (2 ^ m * (C * C)) * R ^ 2 * S := by gcongr
      _ = _ := by ring
  rw [ht]
  simp only [hh, hm]
  refine ⟨⟨fun j l => ((hD2.clm_apply (hE j)).clm_apply (hE l)).add (contDiff_const.mul h1),
    fun j => (hD2.clm_apply contDiff_const).clm_apply (hE j),
    (hD2.clm_apply contDiff_const).clm_apply contDiff_const⟩, fun i hi => ⟨fun j l => ?_,
    fun j => (two contDiff_const (hE j) hcR (hER j) i hi).trans hle,
    (two contDiff_const contDiff_const hcR hcR i hi).trans hle⟩⟩
  have h3 : SeedTrialOpJet m (fun w : Slow => fderiv ℝ (fderiv ℝ V) w
      (0, interiorHyperbolicFrameMap w.2 (b j)) (0, interiorHyperbolicFrameMap w.2 (b l))) (θ, 0)
        (2 ^ m * (2 ^ m * C ^ 2) * R ^ 2 * S) :=
    .of_forall_le ((hD2.clm_apply (hE j)).clm_apply (hE l)).contDiffAt (two (hE j) (hE l) (hER j) (hER l))
  have h4 := (SeedTrialOpJet.of_forall_le h1.contDiffAt h1').const_mul (if j = l then (1 : ℝ) else 0)
  have h5 : |(if j = l then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
  exact ((h3.add h4).le i hi).trans ((add_le_add le_rfl
    (mul_le_of_le_one_left (by positivity) h5)).trans (le_of_eq (by ring)))

end NLW
