module

public import NLW.Oscillator.TransferJet

public import NLW.Oscillator.JetComparison
import NLW.Oscillator.HillStability
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted moment estimates for regular Hill transfer jets

A degree-`k + 2` absolute potential moment controls the first `k` frequency
derivatives of the regular Hill transfer and their changes under perturbations
of the potential. All frequency derivatives are ordinary derivatives.
-/

public section

open Set
open scoped Matrix

namespace NLW

/-- The degree-`k + 2` weighted absolute moment used to control order-`k`
frequency jets of the regular Hill transfer. -/
@[expose] noncomputable def hillJetMoment (k : ℕ) (W : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ t in a..b, (1 + |t|) ^ (k + 2) * |W t|

/-- The moment is nonnegative on every forward interval. -/
theorem hillJetMoment_nonneg (k : ℕ) (W : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    0 ≤ hillJetMoment k W a b :=
  intervalIntegral.integral_nonneg_of_forall hab fun t =>
    mul_nonneg (pow_nonneg (add_nonneg zero_le_one (abs_nonneg t)) _) (abs_nonneg _)

/-- The growth constant for all regular transfer frequency jets through order `k`. -/
@[expose] noncomputable def hillTransferJetBound (k : ℕ) (M : ℝ) : ℝ :=
  linearJetBound k ((2 * 2 ^ k) * M)

/-- The Lipschitz constant for regular transfer jets with respect to the weighted
absolute moment of a potential difference. -/
@[expose] noncomputable def hillTransferJetComparisonBound (k : ℕ) (M : ℝ) : ℝ :=
  linearJetComparisonBound k ((2 * 2 ^ k) * M) * (2 * 2 ^ k)

variable {W Z : ℝ → ℝ} {a b M : ℝ}

private theorem continuous_generatorJet_along (hW : Continuous W) (j : ℕ) :
    Continuous (fun p : ℝ × ℝ => realTransferGeneratorJet j p.1 p.2 (W p.2)) :=
  (continuous_realTransferGeneratorJet j).comp (continuous_id.prodMk (hW.comp continuous_snd))

private theorem integral_norm_generatorJet_le (hab : a ≤ b) (hW : Continuous W)
    {j k : ℕ} (hj : j ≤ k) (u : ℝ) :
    (∫ t in a..b, ‖realTransferGeneratorJet j u t (W t)‖) ≤
      (2 * 2 ^ k) * hillJetMoment k W a b := by
  have hc := (continuous_generatorJet_along hW j).comp (continuous_const.prodMk continuous_id
    (f := fun _ : ℝ => u))
  have hweight : Continuous (fun t : ℝ => (1 + |t|) ^ (k + 2)) :=
    (continuous_const.add continuous_abs).pow _
  rw [hillJetMoment, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hab (hc.norm.intervalIntegrable _ _)
    ((continuous_const.mul (hweight.mul hW.abs)).intervalIntegrable _ _) (fun t _ => ?_)
  refine (norm_iteratedDeriv_realTransferGenerator_le j u t (W t)).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj) zero_le_two)
    (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg t)) (Nat.add_le_add_right hj 2))
    (pow_nonneg (add_nonneg zero_le_one (abs_nonneg t)) _) (by positivity)

private theorem generatorJet_sub (j : ℕ) (u t w z : ℝ) :
    realTransferGeneratorJet j u t w - realTransferGeneratorJet j u t z =
      realTransferGeneratorJet j u t (w - z) :=
  iteratedDeriv_realTransferGenerator_sub j u t w z

private theorem hasDerivAt_coords_generator_zero (hW : Continuous W) (u : ℝ)
    (x : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (hillTransferCoords u hW a x)
      (realTransferGeneratorJet 0 u t (W t) (hillTransferCoords u hW a x t)) t := by
  rw [real_transfer_generator_jet_zero]
  exact hasDerivAt_hillTransferCoords u hW a x t

private theorem within_eq_hillTransferJet (hW : Continuous W) {t : ℝ}
    (hat : a ≤ t) (j : ℕ) (u : ℝ) (x : ℝ × ℝ) :
    iteratedDerivWithin j (fun v => hillTransferCoords v hW a x t)
      (Icc (u - 1) (u + 1)) u = hillTransferJet j u hW a x t := by
  have hl := sub_lt_self u zero_lt_one
  have hr := lt_add_of_pos_right u zero_lt_one
  unfold hillTransferJet
  exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (hl.trans hr))
    ((contDiff_hillTransferCoords hW hat x).contDiffAt.of_le (by simp))
    ⟨hl.le, hr.le⟩

/-- Every canonical regular-coordinate jet through order `k` is bounded by
the initial vector norm times a constant depending only on `k` and `M`. -/
theorem norm_hillTransferJet_le (hW : Continuous W) (hab : a ≤ b) {j k : ℕ}
    (hj : j ≤ k) (hM : hillJetMoment k W a b ≤ M)
    (u : ℝ) (x : ℝ × ℝ) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖hillTransferJet j u hW a x t‖ ≤ hillTransferJetBound k M * ‖x‖ := by
  have hl := sub_lt_self u zero_lt_one
  have hr := lt_add_of_pos_right u zero_lt_one
  have hM₀ := (hillJetMoment_nonneg k W hab).trans hM
  rw [← within_eq_hillTransferJet hW ht.1 j u x]
  exact norm_iteratedDerivWithin_linear_ode_le hab (hl.trans hr)
    (mul_nonneg (by positivity) hM₀)
    (L := fun i v s => realTransferGeneratorJet i v s (W s))
    (Y := fun v => hillTransferCoords v hW a x)
    (fun i _ => (continuous_generatorJet_along hW i).continuousOn)
    (fun i _ v _ s _ => hasDerivAt_realTransferGeneratorJet i v s (W s))
    (fun v _ => HasDerivAt.continuousOn (fun s _ => hasDerivAt_hillTransferCoords v hW a x s))
    (fun v _ => hill_transfer_coords_initial v hW a x)
    (fun v _ s _ => hasDerivAt_coords_generator_zero hW v x s)
    (fun i hi v _ => (integral_norm_generatorJet_le hab hW hi v).trans
      (mul_le_mul_of_nonneg_left hM (by positivity)))
    j hj u ⟨hl.le, hr.le⟩ t ht

/-- The canonical regular-coordinate jets of two potentials with fixed common
initial data differ by at most the weighted absolute moment of the potential
difference times the initial norm and a constant depending only on `k` and `M`. -/
theorem norm_sub_hillTransferJet_le (hW : Continuous W) (hZ : Continuous Z)
    (hab : a ≤ b) {j k : ℕ} (hj : j ≤ k) (hM : hillJetMoment k W a b ≤ M)
    (hZM : hillJetMoment k Z a b ≤ M)
    (u : ℝ) (x : ℝ × ℝ) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖hillTransferJet j u hW a x t - hillTransferJet j u hZ a x t‖ ≤
      hillTransferJetComparisonBound k M * ‖x‖ * hillJetMoment k (W - Z) a b := by
  have hl := sub_lt_self u zero_lt_one
  have hr := lt_add_of_pos_right u zero_lt_one
  have hM₀ := (hillJetMoment_nonneg k W hab).trans hM
  rw [← within_eq_hillTransferJet hW ht.1 j u x, ← within_eq_hillTransferJet hZ ht.1 j u x]
  refine (norm_sub_iteratedDerivWithin_linear_ode_le hab (hl.trans hr)
    (mul_nonneg (by positivity) hM₀)
    (δ := (2 * 2 ^ k) * hillJetMoment k (W - Z) a b)
    (mul_nonneg (by positivity) (hillJetMoment_nonneg k (W - Z) hab))
    (L := fun i v s => realTransferGeneratorJet i v s (W s))
    (K := fun i v s => realTransferGeneratorJet i v s (Z s))
    (Y := fun v => hillTransferCoords v hW a x)
    (W := fun v => hillTransferCoords v hZ a x)
    (fun i _ => (continuous_generatorJet_along hW i).continuousOn)
    (fun i _ => (continuous_generatorJet_along hZ i).continuousOn)
    (fun i _ v _ s _ => hasDerivAt_realTransferGeneratorJet i v s (W s))
    (fun i _ v _ s _ => hasDerivAt_realTransferGeneratorJet i v s (Z s))
    (fun v _ => HasDerivAt.continuousOn (fun s _ => hasDerivAt_hillTransferCoords v hW a x s))
    (fun v _ => HasDerivAt.continuousOn (fun s _ => hasDerivAt_hillTransferCoords v hZ a x s))
    (fun v _ => hill_transfer_coords_initial v hW a x)
    (fun v _ => hill_transfer_coords_initial v hZ a x)
    (fun v _ s _ => hasDerivAt_coords_generator_zero hW v x s)
    (fun v _ s _ => hasDerivAt_coords_generator_zero hZ v x s)
    (fun i hi v _ => (integral_norm_generatorJet_le hab hW hi v).trans
      (mul_le_mul_of_nonneg_left hM (by positivity)))
    (fun i hi v _ => (integral_norm_generatorJet_le hab hZ hi v).trans
      (mul_le_mul_of_nonneg_left hZM (by positivity)))
    (fun i hi v _ => by
      simp only [generatorJet_sub]
      exact integral_norm_generatorJet_le hab (hW.sub hZ) hi v)
    j hj u ⟨hl.le, hr.le⟩ t ht).trans_eq ?_
  unfold hillTransferJetComparisonBound
  ring

private noncomputable def coordsToVec : (ℝ × ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.fst ℝ ℝ ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ]

private theorem coordsToVec_apply (x : ℝ × ℝ) : coordsToVec x = ![x.1, x.2] := by
  ext i
  fin_cases i <;> rfl

private theorem norm_coordsToVec (x : ℝ × ℝ) : ‖coordsToVec x‖ = ‖x‖ := by
  rw [coordsToVec_apply]
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonempty]
    intro i
    fin_cases i
    · exact norm_fst_le x
    · exact norm_snd_le x
  · rw [norm_prod_le_iff]
    exact ⟨norm_le_pi_norm ![x.1, x.2] 0, norm_le_pi_norm ![x.1, x.2] 1⟩

private theorem iteratedDeriv_clm_comp {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : ℝ → E} {k : ℕ} {u : ℝ} (hf : ContDiffAt ℝ k f u) :
    iteratedDeriv k (L ∘ f) u = L (iteratedDeriv k f u) := by
  rw [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_left hf le_rfl,
    iteratedDeriv_eq_iteratedFDeriv]
  rfl

private theorem iteratedDeriv_hillTransfer_mulVec_coords (hW : Continuous W) (hab : a ≤ b)
    (j : ℕ) (u : ℝ) (x : ℝ × ℝ) :
    iteratedDeriv j (fun v => hillTransfer v hW a b *ᵥ ![x.1, x.2]) u =
      coordsToVec (hillTransferJet j u hW a x b) := by
  have hfun : (fun v => hillTransfer v hW a b *ᵥ ![x.1, x.2]) =
      coordsToVec ∘ (fun v => hillTransferCoords v hW a x b) := by
    funext v
    rw [Function.comp_apply, coordsToVec_apply, hill_transfer_mulVec_eq_coords]
  rw [hfun, iteratedDeriv_clm_comp coordsToVec
    ((contDiff_hillTransferCoords hW hab x).contDiffAt.of_le (by simp))]
  rfl

/-- The actual order-`j` derivative of the transfer applied to a fixed vector
is bounded in the maximum norm, uniformly on the whole real frequency line. -/
theorem norm_iteratedDeriv_hillTransfer_mulVec_le (hW : Continuous W) (hab : a ≤ b)
    {j k : ℕ} (hj : j ≤ k) (hM : hillJetMoment k W a b ≤ M)
    (u : ℝ) (x : Fin 2 → ℝ) :
    ‖iteratedDeriv j (fun v => hillTransfer v hW a b *ᵥ x) u‖ ≤
      hillTransferJetBound k M * ‖x‖ := by
  let y : ℝ × ℝ := (x 0, x 1)
  have hx : coordsToVec y = x := by
    rw [coordsToVec_apply]
    ext i
    fin_cases i <;> rfl
  rw [← hx, coordsToVec_apply, iteratedDeriv_hillTransfer_mulVec_coords hW hab,
    norm_coordsToVec, ← coordsToVec_apply, norm_coordsToVec]
  exact norm_hillTransferJet_le hW hab hj hM u y ⟨hab, le_rfl⟩

/-- The actual derivatives of the two transfers applied to a common vector
obey the degree-`k + 2` weighted Lipschitz estimate. -/
theorem norm_sub_iteratedDeriv_hillTransfer_mulVec_le (hW : Continuous W) (hZ : Continuous Z)
    (hab : a ≤ b) {j k : ℕ} (hj : j ≤ k) (hM : hillJetMoment k W a b ≤ M)
    (hZM : hillJetMoment k Z a b ≤ M) (u : ℝ) (x : Fin 2 → ℝ) :
    ‖iteratedDeriv j (fun v => hillTransfer v hW a b *ᵥ x) u -
      iteratedDeriv j (fun v => hillTransfer v hZ a b *ᵥ x) u‖ ≤
      hillTransferJetComparisonBound k M * ‖x‖ * hillJetMoment k (W - Z) a b := by
  let y : ℝ × ℝ := (x 0, x 1)
  have hx : coordsToVec y = x := by
    rw [coordsToVec_apply]
    ext i
    fin_cases i <;> rfl
  rw [← hx, coordsToVec_apply, iteratedDeriv_hillTransfer_mulVec_coords hW hab,
    iteratedDeriv_hillTransfer_mulVec_coords hZ hab, ← map_sub, norm_coordsToVec,
    ← coordsToVec_apply, norm_coordsToVec]
  exact norm_sub_hillTransferJet_le hW hZ hab hj hM hZM u y ⟨hab, le_rfl⟩

private theorem iteratedDeriv_hillTransfer_entry_eq (hW : Continuous W) (hab : a ≤ b)
    (j : ℕ) (u : ℝ) (i l : Fin 2) :
    iteratedDeriv j (fun v => hillTransfer v hW a b i l) u =
      iteratedDeriv j (fun v => hillTransfer v hW a b *ᵥ Pi.single l 1) u i := by
  let x : ℝ × ℝ := ((Pi.single l 1 : Fin 2 → ℝ) 0, (Pi.single l 1 : Fin 2 → ℝ) 1)
  have hx : ![x.1, x.2] = Pi.single l 1 := by
    ext m
    fin_cases m <;> rfl
  let F (v : ℝ) := hillTransfer v hW a b *ᵥ Pi.single l 1
  have hF : F = coordsToVec ∘ (fun v => hillTransferCoords v hW a x b) := by
    funext v
    rw [Function.comp_apply, coordsToVec_apply, ← hill_transfer_mulVec_eq_coords, hx]
  have hs : ContDiffAt ℝ j F u := by
    rw [hF]
    exact (coordsToVec.contDiff.comp ((contDiff_hillTransferCoords hW hab x).of_le
      (by simp))).contDiffAt
  have hentry : (fun v => hillTransfer v hW a b i l) =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i) ∘ F := by
    funext v
    change _ = (hillTransfer v hW a b *ᵥ Pi.single l 1) i
    rw [Matrix.mulVec_single_one]
    rfl
  rw [hentry, iteratedDeriv_clm_comp _ hs]
  rfl

private theorem norm_single_fin_two (l : Fin 2) : ‖(Pi.single l 1 : Fin 2 → ℝ)‖ = 1 := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonempty]
    intro i
    by_cases h : i = l
    · simp [h]
    · simp [Pi.single_eq_of_ne h]
  · simpa using norm_le_pi_norm (Pi.single l 1 : Fin 2 → ℝ) l

/-- Each entry of the regular transfer satisfies the same frequency-jet bound. -/
theorem abs_iteratedDeriv_hillTransfer_entry_le (hW : Continuous W) (hab : a ≤ b)
    {j k : ℕ} (hj : j ≤ k) (hM : hillJetMoment k W a b ≤ M)
    (u : ℝ) (i l : Fin 2) :
    |iteratedDeriv j (fun v => hillTransfer v hW a b i l) u| ≤ hillTransferJetBound k M := by
  rw [iteratedDeriv_hillTransfer_entry_eq hW hab, ← Real.norm_eq_abs]
  refine (norm_le_pi_norm _ i).trans ?_
  simpa only [norm_single_fin_two, mul_one] using
    norm_iteratedDeriv_hillTransfer_mulVec_le hW hab hj hM u (Pi.single l 1)

/-- Each entry satisfies the weighted Lipschitz estimate for its canonical
frequency derivatives. -/
theorem abs_sub_iteratedDeriv_hillTransfer_entry_le (hW : Continuous W) (hZ : Continuous Z)
    (hab : a ≤ b) {j k : ℕ} (hj : j ≤ k) (hM : hillJetMoment k W a b ≤ M)
    (hZM : hillJetMoment k Z a b ≤ M) (u : ℝ) (i l : Fin 2) :
    |iteratedDeriv j (fun v => hillTransfer v hW a b i l) u -
      iteratedDeriv j (fun v => hillTransfer v hZ a b i l) u| ≤
      hillTransferJetComparisonBound k M * hillJetMoment k (W - Z) a b := by
  rw [iteratedDeriv_hillTransfer_entry_eq hW hab, iteratedDeriv_hillTransfer_entry_eq hZ hab,
    ← Real.norm_eq_abs, ← Pi.sub_apply]
  refine (norm_le_pi_norm _ i).trans ?_
  simpa only [norm_single_fin_two, mul_one] using
    norm_sub_iteratedDeriv_hillTransfer_mulVec_le hW hZ hab hj hM hZM u (Pi.single l 1)

private theorem hillJetMoment_congr (k : ℕ) (hab : a ≤ b) (h : EqOn W Z (Icc a b)) :
    hillJetMoment k W a b = hillJetMoment k Z a b := by
  unfold hillJetMoment
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  intro t ht
  simp only [h ht]

private theorem eqOn_intervalExtension (hab : a ≤ b) :
    EqOn (IccExtend hab ((Icc a b).domRestrict W)) W (Icc a b) :=
  fun _ ht => IccExtend_of_mem hab _ ht

/-- The regular Hill transfer for a potential continuous on the traversed
interval. The defining global extension is constant on each exterior ray. -/
noncomputable def hillTransferOn (u : ℝ) (hab : a ≤ b) (hW : ContinuousOn W (Icc a b)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  hillTransfer u (hW.domRestrict.Icc_extend' (h := hab)) a b

/-- The interval transfer agrees with the original transfer for a globally
continuous potential. -/
theorem hillTransferOn_eq_hillTransfer (u : ℝ) (hab : a ≤ b) (hW : Continuous W) :
    hillTransferOn u hab hW.continuousOn = hillTransfer u hW a b := by
  unfold hillTransferOn
  exact hill_transfer_eq_of_eqOn _ hW hab (eqOn_intervalExtension hab)

/-- The derivative bound for a potential continuous on the traversed interval. -/
theorem norm_iteratedDeriv_hillTransferOn_mulVec_le (hab : a ≤ b)
    (hW : ContinuousOn W (Icc a b)) {j k : ℕ} (hj : j ≤ k)
    (hM : hillJetMoment k W a b ≤ M) (u : ℝ) (x : Fin 2 → ℝ) :
    ‖iteratedDeriv j (fun v => hillTransferOn v hab hW *ᵥ x) u‖ ≤
      hillTransferJetBound k M * ‖x‖ := by
  unfold hillTransferOn
  apply norm_iteratedDeriv_hillTransfer_mulVec_le _ hab hj
  rwa [hillJetMoment_congr k hab (eqOn_intervalExtension hab)]

/-- The derivative difference bound for two potentials continuous on the
traversed interval, using only their moments on that interval. -/
theorem norm_sub_iteratedDeriv_hillTransferOn_mulVec_le (hab : a ≤ b)
    (hW : ContinuousOn W (Icc a b)) (hZ : ContinuousOn Z (Icc a b))
    {j k : ℕ} (hj : j ≤ k) (hM : hillJetMoment k W a b ≤ M)
    (hZM : hillJetMoment k Z a b ≤ M) (u : ℝ) (x : Fin 2 → ℝ) :
    ‖iteratedDeriv j (fun v => hillTransferOn v hab hW *ᵥ x) u -
      iteratedDeriv j (fun v => hillTransferOn v hab hZ *ᵥ x) u‖ ≤
      hillTransferJetComparisonBound k M * ‖x‖ * hillJetMoment k (W - Z) a b := by
  unfold hillTransferOn
  have hWe := eqOn_intervalExtension (W := W) hab
  have hZe := eqOn_intervalExtension (W := Z) hab
  refine (norm_sub_iteratedDeriv_hillTransfer_mulVec_le (M := M) _ _ hab hj ?_ ?_ u x).trans_eq ?_
  · rwa [hillJetMoment_congr k hab hWe]
  · rwa [hillJetMoment_congr k hab hZe]
  · congr 1
    exact hillJetMoment_congr k hab (fun _ ht => congrArg₂ (· - ·) (hWe ht) (hZe ht))

/-- The entrywise derivative bound under interval continuity. -/
theorem abs_iteratedDeriv_hillTransferOn_entry_le (hab : a ≤ b)
    (hW : ContinuousOn W (Icc a b)) {j k : ℕ} (hj : j ≤ k)
    (hM : hillJetMoment k W a b ≤ M) (u : ℝ) (i l : Fin 2) :
    |iteratedDeriv j (fun v => hillTransferOn v hab hW i l) u| ≤ hillTransferJetBound k M := by
  unfold hillTransferOn
  apply abs_iteratedDeriv_hillTransfer_entry_le _ hab hj
  rwa [hillJetMoment_congr k hab (eqOn_intervalExtension hab)]

/-- The entrywise derivative difference bound under interval continuity. -/
theorem abs_sub_iteratedDeriv_hillTransferOn_entry_le (hab : a ≤ b)
    (hW : ContinuousOn W (Icc a b)) (hZ : ContinuousOn Z (Icc a b))
    {j k : ℕ} (hj : j ≤ k) (hM : hillJetMoment k W a b ≤ M)
    (hZM : hillJetMoment k Z a b ≤ M) (u : ℝ) (i l : Fin 2) :
    |iteratedDeriv j (fun v => hillTransferOn v hab hW i l) u -
      iteratedDeriv j (fun v => hillTransferOn v hab hZ i l) u| ≤
      hillTransferJetComparisonBound k M * hillJetMoment k (W - Z) a b := by
  unfold hillTransferOn
  have hWe := eqOn_intervalExtension (W := W) hab
  have hZe := eqOn_intervalExtension (W := Z) hab
  refine (abs_sub_iteratedDeriv_hillTransfer_entry_le (M := M) _ _ hab hj ?_ ?_ u i l).trans_eq ?_
  · rwa [hillJetMoment_congr k hab hWe]
  · rwa [hillJetMoment_congr k hab hZe]
  · congr 1
    exact hillJetMoment_congr k hab (fun _ ht => congrArg₂ (· - ·) (hWe ht) (hZe ht))

/-- Any globally continuous extension of the interval potential gives the same
regular Hill transfer at every real frequency. -/
theorem hillTransferOn_eq_hillTransfer_of_eqOn (u : ℝ) (hab : a ≤ b)
    (hW : ContinuousOn W (Icc a b)) (hZ : Continuous Z) (h : EqOn W Z (Icc a b)) :
    hillTransferOn u hab hW = hillTransfer u hZ a b := by
  unfold hillTransferOn
  exact hill_transfer_eq_of_eqOn _ hZ hab ((eqOn_intervalExtension hab).trans h)

/-- A common constant depending only on `k` and `M` bounds both transfers
and their difference for all derivative orders through `k` and all real frequencies. -/
theorem exists_hillTransferOn_jet_bounds (k : ℕ) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a b : ℝ} (hab : a ≤ b) {W Z : ℝ → ℝ}
        (hW : ContinuousOn W (Icc a b)) (hZ : ContinuousOn Z (Icc a b)),
        hillJetMoment k W a b ≤ M → hillJetMoment k Z a b ≤ M →
        ∀ j ≤ k, ∀ u : ℝ, ∀ x : Fin 2 → ℝ,
          ‖iteratedDeriv j (fun v => hillTransferOn v hab hW *ᵥ x) u‖ ≤ C * ‖x‖ ∧
          ‖iteratedDeriv j (fun v => hillTransferOn v hab hZ *ᵥ x) u‖ ≤ C * ‖x‖ ∧
          ‖iteratedDeriv j (fun v => hillTransferOn v hab hW *ᵥ x) u -
            iteratedDeriv j (fun v => hillTransferOn v hab hZ *ᵥ x) u‖ ≤
              C * ‖x‖ * hillJetMoment k (W - Z) a b := by
  let C := max 0 (max (hillTransferJetBound k M) (hillTransferJetComparisonBound k M))
  have hC : 0 ≤ C := le_max_left _ _
  have hg : hillTransferJetBound k M ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hd : hillTransferJetComparisonBound k M ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, hC, ?_⟩
  intro a b hab W Z hW hZ hM hZM j hj u x
  have hx := mul_le_mul_of_nonneg_right hg (norm_nonneg x)
  exact ⟨(norm_iteratedDeriv_hillTransferOn_mulVec_le hab hW hj hM u x).trans hx,
    (norm_iteratedDeriv_hillTransferOn_mulVec_le hab hZ hj hZM u x).trans hx,
    (norm_sub_iteratedDeriv_hillTransferOn_mulVec_le hab hW hZ hj hM hZM u x).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (norm_nonneg x))
        (hillJetMoment_nonneg k (W - Z) hab))⟩

end NLW
