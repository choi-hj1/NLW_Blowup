module

public import NLW.Acoustic.GraphJoinLimitBalance
public import NLW.Scalar.LogBandCurrentDefect

import all NLW.Scalar.NarrowActualWeyl
import NLW.Scalar.HighSignedGenerator
import all NLW.Scalar.HighSignedReconstruction

import all NLW.Scalar.NarrowWindowComposition

/-! # Operator bounds and smooth localization for the graph-join band current

The moving top and the differentiated edges are estimated as actual Weyl
operators. Smooth localization of a transport law introduces a flux term;
multiplication by a cutoff is not restriction of the transport law.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform InnerProductSpace Matrix Matrix.Norms.Elementwise Topology

namespace NLW

local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ
local notation "PairL²" => PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (volume : Measure Space))
local notation "Op" => PairL² →L[ℂ] PairL²

/-- The Fourier representative of a narrow-window symbol uses exactly the high signed shift measure
after the frequency dilation. This includes the exterior atom, not just the compact Fourier part.
Paper: Section 8.9. -/
theorem graph_join_weylFourierOp_narrowWindowEntryAmplitude
    (q : Space → Space → ℂ) (y₀ : Space) (H : ℝ) (u : Space → ℂ) (x : Space) :
    let c := 2 * Real.pi
    let A := highSignedShiftAmplitude (fun ξ ↦ q y₀ (H • ξ))
      (fun y ξ ↦ q y (H • ξ) - q y₀ (H • ξ))
    weylFourierOp highSignedShiftMeasure A (fun ξ ↦ u (c⁻¹ • ξ)) (c • x) =
      weylFourierOp ((volume : Measure Space) + Measure.dirac 0) (narrowWindowEntryAmplitude q y₀ H) u x := by
  intro c A
  let p (ξ : Space) := q y₀ (H • ξ)
  let a (y ξ : Space) := q y (H • ξ) - q y₀ (H • ξ)
  let w (z : Space) := (japaneseBracket z ^ (12 : ℕ))⁻¹
  have hw (z : Space) : 0 < w z := inv_pos.mpr (pow_pos (japaneseBracket_pos z) _)
  have hw' (z : Space) : ENNReal.ofReal (w z) = signedShiftWeight z := by
    rw [ENNReal.ofReal_eq_coe_nnreal (hw z).le]
    congr 1
  have hwm : Measurable w := (lipschitzWith_japaneseBracket.continuous.measurable.pow_const 12).inv
  have hmeasure : signedAtomShiftMeasure.withDensity (fun z ↦ ENNReal.ofReal (w z)) =
      highSignedShiftMeasure := by
    rw [signedAtomShiftMeasure, withDensity_add_measure, dirac_withDensity]
    have hzero : ENNReal.ofReal (w 0) = 1 := by simp [w, japaneseBracket]
    simp only [hzero, one_smul, hw', highSignedShiftMeasure]
  have hA : A = fun z ξ ↦ signedAtomShiftAmplitude p a z ξ / (w z : ℂ) := by
    funext z ξ
    simp only [A, p, a, highSignedShiftAmplitude, w, Complex.real_smul, Complex.ofReal_inv,
      div_inv_eq_mul]
    exact mul_comm ..
  have hc : 0 < c := mul_pos (by norm_num) Real.pi_pos
  let e := Homeomorph.smulOfNeZero (α := Space) c hc.ne'
  have hem : MeasurableEmbedding e := e.toMeasurableEquiv.measurableEmbedding
  have hmap : ((volume : Measure Space) + Measure.dirac 0).map e = signedAtomShiftMeasure := by
    rw [Measure.map_add _ _ hem.measurable, Measure.map_dirac' hem.measurable]
    change radianShiftMeasure + Measure.dirac (c • (0 : Space)) = _
    rw [smul_zero, signedAtomShiftMeasure, add_comm]
  let : SFinite signedAtomShiftMeasure := hmap ▸ inferInstanceAs
    (SFinite (((volume : Measure Space) + Measure.dirac 0).map e))
  rw [hA, ← hmeasure, weylFourierOp_withDensity_div hwm hw]
  rw [weylFourierOp, ← hmap, hem.integral_map, weylFourierOp]
  apply integral_congr_ae
  exact .of_forall fun z ↦ by
    change signedAtomShiftAmplitude p a (c • z) (c • x - (1 / 2 : ℝ) • (c • z)) *
      u (c⁻¹ • (c • x - c • z)) = _
    rw [← smul_sub, inv_smul_smul₀ hc.ne', smul_comm (1 / 2 : ℝ) c, ← smul_sub]
    congr 1
    simp only [signedAtomShiftAmplitude, narrowWindowEntryAmplitude, smul_eq_zero, hc.ne',
      false_or, p, a]
    change (if z = 0 then q y₀ (H • (c • (x - (1 / 2 : ℝ) • z))) else _) = _
    rw [show (2 * Real.pi : ℝ) = c from rfl, inv_smul_smul₀ hc.ne']
    simp only [windowSpatialFourier, smul_smul, mul_comm H c]

/-- Row identification for an actual narrow-window Weyl representative, in
 the radian shift convention of the finite-scale signed equations. -/
theorem graph_join_narrowWindow_fourier_row_radian
    {K : Set Space} (hK : IsCompact K) {q : Space → Space → Mat₂} {y₀ : Space} {H L : ℝ}
    (hH : 0 < H) (hj : NarrowWindowSymbolJets K y₀ L q)
    {W : Op} (hW : RepresentsNarrowWindowWeyl y₀ H q W) (u : PairL²) (i : Fin 2) :
    (𝓕 ((W u) i) : Lp ℂ 2 (volume : Measure Space)) =ᵐ[volume] fun x ↦
      ∑ j, weylFourierOp highSignedShiftMeasure
        (highSignedShiftAmplitude (fun ξ ↦ q y₀ (H • ξ) i j)
          (fun y ξ ↦ q y (H • ξ) i j - q y₀ (H • ξ) i j))
        (fun ξ ↦ (𝓕 (u j) : Lp ℂ 2 (volume : Measure Space)) ((2 * Real.pi : ℝ)⁻¹ • ξ))
        ((2 * Real.pi) • x) := by
  filter_upwards [narrowWindow_matrix_row_ae hK hH hj.contDiff hj.norm_iteratedFDeriv_le
    hj.eq_exterior hW u i] with x hx
  refine hx.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  exact (graph_join_weylFourierOp_narrowWindowEntryAmplitude (fun y z ↦ q y z i j) y₀ H _ x).symm

private theorem norm_matrix_action_le_of_entry_le {A : Mat₂} {B : ℝ}
    (hB : 0 ≤ B) (hA : ∀ i j, ‖A i j‖ ≤ B) :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A‖ ≤ 2 * B := by
  rw [Matrix.l2_opNorm_toEuclideanCLM]
  have h := Matrix.l2_opNorm_le_sqrt_card_mul_norm A
  have hcard : Real.sqrt ((Fintype.card (Fin 2) : ℝ) * Fintype.card (Fin 2)) = 2 := by
    rw [show (Fintype.card (Fin 2) : ℝ) = 2 by norm_num, ← pow_two, Real.sqrt_sq zero_le_two]
  rw [hcard] at h
  exact h.trans (mul_le_mul_of_nonneg_left ((Matrix.norm_le_iff hB).2 hA) zero_le_two)

/-- The top symbol in Section 8.9, evaluated with the active set frozen at a reference scale. -/
@[expose] def graphJoinLogBandTop (s : Finset ℕ) (F φ : ℝ → ℝ) (n w : ℕ → ℝ)
    (a H δ : ℝ) (k Q : Space → Space → ℝ) (y z : Space) : Mat₂ :=
  let N := Real.log (1 / H) / a
  ((∑ j ∈ s, deriv φ (n j / N) * (-(n j * (δ / a)) / N ^ 2) *
      (logBandWeight F n w j (k y z) * Q y ((n j)⁻¹ • z)) : ℝ) : ℂ) • hillCurrentMatrix

private theorem norm_hillCurrentMatrix_entry_le_one (i j : Fin 2) :
    ‖hillCurrentMatrix i j‖ ≤ 1 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [hillCurrentMatrix, norm_div, norm_mul, Complex.norm_I]

/-- Section 8.9: actual operator estimate for the differentiated logarithmic top cutoff. The jet
 budget is used only in the semiclassical error, not in the inverse-logarithmic principal bound. -/
theorem exists_graph_join_logBand_top_operator_bound
    {K : Set Space} (hK : IsCompact K) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C ≥ (0 : ℝ), ∀ (s : Finset ℕ) {F φ : ℝ → ℝ} {n w : ℕ → ℝ}
      {a H δ b D M : ℝ} {k Q : Space → Space → ℝ} {y₀ : Space} {T : Op},
      0 < a → 0 < H → H < 1 → (∀ j ∈ s, 0 ≤ n j) →
      0 ≤ b → 0 ≤ D → 0 ≤ M → (∀ y z, |Q y z| ≤ M) →
      (∀ u ≥ b, φ u = 0) → (∀ u, |deriv φ u| ≤ D) →
      (∀ u, 0 ≤ F u) → (∀ u, F u ≤ 1) →
      (∀ u ≤ -1, F u = 0) → (∀ u ≥ 1, F u = 1) →
      (∀ j, 0 < w j) → (∀ j, n j + w j ≤ n (j + 1) - w (j + 1)) →
      let q := graphJoinLogBandTop s F φ n w a H δ k Q
      NarrowWindowSymbolJets K y₀ (L * H ^ (-(1 / 100 : ℝ))) q →
      RepresentsNarrowWindowWeyl y₀ H q T →
      ‖T‖ ≤ 2 * (D * (b * |δ / a|) / (Real.log (1 / H) / a) * M) +
        C * H ^ (1 - 1 / 100 : ℝ) := by
  obtain ⟨C, hC, hquant⟩ := exists_narrowWindow_weyl_of_jets hK hL
  refine ⟨C, hC, ?_⟩
  intro s F φ n w a H δ b D M k Q y₀ T ha hH hH₁ hn hb hD hM hQ hφ hd hF₀ hF₁ hl hr hw ho q hq hT
  have hN : 0 < Real.log (1 / H) / a :=
    div_pos (Real.log_pos ((lt_div_iff₀ hH).2 (by simpa))) ha
  have hpoint y z := abs_graph_join_logBand_top_le s (δ := δ) (k := k y z)
    (Q := fun j ↦ Q y ((n j)⁻¹ • z)) ha hH hH₁ hn hb hD hM (fun j _ ↦ hQ _ _) hφ hd
    hF₀ hF₁ hl hr hw ho
  let P := D * (b * |δ / a|) / (Real.log (1 / H) / a) * M
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  obtain ⟨W, hW, hnW, _⟩ := hquant (M := 2 * P) hH hq.contDiff
    hq.norm_iteratedFDeriv_le hq.eq_exterior
    (fun y z ↦ norm_matrix_action_le_of_entry_le hP (fun i j ↦ by
      have hp := hpoint y z
      dsimp only at hp
      simp only [q, graphJoinLogBandTop, Matrix.smul_apply, smul_eq_mul,
        norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) (norm_hillCurrentMatrix_entry_le_one i j)).trans hp))
  rw [hT.unique (show RepresentsNarrowWindowWeyl y₀ H q W from hW)]
  exact hnW

/-- The spatial Weyl estimate for the differentiated band edge in Section 8.9. Given the pointwise
factorization, the bounded quotient and the composition error are obtained from a common jet budget.
No bound on the length of the active prefix is used here. -/
theorem exists_graph_join_logBand_edge_operator_bounds
    {K : Set Space} (hK : IsCompact K) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ {r q e : Space → Space → Mat₂} {y₀ : Space} {H B : ℝ} {Q T : Op},
      0 < H → 0 ≤ B → (∀ y z i j, ‖r y z i j‖ ≤ B) →
      (∀ y z, e y z = r y z * q y z) →
      NarrowWindowSymbolJets K y₀ (L * H ^ (-(1 / 100 : ℝ))) r →
      NarrowWindowSymbolJets K y₀ (L * H ^ (-(1 / 100 : ℝ))) q →
      RepresentsNarrowWindowWeyl y₀ H q Q → RepresentsNarrowWindowWeyl y₀ H e T →
      ∃ R : Op, RepresentsNarrowWindowWeyl y₀ H r R ∧
        ‖R‖ ≤ 2 * B + C₁ * H ^ (1 - 1 / 100 : ℝ) ∧
        ‖T - R.comp Q‖ ≤ C₂ * H ^ (1 - 2 / 100 : ℝ) := by
  obtain ⟨C₁, hC₁, hquant⟩ := exists_narrowWindow_weyl_of_jets hK hL
  obtain ⟨C₂, hC₂, hprod⟩ := exists_narrowWindow_matrix_weyl_product hK hL hL
  refine ⟨C₁, C₂, hC₁, hC₂, ?_⟩
  intro r q e y₀ H B Q T hH hB hb he hr hq hQ hT
  obtain ⟨R, hR, hRn, _⟩ := hquant hH hr.contDiff hr.norm_iteratedFDeriv_le hr.eq_exterior
    (fun y z ↦ norm_matrix_action_le_of_entry_le hB (hb y z))
  obtain ⟨R', Q', E, hR', hQ', hE, hbound⟩ := hprod hH hr.contDiff hq.contDiff
    hr.norm_iteratedFDeriv_le hq.norm_iteratedFDeriv_le hr.eq_exterior hq.eq_exterior
  have he' : e = fun y z ↦ r y z * q y z := funext fun y ↦ funext (he y)
  have hE' : RepresentsNarrowWindowWeyl y₀ H e E := he'.symm ▸ hE
  have hReq := RepresentsNarrowWindowWeyl.unique (q := r) (H := H) (y₀ := y₀) hR hR'
  have hQeq := hQ.unique (show RepresentsNarrowWindowWeyl y₀ H q Q' from hQ')
  have hTeq := hT.unique hE'
  rw [← hReq, ← hQeq, ← hTeq, norm_sub_rev] at hbound
  exact ⟨R, hR, hRn, hbound⟩

/-- First ordered symbol of the cut Hill current. -/
@[expose] def graphJoinRapidFirst (q k χ : Space → Space → ℝ) (V : ℝ) (y z : Space) : Mat₂ :=
  let f := (1 / (2 * Complex.I)) • narrowWindowOrderedBracket
    (fun x ξ ↦ q x ξ • hillCurrentMatrix)
    (fun x ξ ↦ χ x ξ • complexScaledHillGenerator (k x ξ) V) y z
  fᴴ + f

private theorem graphJoinRapidFirst_sub_eq
    {q k χ : Space → Space → ℝ} {V : ℝ} {y z : Space}
    (hq : DifferentiableAt ℝ (Function.uncurry q) (y, z))
    (hk : DifferentiableAt ℝ (Function.uncurry k) (y, z)) (hk₀ : k y z ≠ 0)
    (hloc : (Function.uncurry χ =ᶠ[𝓝 (y, z)] fun _ ↦ 1) ∨
      (Function.uncurry q =ᶠ[𝓝 (y, z)] fun _ ↦ 0)) :
    graphJoinRapidFirst q k χ V y z - graphJoinRapidFirst q k χ 0 y z =
      !![((-logBandRadialBracket (fun p ↦ V / k p.1 p.2) (Function.uncurry q) (y, z) / 2 : ℝ) : ℂ),
        0; 0, 0] := by
  unfold graphJoinRapidFirst
  rw [logBand_current_ordered_bracket_eq (V := V) hq hk hk₀ hloc,
    logBand_current_ordered_bracket_eq (V := 0) hq hk hk₀ hloc]
  rw [← smul_neg, ← smul_neg, neg_hillCurrentFrequencySymbol_eq_free_add hk₀,
    neg_hillCurrentFrequencySymbol_eq_free_add hk₀]
  have hr := logBandRadialBracket_window («ω» := fun _ ↦ (1 : ℝ)) (V := V) hk hk₀
    (differentiableAt_const _) hq
  simp only [one_mul] at hr
  change logBandRadialBracket (fun p ↦ V / k p.1 p.2) (Function.uncurry q) (y, z) = _ at hr
  rw [hr]
  simp only [logBandRadialBracket, Function.uncurry, smul_add, add_sub_add_left_eq_sub]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.sub_apply, Complex.real_smul, Complex.ofReal_div]; ring

/-- Section 8.9: quantized rapid part of the narrow-band Hill current. Subtract the two cut
generators (with and without potential) before taking the sharp symbol norm. The radial bracket
bound can come from `abs_graph_join_logBand_symbol_rapid_bracket_le`; it is not a bound on the
derivatives of the shrinking band windows. -/
theorem exists_graph_join_logBand_rapid_operator_bound
    {K : Set Space} (hK : IsCompact K) {L M N : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hN : 0 ≤ N) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
      ∀ {q k χ : Space → Space → ℝ} {H V B : ℝ} {y₀ : Space} {W A A₀ : Op},
      y₀ ∉ K → 0 < H → 0 ≤ B →
      (∀ y z, q y z ≠ 0 → χ y z = 1) →
      (∀ y z, DifferentiableAt ℝ (Function.uncurry q) (y, z)) →
      (∀ y z, DifferentiableAt ℝ (Function.uncurry k) (y, z)) →
      (∀ y z, k y z ≠ 0) →
      (∀ y z, (Function.uncurry χ =ᶠ[𝓝 (y, z)] fun _ ↦ 1) ∨
        (Function.uncurry q =ᶠ[𝓝 (y, z)] fun _ ↦ 0)) →
      (∀ y z, |logBandRadialBracket (fun p ↦ V / k p.1 p.2) (Function.uncurry q) (y, z)| ≤ B) →
      let s := fun y z ↦ q y z • hillCurrentMatrix
      let g (v : ℝ) := fun y z ↦ χ y z • complexScaledHillGenerator (k y z) v
      (∀ i j, ContDiff ℝ 12 (fun t : Space × Space ↦ s t.1 t.2 i j)) →
      (∀ v ∈ ({V, 0} : Set ℝ), ∀ i j, ContDiff ℝ 12 (fun t : Space × Space ↦ g v t.1 t.2 i j)) →
      (∀ n ≤ 12, ∀ t i j, ‖iteratedFDeriv ℝ n (fun x : Space × Space ↦ s x.1 x.2 i j) t‖ ≤
        L * H ^ (-(1 / 100 : ℝ))) →
      (∀ v ∈ ({V, 0} : Set ℝ), ∀ n ≤ 12, ∀ t i j,
        ‖iteratedFDeriv ℝ n (fun x : Space × Space ↦ g v x.1 x.2 i j) t‖ ≤ M * H ^ (-(1 / 100 : ℝ))) →
      (∀ y ∉ K, ∀ z, s y z = s y₀ z) → (∀ v y, y ∉ K → ∀ z, g v y z = g v y₀ z) →
      RepresentsNarrowWindowWeyl y₀ H s W → RepresentsNarrowWindowWeyl y₀ H (g V) A →
      RepresentsNarrowWindowWeyl y₀ H (g 0) A₀ →
      (∀ v ∈ ({V, 0} : Set ℝ), NarrowWindowSymbolJets K y₀ (N * H ^ (-(1 / 100 : ℝ)))
        (graphJoinRapidFirst q k χ v)) →
      ‖H⁻¹ • ((A.adjoint.comp W + W.comp A) - (A₀.adjoint.comp W + W.comp A₀))‖ ≤
        B + C * H ^ (1 - 1 / 100 : ℝ) + D * H ^ (1 - 2 / 100 : ℝ) := by
  obtain ⟨D, hD, hord⟩ := exists_logBand_hill_current_ordered_defect hK hL hM
  obtain ⟨C, hC, hnorm⟩ := exists_narrowWindow_weyl_of_jets hK (show 0 ≤ N + N by positivity)
  refine ⟨C, 2 * D, hC, by positivity, ?_⟩
  intro q k χ H V B y₀ W A A₀ hy₀ hH hB hχ hq hk hk₀ hloc hb s g hs hg hsJ hgJ hse hge hW hA hA₀ hj
  have hv : V ∈ ({V, 0} : Set ℝ) := by simp
  have hz : 0 ∈ ({V, 0} : Set ℝ) := by simp
  obtain ⟨P, hP, hPn⟩ := hord (V := V) hy₀ hH hχ hs (hg V hv) hsJ (hgJ V hv) hse (hge V) hW hA
  obtain ⟨P₀, hP₀, hP₀n⟩ := hord (V := 0) hy₀ hH hχ hs (hg 0 hz) hsJ (hgJ 0 hz) hse (hge 0) hW hA₀
  change RepresentsNarrowWindowWeyl y₀ H (graphJoinRapidFirst q k χ V) P at hP
  change RepresentsNarrowWindowWeyl y₀ H (graphJoinRapidFirst q k χ 0) P₀ at hP₀
  have hsub := hP.sub_smul hK (hj V hv) (hj 0 hz) hP₀ (1 : ℂ)
  have hjet := (hj V hv).sub_smul (hj 0 hz) (1 : ℂ)
  simp only [norm_one, one_smul, one_mul, ← add_mul] at hsub hjet
  obtain ⟨R, hR, hRn, _⟩ := hnorm (M := B) hH hjet.contDiff hjet.norm_iteratedFDeriv_le hjet.eq_exterior
    (fun y z ↦ by
      rw [show B = 2 * (B / 2) by ring]
      apply norm_matrix_action_le_of_entry_le (by positivity)
      rw [graphJoinRapidFirst_sub_eq (hq y z) (hk y z) (hk₀ y z) (hloc y z)]
      intro i j
      have hp := div_le_div_of_nonneg_right (hb y z) (show (0 : ℝ) ≤ 2 by norm_num)
      fin_cases i <;> fin_cases j
      · change ‖((-logBandRadialBracket (fun p ↦ V / k p.1 p.2)
            (Function.uncurry q) (y, z) / 2 : ℝ) : ℂ)‖ ≤ B / 2
        rwa [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg,
          abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
      all_goals
        change ‖(0 : ℂ)‖ ≤ B / 2
        simpa only [norm_zero] using div_nonneg hB (zero_le_two : (0 : ℝ) ≤ 2))
  have heq : P - P₀ = R := hsub.unique (show RepresentsNarrowWindowWeyl y₀ H _ R from hR)
  rw [smul_sub]
  calc
    _ ≤ ‖(H⁻¹ • (A.adjoint.comp W + W.comp A) - P) -
        (H⁻¹ • (A₀.adjoint.comp W + W.comp A₀) - P₀)‖ + ‖P - P₀‖ := by
      convert norm_add_le ((H⁻¹ • (A.adjoint.comp W + W.comp A) - P) -
        (H⁻¹ • (A₀.adjoint.comp W + W.comp A₀) - P₀)) (P - P₀) using 2; abel
    _ ≤ _ := by
      rw [heq]
      have hb' := add_le_add ((norm_sub_le _ _).trans (add_le_add hPn hP₀n)) hRn
      convert hb' using 1
      ring

/-- Smooth localization of a scalar transport identity has a flux through the cutoff. This is the
term that must be controlled before taking an indicator limit. In Section 8.10 the derivative of
each cutoff is supported where the measures vanish. -/
theorem integral_graph_join_smooth_localization
    {d : ℕ} {μ : Measure (Fin d → ℝ)} {v : (Fin d → ℝ) → (Fin d → ℝ)}
    {c f χ : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (hχ : ContDiff ℝ ∞ χ)
    (hstat : ∀ g : (Fin d → ℝ) → ℝ, ContDiff ℝ ∞ g →
      (∫ x, fderiv ℝ g x (v x) + c x * g x ∂μ) = 0)
    (hbulk : Integrable (fun x ↦ χ x * (fderiv ℝ f x (v x) + c x * f x)) μ)
    (hflux : Integrable (fun x ↦ f x * fderiv ℝ χ x (v x)) μ) :
    (∫ x, χ x * (fderiv ℝ f x (v x) + c x * f x) ∂μ) =
      -(∫ x, f x * fderiv ℝ χ x (v x) ∂μ) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← integral_add hbulk hflux]
  convert hstat (χ * f) (hχ.mul hf) using 1
  apply integral_congr_ae
  exact .of_forall fun x ↦ by
    have hD := ((hχ.differentiable (by simp) x).hasFDerivAt.mul
      (hf.differentiable (by simp) x).hasFDerivAt).fderiv
    change χ x * (fderiv ℝ f x (v x) + c x * f x) + f x * fderiv ℝ χ x (v x) =
      fderiv ℝ (χ * f) x (v x) + c x * (χ x * f x)
    rw [hD]
    change _ = χ x * fderiv ℝ f x (v x) + f x * fderiv ℝ χ x (v x) + c x * (χ x * f x)
    ring

/-- The inverse local log is dominated by the inverse reference log on each slab. Thus the quantized
top bound still gives a vanishing pairing when the lengths of the slabs are unbounded. Paper:
Section 8.9. -/
theorem tendsto_graph_join_logBand_top_pairing_of_operator_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {a b h : ℕ → ℝ} {H : ℕ → ℝ → ℝ} {α A C M : ℝ}
    {Z : ℕ → ℝ → E} {T : ℕ → ℝ → E →L[ℂ] E}
    (hab : ∀ n, a n ≤ b n) (hh : Tendsto h atTop (𝓝 0))
    (hh₀ : ∀ n, 0 < h n) (hh₁ : ∀ n, h n < 1) (hα : 0 < α)
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hH : ∀ n t, t ∈ Ioc (a n) (b n) → 0 < H n t ∧ H n t ≤ h n)
    (hZ : ∀ n, MemLp (Z n) 2 (volume.restrict (Ioc (a n) (b n))))
    (hT : ∀ n, AEStronglyMeasurable (fun t ↦ T n t (Z n t)) (volume.restrict (Ioc (a n) (b n))))
    (hM : ∀ n, (∫ t in Ioc (a n) (b n), ‖Z n t‖ ^ 2) ≤ M)
    (hbound : ∀ n t, t ∈ Ioc (a n) (b n) →
      ‖T n t‖ ≤ A * (Real.log (1 / H n t) / α)⁻¹ + C * H n t ^ (1 - 1 / 100 : ℝ)) :
    Tendsto (fun n ↦ ∫ t in a n..b n, ⟪Z n t, T n t (Z n t)⟫_ℂ) atTop (𝓝 0) := by
  let ε n := A * (Real.log (1 / h n) / α)⁻¹ + C * h n ^ (1 - 1 / 100 : ℝ)
  have hpos (n : ℕ) : 0 < Real.log (1 / h n) / α :=
    div_pos (Real.log_pos ((lt_div_iff₀ (hh₀ n)).2 (by simpa using hh₁ n))) hα
  have hwin := tendsto_logBand_inv_window
    (tendsto_nhdsWithin_iff.mpr ⟨hh, .of_forall hh₀⟩) hα
  have hpow := (Real.continuousAt_rpow_const 0 (1 - 1 / 100) (Or.inr (by norm_num))).tendsto.comp hh
  rw [show (0 : ℝ) ^ (1 - 1 / 100 : ℝ) = 0 from Real.zero_rpow (by norm_num)] at hpow
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, Function.comp_apply, mul_zero, add_zero] using (hwin.const_mul A).add (hpow.const_mul C)
  refine tendsto_logBand_small_operator_pairing hab hZ hT hM hε
    (fun n ↦ add_nonneg (mul_nonneg hA (inv_nonneg.mpr (hpos n).le))
      (mul_nonneg hC (Real.rpow_nonneg (hh₀ n).le _))) (fun n t ht ↦ (hbound n t ht).trans ?_)
  obtain ⟨ht₀, hth⟩ := hH n t ht
  have hl : Real.log (1 / h n) / α ≤ Real.log (1 / H n t) / α :=
    div_le_div_of_nonneg_right (Real.log_le_log (one_div_pos.mpr (hh₀ n))
      (one_div_le_one_div_of_le ht₀ hth)) hα.le
  exact add_le_add (mul_le_mul_of_nonneg_left ((inv_le_inv₀ ((hpos n).trans_le hl) (hpos n)).2 hl) hA)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht₀.le hth (by norm_num)) hC)

/-- If smooth cutoffs approximate a measurable region, the localized current is the negative limit
of the cutoff fluxes. In particular an indicator readout by dominated convergence alone does not
prove stationarity on the region. In Section 8.10 the derivative of each cutoff is supported where
the measures vanish. -/
theorem tendsto_graph_join_cutoff_flux
    {d : ℕ} {μ : Measure (Fin d → ℝ)} {v : (Fin d → ℝ) → (Fin d → ℝ)}
    {c f : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)} (hD : MeasurableSet D)
    {χ : ℕ → (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (hχ : ∀ J, ContDiff ℝ ∞ (χ J))
    (hstat : ∀ g : (Fin d → ℝ) → ℝ, ContDiff ℝ ∞ g →
      (∫ x, fderiv ℝ g x (v x) + c x * g x ∂μ) = 0)
    (hχ₁ : ∀ J x, ‖χ J x‖ ≤ 1)
    (hχlim : ∀ᵐ x ∂μ, Tendsto (fun J ↦ χ J x) atTop (𝓝 (D.indicator (fun _ ↦ (1 : ℝ)) x)))
    (hbulk : Integrable (fun x ↦ fderiv ℝ f x (v x) + c x * f x) μ)
    (hflux : ∀ J, Integrable (fun x ↦ f x * fderiv ℝ (χ J) x (v x)) μ) :
    Tendsto (fun J ↦ -(∫ x, f x * fderiv ℝ (χ J) x (v x) ∂μ)) atTop
      (𝓝 (∫ x in D, fderiv ℝ f x (v x) + c x * f x ∂μ)) := by
  let F := fun x ↦ fderiv ℝ f x (v x) + c x * f x
  have hm (J : ℕ) : AEStronglyMeasurable (fun x ↦ χ J x * F x) μ :=
    (hχ J).continuous.aestronglyMeasurable.mul hbulk.aestronglyMeasurable
  have hb (J : ℕ) : ∀ᵐ x ∂μ, ‖χ J x * F x‖ ≤ ‖F x‖ := .of_forall fun x ↦ by
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hχ₁ J x) (norm_nonneg (F x))
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun J ↦ χ J x * F x) atTop (𝓝 (D.indicator F x)) := by
    filter_upwards [hχlim] with x hx
    have he : D.indicator F x = D.indicator (fun _ ↦ (1 : ℝ)) x * F x := by
      by_cases hd : x ∈ D <;> simp [hd]
    rw [he]
    exact hx.mul_const (F x)
  have hl := tendsto_integral_of_dominated_convergence (fun x ↦ ‖F x‖) hm hbulk.norm hb hlim
  rw [integral_indicator hD] at hl
  refine hl.congr fun J ↦ ?_
  exact integral_graph_join_smooth_localization hf (hχ J) hstat (hbulk.norm.mono' (hm J) (hb J)) (hflux J)

end NLW
