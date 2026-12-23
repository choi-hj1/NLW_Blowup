module

public import NLW.Scalar.LevelAdjointNormComparison
import all NLW.Scalar.LevelAdjointNormComparison
import all NLW.Scalar.LevelShiftConjugation
import NLW.Scalar.AdjointCarrierCycles
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Normed.Module.Seminorm.Norm
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.Dual

/-! # Shifted duality on the physical graph carrier

The large-shift estimate controls a pair of test images, not the differential
image alone. The second output of duality accounts for the low-frequency term.
We use cycles coordinates with the physical bracket, without a change of norm.
-/

public section

open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace ComplexConjugate

namespace NLW

noncomputable section

private theorem exists_pair_of_representatives
    {T E X Y : Type*} [AddCommGroup T] [Module ℝ T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (A : T →ₗ[ℝ] X) (L : T →ₗ[ℝ] Y) (B : T →ₗ[ℝ] E)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ t, ‖B t‖ ≤ C * (‖A t‖ + ‖L t‖)) (f : E) :
    ∃ u : X, ∃ v : Y, max ‖u‖ ‖v‖ ≤ C * ‖f‖ ∧
      ∀ t, ⟪A t, u⟫ + ⟪L t, v⟫ = ⟪B t, f⟫ := by
  let M := C * ‖f‖
  have hM : 0 ≤ M := mul_nonneg hC (norm_nonneg _)
  let P := A.prod L
  let a := P.rangeRestrict
  let b := (LinearMap.applyₗ (R := ℝ) (M₂ := ℝ) f).comp ((innerₗ E).comp B)
  have hb (t : T) : ‖b t‖ ≤ M * (‖A t‖ + ‖L t‖) := by
    change ‖⟪B t, f⟫‖ ≤ _
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (by
      change _ ≤ (C * ‖f‖) * _
      rw [mul_right_comm C ‖f‖]; exact mul_le_mul_of_nonneg_right (h t) (norm_nonneg f))
  have hb' (t : T) : ‖b t‖ ≤ (M * 2) * ‖a t‖ := by
    refine (hb t).trans ?_
    change M * (‖A t‖ + ‖L t‖) ≤ (M * 2) * max ‖A t‖ ‖L t‖
    rw [mul_assoc M 2, two_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (le_max_left _ _) (le_max_right _ _)) hM
  let k := b.extendOfNorm a
  have hk (t : T) : k (a t) = b t :=
    LinearMap.extendOfNorm_eq P.surjective_rangeRestrict.denseRange ⟨_, hb'⟩ t
  let p : Seminorm ℝ (X × Y) := Seminorm.of (fun z ↦ M * (‖z.1‖ + ‖z.2‖))
    (fun x y ↦ by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left
        ((add_le_add (norm_add_le x.1 y.1) (norm_add_le x.2 y.2)).trans_eq (add_add_add_comm ..)) hM)
    (fun r x ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, ← mul_add, mul_left_comm M])
  have hp (z : X × Y) : p z = M * (‖z.1‖ + ‖z.2‖) := rfl
  obtain ⟨g, hg, hgB⟩ := Module.Dual.exists_extension_of_le_seminorm_real
    (LinearMap.range P) k.toLinearMap (p := p) (by
      rintro ⟨_, t, rfl⟩
      change k (a t) ≤ p (P t)
      rw [hk, hp]
      exact (le_abs_self _).trans (hb t))
  let gx := g.comp (LinearMap.inl ℝ X Y)
  let gy := g.comp (LinearMap.inr ℝ X Y)
  have hx (x : X) : ‖gx x‖ ≤ M * ‖x‖ := by
    simpa only [gx, LinearMap.comp_apply, LinearMap.inl_apply, hp, norm_zero, add_zero,
      Real.norm_eq_abs] using hgB (x, 0)
  have hy (y : Y) : ‖gy y‖ ≤ M * ‖y‖ := by
    simpa only [gy, LinearMap.comp_apply, LinearMap.inr_apply, hp, norm_zero, zero_add,
      Real.norm_eq_abs] using hgB (0, y)
  let u := (InnerProductSpace.toDual ℝ X).symm (gx.mkContinuous M hx)
  let v := (InnerProductSpace.toDual ℝ Y).symm (gy.mkContinuous M hy)
  refine ⟨u, v, max_le ?_ ?_, fun t ↦ ?_⟩
  · dsimp only [u]; rw [LinearIsometryEquiv.norm_map]; exact gx.mkContinuous_norm_le hM hx
  · dsimp only [v]; rw [LinearIsometryEquiv.norm_map]; exact gy.mkContinuous_norm_le hM hy
  · rw [real_inner_comm u (A t), real_inner_comm v (L t),
      InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
    change g (A t, 0) + g (0, L t) = b t
    rw [← map_add]
    rw [Prod.mk_add_mk, add_zero, zero_add]
    exact (hg (a t)).trans (hk t)

local notation "ST" => ℝ × Space
local notation "E[" a "]" => Lp ℂ 2 (sourceTailMeasure a)
local notation "R[" a "]" => Lp ℝ 2 (sourceTailMeasure a)

/-- The exact multiplier of the endpoint's low-frequency error. Frequencies
are in cycles, so `scalarBracketFrequency` includes the factor `2π`. -/
@[expose] def graphCarrierLowMultiplier (H : ℝ → ℝ) (z : ST) : ℝ :=
  if H z.1 * scalarBracketFrequency z.2 ≤ 2 then (H z.1)⁻¹ else 0

private theorem memLp_graphCarrierLow {H : ℝ → ℝ} (hH : Continuous H) (hp : ∀ a, 0 < H a)
    {w : ST → ℝ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    MemLp (fun z : ST ↦ graphCarrierLowMultiplier H z • weightedLevelTestFourier w z) 2 volume := by
  -- Bound the multiplier on the compact time projection of the test support.
  obtain ⟨D, hD⟩ := (hc.image continuous_fst).exists_bound_of_continuousOn
    (hH.inv₀ (fun a ↦ (hp a).ne')).continuousOn
  have hbr : Continuous (scalarBracketFrequency (n := 3)) :=
    (continuous_const.add (continuous_const.mul (continuous_norm.pow 2))).sqrt
  have hm : Measurable (graphCarrierLowMultiplier H) :=
    Measurable.ite (measurableSet_le ((hH.measurable.comp measurable_fst).mul
      (hbr.measurable.comp measurable_snd)) measurable_const)
      (hH.measurable.comp measurable_fst).inv measurable_const
  have hfc : HasCompactSupport (fun z ↦ (w z : ℂ)) :=
    hc.mono fun _ hz h ↦ hz (Complex.ofReal_eq_zero.mpr h)
  have hF : MemLp (weightedLevelTestFourier w) 2 volume :=
    (level_fourier_memLp (Complex.ofRealCLM.contDiff.comp hw) hfc).1.1
  apply (hF.norm.const_smul (max D 0)).mono'
    (hm.smul (measurable_weightedLevelTestFourier hw hc)).aestronglyMeasurable
  filter_upwards with z
  change ‖graphCarrierLowMultiplier H z • weightedLevelTestFourier w z‖ ≤
    max D 0 * ‖weightedLevelTestFourier w z‖
  by_cases hz : z.1 ∈ Prod.fst '' tsupport w
  · rw [norm_smul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    unfold graphCarrierLowMultiplier
    split
    · exact (hD z.1 hz).trans (le_max_left _ _)
    · rw [norm_zero]; exact le_max_right _ _
  · have hf : weightedLevelTestFourier w z = 0 := by
      unfold weightedLevelTestFourier
      rw [show (fun x : Space ↦ (w (z.1, x) : ℂ)) = 0 from funext fun x ↦
        Complex.ofReal_eq_zero.mpr (by
          by_contra hn
          exact hz ⟨(z.1, x), subset_tsupport w hn, rfl⟩)]
      simp [Real.fourier_eq]
    simp only [hf, smul_zero, norm_zero, mul_zero, le_refl]

private theorem integrable_level_slice {w : ST → ℝ} (hw : Continuous w)
    (hc : HasCompactSupport w) (a : ℝ) : Integrable (fun x : Space ↦ (w (a, x) : ℂ)) := by
  apply (Complex.continuous_ofReal.comp (hw.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (hc.image continuous_snd)
  exact fun x hx ↦ ⟨(a, x), subset_tsupport w (fun h ↦ hx (Complex.ofReal_eq_zero.mpr h)), rfl⟩

private def physicalLpCoordinate {T : Type*} [AddCommGroup T] [Module ℝ T] {a : ℝ}
    (P : T →ₗ[ℝ] (ST → ℝ)) (h : ∀ t, MemLp (P t) 2 (sourceTailMeasure a)) : T →ₗ[ℝ] R[a] where
  toFun t := (h t).toLp _
  map_add' u v := by
    rw [← MemLp.toLp_add (h u) (h v)]
    exact (MemLp.toLp_eq_toLp_iff _ _).2 (Filter.Eventually.of_forall (fun z ↦ congrFun (P.map_add u v) z))
  map_smul' r u := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul r (h u)]
    exact (MemLp.toLp_eq_toLp_iff _ _).2 (Filter.Eventually.of_forall (fun z ↦ congrFun (P.map_smul r u) z))

private theorem re_fourier_pairing {a : ℝ} {m : ST → ℝ} {w : ST → ℝ}
    {q f : E[a]} (hq : q =ᵐ[sourceTailMeasure a] fun z ↦ m z • weightedLevelTestFourier w z) :
    let density := fun z ↦ (m z • f z) * conj (weightedLevelTestFourier w z)
    Integrable density (sourceTailMeasure a) ∧
      ⟪q, f⟫ = ∫ z, (density z).re ∂sourceTailMeasure a := by
  intro density
  have he : (fun z ↦ inner ℂ (q z) (f z)) =ᵐ[sourceTailMeasure a] density := by
    filter_upwards [hq] with z hz
    dsimp only [density]
    rw [hz, RCLike.inner_apply]
    simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]
    rw [mul_left_comm, mul_assoc]
  refine ⟨(L2.integrable_inner q f).congr he, ?_⟩
  rw [L2.inner_def]
  exact integral_congr_ae (he.mono fun z hz ↦ congrArg Complex.re hz)

/-- (2.24) and duality. On the endpoint's late graph-carrier domain, the shifted estimate gives a
real weak solution for the same shift `s`, with an explicitly localized correction. The source
Fourier profile is `λ f`, where `λ = scalarBracketFrequency`; hence `‖f‖` is exactly the
reciprocal-bracket source norm on the time tail. The maximum of the two output norms is bounded with
the original constant. -/
theorem exists_graph_carrier_shifted_solution
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V : ST → ℝ}
    {h δ a outer ρ s C : ℝ} (hh : 0 < h) (hC : 0 ≤ C)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hV : ContDiff ℝ ∞ V) :
    let H := carrierScale h δ
    let Ω := (Ioi a ×ˢ Metric.ball (0 : Space) outer) ∩ {z : ST | H z.1 < ρ}
    (∀ w : weightedLevelCompactTests Ω,
      adjointLargeNorm H (levelCoordinateTest w) ≤ C *
        (scalarL2Norm (levelCoordinateTest (physicalLevelOperator B g V s w)) +
          adjointLowNorm H (levelCoordinateTest w))) →
    ∀ f : E[a], ∃ u : R[a], ∃ v : E[a], max ‖u‖ ‖v‖ ≤ C * ‖f‖ ∧
      ∀ w : weightedLevelCompactTests Ω,
        let lhs := fun z ↦ u z * physicalLevelOperator B g V s w z
        let low := fun z ↦ (graphCarrierLowMultiplier H z • v z) *
          conj (weightedLevelTestFourier w z)
        let rhs := fun z ↦ (scalarBracketFrequency z.2 • f z) *
          conj (weightedLevelTestFourier w z)
        Integrable lhs (sourceTailMeasure a) ∧ Integrable low (sourceTailMeasure a) ∧
          Integrable rhs (sourceTailMeasure a) ∧
          (∫ z, lhs z ∂sourceTailMeasure a) + (∫ z, (low z).re ∂sourceTailMeasure a) =
            ∫ z, (rhs z).re ∂sourceTailMeasure a := by
  intro H Ω hEst f
  have hH : Continuous H := continuous_const.mul (Real.continuous_exp.comp
    (continuous_const.mul continuous_id))
  have hHp (t : ℝ) : 0 < H t := mul_pos hh (Real.exp_pos _)
  have hμ : sourceTailMeasure a ≤ volume := by
    rw [sourceTailMeasure_eq_restrict]; exact Measure.restrict_le_self
  let P := physicalLevelAdjoint Ω hB hg hV s
  have hP (w : weightedLevelCompactTests Ω) : P w = physicalLevelOperator B g V s w :=
    physicalLevelAdjoint_apply hB hg hV s w
  have hA (w : weightedLevelCompactTests Ω) : MemLp (P w) 2 volume := by
    rw [hP]
    obtain ⟨hs, hc⟩ := physicalLevelOperator_test hB hg hV s w.property.1
    exact hs.continuous.memLp_of_hasCompactSupport
      (w.property.2.1.of_isClosed_subset (isClosed_tsupport _) hc)
  let A := physicalLpCoordinate P (fun w ↦ (hA w).mono_measure hμ)
  let I := (weightedLevelCompactTests Ω).subtype
  have hi (w : weightedLevelCompactTests Ω) (t : ℝ) :
      Integrable (fun x : Space ↦ (I w (t, x) : ℂ)) :=
    integrable_level_slice w.property.1.continuous w.property.2.1 t
  have hL (w : weightedLevelCompactTests Ω) :
      MemLp (fun z ↦ graphCarrierLowMultiplier H z • weightedLevelTestFourier (I w) z) 2 volume :=
    memLp_graphCarrierLow hH hHp w.property.1 w.property.2.1
  have hQ (w : weightedLevelCompactTests Ω) :
      MemLp (fun z : ST ↦ scalarBracketFrequency z.2 • weightedLevelTestFourier (I w) z) 2 volume :=
    memLp_scalarBracket_of_levelTest w.property.1 w.property.2.1
  let L := weightedLevelTestCoordinate I (graphCarrierLowMultiplier H) hi (fun w ↦ (hL w).mono_measure hμ)
  let Q := weightedLevelTestCoordinate I (fun z ↦ scalarBracketFrequency z.2) hi
    (fun w ↦ (hQ w).mono_measure hμ)
  have hnorm {F : ST → ℂ} (hf : MemLp F 2 volume) :
      ‖(hf.mono_measure hμ).toLp F‖ ≤ scalarL2Norm F := by
    rw [Lp.norm_toLp]
    exact lpNorm_sourceTailMeasure_le_of_norm_le hf (fun _ ↦ le_rfl)
  -- Use the full sum on the right of the endpoint estimate; a bound on the
  -- test images by that sum would go in the wrong direction. Their norms
  -- agree exactly on the time tail because both images vanish off it.
  have hs (w : weightedLevelCompactTests Ω) : tsupport (w : ST → ℝ) ⊆ Prod.fst ⁻¹' Ioi a :=
    fun z hz ↦ (w.property.2.2 hz).1.1
  have htail {F : ST → ℂ} (hf : MemLp F 2 volume)
      (hF : Function.support F ⊆ Ioi a ×ˢ univ) :
      ‖(hf.mono_measure hμ).toLp F‖ = scalarL2Norm F := by
    rw [Lp.norm_toLp]
    change (eLpNorm F 2 (sourceTailMeasure a)).toReal = _
    rw [sourceTailMeasure_eq_restrict,
      eLpNorm_restrict_eq_of_support_subset hf.aestronglyMeasurable hF, toReal_eLpNorm,
      scalarL2Norm_eq_lpNorm hf.aestronglyMeasurable]
  have hAL (w : weightedLevelCompactTests Ω) :
      ‖A w‖ = scalarL2Norm (levelCoordinateTest (P w)) := by
    have hout : Function.support (P w) ⊆ Ioi a ×ˢ univ := by
      intro z hz
      have hsub : tsupport (P w) ⊆ tsupport (w : ST → ℝ) := by
        rw [hP]; exact (physicalLevelOperator_test hB hg hV s w.property.1).2
      exact ⟨hs w (hsub (subset_tsupport _ hz)), mem_univ _⟩
    have hf : MemLp (fun z ↦ (P w z : ℂ)) 2 volume := by
      apply (hA w).norm.mono'
        (Complex.continuous_ofReal.comp_aestronglyMeasurable (hA w).aestronglyMeasurable)
      exact ae_of_all _ (fun z ↦ le_of_eq (Complex.norm_real _))
    have hn := htail hf (fun z hz ↦ hout (fun h ↦ hz (Complex.ofReal_eq_zero.mpr h)))
    rw [Lp.norm_toLp] at hn
    change ‖((hA w).mono_measure hμ).toLp (P w)‖ = _
    rw [Lp.norm_toLp, scalarL2Norm_levelCoordinateTest, ← hn]
    apply congrArg ENNReal.toReal
    exact eLpNorm_congr_norm_ae ((hA w).mono_measure hμ).aestronglyMeasurable
      (hf.mono_measure hμ).aestronglyMeasurable (ae_of_all _ fun z ↦ (Complex.norm_real _).symm)
  have hLL (w : weightedLevelCompactTests Ω) :
      ‖L w‖ = adjointLowNorm H (levelCoordinateTest w) := by
    rw [show L w = ((hL w).mono_measure hμ).toLp _ from by
      exact Lp.ext ((weightedLevelTestCoordinate_ae I _ hi _ w).trans
        ((hL w).mono_measure hμ).coeFn_toLp.symm)]
    rw [adjointLowNorm, scalarSpatialFourier_levelCoordinateTest]
    apply htail (hL w)
    intro z hz
    by_contra hn
    have ht : z.1 ∉ Ioi a := fun ha ↦ hn ⟨ha, mem_univ _⟩
    have hf : weightedLevelTestFourier (I w) z = 0 := by
      unfold weightedLevelTestFourier
      rw [show (fun x : Space ↦ (I w (z.1, x) : ℂ)) = 0 from funext fun x ↦
        Complex.ofReal_eq_zero.mpr (by
          by_contra he
          change (w : ST → ℝ) (z.1, x) ≠ 0 at he
          have hx : (z.1, x) ∈ Prod.fst ⁻¹' Ioi a :=
            hs w (subset_tsupport _ (a := (z.1, x)) he)
          exact ht hx)]
      simp [Real.fourier_eq]
    exact hz (by simp only [hf, smul_zero])
  have hbound (w : weightedLevelCompactTests Ω) : ‖Q w‖ ≤ C * (‖A w‖ + ‖L w‖) := by
    rw [hAL, hP, hLL]
    apply le_trans _ (hEst w)
    rw [show Q w = ((hQ w).mono_measure hμ).toLp _ from by
      exact Lp.ext ((weightedLevelTestCoordinate_ae I _ hi _ w).trans
        ((hQ w).mono_measure hμ).coeFn_toLp.symm)]
    apply (hnorm (hQ w)).trans
    rw [adjointLargeNorm, adjointBracketNorm, scalarSpatialFourier_levelCoordinateTest]
    exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans
      (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  obtain ⟨u, v, huv, he⟩ := exists_pair_of_representatives A L Q hC hbound f
  refine ⟨u, v, huv, fun w ↦ ?_⟩
  have hleft : (fun z ↦ inner ℝ (A w z) (u z)) =ᵐ[sourceTailMeasure a]
      fun z ↦ u z * physicalLevelOperator B g V s w z := by
    filter_upwards [((hA w).mono_measure hμ).coeFn_toLp] with z hz
    rw [Real.inner_apply]
    change A w z = P w z at hz
    rw [hz, hP, mul_comm]
  obtain ⟨hlow, elow⟩ := re_fourier_pairing (f := v) (q := L w) (weightedLevelTestCoordinate_ae I _ hi _ w)
  obtain ⟨hrhs, erhs⟩ := re_fourier_pairing (f := f) (q := Q w) (weightedLevelTestCoordinate_ae I _ hi _ w)
  refine ⟨(L2.integrable_inner (A w) u).congr hleft, hlow, hrhs, ?_⟩
  have eleft : ⟪A w, u⟫ = ∫ z, u z * physicalLevelOperator B g V s w z ∂sourceTailMeasure a := by
    rw [L2.inner_def]
    exact integral_congr_ae hleft
  calc
    _ = ⟪A w, u⟫ + ⟪L w, v⟫ := congrArg₂ (· + ·) eleft.symm elow.symm
    _ = ⟪Q w, f⟫ := he w
    _ = _ := erhs

/-- Raw-source form of the shifted graph-carrier construction ((2.24) and duality). The source is
given in spatial Fourier coordinates after the time shift. Its norm is exactly the time-tail `L²`
norm with the reciprocal physical bracket. The returned field solves the shifted equation modulo the
displayed low output, and solves the uncorrected equation against tests that annihilate that output.
-/
theorem exists_graph_carrier_shifted_solution_of_memLp
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V : ST → ℝ}
    {h δ a outer ρ s C : ℝ} (hh : 0 < h) (hC : 0 ≤ C)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hV : ContDiff ℝ ∞ V) :
    let H := carrierScale h δ
    let Ω := (Ioi a ×ˢ Metric.ball (0 : Space) outer) ∩ {z : ST | H z.1 < ρ}
    (∀ w : weightedLevelCompactTests Ω,
      adjointLargeNorm H (levelCoordinateTest w) ≤ C *
        (scalarL2Norm (levelCoordinateTest (physicalLevelOperator B g V s w)) +
          adjointLowNorm H (levelCoordinateTest w))) →
    ∀ F : ST → ℂ,
      let Fw := fun z : ST ↦ (scalarBracketFrequency z.2)⁻¹ • F z
      MemLp Fw 2 (sourceTailMeasure a) →
      ∃ u : R[a], ∃ v : E[a], max ‖u‖ ‖v‖ ≤ C * lpNorm Fw 2 (sourceTailMeasure a) ∧
        ∀ w : weightedLevelCompactTests Ω,
          let lhs := fun z ↦ u z * physicalLevelOperator B g V s w z
          let low := fun z ↦ (graphCarrierLowMultiplier H z • v z) *
            conj (weightedLevelTestFourier w z)
          let rhs := fun z ↦ F z * conj (weightedLevelTestFourier w z)
          Integrable lhs (sourceTailMeasure a) ∧ Integrable low (sourceTailMeasure a) ∧
            Integrable rhs (sourceTailMeasure a) ∧
            (∫ z, lhs z ∂sourceTailMeasure a) + (∫ z, (low z).re ∂sourceTailMeasure a) =
              ∫ z, (rhs z).re ∂sourceTailMeasure a := by
  intro H Ω hEst F Fw hF
  obtain ⟨u, v, huv, hu⟩ := exists_graph_carrier_shifted_solution hh hC hB hg hV hEst (hF.toLp Fw)
  have hdecode : (fun z : ST ↦ scalarBracketFrequency z.2 • hF.toLp Fw z) =ᵐ[sourceTailMeasure a] F := by
    filter_upwards [hF.coeFn_toLp] with z hz
    rw [hz]
    change scalarBracketFrequency z.2 • ((scalarBracketFrequency z.2)⁻¹ • F z) = _
    exact smul_inv_smul₀ ((japaneseBracket_pos z.2).trans_le
      (japaneseBracket_le_scalarBracketFrequency z.2)).ne' _
  refine ⟨u, v, by simpa only [Lp.norm_toLp, toReal_eLpNorm] using huv, fun w ↦ ?_⟩
  obtain ⟨h₁, h₂, h₃, he⟩ := hu w
  have hd := hdecode.mono fun z hz ↦ congrArg (· * conj (weightedLevelTestFourier w z)) hz
  exact ⟨h₁, h₂, h₃.congr hd, he.trans (integral_congr_ae (hd.mono fun _ hz ↦ congrArg Complex.re hz))⟩

private theorem const_shift_weighted_test
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V : ST → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    {w : ST → ℝ} (hw : ContDiff ℝ ∞ w) (b γ : ℝ) :
    physicalLevelOperator B g V (b + γ) (physicalLevelWeightedTest (fun t ↦ γ * t) w) =
      physicalLevelWeightedTest (fun t ↦ γ * t) (physicalLevelOperator B g V b w) := by
  let F : ℝ → ℝ := fun t ↦ γ * t
  have hF : ContDiff ℝ ∞ F := contDiff_const.mul contDiff_id
  let w' := physicalLevelWeightedTest F w
  have hw' : ContDiff ℝ ∞ w' := (hF.neg.exp.comp contDiff_fst).mul hw
  have he : deriv F = fun _ ↦ γ := by
    funext t
    exact (((hasDerivAt_id t).const_mul γ).congr_of_eventuallyEq (Filter.Eventually.of_forall (fun _ ↦ rfl))).deriv.trans (mul_one _)
  have hq : ContDiff ℝ ∞ (deriv F) := by rw [he]; exact contDiff_const
  have hconj := physicalLevelVariableShiftOperator_weightedTest (V := V) hB hg hF hw b
  funext z
  change physicalLevelOperator B g V (b + γ) w' z = _
  rw [← congrFun hconj z, physicalLevelVariableShiftOperator_eq_square hB hq hw' b z, he]
  simp only
  rfl

/-- (2.24) and duality, in the original physical variables. A bound at shift `b + γ` gives a
solution at shift `b` in the time weight `exp (γ * t)`, with a correction supported at `H * λ ≤ 2`
in spatial Fourier coordinates. The source norm is precisely `‖exp (γ * t) λ⁻¹ F‖₂` in cycles
coordinates. -/
theorem exists_graph_carrier_time_weighted_solution
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V : ST → ℝ}
    {h δ a outer ρ b γ C : ℝ} (hh : 0 < h) (hC : 0 ≤ C)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hV : ContDiff ℝ ∞ V) :
    let H := carrierScale h δ
    let Ω := (Ioi a ×ˢ Metric.ball (0 : Space) outer) ∩ {z : ST | H z.1 < ρ}
    (∀ w : weightedLevelCompactTests Ω,
      adjointLargeNorm H (levelCoordinateTest w) ≤ C *
        (scalarL2Norm (levelCoordinateTest (physicalLevelOperator B g V (b + γ) w)) +
          adjointLowNorm H (levelCoordinateTest w))) →
    ∀ F : ST → ℂ,
      let Fγ := fun z : ST ↦ Real.exp (γ * z.1) • F z
      let Fw := fun z : ST ↦ (scalarBracketFrequency z.2)⁻¹ • Fγ z
      MemLp Fw 2 (sourceTailMeasure a) →
      ∃ (u : ST → ℝ) (v : E[a]),
        let uw := fun z : ST ↦ Real.exp (γ * z.1) * u z
        MemLp uw 2 (sourceTailMeasure a) ∧
        max (lpNorm uw 2 (sourceTailMeasure a)) ‖v‖ ≤ C * lpNorm Fw 2 (sourceTailMeasure a) ∧
        ∀ w : weightedLevelCompactTests Ω,
          let lhs := fun z ↦ u z * physicalLevelOperator B g V b w z
          let low := fun z ↦ (Real.exp (-(γ * z.1)) • (graphCarrierLowMultiplier H z • v z)) *
            conj (weightedLevelTestFourier w z)
          let rhs := fun z ↦ F z * conj (weightedLevelTestFourier w z)
          Integrable lhs (sourceTailMeasure a) ∧ Integrable low (sourceTailMeasure a) ∧
            Integrable rhs (sourceTailMeasure a) ∧
            (∫ z, lhs z ∂sourceTailMeasure a) + (∫ z, (low z).re ∂sourceTailMeasure a) =
              ∫ z, (rhs z).re ∂sourceTailMeasure a := by
  intro H Ω hEst F Fγ Fw hF
  obtain ⟨U, v, hUv, hU⟩ := exists_graph_carrier_shifted_solution_of_memLp hh hC hB hg hV hEst Fγ hF
  let k := fun t : ℝ ↦ Real.exp (-(γ * t))
  let u := fun z : ST ↦ k z.1 * U z
  have hcancel (t : ℝ) : Real.exp (γ * t) * k t = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hu : (fun z : ST ↦ Real.exp (γ * z.1) * u z) = (U : ST → ℝ) := by
    funext z
    change Real.exp (γ * z.1) * (k z.1 * U z) = _
    rw [← mul_assoc, hcancel, one_mul]
  refine ⟨u, v, hu ▸ ?_⟩
  refine ⟨Lp.memLp U, ?_, fun w ↦ ?_⟩
  · rw [← toReal_eLpNorm, ← Lp.norm_def]
    exact hUv
  let w' := physicalLevelWeightedTest (fun t ↦ γ * t) (w : ST → ℝ)
  have hsup : tsupport w' ⊆ tsupport (w : ST → ℝ) := tsupport_mul_subset_right
  have hsm : ContDiff ℝ ∞ w' :=
    (((contDiff_const.mul contDiff_id).neg.exp).comp contDiff_fst).mul w.property.1
  let W : weightedLevelCompactTests Ω := ⟨w', hsm,
    w.property.2.1.of_isClosed_subset (isClosed_tsupport _) hsup, hsup.trans w.property.2.2⟩
  have hl (z : ST) : U z * physicalLevelOperator B g V (b + γ) W z =
      u z * physicalLevelOperator B g V b w z := by
    change U z * physicalLevelOperator B g V (b + γ) w' z = _
    rw [show w' = physicalLevelWeightedTest (fun t ↦ γ * t) w from rfl,
      const_shift_weighted_test hB hg w.property.1]
    change U z * (k z.1 * physicalLevelOperator B g V b w z) = _
    rw [mul_left_comm, ← mul_assoc]
  have hf (z : ST) : weightedLevelTestFourier W z = k z.1 • weightedLevelTestFourier w z :=
    weightedLevelFourier_time_mul k w z
  have hpair (z : ST) (c : ℂ) : c * conj (weightedLevelTestFourier W z) =
      (k z.1 • c) * conj (weightedLevelTestFourier w z) := by
    rw [hf, Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal, mul_left_comm, mul_assoc]
  have hr (z : ST) : Fγ z * conj (weightedLevelTestFourier W z) =
      F z * conj (weightedLevelTestFourier w z) := by
    rw [hpair]
    change (k z.1 • (Real.exp (γ * z.1) • F z)) * _ = _
    rw [← mul_smul, mul_comm (k z.1), hcancel, one_smul]
  have ht := hU W
  simp only [hl, hr] at ht
  simpa only [hpair, k] using ht

end

end NLW
