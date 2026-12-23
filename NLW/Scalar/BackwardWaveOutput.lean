module

public import NLW.Scalar.BackwardWaveDensity

import all NLW.Scalar.BackwardWaveRange

/-! # The physical field and time-derivative maps on encoded wave tests -/

public section

noncomputable section

open Filter Set MeasureTheory FourierTransform
open scoped ContDiff ENNReal FourierTransform

namespace NLW

local notation "ST" => ℝ × Space

/-- Spatial Fourier transformation of the slices of a spacetime function. -/
@[expose] def backwardWaveSpatialFourier (F : ST → ℂ) (q : ST) : ℂ :=
  𝓕 (fun x ↦ F (q.1, x)) q.2

/-- The time derivative of a compact test at fixed physical position. -/
@[expose] def backwardWavePhysicalTimeDerivative (z : ST → ℂ) (q : ST) : ℂ :=
  fderiv ℝ z q (1, 0)

private def backwardWaveTestTimeDerivative : backwardWaveTestSpace →ₗ[ℂ] backwardWaveTestSpace where
  toFun z := ⟨backwardWavePhysicalTimeDerivative z,
    (z.property.1.fderiv_right (by simp)).clm_apply contDiff_const,
    z.property.2.fderiv_apply ℝ (1, 0)⟩
  map_add' z w := by
    apply Subtype.ext
    funext q
    simp only [backwardWavePhysicalTimeDerivative, Submodule.coe_add,
      fderiv_add (z.property.1.differentiable (by simp) q) (w.property.1.differentiable (by simp) q),
      add_apply, Pi.add_apply]
  map_smul' c z := by
    apply Subtype.ext
    funext q
    simp only [backwardWavePhysicalTimeDerivative, Submodule.coe_smul,
      fderiv_const_smul (z.property.1.differentiable (by simp) q), smul_apply, Pi.smul_apply,
      RingHom.id_apply]

private theorem integrable_waveTest_slice (z : backwardWaveTestSpace) (s : ℝ) :
    Integrable (fun x : Space ↦ (z : ST → ℂ) (s, x)) := by
  have hc : HasCompactSupport (fun x : Space ↦ (z : ST → ℂ) (s, x)) := by
    apply HasCompactSupport.of_support_subset_isCompact (z.property.2.image continuous_snd)
    intro x hx
    exact ⟨(s, x), subset_tsupport (z : ST → ℂ) hx, rfl⟩
  have hcont : Continuous (fun x : Space ↦ (z : ST → ℂ) (s, x)) :=
    z.property.1.continuous.comp (continuous_const.prodMk continuous_id)
  exact hcont.integrable_of_hasCompactSupport hc

/-- Spatial Fourier profiles of smooth compact spacetime functions are jointly measurable. -/
theorem measurable_backwardWaveSpatialFourier {F : ST → ℂ} (hF : ContDiff ℝ ∞ F)
    (hFc : HasCompactSupport F) : Measurable (backwardWaveSpatialFourier F) :=
  (contDiff_spatial_fourier_wave hF hFc).continuous.measurable

/-- Each physical test slice has square-integrable spatial Fourier weights through order four. -/
theorem memLp_backwardWaveSpatialFourier_slice {F : ST → ℂ} (hF : ContDiff ℝ ∞ F)
    (hFc : HasCompactSupport F) (s : ℝ) {j : ℤ} (hj : j ≤ 4) :
    MemLp (fun x ↦ japaneseBracket x ^ j • backwardWaveSpatialFourier F (s, x)) 2 volume := by
  obtain ⟨C, hC, hdec⟩ := norm_fourier_wave_slice_decay hF hFc
  apply (memLp_inv_japaneseBracket_sq.const_mul C).mono'
  · exact ((lipschitzWith_japaneseBracket.continuous.measurable.pow_const j).smul
      ((measurable_backwardWaveSpatialFourier hF hFc).comp
        (measurable_const.prodMk measurable_id))).aestronglyMeasurable
  · refine ae_of_all _ fun x ↦ ?_
    have hx := japaneseBracket_pos x
    rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg hx.le _)]
    calc
      _ ≤ japaneseBracket x ^ j * (C * japaneseBracket x ^ (-6 : ℤ)) :=
        mul_le_mul_of_nonneg_left (hdec s x) (zpow_nonneg hx.le _)
      _ = C * japaneseBracket x ^ (j - 6) := by
        rw [sub_eq_add_neg, zpow_add₀ hx.ne']
        ring
      _ ≤ C * japaneseBracket x ^ (-2 : ℤ) :=
        mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (one_le_japaneseBracket _) (by omega)) hC
      _ = _ := by rw [zpow_neg, zpow_ofNat]

section Output

variable {h δ γ a : ℝ} {A t : ℕ → ℝ}
variable (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
variable (ha : Real.log h / δ < a)

local notation "L²" => Lp ℂ 2 (backwardSourceMeasure a)
local notation "W" => backwardWaveWeight h δ γ A t
local notation "hW" => (fun p (_ : p ∈ backwardWavePairs) ↦
  measurable_backwardWaveWeight (h := h) (δ := δ) (γ := γ) ht hA (Prod.snd p))
local notation "hpos" => ae_backwardWaveWeight_pos_backwardSourceMeasure (γ := γ) (A := A)
  (t := t) hh hδ ha

include hh hδ ht hA ha
/-- An ordinary spatial Fourier profile of a compact test has a square-integrable
encoding at each nonnegative loss, including loss zero for the field itself. -/
theorem memLp_backwardWaveSpatialFourier_encode {F : ST → ℂ}
    (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F) {loss : ℤ} (hloss : 0 ≤ loss) :
    MemLp (backwardEncode W loss (backwardWaveSpatialFourier F)) 2 (backwardSourceMeasure a) := by
  apply (memLp_backwardEncode_iff hW hpos).2
  intro p hp
  have hj : p.1 ≤ 4 := by
    simp only [backwardWavePairs, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> decide
  exact memLp_weighted_spatial_fourier_wave hF hFc a (hW p hp)
    ((contDiffOn_backwardWaveWeight hh hδ ht hA).continuousOn.mono
      (fun s hs ↦ ha.trans_le hs)) ((sub_le_self _ hloss).trans hj)

private theorem encodedTest_memLp {loss : ℤ} (hloss : 0 ≤ loss) (z : backwardWaveTestSpace) :
    MemLp (backwardEncode W loss (backwardWaveSpatialFourier z)) 2 (backwardSourceMeasure a) :=
  memLp_backwardWaveSpatialFourier_encode (γ := γ) hh hδ ht hA ha z.property.1 z.property.2 hloss

local notation "M" => encodedTest_memLp (γ := γ) hh hδ ht hA ha

private def backwardWaveTestEncoding {loss : ℤ} (hloss : 0 ≤ loss) :
    backwardWaveTestSpace →ₗ[ℂ] L² where
  toFun z := (M hloss z).toLp (backwardEncode W loss (backwardWaveSpatialFourier z))
  map_add' z w := by
    change (M hloss (z + w)).toLp _ = (M hloss z).toLp _ + (M hloss w).toLp _
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
    refine .of_forall fun q ↦ ?_
    have hslice : (fun y ↦ ((z + w : backwardWaveTestSpace) : ST → ℂ) (q.1, y)) =
        (fun y ↦ (z : ST → ℂ) (q.1, y)) + (fun y ↦ (w : ST → ℂ) (q.1, y)) := rfl
    simp only [backwardEncode, backwardWaveSpatialFourier, hslice, Pi.add_apply]
    rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq]
    simp only [Pi.add_apply, smul_add]
    rw [integral_add ((Real.fourierIntegral_convergent_iff q.2).2 (integrable_waveTest_slice z q.1))
      ((Real.fourierIntegral_convergent_iff q.2).2 (integrable_waveTest_slice w q.1)), smul_add]
  map_smul' c z := by
    change (M hloss (c • z)).toLp _ = c • (M hloss z).toLp _
    rw [← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
    refine .of_forall fun q ↦ ?_
    have hslice : (fun y ↦ ((c • z : backwardWaveTestSpace) : ST → ℂ) (q.1, y)) =
        c • (fun y ↦ (z : ST → ℂ) (q.1, y)) := rfl
    simp only [backwardEncode, backwardWaveSpatialFourier, hslice, Pi.smul_apply, Real.fourier_eq]
    simp_rw [smul_comm (Real.fourierChar _) c, integral_smul,
      smul_comm (backwardTotalWeight W loss q) c]

/-- The backward field output on compact spacetime tests is the spatial Fourier encoding
with loss zero. -/
def backwardWaveEncodedField : backwardWaveTestSpace →ₗ[ℝ] L² :=
  (backwardWaveTestEncoding (γ := γ) hh hδ ht hA ha (loss := 0) le_rfl).restrictScalars ℝ

/-- The backward time-derivative output is the spatial Fourier encoding of the
physical time derivative with loss one. -/
def backwardWaveEncodedTimeDerivative : backwardWaveTestSpace →ₗ[ℝ] L² :=
  ((backwardWaveTestEncoding (γ := γ) hh hδ ht hA ha (loss := 1) zero_le_one).comp
    backwardWaveTestTimeDerivative).restrictScalars ℝ

/-- The loss-zero field map represents its advertised encoding almost everywhere. -/
theorem backwardWaveEncodedField_ae (z : backwardWaveTestSpace) :
    backwardWaveEncodedField (γ := γ) hh hδ ht hA ha z =ᵐ[backwardSourceMeasure a]
      backwardEncode W 0 (backwardWaveSpatialFourier z) :=
  (M (show (0 : ℤ) ≤ 0 from le_rfl) z).coeFn_toLp

/-- The loss-one time-derivative map represents the encoding of the actual
physical time derivative almost everywhere. -/
theorem backwardWaveEncodedTimeDerivative_ae (z : backwardWaveTestSpace) :
    backwardWaveEncodedTimeDerivative (γ := γ) hh hδ ht hA ha z =ᵐ[backwardSourceMeasure a]
      backwardEncode W 1 (backwardWaveSpatialFourier (backwardWavePhysicalTimeDerivative z)) :=
  (M (show (0 : ℤ) ≤ 1 from zero_le_one) (backwardWaveTestTimeDerivative z)).coeFn_toLp

/-- The encoding of the physical test time derivative belongs to the tail space. -/
theorem memLp_backwardWavePhysicalTimeDerivative_encode (z : backwardWaveTestSpace) :
    MemLp (backwardEncode W 1
      (backwardWaveSpatialFourier (backwardWavePhysicalTimeDerivative z))) 2
      (backwardSourceMeasure a) :=
  M (show (0 : ℤ) ≤ 1 from zero_le_one) (backwardWaveTestTimeDerivative z)

private theorem norm_backwardCoordinate_of_encoding_ae {F : ST → ℂ} {loss : ℤ} {u : L²}
    (p : ↥backwardWavePairs) (hf : MemLp (backwardEncode W loss F) 2 (backwardSourceMeasure a))
    (he : (u : ST → ℂ) =ᵐ[backwardSourceMeasure a] backwardEncode W loss F) :
    ‖backwardCoordinate hW hpos (loss := loss) p u‖ =
      lpNorm (fun q ↦ backwardCoordinateWeight W loss p q • F q) 2
        (backwardSourceMeasure a) := by
  have hu : u = hf.toLp (backwardEncode W loss F) := Lp.ext (he.trans hf.coeFn_toLp.symm)
  rw [hu, norm_backwardCoordinate_toLp]

/-- The field coordinate norm is the weighted norm of its physical Fourier profile. -/
theorem norm_backwardCoordinate_backwardWaveEncodedField
    (p : ↥backwardWavePairs) (z : backwardWaveTestSpace) :
    ‖backwardCoordinate hW hpos (loss := 0) p
      (backwardWaveEncodedField (γ := γ) hh hδ ht hA ha z)‖ =
      lpNorm (fun q ↦ backwardCoordinateWeight W 0 p q • backwardWaveSpatialFourier z q) 2
        (backwardSourceMeasure a) :=
  norm_backwardCoordinate_of_encoding_ae hh hδ ht hA ha p (M (show (0 : ℤ) ≤ 0 from le_rfl) z)
    (backwardWaveEncodedField_ae hh hδ ht hA ha z)

/-- The time-derivative coordinate norm is the weighted norm of its physical Fourier profile. -/
theorem norm_backwardCoordinate_backwardWaveEncodedTimeDerivative
    (p : ↥backwardWavePairs) (z : backwardWaveTestSpace) :
    ‖backwardCoordinate hW hpos (loss := 1) p
      (backwardWaveEncodedTimeDerivative (γ := γ) hh hδ ht hA ha z)‖ =
      lpNorm (fun q ↦ backwardCoordinateWeight W 1 p q •
        backwardWaveSpatialFourier (backwardWavePhysicalTimeDerivative z) q) 2
        (backwardSourceMeasure a) :=
  norm_backwardCoordinate_of_encoding_ae hh hδ ht hA ha p
    (memLp_backwardWavePhysicalTimeDerivative_encode hh hδ ht hA ha z)
    (backwardWaveEncodedTimeDerivative_ae hh hδ ht hA ha z)

variable {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ}
  (b : ℝ) (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))

local notation "hc" => contDiff_backwardHalfDivergenceShift hB b
local notation "Lr" => backwardWaveEncodedRealLinear (γ := γ) b hB hd hh hδ ht hA ha
local notation "wave" => backwardTestWave B (backwardHalfDivergenceShift B b) d

/-- The actual wave input is the loss-one encoding of the Fourier transform of
the physical wave operator on the test. -/
theorem backwardWaveEncodedRealLinear_ae (z : backwardWaveTestSpace) :
    Lr z =ᵐ[backwardSourceMeasure a] backwardEncode W 1 (backwardWaveSpatialFourier (wave z)) := by
  have he := waveOperatorFourier_eq hB hc hd z.property.1 z.property.2
  change Lr z =ᵐ[backwardSourceMeasure a]
    backwardEncode W 1 (fun q : ST ↦ 𝓕 (fun x ↦ wave z (q.1, x)) q.2)
  rw [← he]
  exact (waveEncodedFunction_memLp (γ := γ) hB hc hd hh hδ ht hA ha z).coeFn_toLp

/-- The wave coordinate norm is the weighted norm of the physical wave's Fourier profile. -/
theorem norm_backwardCoordinate_backwardWaveEncodedRealLinear
    (p : ↥backwardWavePairs) (z : backwardWaveTestSpace) :
    ‖backwardCoordinate hW hpos (loss := 1) p (Lr z)‖ =
      lpNorm (fun q ↦ backwardCoordinateWeight W 1 p q •
        backwardWaveSpatialFourier (wave z) q) 2 (backwardSourceMeasure a) := by
  have he := backwardWaveEncodedRealLinear_ae (γ := γ) hh hδ ht hA ha b hB hd z
  have hm := MemLp.ae_eq he (Lp.memLp (Lr z))
  exact norm_backwardCoordinate_of_encoding_ae hh hδ ht hA ha p hm he

variable (Bbase : ℝ → Space) (dbase : Fin 3 → Fin 3 → ℝ → ℝ) {K : Set Space}
variable (hBbase : ContDiff ℝ ∞ Bbase) (hdbase : ∀ i j, ContDiff ℝ ∞ (dbase i j))
variable (hK : IsCompact K)
variable (hB_out : ∀ s x, x ∉ K → B (s, x) = Bbase s)
variable (hd_out : ∀ i j s x, x ∉ K → d i j (s, x) = dbase i j s)
variable (hsymm : ∀ s x i j, d i j (s, x) = d j i (s, x))
variable (hell : ∀ r ≥ a, ∃ ell > 0, ∀ s ∈ Icc a r, ∀ x (η : Fin 3 → ℝ),
  ell * (∑ i, η i ^ 2) ≤ ∑ i, ∑ j, d i j (s, x) * (η i * η j))

local notation "Ztest" => backwardWaveEncodedField (γ := γ) hh hδ ht hA ha
local notation "DtTest" => backwardWaveEncodedTimeDerivative (γ := γ) hh hδ ht hA ha

include Bbase dbase hBbase hdbase hK hB_out hd_out hsymm hell in
/-- The four weighted Fourier estimates for actual compact wave tests give a unique
bounded joint inverse extending the physical field and time-derivative test outputs. -/
theorem existsUnique_backwardWavePhysicalOutputs
    (C : ↥backwardWavePairs → ℝ) (hC : ∀ p, 0 ≤ C p)
    (hbound : ∀ (p : ↥backwardWavePairs) (z : backwardWaveTestSpace),
      lpNorm (fun q ↦ backwardCoordinateWeight W 0 p q • backwardWaveSpatialFourier z q) 2
          (backwardSourceMeasure a) +
        lpNorm (fun q ↦ backwardCoordinateWeight W 1 p q •
          backwardWaveSpatialFourier (backwardWavePhysicalTimeDerivative z) q) 2
          (backwardSourceMeasure a) ≤
        C p * lpNorm (fun q ↦ backwardCoordinateWeight W 1 p q • backwardWaveSpatialFourier (wave z) q)
          2 (backwardSourceMeasure a)) :
    ∃! G : L² →L[ℝ] (L² × L²),
      (∀ x : backwardWaveTestSpace, G (Lr x) = (Ztest x, DtTest x)) ∧
      (∀ (p : ↥backwardWavePairs) (y : L²),
        ‖backwardCoordinate hW hpos (loss := 0) p (G y).1‖ +
          ‖backwardCoordinate hW hpos (loss := 1) p (G y).2‖ ≤
        C p * ‖backwardCoordinate hW hpos (loss := 1) p y‖) ∧
      (∀ R : Set (L² × (L² × L²)), IsClosed R →
        (∀ x : backwardWaveTestSpace, (Lr x, (Ztest x, DtTest x)) ∈ R) → ∀ y, (y, G y) ∈ R) ∧
      closure (range (fun x : backwardWaveTestSpace ↦ (Lr x, (Ztest x, DtTest x)))) =
        (fun y ↦ G y).graph ∧
      ‖G‖ ≤ ∑ p, C p := by
  apply existsUnique_backwardWaveJointInverse b hB hd hh hδ ht hA ha Bbase dbase hBbase hdbase
    hK hB_out hd_out hsymm hell Ztest DtTest C hC
  intro p z
  rw [norm_backwardCoordinate_backwardWaveEncodedField, norm_backwardCoordinate_backwardWaveEncodedTimeDerivative,
    norm_backwardCoordinate_backwardWaveEncodedRealLinear]
  exact hbound p z

end Output

end NLW
