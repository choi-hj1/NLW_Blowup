module

public import NLW.Scalar.TemporalAssembled
public import NLW.Scalar.WeightedLevelInverse
public import NLW.Scalar.JoinErrorOperator
public import NLW.Scalar.WeightedLowTemporal
import NLW.Scalar.JoinReality
import NLW.Scalar.TemporalGluing
import NLW.Scalar.TemporalJoinVelocity
import NLW.Scalar.TemporalProjection
import NLW.Scalar.RealInverse
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Linearity and reality of the localized temporal branch -/

public section

noncomputable section

namespace NLW

open Filter FourierTransform MeasureTheory Set
open scoped ComplexConjugate ContDiff ENNReal FourierTransform SchwartzMap

local notation "ST" => ℝ × Space
local notation "dx" => (volume : Measure Space)
local notation "L²" => Lp ℂ 2 dx
local notation "ν[" a "]" => (volume.restrict (Ioi a) : Measure ℝ)
local notation "E[" a "]" => Lp ℂ 2 (Measure.prod (ν[a]) dx)
local notation "J[" a "]" => jointConjReflection (ν[a])
local notation "S" => 𝓢(Space, ℂ)
/-- Conjugate frequency reflection of a joint Fourier representative. -/
@[expose] def temporalReflect (f : ST → ℂ) (z : ST) : ℂ :=
  conj (f (z.1, -z.2))

local notation "R(" f ")" => temporalReflect f

private theorem neg_measurePreserving :
    MeasurePreserving (fun ξ : Space ↦ -ξ) dx dx :=
  (LinearIsometryEquiv.neg ℝ (E := Space)).measurePreserving

/-- Conjugate frequency reflection on the spatial (L^2) chart. -/
def temporalSpatialReflection : L² →L[ℝ] L² :=
  (Complex.conjCLE.toContinuousLinearMap.compLpL 2 dx).comp
    (Lp.compMeasurePreservingₗᵢ ℝ _ neg_measurePreserving).toContinuousLinearMap

/-- The spatial reflection has the usual conjugated frequency representative. -/
theorem temporalSpatialReflection_ae (u : L²) :
    temporalSpatialReflection u =ᵐ[dx] fun ξ ↦ conj (u (-ξ)) := by
  unfold temporalSpatialReflection
  exact (Complex.conjCLE.toContinuousLinearMap.coeFn_compLp'
    (Lp.compMeasurePreserving _ neg_measurePreserving u)).trans
      ((Lp.coeFn_compMeasurePreserving u neg_measurePreserving).mono fun ξ h ↦ congrArg conj h)

private theorem spatialReflection_slice {u : L²} {f : Space → ℂ}
    (h : u =ᵐ[dx] f) : temporalSpatialReflection u =ᵐ[dx] fun ξ ↦ conj (f (-ξ)) :=
  (temporalSpatialReflection_ae u).trans
    ((show ∀ᵐ ξ ∂dx, u (-ξ) = f (-ξ) from neg_measurePreserving.quasiMeasurePreserving.ae h).mono
      (fun _ hξ ↦ congrArg conj hξ))

private theorem lower_reflection (n : ℕ) (u : L²) :
    backwardBesselLower n (temporalSpatialReflection u) =
      temporalSpatialReflection (backwardBesselLower n u) := by
  apply Lp.ext
  filter_upwards [backwardBesselLower_ae n (temporalSpatialReflection u),
    temporalSpatialReflection_ae u, spatialReflection_slice (backwardBesselLower_ae n u)]
    with ξ h₁ h₂ h₃
  rw [h₁, h₂, h₃, japaneseBracket_neg, Complex.real_smul, Complex.real_smul,
    map_mul, Complex.conj_ofReal]

private theorem cutoff_reflect_profile (χ : S) (hχ : ∀ x, conj (χ x) = χ x)
    (f : ST → ℂ) (z : ST) :
    (temporalPhysicalCutoffCoefficient χ).applyCutoff R(f) z =
      conj ((temporalPhysicalCutoffCoefficient χ).applyCutoff f (z.1, -z.2)) := by
  have hk (ξ : Space) : (𝓕 χ : S) ξ = conj ((𝓕 χ : S) (-ξ)) := by
    simp only [SchwartzMap.fourier_coe]
    rw [← fourier_conj_eq_conj_fourier_neg, show (fun x ↦ conj (χ x)) = (χ : Space → ℂ)
      from funext hχ]
  simp only [TemporalFourierCoefficient.applyCutoff, temporalFourierProduct,
    temporalPhysicalCutoffCoefficient, one_mul, zero_mul, zero_add, complexConvolution, temporalReflect]
  rw [← integral_conj]
  calc
    _ = ∫ y, conj ((𝓕 χ : S) (-y) * f (z.1, -z.2 - -y)) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun y ↦ by
        change (𝓕 χ : S) y * conj (f (z.1, -(z.2 - y))) =
          conj ((𝓕 χ : S) (-y) * f (z.1, -z.2 - -y))
        rw [map_mul, hk y, neg_sub, sub_neg_eq_add, ← sub_eq_neg_add]
    _ = _ := neg_measurePreserving.integral_comp (Homeomorph.neg Space).toMeasurableEquiv.measurableEmbedding
      (fun y ↦ conj ((𝓕 χ : S) y * f (z.1, -z.2 - y)))

/-- A real spatial cutoff commutes with conjugate frequency reflection in the order-zero chart. -/
theorem temporalPDECutoff_reflection (χ : S) (hχ : ∀ x, conj (χ x) = χ x) (u : L²) :
    temporalPDECutoff 0 χ (temporalSpatialReflection u) =
      temporalSpatialReflection (temporalPDECutoff 0 χ u) := by
  let f : ST → ℂ := fun z ↦ u z.2
  have hcut {v : L²} {F : ST → ℂ} (h : v =ᵐ[dx] fun ξ ↦ F (0, ξ)) :
      temporalPDECutoff 0 χ v =ᵐ[dx] fun ξ ↦
        (temporalPhysicalCutoffCoefficient χ).applyCutoff F (0, ξ) := by
    simpa only [zpow_zero, Complex.ofReal_one, one_mul] using
      temporalPDECutoff_fourier_profile 0 χ
        (by simpa only [zpow_zero, Complex.ofReal_one, one_mul] using h :
          v =ᵐ[dx] fun ξ ↦ ((japaneseBracket ξ ^ (0 : ℤ) : ℝ) : ℂ) * F (0, ξ))
  apply Lp.ext
  refine (hcut (F := R(f)) (temporalSpatialReflection_ae u)).trans ?_
  have he : (fun ξ ↦ (temporalPhysicalCutoffCoefficient χ).applyCutoff R(f) (0, ξ)) =ᵐ[dx]
      fun ξ ↦ conj ((temporalPhysicalCutoffCoefficient χ).applyCutoff f (0, -ξ)) :=
    Eventually.of_forall fun ξ ↦ cutoff_reflect_profile χ hχ f (0, ξ)
  exact he.trans (spatialReflection_slice (hcut (F := f) EventuallyEq.rfl)).symm

private theorem ae_eq_joint_of_slices {a : ℝ} {f g : ST → ℂ}
    (hf : AEStronglyMeasurable f (sourceTailMeasure a))
    (hg : AEStronglyMeasurable g (sourceTailMeasure a))
    (h : ∀ᵐ t ∂ν[a], (fun ξ ↦ f (t, ξ)) =ᵐ[dx] fun ξ ↦ g (t, ξ)) :
    f =ᵐ[sourceTailMeasure a] g := by
  have hfm := hf.ae_eq_mk
  have hgm := hg.ae_eq_mk
  refine hfm.trans ((ae_eq_prod_of_ae_eq_spatial_slices
    (F := hf.mk f) (G := hg.mk g) hf.measurable_mk hg.measurable_mk ?_).trans hgm.symm)
  filter_upwards [h, Measure.ae_ae_of_ae_prod hfm, Measure.ae_ae_of_ae_prod hgm] with t ht hft hgt
  filter_upwards [hft, ht, hgt] with ξ h₁ h₂ h₃
  exact h₁.symm.trans (h₂.trans h₃)

private theorem ae_eq_joint_of_bessel_slices {a : ℝ} (n : ℕ)
    {f g : ST → ℂ} {u v : ℝ → L²}
    (hf : AEStronglyMeasurable f (sourceTailMeasure a))
    (hg : AEStronglyMeasurable g (sourceTailMeasure a))
    (hu : ∀ᵐ t ∂ν[a], u t =ᵐ[dx] fun ξ ↦ japaneseBracket ξ ^ (-(n : ℤ)) • f (t, ξ))
    (hv : ∀ᵐ t ∂ν[a], v t =ᵐ[dx] fun ξ ↦ japaneseBracket ξ ^ (-(n : ℤ)) • g (t, ξ))
    (he : u =ᵐ[ν[a]] v) :
    f =ᵐ[sourceTailMeasure a] g := by
  apply ae_eq_joint_of_slices hf hg
  filter_upwards [hu, hv, he] with t ht hs hts
  rw [hts] at ht
  filter_upwards [ht.symm.trans hs] with ξ hξ
  exact smul_right_injective ℂ (zpow_ne_zero _ (japaneseBracket_pos ξ).ne') hξ

private theorem loc_of_initial_memLp {a : ℝ} {f : ℝ → L²}
    (h : ∀ b, a < b → MemLp f 2 (volume.restrict (Ioo a b))) :
    LocallyIntegrableOn f (Ioi a) := by
  refine (locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).2 fun K hK hc ↦ ?_
  obtain ⟨M, hM⟩ := hc.bddAbove
  have hb : a < max a M + 1 := (le_max_left _ _).trans_lt (lt_add_one _)
  have hi : IntegrableOn f (Ioo a (max a M + 1)) := (h _ hb).integrable (by norm_num)
  exact hi.mono_set fun x hx ↦
    ⟨hK hx, (hM hx).trans_lt ((le_max_right _ _).trans_lt (lt_add_one _))⟩

private theorem integrable_test {a : ℝ} {f : ℝ → L²} {φ : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Ioi a)) (hc : Continuous φ) (hk : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ioi a) : Integrable (fun t ↦ φ t • f t) := by
  have hi : Integrable ((tsupport φ).indicator f) :=
    (integrable_indicator_iff isClosed_closure.measurableSet).2
      (hf.integrableOn_compact_subset hs hk)
  refine (hi.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hc hk).congr
    (Eventually.of_forall fun t ↦ ?_)
  change φ t • (tsupport φ).indicator f t = φ t • f t
  by_cases ht : t ∈ tsupport φ
  · rw [indicator_of_mem ht]
  · rw [image_eq_zero_of_notMem_tsupport ht, zero_smul, zero_smul]

private theorem integral_test_congr {a : ℝ} {φ : ℝ → ℝ} {f g : ℝ → L²}
    (hs : tsupport φ ⊆ Ioi a) (he : f =ᵐ[ν[a]] g) :
    (∫ t, φ t • f t) = ∫ t, φ t • g t := by
  have hz (t : ℝ) (ht : t ∉ Ioi a) : φ t = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hx ↦ ht (hs hx))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun t ht ↦ show φ t • f t = 0 by rw [hz t ht, zero_smul]),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun t ht ↦ show φ t • g t = 0 by rw [hz t ht, zero_smul])]
  exact integral_congr_ae (he.mono fun t ht ↦ congrArg (φ t • ·) ht)

private abbrev weakTime (a : ℝ) (g v : ℝ → L²) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
    (∫ t, deriv φ t • g t) = -(∫ t, φ t • v t)

local notation "Weak[" a "]" => weakTime a

private theorem weak_linear {a : ℝ} {g₁ g₂ v₁ v₂ : ℝ → L²} (r s : ℝ)
    (hg₁ : LocallyIntegrableOn g₁ (Ioi a)) (hg₂ : LocallyIntegrableOn g₂ (Ioi a))
    (hv₁ : LocallyIntegrableOn v₁ (Ioi a)) (hv₂ : LocallyIntegrableOn v₂ (Ioi a))
    (h₁ : Weak[a] g₁ v₁) (h₂ : Weak[a] g₂ v₂) :
    Weak[a] (r • g₁ + s • g₂) (r • v₁ + s • v₂) := by
  intro φ hφ hk hs
  have he {ψ : ℝ → ℝ} {f g : ℝ → L²}
      (hf : LocallyIntegrableOn f (Ioi a)) (hg : LocallyIntegrableOn g (Ioi a))
      (hc : Continuous ψ) (hK : HasCompactSupport ψ) (hS : tsupport ψ ⊆ Ioi a) :
      (∫ t, ψ t • (r • f + s • g) t) =
        r • (∫ t, ψ t • f t) + s • (∫ t, ψ t • g t) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_add]
    simp_rw [smul_comm (ψ _) r, smul_comm (ψ _) s]
    have hi : Integrable (fun t ↦ r • ψ t • f t) := (integrable_test hf hc hK hS).smul r
    have hj : Integrable (fun t ↦ s • ψ t • g t) := (integrable_test hg hc hK hS).smul s
    rw [integral_add hi hj, integral_smul, integral_smul]
  rw [he hg₁ hg₂ (hφ.deriv' (n := ∞)).continuous hk.deriv (tsupport_deriv_subset.trans hs),
    he hv₁ hv₂ hφ.continuous hk hs, h₁ φ hφ hk hs, h₂ φ hφ hk hs, smul_neg, smul_neg, neg_add]

private theorem weak_reflection {a : ℝ} {g v : ℝ → L²}
    (hg : LocallyIntegrableOn g (Ioi a)) (hv : LocallyIntegrableOn v (Ioi a))
    (h : Weak[a] g v) :
    Weak[a] (temporalSpatialReflection ∘ g) (temporalSpatialReflection ∘ v) := by
  intro φ hφ hk hs
  simp only [Function.comp_apply, ← temporalSpatialReflection.map_smul]
  rw [temporalSpatialReflection.integral_comp_comm
    (integrable_test hg (hφ.deriv' (n := ∞)).continuous hk.deriv (tsupport_deriv_subset.trans hs)),
    temporalSpatialReflection.integral_comp_comm (integrable_test hv hφ.continuous hk hs),
    h φ hφ hk hs, map_neg]

private theorem slice_linear (n : ℕ) {u v : L²} {f g : Space → ℂ} (r s : ℝ)
    (hu : u =ᵐ[dx] fun ξ ↦ japaneseBracket ξ ^ (-(n : ℤ)) • f ξ)
    (hv : v =ᵐ[dx] fun ξ ↦ japaneseBracket ξ ^ (-(n : ℤ)) • g ξ) :
    (r • u + s • v : L²) =ᵐ[dx] fun ξ ↦
      japaneseBracket ξ ^ (-(n : ℤ)) • (r • f ξ + s • g ξ) := by
  filter_upwards [Lp.coeFn_add (r • u) (s • v), Lp.coeFn_smul r u, Lp.coeFn_smul s v,
    hu, hv] with ξ h₁ h₂ h₃ h₄ h₅
  simp only [h₁, Pi.add_apply, h₂, h₃, Pi.smul_apply, h₄, h₅, smul_add]
  rw [smul_comm r, smul_comm s]

private theorem slice_reflection (n : ℕ) {u : L²} {f : Space → ℂ}
    (hu : u =ᵐ[dx] fun ξ ↦ japaneseBracket ξ ^ (-(n : ℤ)) • f ξ) :
    temporalSpatialReflection u =ᵐ[dx] fun ξ ↦
      japaneseBracket ξ ^ (-(n : ℤ)) • conj (f (-ξ)) := by
  refine (spatialReflection_slice hu).mono fun ξ hξ ↦ ?_
  rw [hξ]
  dsimp only
  rw [japaneseBracket_neg, Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal]

private theorem decoded_linear {a : ℝ} (G : E[a] →L[ℝ] E[a]) (m : ST → ℝ)
    (r s : ℝ) (F H : E[a]) :
    (fun z ↦ m z • G (r • F + s • H) z) =ᵐ[sourceTailMeasure a]
      fun z ↦ r • (m z • G F z) + s • (m z • G H z) := by
  rw [map_add, map_smul, map_smul]
  filter_upwards [Lp.coeFn_add (r • G F) (s • G H), Lp.coeFn_smul r (G F),
    Lp.coeFn_smul s (G H)] with z h₁ h₂ h₃
  simp only [h₁, Pi.add_apply, h₂, h₃, Pi.smul_apply, smul_add]
  rw [smul_comm (m z) r, smul_comm (m z) s]

private theorem decoded_reflection {a : ℝ} (G : E[a] →L[ℝ] E[a]) {m : ST → ℝ}
    (hm : ∀ z, m (z.1, -z.2) = m z)
    (hG : ∀ F : E[a], G (J[a] F) = J[a] (G F)) (F : E[a]) :
    (fun z ↦ m z • G (J[a] F) z) =ᵐ[sourceTailMeasure a]
      R(fun z ↦ m z • G F z) := by
  filter_upwards [coeFn_jointConjReflection_ae (G F)] with z hz
  simp only [hG F, temporalReflect, hm, hz, Complex.real_smul, map_mul, Complex.conj_ofReal]

/-- The order-zero cutoff and its weak velocity inherit the real linearity and
conjugate reflection of a decoded contraction. The order-minus-one velocity
itself is compared by injectivity of the inclusion into order minus two. -/
theorem temporal_branch_linearity {a : ℝ} (χ : S) (hχ : ∀ x, conj (χ x) = χ x)
    (G : E[a] →L[ℝ] E[a]) (hG : ∀ F : E[a], G (J[a] F) = J[a] (G F))
    (m : ST → ℝ) (hm : ∀ z, m (z.1, -z.2) = m z)
    (w u U : E[a] → ℝ → L²) (g V : E[a] → ST → ℂ)
    (hwloc : ∀ F, LocallyIntegrable (w F) ν[a])
    (hw : ∀ F, ∀ᵐ t ∂ν[a], w F t =ᵐ[dx] fun ξ ↦ m (t, ξ) • G F (t, ξ))
    (hg : ∀ F, ∀ᵐ t ∂ν[a], temporalPDECutoff 0 χ (w F t) =ᵐ[dx] fun ξ ↦ g F (t, ξ))
    (hgmeas : ∀ F, AEStronglyMeasurable (g F) (sourceTailMeasure a))
    (hVmeas : ∀ F, Measurable (V F))
    (huloc : ∀ F r, a < r → MemLp (u F) 2 (volume.restrict (Ioo a r)))
    (hU : ∀ F, ∀ᵐ t ∂ν[a], U F t =ᵐ[dx] fun ξ ↦ (japaneseBracket ξ)⁻¹ • V F (t, ξ))
    (hlower : ∀ F, ∀ᵐ t ∂ν[a], backwardBesselLower 1 (U F t) = u F t)
    (hweak : ∀ F (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
      (∫ t, deriv φ t • backwardBesselLower 2 (temporalPDECutoff 0 χ (w F t))) =
        -(∫ t, φ t • u F t)) :
    (∀ (r s : ℝ) F H, g (r • F + s • H) =ᵐ[sourceTailMeasure a] r • g F + s • g H) ∧
    (∀ (r s : ℝ) F H, V (r • F + s • H) =ᵐ[sourceTailMeasure a] r • V F + s • V H) ∧
    (∀ F, g (J[a] F) =ᵐ[sourceTailMeasure a] R(g F)) ∧
    (∀ F, V (J[a] F) =ᵐ[sourceTailMeasure a] R(V F)) := by
  let q (F : E[a]) (t : ℝ) := temporalPDECutoff 0 χ (w F t)
  let B := (backwardBesselLower 2).restrictScalars ℝ
  have hqloc (F) : LocallyIntegrableOn (B ∘ q F) (Ioi a) :=
    (B.comp ((temporalPDECutoff 0 χ).restrictScalars ℝ)).locallyIntegrableOn_comp
      (locallyIntegrableOn_of_locallyIntegrable_restrict (hwloc F))
  have hvloc (F) := loc_of_initial_memLp (huloc F)
  have hwlin (r s : ℝ) (F H : E[a]) : w (r • F + s • H) =ᵐ[ν[a]] r • w F + s • w H := by
    filter_upwards [hw (r • F + s • H), hw F, hw H,
      Measure.ae_ae_of_ae_prod (decoded_linear G m r s F H)] with t h₁ h₂ h₃ h₄
    apply Lp.ext
    have hs := slice_linear 0 r s
      (by simpa only [Nat.cast_zero, neg_zero, zpow_zero, one_smul] using h₂ :
        w F t =ᵐ[dx] fun ξ ↦ japaneseBracket ξ ^ (-((0 : ℕ) : ℤ)) • (m (t, ξ) • G F (t, ξ)))
      (by simpa only [Nat.cast_zero, neg_zero, zpow_zero, one_smul] using h₃ :
        w H t =ᵐ[dx] fun ξ ↦ japaneseBracket ξ ^ (-((0 : ℕ) : ℤ)) • (m (t, ξ) • G H (t, ξ)))
    simp only [Nat.cast_zero, neg_zero, zpow_zero, one_smul] at hs
    exact h₁.trans (EventuallyEq.trans h₄ hs.symm)
  have hwref (F : E[a]) : w (J[a] F) =ᵐ[ν[a]] temporalSpatialReflection ∘ w F := by
    filter_upwards [hw (J[a] F), hw F,
      Measure.ae_ae_of_ae_prod (decoded_reflection G hm hG F)] with t h₁ h₂ h₃
    exact Lp.ext (h₁.trans (EventuallyEq.trans h₃ (spatialReflection_slice h₂).symm))
  have hglin (r s : ℝ) (F H : E[a]) : q (r • F + s • H) =ᵐ[ν[a]] r • q F + s • q H := by
    filter_upwards [hwlin r s F H] with t ht
    change temporalPDECutoff 0 χ (w (r • F + s • H) t) =
      r • temporalPDECutoff 0 χ (w F t) + s • temporalPDECutoff 0 χ (w H t)
    rw [ht]
    let P := (temporalPDECutoff 0 χ).restrictScalars ℝ
    change P (r • w F t + s • w H t) = r • P (w F t) + s • P (w H t)
    simp only [map_add, map_smul]
  have hgref (F : E[a]) : q (J[a] F) =ᵐ[ν[a]] temporalSpatialReflection ∘ q F := by
    filter_upwards [hwref F] with t ht
    change temporalPDECutoff 0 χ (w (J[a] F) t) =
      temporalSpatialReflection (temporalPDECutoff 0 χ (w F t))
    rw [ht, Function.comp_apply, temporalPDECutoff_reflection χ hχ]
  have hulin (r s : ℝ) (F H : E[a]) : u (r • F + s • H) =ᵐ[ν[a]] r • u F + s • u H := by
    have hq : (B ∘ q (r • F + s • H)) =ᵐ[ν[a]] r • (B ∘ q F) + s • (B ∘ q H) := by
      filter_upwards [hglin r s F H] with t ht
      simp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, ht, map_add, map_smul]
    apply ae_eq_of_weak_time_deriv_Ioi (hvloc _) ((hvloc F).smul r |>.add ((hvloc H).smul s))
      (hweak _)
    intro φ hφ hk hs
    change (∫ t, deriv φ t • (B ∘ q (r • F + s • H)) t) = _
    rw [integral_test_congr (tsupport_deriv_subset.trans hs) hq]
    exact weak_linear r s (hqloc F) (hqloc H) (hvloc F) (hvloc H) (hweak F) (hweak H) φ hφ hk hs
  have huref (F : E[a]) : u (J[a] F) =ᵐ[ν[a]] temporalSpatialReflection ∘ u F := by
    have hq : (B ∘ q (J[a] F)) =ᵐ[ν[a]] temporalSpatialReflection ∘ (B ∘ q F) := by
      filter_upwards [hgref F] with t ht
      change backwardBesselLower 2 (q (J[a] F) t) =
        temporalSpatialReflection (backwardBesselLower 2 (q F t))
      rw [ht, Function.comp_apply, lower_reflection]
    apply ae_eq_of_weak_time_deriv_Ioi (hvloc _)
      (temporalSpatialReflection.locallyIntegrableOn_comp (hvloc F)) (hweak _)
    intro φ hφ hk hs
    change (∫ t, deriv φ t • (B ∘ q (J[a] F)) t) = _
    rw [integral_test_congr (tsupport_deriv_subset.trans hs) hq]
    exact weak_reflection (hqloc F) (hvloc F) (hweak F) φ hφ hk hs
  have hUlin (r s : ℝ) (F H : E[a]) : U (r • F + s • H) =ᵐ[ν[a]] r • U F + s • U H := by
    filter_upwards [hulin r s F H, hlower (r • F + s • H), hlower F, hlower H] with t h h₁ h₂ h₃
    apply backwardBesselLower_injective 1
    let P := (backwardBesselLower 1).restrictScalars ℝ
    change P (U (r • F + s • H) t) = P (r • U F t + s • U H t)
    simp only [map_add, map_smul]
    exact h₁.trans (h.trans (congrArg₂ (fun x y : L² ↦ r • x + s • y) h₂ h₃).symm)
  have hUref (F : E[a]) : U (J[a] F) =ᵐ[ν[a]] temporalSpatialReflection ∘ U F := by
    filter_upwards [huref F, hlower (J[a] F), hlower F] with t h h₁ h₂
    apply backwardBesselLower_injective 1
    simp only [Function.comp_apply, lower_reflection, h₁, h₂, h]
  have hg₀ (F) : ∀ᵐ t ∂ν[a], q F t =ᵐ[dx]
      fun ξ ↦ japaneseBracket ξ ^ (-((0 : ℕ) : ℤ)) • g F (t, ξ) := by
    simpa only [Nat.cast_zero, neg_zero, zpow_zero, one_smul] using hg F
  have hU₁ (F) : ∀ᵐ t ∂ν[a], U F t =ᵐ[dx]
      fun ξ ↦ japaneseBracket ξ ^ (-((1 : ℕ) : ℤ)) • V F (t, ξ) := by
    simpa only [Nat.cast_one, zpow_neg, zpow_one] using hU F
  have ref_meas {f : ST → ℂ} (hf : AEStronglyMeasurable f (sourceTailMeasure a)) :
      AEStronglyMeasurable R(f) (sourceTailMeasure a) :=
    Complex.continuous_conj.comp_aestronglyMeasurable
      (hf.comp_quasiMeasurePreserving (measurePreserving_joint_frequency_neg (ν[a])).quasiMeasurePreserving)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r s F H
    refine ae_eq_joint_of_bessel_slices 0 (hgmeas _) (((hgmeas F).const_smul r).add
      ((hgmeas H).const_smul s)) (hg₀ _) ?_ (hglin r s F H)
    filter_upwards [hg₀ F, hg₀ H] with t hF hH
    exact slice_linear 0 r s hF hH
  · intro r s F H
    refine ae_eq_joint_of_bessel_slices 1 (hVmeas _).aestronglyMeasurable
      (((hVmeas F).const_smul r).add ((hVmeas H).const_smul s)).aestronglyMeasurable
      (hU₁ _) ?_ (hUlin r s F H)
    filter_upwards [hU₁ F, hU₁ H] with t hF hH
    exact slice_linear 1 r s hF hH
  · intro F
    refine ae_eq_joint_of_bessel_slices 0 (hgmeas _) (ref_meas (hgmeas F))
      (hg₀ _) ?_ (hgref F)
    filter_upwards [hg₀ F] with t ht
    exact slice_reflection 0 ht
  · intro F
    refine ae_eq_joint_of_bessel_slices 1 (hVmeas _).aestronglyMeasurable
      (ref_meas (hVmeas F).aestronglyMeasurable) (hU₁ _) ?_ (hUref F)
    filter_upwards [hU₁ F] with t ht
    exact slice_reflection 1 ht

/-- The weighted coordinates of real adjoint tests and their closure are fixed
by conjugate reflection. In particular the contraction from
`exists_weightedLevelInverse` vanishes on the negative eigenspace. -/
theorem weighted_level_inverse_eq_zero_of_reflection_neg {a : ℝ} {T : Type*}
    [AddCommGroup T] [Module ℝ T] (test : T →ₗ[ℝ] (ST → ℝ))
    (m : ST → ℝ) (hm : ∀ z, m (z.1, -z.2) = m z)
    (hi : ∀ p t, Integrable (fun x : Space ↦ (test p (t, x) : ℂ)))
    (hLp : ∀ p, MemLp (fun z ↦ m z • weightedLevelTestFourier (test p) z) 2 (sourceTailMeasure a))
    (G : E[a] →L[ℝ] E[a]) (hG : ∀ F : E[a], G (J[a] F) = J[a] (G F))
    (hRange : ∀ F, G F ∈ (LinearMap.range (weightedLevelTestCoordinate test m hi hLp)).topologicalClosure)
    {F : E[a]} (hF : J[a] F = -F) : G F = 0 := by
  have hfix : G F ∈ jointHermitianSubspace (ν[a]) := by
    refine ((Submodule.topologicalClosure_minimal _ ?_ (isClosed_jointHermitianSubspace (ν[a]))) (hRange F))
    rintro _ ⟨p, rfl⟩
    apply (mem_jointHermitianSubspace_iff _).2
    exact ((joint_hermitian_ae_weightedLevelTestFourier (test p) (ν[a])).smul_even
      (Eventually.of_forall hm)).congr (weightedLevelTestCoordinate_ae test m hi hLp p).symm
  have he := (jointConjReflection_eq_self_iff (G F)).2 hfix
  have hn := hG F
  rw [hF, map_neg, he] at hn
  refine smul_right_injective (E[a]) (show (2 : ℝ) ≠ 0 by norm_num) ?_
  simpa only [smul_zero, two_smul] using (neg_eq_iff_add_eq_zero.mp hn)

private def hermitianPart {a : ℝ} (F : E[a]) : E[a] :=
  (1 / 2 : ℝ) • (F + J[a] F)

private theorem hermitianPart_fixed {a : ℝ} (F : E[a]) : J[a] (hermitianPart F) = hermitianPart F := by
  have hi := jointConjReflection_involutive (ν[a]) F
  simp only [hermitianPart, map_smul, map_add, hi, add_comm]

private theorem hermitianPart_norm_le {a : ℝ} (F : E[a]) : ‖hermitianPart F‖ ≤ ‖F‖ := by
  rw [hermitianPart, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc
    (1 / 2 : ℝ) * ‖F + J[a] F‖ ≤ (1 / 2 : ℝ) * (‖F‖ + ‖J[a] F‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ = ‖F‖ := by rw [(J[a]).norm_map]; ring

private theorem inverse_hermitianPart {a : ℝ} (G : E[a] →L[ℝ] E[a])
    (hzero : ∀ F : E[a], J[a] F = -F → G F = 0) (F : E[a]) : G (hermitianPart F) = G F := by
  have hi := jointConjReflection_involutive (ν[a]) F
  have hneg : J[a] (F - J[a] F) = -(F - J[a] F) := by
    rw [map_sub, hi, neg_sub]
  have he : G F = G (J[a] F) := sub_eq_zero.mp (by simpa only [map_sub] using hzero _ hneg)
  simp only [hermitianPart, map_smul, map_add, ← he, ← two_smul ℝ (G F), smul_smul]
  norm_num

private theorem acts_on_reflection_eigenspaces {a : ℝ} {f : E[a] → ST → ℂ}
    (hlin : ∀ (r s : ℝ) F H, f (r • F + s • H) =ᵐ[sourceTailMeasure a] r • f F + s • f H)
    (hcomm : ∀ F, f (J[a] F) =ᵐ[sourceTailMeasure a] R(f F)) :
    (∀ F : E[a], J[a] F = F → joint_hermitian_ae (sourceTailMeasure a) (f F)) ∧
    (∀ F : E[a], J[a] F = -F → R(f F) =ᵐ[sourceTailMeasure a] -f F) := by
  constructor
  · intro F hF
    have h := hcomm F
    rw [hF] at h
    filter_upwards [h] with z hz
    change f F z = conj (f F (z.1, -z.2)) at hz
    rw [hz, Complex.conj_conj]
  · intro F hF
    have h := hcomm F
    rw [hF] at h
    have hn := hlin (-1) 0 F F
    simp only [neg_one_smul, zero_smul, add_zero] at hn
    exact h.symm.trans hn

/-- Select the localized temporal outputs from the assembled estimate on the
Hermitian inputs of the decoded contraction. If the contraction vanishes on
the negative eigenspace, projecting the input leaves the decoded field
unchanged and can only improve the right-hand side of the weighted estimate. -/
theorem exists_weighted_level_temporal_branch {A t K : ℕ → ℝ} {h δ C_b a C : ℝ}
    (hSchedule : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i) (hh : 0 < h) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    (hC : 0 ≤ C) (χ : S) (hχ : ∀ x, conj (χ x) = χ x)
    (G : E[a] →L[ℝ] E[a]) (hG : ∀ F : E[a], G (J[a] F) = J[a] (G F))
    (hzero : ∀ F : E[a], J[a] F = -F → G F = 0) :
    let m := fun z ↦ (weightedLevelFrequencyWeight hSchedule t K (100 * δ) h δ C_b z)⁻¹
    let W := sourceTemporalWeightedProfile hSchedule t K (100 * δ) h δ (2 * C_b)
    let wF := fun (F : E[a]) z ↦ m z • G F z
    let w := fun F ↦ jointSpatialSlice (wF F)
    let q := fun (F : E[a]) t ↦ temporalPDECutoff 0 χ (w F t)
    let g := fun F ↦ (temporalPhysicalCutoffCoefficient χ).applyCutoff (wF F)
    (∀ F : E[a], J[a] F = F →
      ∃ (u U : ℝ → L²) (V : ST → ℂ), Measurable V ∧
        (∀ᵐ x ∂ν[a], q F x =ᵐ[dx] fun ξ ↦ g F (x, ξ)) ∧
        (∀ r, a < r → MemLp u 2 (volume.restrict (Ioo a r))) ∧
        (∀ᵐ x ∂ν[a], U x =ᵐ[dx] fun ξ ↦ (japaneseBracket ξ)⁻¹ • V (x, ξ)) ∧
        (∀ᵐ x ∂ν[a], backwardBesselLower 1 (U x) = u x) ∧
        (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
          (∫ x, deriv φ x • backwardBesselLower 2 (q F x)) = -(∫ x, φ x • u x)) ∧
        MemLp (W 0 (g F)) 2 (sourceTailMeasure a) ∧ MemLp (W 1 V) 2 (sourceTailMeasure a) ∧
        lpNorm (W 0 (g F)) 2 (sourceTailMeasure a) + lpNorm (W 1 V) 2 (sourceTailMeasure a) ≤ C * ‖F‖) →
    ∃ (u : E[a] → ℝ → L²) (V : E[a] → ST → ℂ),
      (∀ (r s : ℝ) F H, g (r • F + s • H) =ᵐ[sourceTailMeasure a] r • g F + s • g H) ∧
      (∀ (r s : ℝ) F H, V (r • F + s • H) =ᵐ[sourceTailMeasure a] r • V F + s • V H) ∧
      (∀ F, g (J[a] F) =ᵐ[sourceTailMeasure a] R(g F)) ∧
      (∀ F, V (J[a] F) =ᵐ[sourceTailMeasure a] R(V F)) ∧
      (∀ F : E[a], J[a] F = F → joint_hermitian_ae (sourceTailMeasure a) (g F) ∧
        joint_hermitian_ae (sourceTailMeasure a) (V F)) ∧
      (∀ F : E[a], J[a] F = -F → R(g F) =ᵐ[sourceTailMeasure a] -g F ∧ R(V F) =ᵐ[sourceTailMeasure a] -V F) ∧
      ∀ F, Measurable (V F) ∧
        (∀ᵐ x ∂ν[a], q F x =ᵐ[dx] fun ξ ↦ g F (x, ξ)) ∧
        (∀ᵐ x ∂ν[a], u F x =ᵐ[dx] fun ξ ↦ (japaneseBracket ξ ^ (2 : ℕ))⁻¹ • V F (x, ξ)) ∧
        (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
          (∫ x, deriv φ x • backwardBesselLower 2 (q F x)) = -(∫ x, φ x • u F x)) ∧
        MemLp (W 0 (g F)) 2 (sourceTailMeasure a) ∧ MemLp (W 1 (V F)) 2 (sourceTailMeasure a) ∧
        lpNorm (W 0 (g F)) 2 (sourceTailMeasure a) + lpNorm (W 1 (V F)) 2 (sourceTailMeasure a) ≤ C * ‖F‖ := by
  intro m W wF w q g hLocalized
  have hproj (F : E[a]) : wF (hermitianPart F) = wF F := by
    simp only [wF, inverse_hermitianPart G hzero]
  have hall (F : E[a]) := hLocalized (hermitianPart F) (hermitianPart_fixed F)
  simp only [q, g, w, hproj] at hall
  choose u U V hVm hg hlocal hs hLower hweak hgb hVb hb using hall
  have hwMem (F : E[a]) : MemLp (wF F) 2 (sourceTailMeasure a) :=
    (memLp_sourceMinusWeight_decode (K := K) (h := h) (C := C_b)
      ht hA hSchedule (mul_nonneg (by norm_num) hδ) hδ ha (G F)).1
  have hwm (F : E[a]) := memLp_jointSpatialSlice (hwMem F)
  have hgm (F : E[a]) : AEStronglyMeasurable (g F) (sourceTailMeasure a) :=
    (temporal_scheduled_join_memLp hSchedule ht hh hδ ha (hVm F) (hgb F) (hVb F)).1.aestronglyMeasurable
  obtain ⟨hgl, hVl, hgr, hVr⟩ := temporal_branch_linearity χ hχ G hG m
    (fun z ↦ congrArg Inv.inv (weightedLevelFrequencyWeight_even hSchedule t K (100 * δ) h δ C_b z))
    w u U g V (fun F ↦ (hwm F).1.locallyIntegrable (by norm_num)) (fun F ↦ (hwm F).2.1)
    hg hgm hVm hlocal hs hLower hweak
  obtain ⟨hgp, hgn⟩ := acts_on_reflection_eigenspaces hgl hgr
  obtain ⟨hVp, hVn⟩ := acts_on_reflection_eigenspaces hVl hVr
  refine ⟨u, V, hgl, hVl, hgr, hVr, fun F hF ↦ ⟨hgp F hF, hVp F hF⟩,
    fun F hF ↦ ⟨hgn F hF, hVn F hF⟩, fun F ↦
      ⟨hVm F, hg F, ?_, hweak F, hgb F, hVb F, (hb F).trans
        (mul_le_mul_of_nonneg_left (hermitianPart_norm_le F) hC)⟩⟩
  filter_upwards [hs F, hLower F] with x hx hl
  rw [← hl]
  filter_upwards [backwardBesselLower_ae 1 (U F x), hx] with ξ h₁ h₂
  simp only [h₁, h₂, Nat.cast_one, zpow_neg, zpow_one, smul_smul, ← mul_inv, pow_two]

/-- The source norm in the assembled temporal estimate is exactly the norm
of the level inverse's input when the tail logarithm is positive. -/
theorem sourceX0_weighted_level_decode {A t K : ℕ → ℝ} {h δ C_b a : ℝ}
    (hSchedule : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (hL : ∀ x > a, 0 < levelDelayLog h δ x) (F : E[a]) :
    let H := sourceScheduleScale h δ
    let W := weightedLevelFrequencyWeight hSchedule t K (100 * δ) h δ C_b⁻¹
    let raw := fun z ↦ weightedFourierSourceReciprocal (levelDelayLog h δ) W z • F z
    MemLp (sourceX0Profile H W raw) 2 (sourceTailMeasure a) ∧
      sourceX0 (sourceTailMeasure a) H W raw = ‖F‖ := by
  intro H W raw
  have hpos : ∀ᵐ z ∂sourceTailMeasure a, 0 < levelDelayLog h δ z.1 ∧ W z ≠ 0 :=
    (ae_time_gt_on_late_product volume volume a).mono fun z hz ↦
      ⟨hL _ hz, (weightedLevelFrequencyWeight_pos hSchedule t K (100 * δ) h δ C_b⁻¹ z).ne'⟩
  obtain ⟨_, hmem, hn⟩ := weightedFourier_source_decode_norm hpos F
  have he : sourceX0Profile H W raw =
      fun z ↦ (levelDelayLog h δ z.1 ^ (1 / 4 : ℝ) * W z * (japaneseBracket z.2)⁻¹) • raw z := by
    funext z
    simp only [H, sourceX0Profile, sourceTimeWeight, levelDelayLog, mul_smul]
  exact ⟨he.symm ▸ hmem, (congrArg (fun f ↦ lpNorm f 2 (sourceTailMeasure a)) he).trans hn⟩

/-- The decoded level contraction supplies the integrability, slice and
weighted norm inputs to the assembled estimate, with field constant one. -/
theorem weighted_level_temporal_assembled_inputs {A t K : ℕ → ℝ} {h δ C_b a : ℝ}
    (hSchedule : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    (hL : ∀ x > a, 1 ≤ levelDelayLog h δ x)
    (G : E[a] →L[ℝ] E[a]) (hG : ‖G‖ ≤ 1) (F : E[a]) :
    let H := sourceScheduleScale h δ
    let Wplus := weightedLevelFrequencyWeight hSchedule t K (100 * δ) h δ C_b⁻¹
    let Wminus := weightedLevelFrequencyWeight hSchedule t K (100 * δ) h δ C_b
    let wF := fun z ↦ (Wminus z)⁻¹ • G F z
    let FF := fun z ↦ weightedFourierSourceReciprocal (levelDelayLog h δ) Wplus z • F z
    let w := jointSpatialSlice wF
    let f := jointSpatialSlice (sourceHnegOneProfile FF)
    let W := sourceTemporalWeightedProfile hSchedule t K (100 * δ) h δ C_b
    LocallyIntegrable w ν[a] ∧ LocallyIntegrable f ν[a] ∧
    (∀ᵐ x ∂ν[a], w x =ᵐ[dx] fun ξ ↦ wF (x, ξ)) ∧
    (∀ᵐ x ∂ν[a], f x =ᵐ[dx] fun ξ ↦
      ((japaneseBracket ξ ^ (-1 : ℤ) : ℝ) : ℂ) * FF (x, ξ)) ∧
    MemLp (sourceX0Profile H Wplus FF) 2 (sourceTailMeasure a) ∧
    MemLp (W 0 wF) 2 (sourceTailMeasure a) ∧
    lpNorm (W 0 wF) 2 (sourceTailMeasure a) ≤ sourceX0 (sourceTailMeasure a) H Wplus FF := by
  intro H Wplus Wminus wF FF w f W
  have hγ : 0 ≤ 100 * δ := mul_nonneg (by norm_num) hδ
  have hw := memLp_jointSpatialSlice
    (memLp_sourceMinusWeight_decode (K := K) (h := h) (C := C_b)
      ht hA hSchedule hγ hδ ha (G F)).1
  have hd : sourceX0Decode H Wplus F =ᵐ[sourceTailMeasure a] FF := by
    filter_upwards [ae_time_gt_on_late_product volume volume a] with z hz
    have hn := (zero_lt_one.trans_le (hL _ hz)).le
    simp only [FF, weightedFourierSourceReciprocal_eq_inv Wplus z hn,
      sourceX0Decode, H, sourceTimeWeight, levelDelayLog, mul_assoc]
  have hFLp : MemLp (sourceHnegOneProfile FF) 2 (sourceTailMeasure a) :=
    (memLp_sourceHnegOneProfile_sourceX0Decode (K := K) (C := C_b)
      ht hA hSchedule hγ hδ ha hL F).1.ae_eq
        (hd.mono fun z hz ↦ congrArg ((japaneseBracket z.2)⁻¹ • ·) hz)
  have hF := memLp_jointSpatialSlice hFLp
  obtain ⟨hmem, hnorm⟩ := sourceX0_weighted_level_decode (t := t) (K := K) (C_b := C_b)
    hSchedule (fun x hx ↦ zero_lt_one.trans_le (hL x hx)) F
  have hcancel : W 0 wF = ⇑(G F) := by
    funext z
    change (Wminus z * (sourceTemporalMultiplier h δ z.1 (japaneseBracket z.2))⁻¹ ^ (0 : ℕ)) •
      ((Wminus z)⁻¹ • G F z) = G F z
    rw [pow_zero, mul_one, smul_inv_smul₀ (weightedLevelFrequencyWeight_pos hSchedule t K
      (100 * δ) h δ C_b z).ne']
  refine ⟨hw.1.locallyIntegrable (by norm_num), hF.1.locallyIntegrable (by norm_num),
    hw.2.1, ?_, hmem, hcancel ▸ Lp.memLp (G F), ?_⟩
  · simpa only [sourceHnegOneProfile, zpow_neg, zpow_one, Complex.real_smul] using hF.2.1
  · rw [hcancel, ← toReal_eLpNorm]
    change ‖G F‖ ≤ sourceX0 (sourceTailMeasure a) H Wplus FF
    exact (G.le_opNorm F).trans (((mul_le_mul_of_nonneg_right hG (norm_nonneg _)).trans_eq
      (one_mul _)).trans_eq hnorm.symm)

/-- The compact real-test pairing of the decoded level contraction gives the
physical weak equation required by the assembled estimate on the Hermitian
eigenspace. The same cutoff branch on all inputs is then obtained from
`exists_weighted_level_temporal_branch`. -/
theorem weighted_level_temporal_assembled_physical {A t K : ℕ → ℝ} {h δ C_b a : ℝ}
    (hSchedule : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    (hL : ∀ x > a, 1 ≤ levelDelayLog h δ x)
    {Ω : Set Space} {B : ST → Space} {c V : ST → ℝ} {d : Fin 3 → Fin 3 → ST → ℝ}
    (hB : ContDiff ℝ ∞ B) (hc : ContDiff ℝ ∞ c) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (hV : ContDiff ℝ ∞ V) {C : ℝ → ℂ} {P : ℝ → S}
    (hpot : ∀ x y, backwardBesselPhysicalCoefficient (C x) (P x) y = (V (x, y) : ℂ))
    (G : E[a] →L[ℝ] E[a]) (hG : ∀ F : E[a], G (J[a] F) = J[a] (G F))
    (F : E[a]) (hF : J[a] F = F) :
    let Wplus := weightedLevelFrequencyWeight hSchedule t K (100 * δ) h δ C_b⁻¹
    let Wminus := weightedLevelFrequencyWeight hSchedule t K (100 * δ) h δ C_b
    let wF := fun z ↦ (Wminus z)⁻¹ • G F z
    let FF := fun z ↦ weightedFourierSourceReciprocal (levelDelayLog h δ) Wplus z • F z
    let w := jointSpatialSlice wF
    let f := jointSpatialSlice (sourceHnegOneProfile FF)
    let adjoint := weightedLevelWaveAdjoint (Ioi a ×ˢ Ω) (V := V) hB hc hd
    (∀ p : weightedLevelCompactTests (Ioi a ×ˢ Ω),
      let l := fun z ↦ wF z * conj (weightedLevelTestFourier (adjoint p) z)
      let r := fun z ↦ FF z * conj (weightedLevelTestFourier (p : ST → ℝ) z)
      Integrable l (sourceTailMeasure a) ∧ Integrable r (sourceTailMeasure a) ∧
      (∫ z, (l z).re ∂sourceTailMeasure a) = ∫ z, (r z).re ∂sourceTailMeasure a) →
    ∀ (p : ST → ℂ) (hp : ContDiff ℝ ∞ p) (hpc : HasCompactSupport p),
      tsupport p ⊆ Ioi a ×ˢ Ω →
      (∫ x in Ioi a, backwardBesselReconstruct 0 (w x)
        (backwardTestWave_schwartzSlice hB hc hd hp hpc x)) =
        ∫ x in Ioi a, physicalHnegOneSlice (f x) (weightedPhysicalTestSlice p hp hpc x) -
          backwardBesselReconstruct (-2)
            (backwardBesselCoefficient (-2) (C x) (P x) (backwardBesselLower 2 (w x)))
            (weightedPhysicalTestSlice p hp hpc x) := by
  intro Wplus Wminus wF FF w f adjoint hpair p hp hpc hps
  have hγ : 0 ≤ 100 * δ := mul_nonneg (by norm_num) hδ
  have hFreal := (jointConjReflection_eq_self_iff F).1 hF
  have hwReal : joint_hermitian_ae (sourceTailMeasure a) wF :=
    (weightedFourier_decode_hermitian hG
      (measurable_weightedLevelFrequencyWeight ht hSchedule K (100 * δ) h δ C_b).inv.aemeasurable
      (ae_of_all _ fun z ↦ congrArg Inv.inv
        (weightedLevelFrequencyWeight_even hSchedule t K (100 * δ) h δ C_b z)) hFreal).2
  have hFFreal : joint_hermitian_ae (sourceTailMeasure a) FF :=
    hFreal.smul_even (weightedFourierSourceReciprocal_even (levelDelayLog h δ)
      (ae_of_all _ (weightedLevelFrequencyWeight_even hSchedule t K (100 * δ) h δ C_b⁻¹)))
  have hwLp : MemLp wF 2 (sourceTailMeasure a) :=
    (memLp_sourceMinusWeight_decode (K := K) (h := h) (C := C_b)
      ht hA hSchedule hγ hδ ha (G F)).1
  have he : sourceX0Decode (sourceScheduleScale h δ) Wplus F =ᵐ[sourceTailMeasure a] FF := by
    filter_upwards [ae_time_gt_on_late_product volume volume a] with z hz
    have hn := (zero_lt_one.trans_le (hL _ hz)).le
    simp only [FF, weightedFourierSourceReciprocal_eq_inv Wplus z hn,
      sourceX0Decode, sourceTimeWeight, levelDelayLog, mul_assoc]
  have hFLp : MemLp (sourceHnegOneProfile FF) 2 (sourceTailMeasure a) :=
    (memLp_sourceHnegOneProfile_sourceX0Decode (K := K) (C := C_b)
      ht hA hSchedule hγ hδ ha hL F).1.ae_eq
        (he.mono fun z hz ↦ congrArg ((japaneseBracket z.2)⁻¹ • ·) hz)
  exact (weighted_level_physical_weak_equation hB hc hd hV hpot hwLp hFLp
    (fun _ qhq qhc qhs ↦ weighted_level_complex_adjoint_pairing hB hc hd hV adjoint
      (weightedLevelWaveAdjoint_apply hB hc hd) hwReal hFFreal hpair qhq qhc qhs)
    p hp hpc hps).2.2.2

/-- Apply the assembled estimate to the actual decoded level contraction.
The schedule and time threshold are independent of the forcing. The compact
test pairing is the one supplied by the weighted level inverse. -/
theorem exists_temporal_assembled_level_branch
    {h δ C_b b a₀ B₀ : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ)
    (hCb : 1 ≤ C_b) (ha₀ : 0 ≤ a₀)
    {Ksp Ω : Set Space} (hKsp : IsCompact Ksp)
    {B : ST → Space} {c W₀ : ST → ℝ} {d : Fin 3 → Fin 3 → ST → ℝ}
    (v : Fin 3 → BackwardBesselCoefficientFamily)
    (m : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily)
    {Wconst : ℝ → ℂ} {Vprofile : ℝ → S} (V₀ : ℝ → ℝ)
    (hWconst : Continuous Wconst) (hVprofile : Continuous Vprofile)
    (hV₀ : Continuous V₀) (hB₀ : 0 ≤ B₀) (hVbound : ∀ x, |V₀ x| ≤ B₀)
    (hB : ContDiff ℝ ∞ B) (hc : ContDiff ℝ ∞ c) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (hW₀ : Measurable W₀)
    (hmatch : ∀ t i x,
      backwardBesselPhysicalCoefficient ((v i).constant t) ((v i).profile t) x = (B (t, x) i : ℂ))
    (hmatchDeriv : ∀ t i x,
      backwardBesselPhysicalCoefficient ((v i).constantDeriv t) ((v i).profileDeriv t) x =
        ((fderiv ℝ B (t, x) (1, 0)) i : ℂ))
    (hhalf : ∀ t x, c (t, x) =
      (∑ i : Fin 3, fderiv ℝ (fun y ↦ B (t, y) i) x (EuclideanSpace.basisFun (Fin 3) ℝ i)) / 2 - b)
    (hhalfDeriv : ∀ t x, fderiv ℝ c (t, x) (1, 0) =
      (∑ i : Fin 3, fderiv ℝ (fun y ↦ (fderiv ℝ B (t, y) (1, 0)) i) x (EuclideanSpace.basisFun (Fin 3) ℝ i)) / 2)
    (hmetric : ∀ t i j x,
      backwardBesselPhysicalCoefficient ((m j i).constant t) ((m j i).profile t) x =
        (d i j (t, x) : ℂ))
    (hW : ∀ t x, backwardBesselPhysicalCoefficient (Wconst t) (Vprofile t) x = (W₀ (t, x) : ℂ))
    (χ : Space → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχΩ : tsupport χ ⊆ Ω)
    {βInf βtInf : Fin 3 → ℝ → ℝ} {dInf : Fin 3 → Fin 3 → ℝ → ℝ} {WInf : ℝ → ℝ}
    (hβ : ∀ i, JoinCoefficientJetBounds Ksp (Ioi a₀) (sourceScheduleScale h δ) 2
      (fun a x ↦ B (a, x) i) (βInf i))
    (hβt : ∀ i, JoinCoefficientJetBounds Ksp (Ioi a₀) (sourceScheduleScale h δ) 1
      (fun a x ↦ (fderiv ℝ B (a, x) (1, 0)) i) (βtInf i))
    (hD : ∀ i j, JoinCoefficientJetBounds Ksp (Ioi a₀) (sourceScheduleScale h δ) 1
      (fun a x ↦ d i j (a, x)) (dInf i j))
    (hPot : JoinCoefficientJetBounds Ksp (Ioi a₀) (sourceScheduleScale h δ) 0
      (fun a x ↦ W₀ (a, x)) WInf)
    (hPotential : ContDiff ℝ ∞ (fun z : ST ↦ W₀ z +
      (sourceScheduleScale h δ z.1 ^ (2 : ℕ))⁻¹ * V₀ z.1)) :
    let H := sourceScheduleScale h δ
    let χ₁ : S := (hχc.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hχ)
    ∃ ε : ℕ → ℝ, (∀ i, ε i ∈ Ioc (0 : ℝ) 1) ∧
    ∀ {A t K : ℕ → ℝ}
      (hSchedule : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop),
      (∀ i, 0 < t i) → (∀ i, 0 ≤ A i) →
      (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) →
      1 ≤ K 0 → (∀ i, 2 * K i ≤ K (i + 1)) →
      (∀ i x, A i - Real.sqrt (A i) ≤ x →
        K i ≤ Real.log (H x)⁻¹ ^ (1 / 16 : ℝ)) →
      ∀ aₛ, a₀ ≤ aₛ →
      (∀ x, aₛ < x → H x ≤ ε (sourceActiveLevels
        (fun i ↦ A i - Real.sqrt (A i)) hSchedule x).card) →
      ∃ T C : ℝ, aₛ ≤ T ∧ 0 ≤ C ∧ (∀ x, T < x → 1 < Real.log (H x)⁻¹) ∧
      ∀ a, T ≤ a →
      ∀ (G : E[a] →L[ℝ] E[a]), ‖G‖ ≤ 1 →
      (∀ F : E[a], G (J[a] F) = J[a] (G F)) →
      let Vpot := fun z : ST ↦ W₀ z + (H z.1 ^ (2 : ℕ))⁻¹ * V₀ z.1
      let adjoint := weightedLevelWaveAdjoint (Ioi a ×ˢ Ω) (V := Vpot) hB hc hd
      let Wplus := weightedLevelFrequencyWeight hSchedule t K (100 * δ) h δ C_b⁻¹
      let Wminus := weightedLevelFrequencyWeight hSchedule t K (100 * δ) h δ C_b
      let W := sourceTemporalWeightedProfile hSchedule t K (100 * δ) h δ (2 * C_b)
      let wF := fun (F : E[a]) z ↦ (Wminus z)⁻¹ • G F z
      let w := fun F ↦ jointSpatialSlice (wF F)
      let q := fun (F : E[a]) t ↦ temporalPDECutoff 0 χ₁ (w F t)
      let g := fun F ↦ (temporalPhysicalCutoffCoefficient χ₁).applyCutoff (wF F)
      (∀ F : E[a], J[a] F = -F → G F = 0) →
      (∀ F (p : weightedLevelCompactTests (Ioi a ×ˢ Ω)),
        let l := fun z ↦ wF F z * conj (weightedLevelTestFourier (adjoint p) z)
        let r := fun z ↦ (weightedFourierSourceReciprocal (levelDelayLog h δ) Wplus z • F z) *
          conj (weightedLevelTestFourier (p : ST → ℝ) z)
        Integrable l (sourceTailMeasure a) ∧ Integrable r (sourceTailMeasure a) ∧
        (∫ z, (l z).re ∂sourceTailMeasure a) = ∫ z, (r z).re ∂sourceTailMeasure a) →
      ∃ (u : E[a] → ℝ → L²) (V : E[a] → ST → ℂ),
        (∀ (r s : ℝ) F H, g (r • F + s • H) =ᵐ[sourceTailMeasure a] r • g F + s • g H) ∧
        (∀ (r s : ℝ) F H, V (r • F + s • H) =ᵐ[sourceTailMeasure a] r • V F + s • V H) ∧
        (∀ F, g (J[a] F) =ᵐ[sourceTailMeasure a] R(g F)) ∧
        (∀ F, V (J[a] F) =ᵐ[sourceTailMeasure a] R(V F)) ∧
        (∀ F : E[a], J[a] F = F → joint_hermitian_ae (sourceTailMeasure a) (g F) ∧
          joint_hermitian_ae (sourceTailMeasure a) (V F)) ∧
        (∀ F : E[a], J[a] F = -F → R(g F) =ᵐ[sourceTailMeasure a] -g F ∧ R(V F) =ᵐ[sourceTailMeasure a] -V F) ∧
        ∀ F, Measurable (V F) ∧
          (∀ᵐ x ∂ν[a], q F x =ᵐ[dx] fun ξ ↦ g F (x, ξ)) ∧
          (∀ᵐ x ∂ν[a], u F x =ᵐ[dx] fun ξ ↦ (japaneseBracket ξ ^ (2 : ℕ))⁻¹ • V F (x, ξ)) ∧
          (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
            (∫ x, deriv φ x • backwardBesselLower 2 (q F x)) = -(∫ x, φ x • u F x)) ∧
          MemLp (W 0 (g F)) 2 (sourceTailMeasure a) ∧ MemLp (W 1 (V F)) 2 (sourceTailMeasure a) ∧
          lpNorm (W 0 (g F)) 2 (sourceTailMeasure a) + lpNorm (W 1 (V F)) 2 (sourceTailMeasure a) ≤ C * ‖F‖ := by
  intro H χ₁
  obtain ⟨ε, hε, hAssembled⟩ := exists_temporal_assembled_estimate (Cw := 1)
    hh hh₁ hδ hCb zero_le_one ha₀ hKsp v m V₀ hWconst hVprofile hV₀ hB₀ hVbound
    hB hc hd hW₀ hmatch hmatchDeriv hhalf hhalfDeriv hmetric hW χ hχ hχc hχΩ hβ hβt hD hPot
  refine ⟨ε, hε, ?_⟩
  intro A t K hSchedule ht hA hgap hK₀ hK hcap aₛ haₛ hbudget
  obtain ⟨T, C, hT, hC, hlog, hLate⟩ :=
    hAssembled hSchedule ht hA hgap hK₀ hK hcap aₛ haₛ hbudget
  refine ⟨T, C, hT, hC, hlog, ?_⟩
  intro a ha G hnorm hComm Vpot adjoint Wplus Wminus W wF w q g hzero hPair
  have ha' : 0 ≤ a := ha₀.trans (haₛ.trans (hT.trans ha))
  have hL (x : ℝ) (hx : a < x) : 1 ≤ levelDelayLog h δ x := (hlog x (ha.trans_lt hx)).le
  have hχreal (x : Space) : conj (χ₁ x) = χ₁ x := Complex.conj_ofReal (χ x)
  refine exists_weighted_level_temporal_branch hSchedule ht hA hh hδ.le ha' hC χ₁ hχreal
    G hComm hzero ?_
  intro F hF
  obtain ⟨hwloc, hfloc, hwRep, hfRep, hfMem, hwMem, hbound⟩ :=
    weighted_level_temporal_assembled_inputs (C_b := C_b) hSchedule ht hA hδ.le ha' hL G hnorm F
  have hpot (x : ℝ) (y : Space) :
      backwardBesselPhysicalCoefficient
        (Wconst x + (((H x ^ (2 : ℕ))⁻¹ * V₀ x : ℝ) : ℂ)) (Vprofile x) y =
        (Vpot (x, y) : ℂ) := by
    change (Wconst x + (((H x ^ (2 : ℕ))⁻¹ * V₀ x : ℝ) : ℂ)) +
      (𝓕⁻ (Vprofile x) : S) y = _
    rw [add_right_comm]
    change backwardBesselPhysicalCoefficient (Wconst x) (Vprofile x) y +
      (((H x ^ (2 : ℕ))⁻¹ * V₀ x : ℝ) : ℂ) = _
    rw [hW, ← Complex.ofReal_add]
  have hphysical := weighted_level_temporal_assembled_physical (C_b := C_b)
    hSchedule ht hA hδ.le ha' hL hB hc hd hPotential hpot G hComm F hF (hPair F)
  obtain ⟨_, u, U, vF, hVm, hg, _, _, _, _, _, hu, hU, hl, hweak, hgm, hvm, hn⟩ :=
    hLate a ha hwloc hfloc hwRep hfRep hfMem hwMem (hbound.trans_eq (one_mul _).symm) hphysical
  have hsource := (sourceX0_weighted_level_decode (t := t) (K := K) (C_b := C_b)
    hSchedule (fun x hx ↦ zero_lt_one.trans_le (hL x hx)) F).2
  refine ⟨u, U, vF, hVm, hg, fun r hr ↦ (hu r hr).1, hU, hl, hweak, hgm, hvm, ?_⟩
  exact hn.trans_eq (congrArg (C * ·) hsource)

/-- Re-encode a source from the full source norm in the (X_0) coordinate
used by the weighted level inverse. The resulting pullback supplies the
linearity, reality and weighted inputs of `exists_joinLowError_operator`. -/
theorem temporal_branch_join_inputs {a C : ℝ} {H expo : ℝ → ℝ} {plus : ST → ℝ}
    (hH : Measurable H) (hf : Measurable expo) (hplus : Measurable plus)
    (heven : ∀ z, plus (z.1, -z.2) = plus z)
    (hpos : ∀ᵐ z ∂sourceTailMeasure a, 0 < H z.1 ∧ H z.1 < 1 ∧ 0 < plus z)
    (W : ℕ → (ST → ℂ) → ST → ℂ) (g V : E[a] → ST → ℂ)
    (hg : ∀ (r s : ℝ) F F', g (r • F + s • F') =ᵐ[sourceTailMeasure a] r • g F + s • g F')
    (hV : ∀ (r s : ℝ) F F', V (r • F + s • F') =ᵐ[sourceTailMeasure a] r • V F + s • V F')
    (hgr : ∀ F : E[a], g (J[a] F) =ᵐ[sourceTailMeasure a] R(g F))
    (hVr : ∀ F : E[a], V (J[a] F) =ᵐ[sourceTailMeasure a] R(V F))
    (hbound : ∀ F, MemLp (W 0 (g F)) 2 (sourceTailMeasure a) ∧
      MemLp (W 1 (V F)) 2 (sourceTailMeasure a) ∧
      lpNorm (W 0 (g F)) 2 (sourceTailMeasure a) + lpNorm (W 1 (V F)) 2 (sourceTailMeasure a) ≤ C * ‖F‖) :
    let decode := fun F : E[a] ↦ sourceDecode H expo plus F
    let enc : E[a] → E[a] := fun F ↦ (sourceDecode_lp_rep hH hf hplus hpos F).1.1.toLp
      (sourceX0Profile H plus (decode F))
    let g' := g ∘ enc
    let V' := V ∘ enc
    (∀ (r s : ℝ) F F', g' (r • F + s • F') =ᵐ[sourceTailMeasure a] r • g' F + s • g' F') ∧
    (∀ (r s : ℝ) F F', V' (r • F + s • F') =ᵐ[sourceTailMeasure a] r • V' F + s • V' F') ∧
    (∀ F, joint_hermitian_ae (sourceTailMeasure a) (decode F) →
      joint_hermitian_ae (sourceTailMeasure a) (g' F) ∧ joint_hermitian_ae (sourceTailMeasure a) (V' F)) ∧
    (∀ F : E[a], g' (J[a] F) =ᵐ[sourceTailMeasure a] R(g' F)) ∧
    (∀ F : E[a], V' (J[a] F) =ᵐ[sourceTailMeasure a] R(V' F)) ∧
    (∀ F : E[a], J[a] F = -F → R(g' F) =ᵐ[sourceTailMeasure a] -g' F ∧
      R(V' F) =ᵐ[sourceTailMeasure a] -V' F) ∧
    ∀ F, MemLp (W 0 (g' F)) 2 (sourceTailMeasure a) ∧
      MemLp (W 1 (V' F)) 2 (sourceTailMeasure a) ∧
      lpNorm (W 0 (g' F)) 2 (sourceTailMeasure a) + lpNorm (W 1 (V' F)) 2 (sourceTailMeasure a) ≤
        C * sourceX0 (sourceTailMeasure a) H plus (decode F) := by
  intro decode enc g' V'
  let m (z : ST) := sourceTimeWeight H z.1 * (plus z * (japaneseBracket z.2)⁻¹) *
    (sourceTotalWeight H expo plus z)⁻¹
  have hep (F : E[a]) : enc F =ᵐ[sourceTailMeasure a] fun z ↦ m z • F z := by
    refine ((sourceDecode_lp_rep hH hf hplus hpos F).1.1.coeFn_toLp).mono fun z hz ↦ ?_
    exact hz.trans (by simp only [m, sourceX0Profile, sourceDecode, mul_smul]; rfl)
  have hem (z : ST) : m (z.1, -z.2) = m z := by
    simp only [m, heven, japaneseBracket_neg, sourceTotalWeight_frequency_neg z (heven z)]
  have hel (r s : ℝ) (F F' : E[a]) : enc (r • F + s • F') = r • enc F + s • enc F' := by
    apply Lp.ext
    filter_upwards [hep (r • F + s • F'), hep F, hep F', Lp.coeFn_add (r • F) (s • F'),
      Lp.coeFn_smul r F, Lp.coeFn_smul s F', Lp.coeFn_add (r • enc F) (s • enc F'),
      Lp.coeFn_smul r (enc F), Lp.coeFn_smul s (enc F')] with z h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
    simp only [h₁, h₄, h₇, Pi.add_apply, h₅, h₆, h₈, h₉, Pi.smul_apply, h₂, h₃, smul_add]
    rw [smul_comm (m z) r, smul_comm (m z) s]
  have her (F : E[a]) : enc (J[a] F) = J[a] (enc F) := by
    have hh := (measurePreserving_joint_frequency_neg (ν[a])).quasiMeasurePreserving.ae (hep F)
    apply Lp.ext
    filter_upwards [hep (J[a] F), coeFn_jointConjReflection_ae F,
      coeFn_jointConjReflection_ae (enc F), hh] with z h₁ h₂ h₃ h₄
    change enc F (z.1, -z.2) = m (z.1, -z.2) • F (z.1, -z.2) at h₄
    rw [h₁, h₂, h₃, h₄, hem, Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal]
  have hgl' (r s : ℝ) (F F' : E[a]) :
      g' (r • F + s • F') =ᵐ[sourceTailMeasure a] r • g' F + s • g' F' := by
    change g (enc (r • F + s • F')) =ᵐ[_] r • g (enc F) + s • g (enc F')
    rw [hel]
    exact hg r s (enc F) (enc F')
  have hVl' (r s : ℝ) (F F' : E[a]) :
      V' (r • F + s • F') =ᵐ[sourceTailMeasure a] r • V' F + s • V' F' := by
    change V (enc (r • F + s • F')) =ᵐ[_] r • V (enc F) + s • V (enc F')
    rw [hel]
    exact hV r s (enc F) (enc F')
  have hgr' (F : E[a]) : g' (J[a] F) =ᵐ[sourceTailMeasure a] R(g' F) := by
    change g (enc (J[a] F)) =ᵐ[_] R(g (enc F))
    rw [her]
    exact hgr (enc F)
  have hVr' (F : E[a]) : V' (J[a] F) =ᵐ[sourceTailMeasure a] R(V' F) := by
    change V (enc (J[a] F)) =ᵐ[_] R(V (enc F))
    rw [her]
    exact hVr (enc F)
  obtain ⟨hgp, hgn⟩ := acts_on_reflection_eigenspaces hgl' hgr'
  obtain ⟨hVp, hVn⟩ := acts_on_reflection_eigenspaces hVl' hVr'
  refine ⟨hgl', hVl', ?_, hgr', hVr', fun F hF ↦ ⟨hgn F hF, hVn F hF⟩, ?_⟩
  · intro F hF
    have hsource : joint_hermitian_ae (sourceTailMeasure a) (sourceX0Profile H plus (decode F)) := by
      refine (hF.smul_even (w := fun z ↦ sourceTimeWeight H z.1 * (plus z * (japaneseBracket z.2)⁻¹))
        (Eventually.of_forall fun z ↦ by rw [heven, japaneseBracket_neg])).congr ?_
      exact Eventually.of_forall fun z ↦ by simp only [sourceX0Profile, mul_smul]
    have hclass : joint_hermitian_ae (sourceTailMeasure a) (enc F) :=
      hsource.congr ((sourceDecode_lp_rep hH hf hplus hpos F).1.1.coeFn_toLp).symm
    have hG := (acts_on_reflection_eigenspaces hg hgr).1 (enc F)
      ((jointConjReflection_eq_self_iff (enc F)).mpr hclass)
    have hV' := (acts_on_reflection_eigenspaces hV hVr).1 (enc F)
      ((jointConjReflection_eq_self_iff (enc F)).mpr hclass)
    exact ⟨hG, hV'⟩
  · intro F
    have hn : ‖enc F‖ = sourceX0 (sourceTailMeasure a) H plus (decode F) := by
      change ‖(sourceDecode_lp_rep hH hf hplus hpos F).1.1.toLp
        (sourceX0Profile H plus (decode F))‖ = _
      exact (Lp.norm_toLp _ _).trans toReal_eLpNorm
    rw [← hn]
    exact hbound (enc F)

end NLW
