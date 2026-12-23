module

public import NLW.Scalar.HermitianField
public import NLW.Scalar.SourceCoordinates

/-! # The real Hermitian subspace of joint Fourier coordinates

Frequency reflection preserves the parameter–frequency product measure.
Together with complex conjugation it defines a real-linear isometry on joint
L². Its fixed points give the complete real subspace used for weighted
source coordinates.
-/

public section

namespace NLW

open MeasureTheory
open scoped ComplexConjugate

section Product

variable {A : Type*} [MeasurableSpace A] {μ : Measure A}

/-- Negating the frequency preserves the joint product measure. -/
theorem measurePreserving_joint_frequency_neg (μ : Measure A) :
    MeasurePreserving (fun z : A × Space => (z.1, -z.2)) (μ.prod volume) (μ.prod volume) := by
  have hneg : MeasurePreserving (fun ξ : Space => -ξ) volume volume :=
    (LinearIsometryEquiv.neg ℝ (E := Space)).measurePreserving
  refine ⟨measurable_fst.prodMk (hneg.measurable.comp measurable_snd), ?_⟩
  have hmap : Prod.map id (fun ξ : Space => -ξ) = (fun z : A × Space => (z.1, -z.2)) := by
    funext z
    cases z
    rfl
  simpa only [Measure.map_id, hneg.map_eq, hmap] using
    (Measure.map_prod_map μ volume measurable_id hneg.measurable).symm

/-- Joint Hermitian symmetry is independent of the representative on a product measure. -/
theorem joint_hermitian_ae.congr {f g : A × Space → ℂ}
    (hf : joint_hermitian_ae (μ.prod volume) f) (hfg : f =ᵐ[μ.prod volume] g) :
    joint_hermitian_ae (μ.prod volume) g := by
  have hneg : ∀ᵐ z ∂μ.prod volume, f (z.1, -z.2) = g (z.1, -z.2) :=
    (measurePreserving_joint_frequency_neg μ).quasiMeasurePreserving.ae hfg
  filter_upwards [hf, hfg, hneg] with z hz he hne
  rw [← hne, hz, he]

/-- Almost-everywhere equal joint profiles have equivalent Hermitian predicates. -/
theorem joint_hermitian_ae_congr_iff {f g : A × Space → ℂ}
    (hfg : f =ᵐ[μ.prod volume] g) :
    joint_hermitian_ae (μ.prod volume) f ↔ joint_hermitian_ae (μ.prod volume) g :=
  ⟨fun hf => hf.congr hfg, fun hg => hg.congr hfg.symm⟩

/-- Conjugate frequency reflection on joint L², viewed as a real-linear isometry. -/
noncomputable def jointConjReflection (μ : Measure A) :
    Lp ℂ 2 (μ.prod (volume : Measure Space)) →ₗᵢ[ℝ] Lp ℂ 2 (μ.prod (volume : Measure Space)) :=
  { toLinearMap :=
      (Complex.conjCLE.toContinuousLinearMap.compLpₗ 2 (μ.prod (volume : Measure Space))).comp
        (Lp.compMeasurePreservingₗ ℝ _ (measurePreserving_joint_frequency_neg μ))
    norm_map' := fun u =>
      (Complex.conjCLE.toContinuousLinearMap.norm_compLp_of_isometry Complex.conjLIE.isometry
        (Lp.compMeasurePreserving _ (measurePreserving_joint_frequency_neg μ) u)).trans
        (Lp.norm_compMeasurePreserving u (measurePreserving_joint_frequency_neg μ)) }

/-- Conjugate reflection on L² agrees with the pointwise formula almost everywhere. -/
theorem coeFn_jointConjReflection_ae (u : Lp ℂ 2 (μ.prod (volume : Measure Space))) :
    jointConjReflection μ u =ᵐ[μ.prod volume] fun z => conj (u (z.1, -z.2)) := by
  unfold jointConjReflection
  let h := measurePreserving_joint_frequency_neg μ
  refine (Complex.conjCLE.toContinuousLinearMap.coeFn_compLp'
    (Lp.compMeasurePreserving _ h u)).trans ?_
  exact (Lp.coeFn_compMeasurePreserving u h).mono fun z hz =>
    congrArg conj hz

/-- Hermitian L² classes are precisely the fixed points of conjugate reflection. -/
theorem jointConjReflection_eq_self_iff (u : Lp ℂ 2 (μ.prod (volume : Measure Space))) :
    jointConjReflection μ u = u ↔ joint_hermitian_ae (μ.prod volume) u := by
  constructor
  · intro hu
    filter_upwards [coeFn_jointConjReflection_ae u] with z hz
    rw [hu] at hz
    rw [hz, Complex.conj_conj]
  · intro hu
    apply Lp.ext
    filter_upwards [coeFn_jointConjReflection_ae u, hu] with z hz hs
    rw [hz, hs, Complex.conj_conj]

/-- The real submodule of joint L² classes with Hermitian representatives. -/
@[expose] def jointHermitianSubspace (μ : Measure A) :
    Submodule ℝ (Lp ℂ 2 (μ.prod (volume : Measure Space))) where
  carrier := {u | joint_hermitian_ae (μ.prod volume) u}
  zero_mem' := (joint_hermitian_ae.zero (μ.prod volume)).congr
    (Lp.coeFn_zero ℂ 2 (μ.prod (volume : Measure Space))).symm
  add_mem' {u v} hu hv := (hu.add hv).congr (Lp.coeFn_add u v).symm
  smul_mem' r u hu := (hu.smul r).congr (Lp.coeFn_smul r u).symm

/-- Membership in the submodule is the almost-everywhere Hermitian predicate. -/
@[simp] theorem mem_jointHermitianSubspace_iff (u : Lp ℂ 2 (μ.prod (volume : Measure Space))) :
    u ∈ jointHermitianSubspace μ ↔ joint_hermitian_ae (μ.prod volume) u :=
  Iff.rfl

/-- A square-integrable profile and its L² class have the same Hermitian predicate. -/
@[simp] theorem toLp_mem_jointHermitianSubspace_iff {f : A × Space → ℂ}
    (hf : MemLp f 2 (μ.prod volume)) :
    hf.toLp f ∈ jointHermitianSubspace μ ↔ joint_hermitian_ae (μ.prod volume) f :=
  joint_hermitian_ae_congr_iff hf.coeFn_toLp

/-- The real Hermitian submodule is closed in joint L². -/
theorem isClosed_jointHermitianSubspace (μ : Measure A) :
    IsClosed (jointHermitianSubspace μ : Set (Lp ℂ 2 (μ.prod (volume : Measure Space)))) := by
  have heq : (jointHermitianSubspace μ : Set (Lp ℂ 2 (μ.prod (volume : Measure Space)))) =
      {u | jointConjReflection μ u = u} :=
    Set.ext fun u =>
      (mem_jointHermitianSubspace_iff u).trans (jointConjReflection_eq_self_iff u).symm
  rw [heq]
  exact isClosed_eq (jointConjReflection μ).continuous continuous_id

/-- Taking the topological closure of the Hermitian submodule preserves its carrier. -/
theorem closure_jointHermitianSubspace (μ : Measure A) :
    closure (jointHermitianSubspace μ : Set (Lp ℂ 2 (μ.prod (volume : Measure Space)))) =
      (jointHermitianSubspace μ : Set (Lp ℂ 2 (μ.prod (volume : Measure Space)))) :=
  (isClosed_jointHermitianSubspace μ).closure_eq

/-- The Hermitian submodule is complete for the inherited L² metric. -/
noncomputable instance instCompleteSpaceJointHermitianSubspace (μ : Measure A) :
    CompleteSpace (jointHermitianSubspace μ) :=
  (isClosed_jointHermitianSubspace μ).isComplete.completeSpace_coe

end Product

section Source

variable {ρ : Measure (ℝ × Space)} {H f : ℝ → ℝ} {W : ℝ × Space → ℝ}
variable {F U : ℝ × Space → ℂ}

/-- The total source multiplier is even at any frequency where the input weight is even. -/
theorem sourceTotalWeight_frequency_neg (z : ℝ × Space)
    (hW : W (z.1, -z.2) = W z) :
    sourceTotalWeight H f W (z.1, -z.2) = sourceTotalWeight H f W z := by
  classical
  have hhigh : (z.1, -z.2) ∈ sourceHighSet H ↔ z ∈ sourceHighSet H := by
    simp only [sourceHighSet, Set.mem_ofPred_eq, japaneseBracket_neg]
  simp only [sourceTotalWeight_apply, hW, japaneseBracket_neg, Set.indicator_apply, hhigh]

/-- Encoding preserves joint Hermitian symmetry for an almost-everywhere even weight. -/
theorem joint_hermitian_ae.sourceEncode
    (hF : joint_hermitian_ae ρ F) (hW : ∀ᵐ z ∂ρ, W (z.1, -z.2) = W z) :
    joint_hermitian_ae ρ (NLW.sourceEncode H f W F) :=
  hF.smul_even (hW.mono fun z hz => sourceTotalWeight_frequency_neg z hz)

/-- Decoding preserves joint Hermitian symmetry for an almost-everywhere even weight. -/
theorem joint_hermitian_ae.sourceDecode
    (hU : joint_hermitian_ae ρ U) (hW : ∀ᵐ z ∂ρ, W (z.1, -z.2) = W z) :
    joint_hermitian_ae ρ (NLW.sourceDecode H f W U) :=
  hU.smul_even (hW.mono fun z hz => congrArg Inv.inv (sourceTotalWeight_frequency_neg z hz))

/-- The scheduled plus weight is even in frequency. -/
@[simp] theorem sourcePlusWeight_frequency_neg
    (levels : ℝ → Finset ℕ) (K : ℕ → ℝ) (Δ : ℕ → ℝ → ℝ)
    (F₀ H : ℝ → ℝ) (C : ℝ) (z : ℝ × Space) :
    sourcePlusWeight levels K Δ F₀ H C (z.1, -z.2) =
      sourcePlusWeight levels K Δ F₀ H C z := by
  simp only [sourcePlusWeight, japaneseBracket_neg]

variable {levels : ℝ → Finset ℕ} {K : ℕ → ℝ} {Δ : ℕ → ℝ → ℝ}
variable {F₀ : ℝ → ℝ} {C : ℝ}

/-- Encoding with the scheduled plus weight preserves joint Hermitian symmetry. -/
theorem joint_hermitian_ae.sourceEncode_plusWeight (hF : joint_hermitian_ae ρ F) :
    joint_hermitian_ae ρ (NLW.sourceEncode H f (sourcePlusWeight levels K Δ F₀ H C) F) :=
  hF.sourceEncode (Filter.Eventually.of_forall (sourcePlusWeight_frequency_neg levels K Δ F₀ H C))

/-- Decoding with the scheduled plus weight preserves joint Hermitian symmetry. -/
theorem joint_hermitian_ae.sourceDecode_plusWeight (hU : joint_hermitian_ae ρ U) :
    joint_hermitian_ae ρ (NLW.sourceDecode H f (sourcePlusWeight levels K Δ F₀ H C) U) :=
  hU.sourceDecode (Filter.Eventually.of_forall (sourcePlusWeight_frequency_neg levels K Δ F₀ H C))

end Source

end NLW
