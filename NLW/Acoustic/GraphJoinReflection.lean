module

public import NLW.Acoustic.GraphJoinBranches
public import NLW.Scalar.BackwardGraphEquation
public import NLW.Scalar.WeightedTemporalJoinError
public import NLW.Scalar.WeightedHermitianSplit

import NLW.Scalar.JoinMainLinear
import NLW.Scalar.TemporalProjection

/-! # Conjugate frequency reflection for the graph join -/

public section

noncomputable section

open Filter MeasureTheory Set FourierTransform Function
open scoped ComplexConjugate ContDiff ENNReal SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "ν[" a "]" => (volume.restrict (Ioi a) : Measure ℝ)
local notation "μ[" a "]" => backwardSourceMeasure a
local notation "L[" a "]" => Lp ℂ 2 μ[a]
local notation "E[" a "]" => Lp ℂ 2 (sourceTailMeasure a)
local notation "J[" a "]" => jointConjReflection ν[a]
local notation "ref" => jointHermitianReflect

private theorem fderiv_complex_smul (c : ℂ) (v : ST → ℂ) (p e : ST) :
    fderiv ℝ (c • v) p e = c • fderiv ℝ v p e := by
  rw [fderiv_const_smul_field, Pi.smul_apply]
  rfl

private theorem backwardShiftedTransport_complex_smul (B : ST → Space) (c : ST → ℝ)
    (r : ℂ) (v : ST → ℂ) :
    backwardShiftedTransport B c (r • v) = r • backwardShiftedTransport B c v := by
  funext p
  simp only [backwardShiftedTransport, fderiv_complex_smul, Pi.smul_apply, smul_add]
  rw [smul_comm (c p) r]

private theorem backwardTestWave_complex_smul (B : ST → Space) (c : ST → ℝ)
    (d : Fin 3 → Fin 3 → ST → ℝ) (r : ℂ) (v : ST → ℂ) :
    backwardTestWave B c d (r • v) = r • backwardTestWave B c d v := by
  have hflux (i : Fin 3) : (fun p : ST ↦ ∑ k : Fin 3,
      d i k p • fderiv ℝ (r • v) p (0, EuclideanSpace.single k 1)) =
      r • (fun p : ST ↦ ∑ k : Fin 3, d i k p • fderiv ℝ v p (0, EuclideanSpace.single k 1)) := by
    funext p
    simp only [fderiv_complex_smul, Pi.smul_apply, Finset.smul_sum, smul_comm (d i _ p) r]
  funext p
  unfold backwardTestWave
  simp only [backwardShiftedTransport_complex_smul]
  simp_rw [hflux]
  simp only [fderiv_complex_smul, Pi.smul_apply, smul_sub, Finset.smul_sum]

private theorem backwardWaveSpatialFourier_complex_smul (r : ℂ) (v : ST → ℂ) :
    backwardWaveSpatialFourier (r • v) = r • backwardWaveSpatialFourier v := by
  funext p
  simp only [backwardWaveSpatialFourier, Real.fourier_eq', Pi.smul_apply,
    smul_comm _ r, integral_smul]

private theorem backwardWavePhysicalTimeDerivative_complex_smul (r : ℂ) (v : ST → ℂ) :
    backwardWavePhysicalTimeDerivative (r • v) = r • backwardWavePhysicalTimeDerivative v := by
  funext p
  exact fderiv_complex_smul r v p (1, 0)

private theorem encoded_complex_smul {a : ℝ} {U : ℤ → ℝ → ℝ} {k : ℤ}
    {g g' : L[a]} {v : ST → ℂ} (r : ℂ)
    (hg : g =ᵐ[μ[a]] backwardEncode U k v)
    (hg' : g' =ᵐ[μ[a]] backwardEncode U k (r • v)) : g' = r • g := by
  apply Lp.ext
  filter_upwards [hg, hg', Lp.coeFn_smul r g] with p hp hp' hs
  simp only [hp', hs, Pi.smul_apply, hp, backwardEncode, smul_comm (backwardTotalWeight U k p) r]

private def smulBackwardWaveTest (r : ℂ) (v : backwardWaveTestSpace) : backwardWaveTestSpace :=
  ⟨r • (v : ST → ℂ), v.property.1.const_smul r, v.property.2.smul_left (f := fun _ ↦ r)⟩

section Backward

variable {h δ γ a : ℝ} {A t : ℕ → ℝ}
variable (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
variable (ha : Real.log h / δ < a)
variable {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ}
variable (b : ℝ) (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))

local notation "U" => backwardWaveWeight h δ γ A t
local notation "LT" => backwardWaveEncodedRealLinear (γ := γ) b hB hd hh hδ ht hA ha
local notation "ZT" => backwardWaveEncodedField (γ := γ) hh hδ ht hA ha
local notation "DT" => backwardWaveEncodedTimeDerivative (γ := γ) hh hδ ht hA ha

/-- The exact compact wave graph is invariant under complex scalar multiplication. -/
theorem backwardWaveGraph_map_complex_smul {G : L[a] →L[ℝ] (L[a] × L[a])}
    (hgraph : closure (range (fun v : backwardWaveTestSpace ↦
      (LT v, (ZT v, DT v)))) = (fun y ↦ G y).graph)
    (r : ℂ) (y : L[a]) : G (r • y) = r • G y := by
  let test := fun v : backwardWaveTestSpace ↦ (LT v, (ZT v, DT v))
  have hgraph' : closure (range test) = (fun y ↦ G y).graph := hgraph
  have htest (v : backwardWaveTestSpace) : test (smulBackwardWaveTest r v) = r • test v := by
    apply Prod.ext
    · apply encoded_complex_smul r (backwardWaveEncodedRealLinear_ae hh hδ ht hA ha b hB hd v)
      simpa only [smulBackwardWaveTest, backwardTestWave_complex_smul,
        backwardWaveSpatialFourier_complex_smul] using
        backwardWaveEncodedRealLinear_ae hh hδ ht hA ha b hB hd (smulBackwardWaveTest r v)
    · apply Prod.ext
      · apply encoded_complex_smul r (backwardWaveEncodedField_ae hh hδ ht hA ha v)
        simpa only [smulBackwardWaveTest, backwardWaveSpatialFourier_complex_smul] using
          backwardWaveEncodedField_ae hh hδ ht hA ha (smulBackwardWaveTest r v)
      · apply encoded_complex_smul r (backwardWaveEncodedTimeDerivative_ae hh hδ ht hA ha v)
        simpa only [smulBackwardWaveTest, backwardWavePhysicalTimeDerivative_complex_smul,
          backwardWaveSpatialFourier_complex_smul] using
          backwardWaveEncodedTimeDerivative_ae hh hδ ht hA ha (smulBackwardWaveTest r v)
  have hy : (y, G y) ∈ closure (range test) := hgraph'.symm ▸ (show (y, G y) ∈ (fun y ↦ G y).graph from rfl)
  have hm : MapsTo (fun x : L[a] × (L[a] × L[a]) ↦ r • x) (range test) (range test) := by
    rintro _ ⟨v, rfl⟩
    exact ⟨smulBackwardWaveTest r v, htest v⟩
  have h := hm.closure (continuous_const_smul r) hy
  rw [hgraph'] at h
  exact h

end Backward


private theorem backward_eq_prod (a : ℝ) : μ[a] = (ν[a]).prod (volume : Measure Space) := by
  rw [backwardSourceMeasure_eq_sourceTailMeasure, sourceTailMeasure]

private theorem ae_backward_iff {a : ℝ} {p : ST → Prop} :
    (∀ᵐ x ∂μ[a], p x) ↔ ∀ᵐ x ∂sourceTailMeasure a, p x := by
  rw [backwardSourceMeasure_eq_sourceTailMeasure]

private theorem reflect_congr {a : ℝ} {f g : ST → ℂ}
    (he : f =ᵐ[sourceTailMeasure a] g) : ref f =ᵐ[sourceTailMeasure a] ref g := by
  exact ((measurePreserving_joint_frequency_neg ν[a]).quasiMeasurePreserving.ae he).mono
    fun _ hx ↦ congrArg conj hx

/-- Frequency reflection on the backward encoded source space. -/
def graphJoinBackwardReflection (a : ℝ) : L[a] →L[ℝ] L[a] :=
  ((graphJoinSourceEquiv a).symm.toContinuousLinearMap.comp (J[a]).toContinuousLinearMap).comp
    (graphJoinSourceEquiv a).toContinuousLinearMap

local notation "JB[" a "]" => graphJoinBackwardReflection a

/-- Transporting the backward reflection gives the usual conjugate frequency reflection. -/
theorem graphJoinSourceEquiv_backwardReflection {a : ℝ} (u : L[a]) :
    graphJoinSourceEquiv a (JB[a] u) = J[a] (graphJoinSourceEquiv a u) :=
  (graphJoinSourceEquiv a).apply_symm_apply _

/-- The two source encodings identify their negative reflection eigenspaces. -/
theorem graphJoinSourceEquiv_reflection_neg_iff {a : ℝ} (u : L[a]) :
    J[a] (graphJoinSourceEquiv a u) = -graphJoinSourceEquiv a u ↔ JB[a] u = -u := by
  have h := graphJoinSourceEquiv_backwardReflection u
  constructor
  · intro hu
    apply (graphJoinSourceEquiv a).injective
    rw [map_neg]
    exact h.trans hu
  · intro hu
    exact h.symm.trans ((congrArg (graphJoinSourceEquiv a) hu).trans (map_neg _ _))

/-- The reflected backward class has the reflected Fourier representative. -/
theorem graphJoinBackwardReflection_ae {a : ℝ} (u : L[a]) :
    JB[a] u =ᵐ[μ[a]] ref u := by
  apply ae_backward_iff.mpr
  refine (graphJoinSourceEquiv_apply_ae (JB[a] u)).symm.trans ?_
  rw [graphJoinSourceEquiv_backwardReflection]
  exact (coeFn_jointConjReflection_ae (graphJoinSourceEquiv a u)).trans
    (reflect_congr (graphJoinSourceEquiv_apply_ae u))

private theorem reflect_even_smul {m : ST → ℝ} (hm : ∀ x : ST, m (x.1, -x.2) = m x)
    (v : ST → ℂ) : ref (fun x ↦ m x • v x) = fun x ↦ m x • ref v x := by
  funext x
  simp only [jointHermitianReflect, hm, Complex.real_smul, map_mul,
    Complex.conj_ofReal]

private theorem backward_fixed_iff {a : ℝ} (u : L[a]) :
    JB[a] u = u ↔ joint_hermitian_ae μ[a] u := by
  constructor
  · intro h
    have he := graphJoinBackwardReflection_ae u
    rw [h] at he
    filter_upwards [he] with x hx
    rw [hx, jointHermitianReflect, Complex.conj_conj]
  · intro h
    apply Lp.ext
    filter_upwards [graphJoinBackwardReflection_ae u, h] with x hx hh
    change u (x.1, -x.2) = conj (u x) at hh
    rw [hx, jointHermitianReflect, hh, Complex.conj_conj]

private theorem backward_reflection_complex_smul {a : ℝ} (c : ℂ) (u : L[a]) :
    JB[a] (c • u) = conj c • JB[a] u := by
  apply Lp.ext
  have hn := ae_backward_iff.mpr ((measurePreserving_joint_frequency_neg ν[a]).quasiMeasurePreserving.ae
    (ae_backward_iff.mp (Lp.coeFn_smul c u)))
  filter_upwards [graphJoinBackwardReflection_ae (c • u), graphJoinBackwardReflection_ae u,
    Lp.coeFn_smul (conj c) (JB[a] u), hn] with x h₁ h₂ h₃ h₄
  simp only [h₁, h₃, h₂, jointHermitianReflect, h₄, Pi.smul_apply, smul_eq_mul, map_mul]

private theorem hermitian_of_I_smul {a : ℝ} {v : ST → ℂ}
    (hv : joint_hermitian_ae μ[a] (Complex.I • v)) : ref v =ᵐ[μ[a]] -v := by
  filter_upwards [hv] with x hx
  change Complex.I * v (x.1, -x.2) = conj (Complex.I * v x) at hx
  rw [map_mul, Complex.conj_I, neg_mul] at hx
  have h := mul_left_cancel₀ Complex.I_ne_zero (hx.trans (mul_neg _ _).symm)
  simp only [jointHermitianReflect, h, map_neg, Complex.conj_conj, Pi.neg_apply]

/-- The decoded compact-graph wave and velocity are anti-Hermitian on the negative
eigenspace of the backward source reflection. -/
theorem backwardWaveGraph_reflection_neg
    {h δ γ a : ℝ} {A t : ℕ → ℝ} (hh : 0 < h) (hδ : 0 < δ)
    (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop) (ha : Real.log h / δ < a)
    {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ}
    (b : ℝ) (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    {G : L[a] →L[ℝ] (L[a] × L[a])}
    (hgraph : closure (range (fun v : backwardWaveTestSpace ↦
      (backwardWaveEncodedRealLinear (γ := γ) b hB hd hh hδ ht hA ha v,
        (backwardWaveEncodedField (γ := γ) hh hδ ht hA ha v,
          backwardWaveEncodedTimeDerivative (γ := γ) hh hδ ht hA ha v)))) =
      (fun y ↦ G y).graph)
    {y : L[a]} (hy : JB[a] y = -y) :
    let U := backwardWaveWeight h δ γ A t
    ref (backwardDecode U 0 (G y).1) =ᵐ[μ[a]] -backwardDecode U 0 (G y).1 ∧
      ref (backwardDecode U 1 (G y).2) =ᵐ[μ[a]] -backwardDecode U 1 (G y).2 := by
  intro U
  have hIy : JB[a] (Complex.I • y) = Complex.I • y := by
    rw [backward_reflection_complex_smul, hy, Complex.conj_I, neg_smul, smul_neg, neg_neg]
  have hI := backwardWaveGraph_hermitian hh hδ ht hA ha b hB hd hgraph
    ((backward_fixed_iff _).mp hIy)
  rw [backwardWaveGraph_map_complex_smul hh hδ ht hA ha b hB hd hgraph] at hI
  have hsmul (j : ℤ) (u : L[a]) :
      backwardDecode U j (⇑(Complex.I • u : L[a])) =ᵐ[μ[a]]
        Complex.I • backwardDecode U j u := by
    filter_upwards [Lp.coeFn_smul Complex.I u] with x hx
    simp only [backwardDecode, hx, Pi.smul_apply, smul_comm (backwardTotalWeight U j x)⁻¹ Complex.I]
  have hcongr {f g : ST → ℂ} (hf : joint_hermitian_ae μ[a] f) (he : f =ᵐ[μ[a]] g) :
      joint_hermitian_ae μ[a] g := by
    rw [backward_eq_prod] at hf he ⊢
    exact hf.congr he
  simp only [Prod.smul_fst, Prod.smul_snd] at hI
  exact ⟨hermitian_of_I_smul (hcongr hI.1 (hsmul 0 (G y).1)),
    hermitian_of_I_smul (hcongr hI.2 (hsmul 1 (G y).2))⟩


private theorem backward_reflection_involutive {a : ℝ} (u : L[a]) : JB[a] (JB[a] u) = u := by
  apply (graphJoinSourceEquiv a).injective
  rw [graphJoinSourceEquiv_backwardReflection, graphJoinSourceEquiv_backwardReflection]
  exact jointConjReflection_involutive ν[a] (graphJoinSourceEquiv a u)

private theorem reflect_ae_backward {a : ℝ} {f g : ST → ℂ} (he : f =ᵐ[μ[a]] g) :
    ref f =ᵐ[μ[a]] ref g :=
  ae_backward_iff.mpr (reflect_congr (ae_backward_iff.mp he))

private theorem reflect_eq_self_of_hermitian {a : ℝ} {f : ST → ℂ}
    (hf : joint_hermitian_ae μ[a] f) : ref f =ᵐ[μ[a]] f := by
  filter_upwards [hf] with x hx
  exact (congrArg conj hx).trans (Complex.conj_conj _)

/-- Real-additive profiles intertwine reflection once they preserve its two eigenspaces. -/
theorem graphJoin_profile_reflection_of_eigenspaces {a : ℝ} (P : L[a] → ST → ℂ)
    (hadd : ∀ u v, P (u + v) =ᵐ[μ[a]] P u + P v)
    (hneg : ∀ u, P (-u) =ᵐ[μ[a]] -P u)
    (hpos : ∀ u, JB[a] u = u → joint_hermitian_ae μ[a] (P u))
    (hanti : ∀ u, JB[a] u = -u → ref (P u) =ᵐ[μ[a]] -P u)
    (u : L[a]) : P (JB[a] u) =ᵐ[μ[a]] ref (P u) := by
  have hp : JB[a] (u + JB[a] u) = u + JB[a] u := by
    rw [map_add, backward_reflection_involutive, add_comm]
  have hm : JB[a] (u - JB[a] u) = -(u - JB[a] u) := by
    rw [map_sub, backward_reflection_involutive, neg_sub]
  have hsum := hadd u (JB[a] u)
  have hsub : P (u - JB[a] u) =ᵐ[μ[a]] P u - P (JB[a] u) := by
    rw [sub_eq_add_neg]
    exact (hadd u _).trans ((hneg (JB[a] u)).mono fun x hx ↦
      congrArg (fun z : ℂ ↦ P u x + z) hx)
  filter_upwards [reflect_eq_self_of_hermitian (hpos _ hp), hanti _ hm, hsum, hsub,
    reflect_ae_backward hsum, reflect_ae_backward hsub] with x hp' hm' h₁ h₂ h₃ h₄
  rw [h₃, h₁] at hp'
  rw [h₄] at hm'
  simp only [Pi.neg_apply] at hm'
  rw [h₂] at hm'
  simp only [jointHermitianReflect, Pi.add_apply, Pi.sub_apply, map_add, map_sub] at hp' hm' ⊢
  apply mul_left_cancel₀ (two_ne_zero (α := ℂ))
  calc
    2 * P (JB[a] u) x = (P u x + P (JB[a] u) x) + -(P u x - P (JB[a] u) x) := by
      rw [two_mul]
      abel
    _ = 2 * conj (P u (x.1, -x.2)) := by
      rw [← hp', ← hm', two_mul]
      abel

private theorem wave_profile_add {a : ℝ} (U : ℤ → ℝ → ℝ) (j : ℤ)
    (T : L[a] →L[ℝ] L[a]) (u v : L[a]) :
    backwardDecode U j (T (u + v)) =ᵐ[μ[a]]
      backwardDecode U j (T u) + backwardDecode U j (T v) := by
  rw [map_add]
  filter_upwards [Lp.coeFn_add (T u) (T v)] with x hx
  simp only [backwardDecode, hx, Pi.add_apply, smul_add]

private theorem wave_profile_neg {a : ℝ} (U : ℤ → ℝ → ℝ) (j : ℤ)
    (T : L[a] →L[ℝ] L[a]) (u : L[a]) :
    backwardDecode U j (T (-u)) =ᵐ[μ[a]] -backwardDecode U j (T u) := by
  rw [map_neg]
  filter_upwards [Lp.coeFn_neg (T u)] with x hx
  simp only [backwardDecode, hx, Pi.neg_apply, smul_neg]

/-- Both decoded wave coordinates intertwine conjugate frequency reflection on the entire
encoded space. -/
theorem backwardWaveGraph_reflection
    {h δ γ a : ℝ} {A t : ℕ → ℝ} (hh : 0 < h) (hδ : 0 < δ)
    (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop) (ha : Real.log h / δ < a)
    {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ}
    (b : ℝ) (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    {G : L[a] →L[ℝ] (L[a] × L[a])}
    (hgraph : closure (range (fun v : backwardWaveTestSpace ↦
      (backwardWaveEncodedRealLinear (γ := γ) b hB hd hh hδ ht hA ha v,
        (backwardWaveEncodedField (γ := γ) hh hδ ht hA ha v,
          backwardWaveEncodedTimeDerivative (γ := γ) hh hδ ht hA ha v)))) =
      (fun y ↦ G y).graph) (y : L[a]) :
    let U := backwardWaveWeight h δ γ A t
    backwardDecode U 0 (G (JB[a] y)).1 =ᵐ[μ[a]] ref (backwardDecode U 0 (G y).1) ∧
      backwardDecode U 1 (G (JB[a] y)).2 =ᵐ[μ[a]] ref (backwardDecode U 1 (G y).2) := by
  intro U
  let T₀ := (ContinuousLinearMap.fst ℝ L[a] L[a]).comp G
  let T₁ := (ContinuousLinearMap.snd ℝ L[a] L[a]).comp G
  have hp (u : L[a]) (hu : JB[a] u = u) :=
    backwardWaveGraph_hermitian hh hδ ht hA ha b hB hd hgraph ((backward_fixed_iff u).mp hu)
  have hm (u : L[a]) (hu : JB[a] u = -u) :=
    backwardWaveGraph_reflection_neg hh hδ ht hA ha b hB hd hgraph hu
  exact ⟨graphJoin_profile_reflection_of_eigenspaces _
      (wave_profile_add U 0 T₀) (wave_profile_neg U 0 T₀)
      (fun u hu ↦ (hp u hu).1) (fun u hu ↦ (hm u hu).1) y,
    graphJoin_profile_reflection_of_eigenspaces _
      (wave_profile_add U 1 T₁) (wave_profile_neg U 1 T₁)
      (fun u hu ↦ (hp u hu).2) (fun u hu ↦ (hm u hu).2) y⟩

private theorem sourceDecode_reflection {a : ℝ} (H f : ℝ → ℝ) (W : ST → ℝ)
    (hW : ∀ x : ST, W (x.1, -x.2) = W x) (u : L[a]) :
    sourceDecode H f W (JB[a] u) =ᵐ[μ[a]] ref (sourceDecode H f W u) := by
  rw [show ref (sourceDecode H f W u) =
    (fun x ↦ (sourceTotalWeight H f W x)⁻¹ • ref u x) from
      reflect_even_smul (fun x ↦ congrArg Inv.inv (sourceTotalWeight_frequency_neg x (hW x))) u]
  exact (graphJoinBackwardReflection_ae u).mono fun x hx ↦
    congrArg (fun v : ℂ ↦ (sourceTotalWeight H f W x)⁻¹ • v) hx

/-- The backward source encoder preserves conjugate reflection for a real even
complementary joining symbol. -/
theorem graphJoin_complement_reflection {a h δ : ℝ} {H f : ℝ → ℝ} {W : ST → ℝ}
    (hW : ∀ x : ST, W (x.1, -x.2) = W x)
    {ρ : 𝓢(Space, ℂ)} (hρe : Function.Even ρ) (hρr : ∀ x, (ρ x).im = 0)
    (U : ℤ → ℝ → ℝ) (Q : L[a] →L[ℝ] L[a])
    (hQ : ∀ u : L[a], Q u =ᵐ[μ[a]] backwardEncode U 1
      (joinBackwardSource ρ h δ (sourceDecode H f W u))) (u : L[a]) :
    Q (JB[a] u) = JB[a] (Q u) := by
  have hsym : ref (joinBackwardSource ρ h δ (sourceDecode H f W u)) =
      joinBackwardSource ρ h δ (ref (sourceDecode H f W u)) := by
    simp only [joinBackwardSource_eq_real_complement ρ hρe hρr]
    apply reflect_even_smul
    intro x
    rw [joinSymbol, joinSymbol, japaneseBracket_neg, (even_joinError hρe h δ x.1) x.2]
  have hp : joinBackwardSource ρ h δ (sourceDecode H f W (JB[a] u)) =ᵐ[μ[a]]
      ref (joinBackwardSource ρ h δ (sourceDecode H f W u)) := by
    rw [hsym]
    exact (sourceDecode_reflection H f W hW u).mono fun x hx ↦ by
      simp only [joinBackwardSource, hx]
  apply Lp.ext
  filter_upwards [hQ (JB[a] u), graphJoinBackwardReflection_ae (Q u),
    reflect_ae_backward (hQ u), hp] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃]
  change backwardTotalWeight U 1 x • _ =
    ref (fun p ↦ backwardTotalWeight U 1 p • _) x
  rw [reflect_even_smul (backwardTotalWeight_frequency_neg U 1)]
  exact congrArg (fun z : ℂ ↦ backwardTotalWeight U 1 x • z) h₄


/-- A spatial convolution with a Hermitian kernel intertwines conjugate frequency reflection
on the time-frequency product measure. -/
theorem graphJoin_convolution_reflection {a : ℝ} {k : ℝ → Space → ℂ}
    (hk : ∀ s, hermitian_ae (k s)) {v v' : ST → ℂ}
    (hv : v' =ᵐ[sourceTailMeasure a] ref v) :
    (fun x : ST ↦ complexConvolution (k x.1) (fun ξ ↦ v' (x.1, ξ)) x.2) =ᵐ[sourceTailMeasure a]
      ref (fun x : ST ↦ complexConvolution (k x.1) (fun ξ ↦ v (x.1, ξ)) x.2) := by
  have hs := Measure.ae_ae_of_ae_prod hv
  have hp := (Measure.quasiMeasurePreserving_fst (μ := ν[a])
    (ν := (volume : Measure Space))).ae hs
  filter_upwards [hp] with x hx
  let N : Space → Space := fun ξ ↦ -ξ
  have hN : MeasurePreserving N volume volume :=
    (LinearIsometryEquiv.neg ℝ (E := Space)).measurePreserving
  change (∫ η, k x.1 η * v' (x.1, x.2 - η)) =
    conj (∫ η, k x.1 η * v (x.1, -x.2 - η))
  rw [← hN.integral_comp measurableEmbedding_neg (fun η ↦ k x.1 η * v (x.1, -x.2 - η)),
    ← integral_conj]
  apply integral_congr_ae
  filter_upwards [(volume.measurePreserving_sub_left x.2).quasiMeasurePreserving.ae hx,
    hk x.1] with η hη hker
  change v' (x.1, x.2 - η) = conj (v (x.1, -(x.2 - η))) at hη
  simp only [hη, map_mul, N, hker, Complex.conj_conj, neg_sub_neg, neg_sub]

/-- The real outer spatial cutoff intertwines reflection of the Fourier profile. -/
theorem graphJoin_cutoff_reflection {a : ℝ} (ψ : 𝓢(Space, ℂ))
    (hψ : ∀ x, (ψ x).im = 0) {v v' : ST → ℂ}
    (h : v' =ᵐ[sourceTailMeasure a] ref v) :
    joinRegularCutoff ψ v' =ᵐ[sourceTailMeasure a] ref (joinRegularCutoff ψ v) := by
  have hψ' : (ψ : Space → ℂ) = fun x ↦ ((ψ x).re : ℂ) :=
    funext fun x ↦ Complex.ext rfl (hψ x)
  exact graphJoin_convolution_reflection
    (k := fun _ ↦ 𝓕 (ψ : Space → ℂ)) (fun _ ↦ hψ'.symm ▸ hermitian_ae_fourier_ofReal _) h

/-- Uniqueness in the decoded Neumann equation gives reflection of the corrected
encoded source when the two errors intertwine reflection. -/
theorem graphJoin_correctedSource_reflection {a : ℝ} {H f : ℝ → ℝ} {W : ST → ℝ}
    (hW : ∀ x : ST, W (x.1, -x.2) = W x)
    (R : L[a] →L[ℝ] L[a]) (E₁ E₂ : L[a] → ST → ℂ)
    (heq : ∀ F, sourceDecode H f W (R F) =ᵐ[μ[a]]
      sourceDecode H f W F - (E₁ (R F) + E₂ (R F)))
    (huniq : ∀ F u : L[a], sourceDecode H f W u =ᵐ[μ[a]]
      sourceDecode H f W F - (E₁ u + E₂ u) → u = R F)
    (hE₁ : ∀ u, E₁ (JB[a] u) =ᵐ[μ[a]] ref (E₁ u))
    (hE₂ : ∀ u, E₂ (JB[a] u) =ᵐ[μ[a]] ref (E₂ u))
    (F : L[a]) : R (JB[a] F) = JB[a] (R F) := by
  symm
  apply huniq
  filter_upwards [sourceDecode_reflection H f W hW (R F), sourceDecode_reflection H f W hW F,
    hE₁ (R F), hE₂ (R F), reflect_ae_backward (heq F)] with x h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₅]
  simp only [Pi.sub_apply, Pi.add_apply, h₂, h₃, h₄, jointHermitianReflect, map_sub, map_add]

/-- The physical terminal potential commutes with reflection, using its convolution
representation on the backward weighted tail. -/
theorem graphJoin_potential_reflection
    {h δ γ a : ℝ} {A t : ℕ → ℝ} (hh : 0 < h) (hδ : 0 < δ)
    (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop) (ha : Real.log h / δ < a)
    {χ : Space → ℝ} (hχc : HasCompactSupport χ)
    {V₀ : ℝ → ℝ} {W₀ : ST → ℝ} {D₀ D₁ : ℝ} (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁)
    (hcoeff : JoinWavePotentialBounds (tsupport χ) a D₀ D₁ (fun x ↦ (χ x : ℂ))
      (fun s _ ↦ (V₀ s : ℂ)) (fun s x ↦ (W₀ (s, x) : ℂ)))
    (u v : L[a]) :
    let H := sourceScheduleScale h δ
    let U := backwardWaveWeight h δ γ A t
    let E := joinWavePotential H (fun x ↦ (χ x : ℂ)) (fun s _ ↦ (V₀ s : ℂ))
      (fun s x ↦ (W₀ (s, x) : ℂ))
    let z := backwardDecode U 0 u
    let z' := backwardDecode U 0 v
    z' =ᵐ[μ[a]] ref z → E z' =ᵐ[μ[a]] ref (E z) := by
  intro H U E z z' hz
  have hU (j : ℤ) : Measurable (U j) := measurable_backwardWaveWeight ht hA j
  have hm (g : L[a]) : Measurable (backwardDecode U 0 g) :=
    (measurable_backwardTotalWeight (loss := (0 : ℤ)) fun p _ ↦ hU p.2).inv.smul
      (Lp.stronglyMeasurable g).measurable
  have hpos := ae_backwardWaveWeight_pos_backwardSourceMeasure (γ := γ) (A := A) (t := t) hh hδ ha
  have hL (g : L[a]) := (backwardDecode_d4_memLp_and_lpNorm_le
    (fun p _ ↦ hU p.2) hpos (g, (0 : L[a]))).1
  have hc (g : L[a]) := joinWavePotential_eq_convolution_of_terminal hh hδ ht hA ha hχc
    hD₀ hD₁ hcoeff (hm g) (hL g)
  apply ae_backward_iff.mpr
  exact (hc v).trans ((graphJoin_convolution_reflection
    (fun s ↦ hermitian_ae_fourier_ofReal
      (fun x ↦ χ x * (H s ^ (-2 : ℤ) * V₀ s + W₀ (s, x))))
    (ae_backward_iff.mp hz)).trans (reflect_congr (hc u).symm))


private theorem joinRegularCutoff_zero (ψ : 𝓢(Space, ℂ)) :
    joinRegularCutoff ψ (0 : ST → ℂ) = 0 := by
  funext x
  simp only [joinRegularCutoff, complexConvolution, Pi.zero_apply, mul_zero, integral_zero]

/-- The order-zero temporal coefficient uses the same Fourier convolution as the
regular spatial cutoff. -/
theorem graphJoin_temporalCutoff_eq_regularCutoff (χ : 𝓢(Space, ℂ)) (w : ST → ℂ) :
    (temporalPhysicalCutoffCoefficient χ).applyCutoff w = joinRegularCutoff χ w := by
  funext x
  simp only [TemporalFourierCoefficient.applyCutoff, temporalPhysicalCutoffCoefficient,
    temporalFourierProduct, zero_mul, zero_add, one_mul, joinRegularCutoff, SchwartzMap.fourier_coe]

/-- The localized weighted low displacement and its weak velocity vanish on the
negative reflection eigenspace. The weak velocity is tested after the same
two-order Bessel lowering used in the temporal construction. -/
theorem graphJoin_low_pair_eq_zero_of_reflection_neg
    {A t K : ℕ → ℝ} {h δ C_b a : ℝ}
    (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ht : ∀ i, 0 < t i) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    {Ω : Set Space} {B : ST → Space} {c V : ST → ℝ} {d : Fin 3 → Fin 3 → ST → ℝ}
    (hB : ContDiff ℝ ∞ B) (hc : ContDiff ℝ ∞ c) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (hV : ContDiff ℝ ∞ V) (χ : 𝓢(Space, ℂ)) :
    let adjoint := weightedLevelWaveAdjoint (Ioi a ×ˢ Ω) (V := V) hB hc hd
    let m := fun x ↦ (weightedLevelFrequencyWeight hs t K (100 * δ) h δ C_b x)⁻¹
    let hInt := fun p ↦ (weightedLevelWaveAdjoint_integrable hB hc hd hV hs ht
      (h := h) (K := K) (γ := 100 * δ) (mul_nonneg (by norm_num) hδ) hδ ha (Cb := C_b) p).1
    let hLp := fun p ↦ (weightedLevelWaveAdjoint_integrable hB hc hd hV hs ht
      (h := h) (K := K) (γ := 100 * δ) (mul_nonneg (by norm_num) hδ) hδ ha (Cb := C_b) p).2
    ∀ (G : E[a] →L[ℝ] E[a]),
      (∀ F, G (J[a] F) = J[a] (G F)) →
      (∀ F, G F ∈ (LinearMap.range (weightedLevelTestCoordinate adjoint m hInt hLp)).topologicalClosure) →
      ∀ (F : L[a]), JB[a] F = -F →
      let w : ST → ℂ := fun x ↦ m x • G (graphJoinSourceEquiv a F) x
      let q := fun s ↦ backwardBesselLower 2 (temporalPDECutoff 0 χ (jointSpatialSlice w s))
      ∀ (u : ℝ → Lp ℂ 2 (volume : Measure Space)) (dw : ST → ℂ),
        Measurable dw → LocallyIntegrableOn u (Ioi a) →
        (∀ᵐ s ∂ν[a], u s =ᵐ[volume]
          fun ξ ↦ (japaneseBracket ξ ^ (2 : ℕ))⁻¹ • dw (s, ξ)) →
        (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
          (∫ s, deriv φ s • q s) = -(∫ s, φ s • u s)) →
        (temporalPhysicalCutoffCoefficient χ).applyCutoff w =ᵐ[μ[a]] 0 ∧ dw =ᵐ[μ[a]] 0 := by
  intro adjoint m hInt hLp G hG hRange F hF w q u dw hmeas hloc hslices hweak
  have hGF := weighted_level_wave_inverse_eq_zero_of_reflection_neg hs ht hδ ha
    (Ω := Ω) hB hc hd hV G hG hRange _ ((graphJoinSourceEquiv_reflection_neg_iff F).mpr hF)
  have hw : w =ᵐ[sourceTailMeasure a] 0 := by
    filter_upwards [hGF ▸ Lp.coeFn_zero ℂ 2 (sourceTailMeasure a)] with x hx
    change m x • G (graphJoinSourceEquiv a F) x = 0
    rw [hx, Pi.zero_apply, smul_zero]
  rw [graphJoin_temporalCutoff_eq_regularCutoff]
  refine ⟨ae_backward_iff.mpr ((joinOuterCutoff_congr_ae χ hw).trans
    (EventuallyEq.of_eq (joinRegularCutoff_zero χ))), ae_backward_iff.mpr ?_⟩
  have hq : q =ᵐ[ν[a]] 0 := by
    filter_upwards [Measure.ae_ae_of_ae_prod hw] with s hs'
    have he : (fun ξ : Space ↦ w (s, ξ)) =ᵐ[volume] (0 : Space → ℂ) := hs'
    have hz : jointSpatialSlice w s = 0 := by
      have hmem : MemLp (fun ξ : Space ↦ w (s, ξ)) 2 volume :=
        (MemLp.zero : MemLp (0 : Space → ℂ) 2 volume).ae_eq he.symm
      apply Lp.ext
      exact (jointSpatialSlice_ae hmem).trans (he.trans (Lp.coeFn_zero ℂ 2 volume).symm)
    simp only [q, hz, map_zero, Pi.zero_apply]
  have hu : u =ᵐ[ν[a]] 0 := by
    apply ae_eq_of_weak_time_deriv_Ioi hloc locallyIntegrableOn_zero hweak
    intro φ hφ hφc hφs
    have hdφs := tsupport_deriv_subset.trans hφs
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi a)
      (fun s hns ↦ show deriv φ s • q s = 0 by
        rw [image_eq_zero_of_notMem_tsupport (fun hx ↦ hns (hdφs hx)), zero_smul])]
    calc
      _ = ∫ s in Ioi a, deriv φ s • (0 : Lp ℂ 2 (volume : Measure Space)) :=
        integral_congr_ae (hq.mono fun s hz ↦ congrArg (deriv φ s • ·) hz)
      _ = _ := by simp only [smul_zero, integral_zero, neg_zero]
  change ∀ᵐ x ∂(ν[a]).prod (volume : Measure Space), dw x ∈ ({0} : Set ℂ)
  apply (Measure.ae_prod_iff_ae_ae (hmeas (measurableSet_singleton (0 : ℂ)))).mpr
  filter_upwards [hu, hslices] with s hz he
  rw [hz] at he
  filter_upwards [he, Lp.coeFn_zero ℂ 2 (volume : Measure Space)] with ξ hh hz'
  change dw (s, ξ) = 0
  simp only [Pi.zero_apply] at hh hz'
  rw [hz'] at hh
  exact (smul_eq_zero.mp hh.symm).resolve_left (inv_ne_zero (pow_ne_zero _ (japaneseBracket_pos ξ).ne'))

private theorem joinLowError_zero (χ ρ : 𝓢(Space, ℂ)) (h δ : ℝ)
    (U₁ : Option (Fin 3) → ST → ℝ)
    (U₂ : Option (Fin 3 ⊕ (Fin 3 × Fin 3)) → ST → ℝ)
    (b₁ : Option (Fin 3) → ℝ → ℝ)
    (b₂ : Option (Fin 3 ⊕ (Fin 3 × Fin 3)) → ℝ → ℝ) :
    joinLowError χ ρ h δ U₁ U₂ b₁ b₂ 0 0 = 0 := by
  funext x
  simp [joinLowError, joinFullCommutator, joinOuterCutoff, joinMainCommutator,
    joinMainTimeTerms_eq_add_transport, joinMainTransportTerm, joinT1T2Bracket,
    joinSpatialCommutator, joinTruncationCommutator, joinTruncationTransport,
    joinTruncationBracket, complexConvolution]

/-- The commutator of the low pair vanishes when its displacement and velocity
vanish almost everywhere. -/
theorem graphJoin_low_error_eq_zero {a h δ : ℝ} (χ ρ : 𝓢(Space, ℂ))
    (U₁ : Option (Fin 3) → ST → ℝ)
    (U₂ : Option (Fin 3 ⊕ (Fin 3 × Fin 3)) → ST → ℝ)
    (b₁ : Option (Fin 3) → ℝ → ℝ)
    (b₂ : Option (Fin 3 ⊕ (Fin 3 × Fin 3)) → ℝ → ℝ)
    {w dw : ST → ℂ} (hw : w =ᵐ[μ[a]] 0) (hdw : dw =ᵐ[μ[a]] 0) :
    joinLowError χ ρ h δ U₁ U₂ b₁ b₂ w dw =ᵐ[μ[a]] 0 := by
  apply ae_backward_iff.mpr
  refine (joinFullCommutator_congr_ae χ ρ h δ _ _ _
    (ae_backward_iff.mp hw) (ae_backward_iff.mp hdw)).trans ?_
  exact EventuallyEq.of_eq (joinLowError_zero χ ρ h δ U₁ U₂ b₁ b₂)


/-- The actual low commutator intertwines reflection when its low wave and weak
velocity have the negative-eigenspace vanishing property. -/
theorem graphJoin_low_error_reflection {a h δ : ℝ} {H f : ℝ → ℝ} {W : ST → ℝ}
    (hW : ∀ x : ST, W (x.1, -x.2) = W x) (χ ρ : 𝓢(Space, ℂ))
    (U₁ : Option (Fin 3) → ST → ℝ)
    (U₂ : Option (Fin 3 ⊕ (Fin 3 × Fin 3)) → ST → ℝ)
    (b₁ : Option (Fin 3) → ℝ → ℝ)
    (b₂ : Option (Fin 3 ⊕ (Fin 3 × Fin 3)) → ℝ → ℝ)
    (w dw err : L[a] → ST → ℂ)
    (hrep : ∀ u, err u =ᵐ[μ[a]] joinLowError χ ρ h δ U₁ U₂ b₁ b₂ (w u) (dw u))
    (hadd : ∀ u v, err (u + v) =ᵐ[μ[a]] err u + err v)
    (hneg : ∀ u, err (-u) =ᵐ[μ[a]] -err u)
    (hreal : ∀ u : L[a], joint_hermitian_ae μ[a] (sourceDecode H f W u) →
      joint_hermitian_ae μ[a] (err u))
    (hzero : ∀ u, JB[a] u = -u → w u =ᵐ[μ[a]] 0 ∧ dw u =ᵐ[μ[a]] 0)
    (u : L[a]) : err (JB[a] u) =ᵐ[μ[a]] ref (err u) := by
  apply graphJoin_profile_reflection_of_eigenspaces err hadd hneg ?_ ?_ u
  · intro v hv
    exact hreal v (((backward_fixed_iff v).mp hv).sourceDecode (Eventually.of_forall hW))
  · intro v hv
    obtain ⟨hw, hdw⟩ := hzero v hv
    have hz := (hrep v).trans (graphJoin_low_error_eq_zero χ ρ U₁ U₂ b₁ b₂ hw hdw)
    filter_upwards [reflect_ae_backward hz, hz] with x h₁ h₂
    rw [h₁]
    simp only [Pi.neg_apply, h₂, Pi.zero_apply, jointHermitianReflect, map_zero, neg_zero]

/-- A backward profile identity transports to the original encoded source over the
source-tail measure. -/
theorem graphJoinSourceEquiv_reflection_of_ae {a : ℝ} {u v : L[a]}
    (h : v =ᵐ[μ[a]] ref u) :
    graphJoinSourceEquiv a v = J[a] (graphJoinSourceEquiv a u) := by
  apply Lp.ext
  have hr : ref u =ᵐ[sourceTailMeasure a] ref (graphJoinSourceEquiv a u) :=
    reflect_congr (graphJoinSourceEquiv_apply_ae u).symm
  have hJ : J[a] (graphJoinSourceEquiv a u) =ᵐ[sourceTailMeasure a]
      ref (graphJoinSourceEquiv a u) := coeFn_jointConjReflection_ae _
  have hv : (v : ST → ℂ) =ᵐ[sourceTailMeasure a] ref u := ae_backward_iff.mp h
  exact (graphJoinSourceEquiv_apply_ae v).trans (hv.trans (hr.trans hJ.symm))

/-- The Neumann correction commutes with reflection on the original encoded space
whenever it commutes on the backward source space. -/
theorem graphJoin_transported_correction_reflection {a : ℝ}
    (R : L[a] →L[ℝ] L[a]) (hR : ∀ u, R (JB[a] u) = JB[a] (R u)) (F : E[a]) :
    graphJoinSourceEquiv a (R ((graphJoinSourceEquiv a).symm (J[a] F))) =
      J[a] (graphJoinSourceEquiv a (R ((graphJoinSourceEquiv a).symm F))) := by
  have h : (graphJoinSourceEquiv a).symm (J[a] F) =
      JB[a] ((graphJoinSourceEquiv a).symm F) := by
    apply (graphJoinSourceEquiv a).injective
    erw [ContinuousLinearEquiv.apply_symm_apply, graphJoinSourceEquiv_backwardReflection,
      ContinuousLinearEquiv.apply_symm_apply]
  rw [h, hR, graphJoinSourceEquiv_backwardReflection]

/-- Reflection of the physical backward profiles transfers to the decoded
complementary coordinates used by the graph join encoder. -/
theorem graphJoinBackwardMap_decode_reflection {a : ℝ}
    (R Q : L[a] →L[ℝ] L[a]) (G : L[a] →L[ℝ] (L[a] × L[a]))
    (U : ℤ → ℝ → ℝ) (F : E[a]) :
    let y := fun F : E[a] ↦ Q (R ((graphJoinSourceEquiv a).symm F))
    let S := graphJoinBackwardMap R Q G
    (backwardDecode U 0 (G (y (J[a] F))).1 =ᵐ[sourceTailMeasure a]
      ref (backwardDecode U 0 (G (y F)).1)) →
    (backwardDecode U 1 (G (y (J[a] F))).2 =ᵐ[sourceTailMeasure a]
      ref (backwardDecode U 1 (G (y F)).2)) →
    (backwardDecode U 0 (S (J[a] F)).1 =ᵐ[sourceTailMeasure a]
      ref (backwardDecode U 0 (S F).1)) ∧
    (backwardDecode U 1 (S (J[a] F)).2 =ᵐ[sourceTailMeasure a]
      ref (backwardDecode U 1 (S F).2)) := by
  intro y S h hDt
  obtain ⟨h₁, h₂⟩ := graphJoinBackwardMap_decode_ae R Q G U F
  obtain ⟨h₁', h₂'⟩ := graphJoinBackwardMap_decode_ae R Q G U (J[a] F)
  exact ⟨h₁'.trans (h.trans (reflect_congr h₁.symm)),
    h₂'.trans (hDt.trans (reflect_congr h₂.symm))⟩

/-- The actual regular field encoding preserves reflection through the real outer
cutoff and the even displacement or velocity weight. -/
theorem graphJoin_regularCoordinate_reflection {a h δ γ C : ℝ} {A t K : ℕ → ℝ}
    (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ψ : 𝓢(Space, ℂ)) (hψ : ∀ x, (ψ x).im = 0)
    (j : ℕ) {v v' : ST → ℂ} {Q Q' : E[a]}
    (hv : v' =ᵐ[sourceTailMeasure a] ref v)
    (hQ : Q =ᵐ[sourceTailMeasure a] joinRegularProfile hs t K γ h δ C j (joinRegularCutoff ψ v))
    (hQ' : Q' =ᵐ[sourceTailMeasure a] joinRegularProfile hs t K γ h δ C j (joinRegularCutoff ψ v')) :
    Q' = J[a] Q := by
  have hcut := graphJoin_cutoff_reflection ψ hψ hv
  have hneg := (measurePreserving_joint_frequency_neg ν[a]).quasiMeasurePreserving.ae hQ
  apply Lp.ext
  filter_upwards [hQ', hneg, coeFn_jointConjReflection_ae Q, hcut] with x h₁ h₂ h₃ h₄
  change Q (x.1, -x.2) =
    joinRegularProfile hs t K γ h δ C j (joinRegularCutoff ψ v) (x.1, -x.2) at h₂
  erw [h₁, h₃, h₂]
  simp only [joinRegularProfile, sourceTemporalWeightedProfile, h₄, jointHermitianReflect,
    japaneseBracket_neg, Complex.real_smul, map_mul, Complex.conj_ofReal]

/-- Reflection on the full real-linear encoded space supplies the two eigenspace
conditions of the regular graph selection constructor. -/
theorem graphJoin_regularCoordinate_eigenspaces {a : ℝ} (Q : E[a] →L[ℝ] E[a])
    (hQ : ∀ F, Q (J[a] F) = J[a] (Q F)) :
    (∀ F : E[a], joint_hermitian_ae (sourceTailMeasure a) F →
      joint_hermitian_ae (sourceTailMeasure a) (Q F)) ∧
    (∀ F : E[a], J[a] F = -F → J[a] (Q F) = -Q F) := by
  constructor
  · intro F hF
    apply (jointConjReflection_eq_self_iff (Q F)).mp
    erw [← hQ F, (jointConjReflection_eq_self_iff F).mpr hF]
  · intro F hF
    erw [← hQ F, hF, map_neg]


/-- The corrected source and both complementary outputs intertwine reflection.
The correction and the fields use the same unique decoded Neumann solution. -/
theorem graphJoin_neumann_pair_reflection
    {h δ γ a : ℝ} {A t : ℕ → ℝ} (hh : 0 < h) (hδ : 0 < δ)
    (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop) (ha : Real.log h / δ < a)
    {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ}
    (b : ℝ) (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    {G : L[a] →L[ℝ] (L[a] × L[a])}
    (hgraph : closure (range (fun v : backwardWaveTestSpace ↦
      (backwardWaveEncodedRealLinear (γ := γ) b hB hd hh hδ ht hA ha v,
        (backwardWaveEncodedField (γ := γ) hh hδ ht hA ha v,
          backwardWaveEncodedTimeDerivative (γ := γ) hh hδ ht hA ha v)))) =
      (fun y ↦ G y).graph)
    {ρ : 𝓢(Space, ℂ)} (hρe : Function.Even ρ) (hρr : ∀ x, (ρ x).im = 0)
    {f : ℝ → ℝ} {W : ST → ℝ} (hW : ∀ x : ST, W (x.1, -x.2) = W x)
    {χ : Space → ℝ} (hχc : HasCompactSupport χ)
    {V₀ : ℝ → ℝ} {W₀ : ST → ℝ} {D₀ D₁ : ℝ} (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁)
    (hcoeff : JoinWavePotentialBounds (tsupport χ) a D₀ D₁ (fun x ↦ (χ x : ℂ))
      (fun s _ ↦ (V₀ s : ℂ)) (fun s x ↦ (W₀ (s, x) : ℂ)))
    (R Q : L[a] →L[ℝ] L[a]) (E₁ : L[a] → ST → ℂ)
    (hE₁ : ∀ u, E₁ (JB[a] u) =ᵐ[μ[a]] ref (E₁ u)) :
    let H := sourceScheduleScale h δ
    let U := backwardWaveWeight h δ γ A t
    let decode := fun u : L[a] ↦ sourceDecode H f W u
    let z := fun u : L[a] ↦ backwardDecode U 0 (G (Q u)).1
    let dz := fun u : L[a] ↦ backwardDecode U 1 (G (Q u)).2
    let E₂ := fun u : L[a] ↦ joinWavePotential H (fun x ↦ (χ x : ℂ)) (fun s _ ↦ (V₀ s : ℂ))
      (fun s x ↦ (W₀ (s, x) : ℂ)) (z u)
    (∀ u, Q u =ᵐ[μ[a]] backwardEncode U 1 (joinBackwardSource ρ h δ (decode u))) →
    (∀ F, decode (R F) =ᵐ[μ[a]] decode F - (E₁ (R F) + E₂ (R F))) →
    (∀ F u, decode u =ᵐ[μ[a]] decode F - (E₁ u + E₂ u) → u = R F) →
    ∀ F : E[a],
      let u := (graphJoinSourceEquiv a).symm F
      let u' := (graphJoinSourceEquiv a).symm (J[a] F)
      graphJoinSourceEquiv a (R u') = J[a] (graphJoinSourceEquiv a (R u)) ∧
      z (R u') =ᵐ[sourceTailMeasure a] ref (z (R u)) ∧
      dz (R u') =ᵐ[sourceTailMeasure a] ref (dz (R u)) := by
  intro H U decode z dz E₂ hQ heq huniq F u u'
  have hQR := graphJoin_complement_reflection hW hρe hρr U Q hQ
  have hfields (v : L[a]) : z (JB[a] v) =ᵐ[μ[a]] ref (z v) ∧
      dz (JB[a] v) =ᵐ[μ[a]] ref (dz v) := by
    simpa only [z, dz, hQR] using backwardWaveGraph_reflection hh hδ ht hA ha b hB hd hgraph (Q v)
  have hE₂ (v : L[a]) : E₂ (JB[a] v) =ᵐ[μ[a]] ref (E₂ v) :=
    graphJoin_potential_reflection hh hδ ht hA ha hχc hD₀ hD₁ hcoeff
      (G (Q v)).1 (G (Q (JB[a] v))).1 (hfields v).1
  have hR := graphJoin_correctedSource_reflection hW R E₁ E₂ heq huniq hE₁ hE₂
  have hu : u' = JB[a] u := by
    apply (graphJoinSourceEquiv a).injective
    have h₁ : graphJoinSourceEquiv a u' = (J[a] F : E[a]) :=
      (graphJoinSourceEquiv a).apply_symm_apply _
    have h₂ : (J[a] F : E[a]) = (J[a] (graphJoinSourceEquiv a u) : E[a]) :=
      congrArg (fun v : E[a] ↦ (J[a] v : E[a])) ((graphJoinSourceEquiv a).apply_symm_apply F).symm
    have h₃ : (J[a] (graphJoinSourceEquiv a u) : E[a]) =
        graphJoinSourceEquiv a (JB[a] u) := (graphJoinSourceEquiv_backwardReflection u).symm
    exact h₁.trans (h₂.trans h₃)
  refine ⟨graphJoin_transported_correction_reflection R hR F, ?_⟩
  rw [hu, hR]
  exact ⟨ae_backward_iff.mp (hfields (R u)).1, ae_backward_iff.mp (hfields (R u)).2⟩

/-- The physical Neumann construction yields a corrected source and complementary
wave pair that intertwine reflection on every late source tail. -/
theorem exists_graphJoin_neumann_reflection_of_physical_bounds
    {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ}
    (b : ℝ) (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (Bbase : ℝ → Space) (dbase : Fin 3 → Fin 3 → ℝ → ℝ) {K₀ : Set Space}
    (hBbase : ContDiff ℝ ∞ Bbase) (hdbase : ∀ i j, ContDiff ℝ ∞ (dbase i j))
    (hK : IsCompact K₀) (hB_out : ∀ s x, x ∉ K₀ → B (s, x) = Bbase s)
    (hd_out : ∀ i j s x, x ∉ K₀ → d i j (s, x) = dbase i j s)
    {a₀ M ell : ℝ} (hM : 0 ≤ M) (hell : 0 < ell)
    (hβc : ∀ s ∈ Ioi a₀, ∀ i, ‖Bbase s i‖ ≤ M)
    (hgc : ∀ s ∈ Ioi a₀, ∀ i j, ‖dbase i j s‖ ≤ M ∧ ‖deriv (dbase i j) s‖ ≤ M)
    (hβjet : ∀ s ∈ Ioi a₀, ∀ i n, n ≤ 7 → ∀ x,
      ‖iteratedFDeriv ℝ n (fun y ↦ B (s, y) i - Bbase s i) x‖ ≤ M)
    (hgjet : ∀ s ∈ Ioi a₀, ∀ i j n, n ≤ 6 → ∀ x,
      ‖iteratedFDeriv ℝ n (fun y ↦ d i j (s, y) - dbase i j s) x‖ ≤ M)
    (hgdjet : ∀ s ∈ Ioi a₀, ∀ i j n, n ≤ 2 → ∀ x,
      ‖iteratedFDeriv ℝ n (fun y ↦ fderiv ℝ (d i j) (s, y) (1, 0) - deriv (dbase i j) s) x‖ ≤ M)
    (hsymm : ∀ s x i j, d i j (s, x) = d j i (s, x))
    (helliptic : ∀ s ∈ Ioi a₀, ∀ x (η : Fin 3 → ℝ),
      ell * (∑ i, η i ^ 2) ≤ ∑ i, ∑ j, d i j (s, x) * (η i * η j))
    {h δ : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ)
    (ρ : 𝓢(Space, ℂ)) (hρ : (ρ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ ↦ 1)
    (hρeven : Function.Even ρ) (hρreal : ∀ x, (ρ x).im = 0)
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {V₀ : ℝ → ℝ} (hV₀ : Measurable V₀) {W₀ : ST → ℝ} (hW₀ : Measurable W₀)
    {M₀ M₁ Ccomm : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hCcomm : 0 ≤ Ccomm)
    (hV : ∀ s ∈ Ioi a₀, ‖V₀ s‖ ≤ M₀)
    (hW : ∀ s ∈ Ioi a₀, ContDiff ℝ 8 (fun x ↦ W₀ (s, x)) ∧
      ∀ n : ℕ, n ≤ 8 → ∀ x, ‖iteratedFDeriv ℝ n (fun y ↦ W₀ (s, y)) x‖ ≤ M₁)
    (delay₀ : ℕ → ℝ) :
    ∃ aStar : ℝ, ∃ delay : ℕ → ℝ,
      a₀ ≤ aStar ∧ 0 < aStar ∧ (∀ i, delay₀ i ≤ delay i) ∧
      ∀ (A t K : ℕ → ℝ) (Cplus : ℝ) (ht : ∀ i, 0 < t i),
        (∀ i, 0 ≤ A i) → ∀ hlim : Tendsto A atTop atTop,
        let starts := fun i ↦ A i - Real.sqrt (A i)
        ∀ hstarts : Tendsto starts atTop atTop,
          Monotone starts → (∀ i, delay i ≤ starts i) → 1 ≤ Cplus →
          (∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ starts i) →
          ∃ a₁ ≥ aStar, ∃ hlate : Real.log h / δ < a₁, ∀ (a : ℝ) (ha : a₁ ≤ a),
          let H := sourceScheduleScale h δ
          let expo := smoothLevelLimit (100 * δ) (δ / 32) A t
          let plus := sourcePlusWeight (sourceActiveLevels starts hstarts) K
            (smoothStageIncrement A t δ) (fun s ↦ (100 * δ) * s) H Cplus
          let U := backwardWaveWeight h δ (100 * δ) A t
          let decode := fun u : L[a] ↦ sourceDecode H expo plus u
          let Ltest := backwardWaveEncodedRealLinear (γ := 100 * δ) b hB hd hh hδ ht hlim (hlate.trans_le ha)
          let Ztest := backwardWaveEncodedField (γ := 100 * δ) hh hδ ht hlim (hlate.trans_le ha)
          let DtTest := backwardWaveEncodedTimeDerivative (γ := 100 * δ) hh hδ ht hlim (hlate.trans_le ha)
          ∃ (Q : L[a] →L[ℝ] L[a]) (G : L[a] →L[ℝ] (L[a] × L[a])),
            closure (range (fun w : backwardWaveTestSpace ↦ (Ltest w, (Ztest w, DtTest w)))) =
              (fun y ↦ G y).graph ∧
            (∀ u : L[a], Q u =ᵐ[μ[a]] backwardEncode U 1 (joinBackwardSource ρ h δ (decode u))) ∧
            ∀ (χLow : 𝓢(Space, ℂ)) (w dw E₁ : L[a] → ST → ℂ)
              (U₁ : Option (Fin 3) → ST → ℝ)
              (U₂ : Option (Fin 3 ⊕ (Fin 3 × Fin 3)) → ST → ℝ)
              (b₁ : Option (Fin 3) → ℝ → ℝ)
              (b₂ : Option (Fin 3 ⊕ (Fin 3 × Fin 3)) → ℝ → ℝ),
              (∀ u, E₁ u =ᵐ[μ[a]] joinLowError χLow ρ h δ U₁ U₂ b₁ b₂ (w u) (dw u)) →
              (∀ u, JB[a] u = -u → w u =ᵐ[μ[a]] 0 ∧ dw u =ᵐ[μ[a]] 0) →
              (∀ u, AEStronglyMeasurable (E₁ u) μ[a]) →
              (∀ u v, E₁ (u + v) =ᵐ[μ[a]] E₁ u + E₁ v) →
              (∀ (r : ℝ) u, E₁ (r • u) =ᵐ[μ[a]] r • E₁ u) →
              (∀ u, MemLp (joinedErrorProfile H expo (E₁ u)) 2 μ[a]) →
              (∀ u, lpNorm (joinedErrorProfile H expo (E₁ u)) 2 μ[a] ≤
                (Ccomm * Real.log ((H a)⁻¹) ^ (-(3 / 4 : ℝ))) * sourceX0 μ[a] H plus (decode u)) →
              (∀ u, joint_hermitian_ae μ[a] (decode u) → joint_hermitian_ae μ[a] (E₁ u)) →
              let z := fun u : L[a] ↦ backwardDecode U 0 (G (Q u)).1
              let v := fun u : L[a] ↦ backwardDecode U 1 (G (Q u)).2
              let E₂ := fun u : L[a] ↦ joinWavePotential H (fun x ↦ (χ x : ℂ))
                (fun s _ ↦ (V₀ s : ℂ)) (fun s x ↦ (W₀ (s, x) : ℂ)) (z u)
              ∃ R : L[a] →L[ℝ] L[a],
                (∀ F, decode (R F) =ᵐ[μ[a]] decode F - (E₁ (R F) + E₂ (R F))) ∧
                ‖R‖ ≤ 4 ∧ ∀ F : E[a],
                  let u := (graphJoinSourceEquiv a).symm F
                  let u' := (graphJoinSourceEquiv a).symm (J[a] F)
                  graphJoinSourceEquiv a (R u') = J[a] (graphJoinSourceEquiv a (R u)) ∧
                  z (R u') =ᵐ[sourceTailMeasure a] ref (z (R u)) ∧
                  v (R u') =ᵐ[sourceTailMeasure a] ref (v (R u)) := by
  obtain ⟨_, _, _, D₀, D₁, hD₀, hD₁, hcoeff⟩ :=
    exists_joinWavePhysicalPotential_bounds hχ hχc hV₀ hW₀ hM₀ hM₁ hV hW
  obtain ⟨aStar, delay, _, _, ha₀, haStar, hdelay, _, _, hsol⟩ :=
    exists_joinWaveSolution_neumann_of_physical_bounds b hB hd Bbase dbase hBbase hdbase hK
      hB_out hd_out hM hell hβc hgc hβjet hgjet hgdjet hsymm helliptic hh hh₁ hδ ρ hρ
      hρeven hρreal hχ hχc hV₀ hW₀ hM₀ hM₁ hCcomm hV hW delay₀
  refine ⟨aStar, delay, ha₀, haStar, hdelay, ?_⟩
  intro A t K Cplus ht hA hlim starts hstarts hmono hstage hCplus hKdel
  obtain ⟨a₁, ha₁, hlate, hwave⟩ :=
    hsol A t K Cplus ht hA hlim hstarts hmono hstage hCplus hKdel
  refine ⟨a₁, ha₁, hlate, ?_⟩
  intro a ha H expo plus U decode Ltest Ztest DtTest
  obtain ⟨Q, G, hgraph, hQ, hneumann⟩ := hwave a ha
  refine ⟨Q, G, hgraph, hQ, ?_⟩
  intro χLow w dw E₁ U₁ U₂ b₁ b₂ hrep hzero hmeas hadd hsmul hmem hbound hreal z v E₂
  obtain ⟨R, heq, huniq, hnorm, _⟩ := hneumann E₁ hmeas hadd hsmul hmem hbound hreal
  have hplus : ∀ x : ST, plus (x.1, -x.2) = plus x :=
    sourcePlusWeight_frequency_neg _ _ _ _ _ _
  have hneg (u : L[a]) : E₁ (-u) =ᵐ[μ[a]] -E₁ u := by
    simpa only [neg_one_smul] using hsmul (-1) u
  have hrefl := graphJoin_low_error_reflection hplus χLow ρ U₁ U₂ b₁ b₂ w dw E₁
    hrep hadd hneg hreal hzero
  exact ⟨R, heq, hnorm, graphJoin_neumann_pair_reflection hh hδ ht hlim (hlate.trans_le ha)
    b hB hd hgraph hρeven hρreal hplus hχc hD₀ hD₁ (hcoeff a (ha₀.trans (ha₁.trans ha)))
    R Q E₁ hrefl hQ heq huniq⟩

private theorem reflect_joinLowSymbol {h δ : ℝ} {ρ : 𝓢(Space, ℂ)}
    (he : Function.Even ρ) (hr : ∀ x, (ρ x).im = 0) (x : ST) :
    conj (joinLowSymbol ρ h δ (x.1, -x.2)) = joinLowSymbol ρ h δ x := by
  simp only [joinLowSymbol, joinSymbol, japaneseBracket_neg, (even_joinError he h δ x.1) x.2,
    map_add, Complex.conj_ofReal]
  have hre := ofReal_re_joinError he hr (h := h) (δ := δ) (a := x.1) (x := x.2)
  rw [← hre, Complex.conj_ofReal]

private theorem reflect_joinLowSymbolDt {h δ : ℝ} {ρ : 𝓢(Space, ℂ)}
    (he : Function.Even ρ) (hr : ∀ x, (ρ x).im = 0) (x : ST) :
    conj (joinLowSymbolDt ρ h δ (x.1, -x.2)) = joinLowSymbolDt ρ h δ x := by
  have h₁ : (fun s ↦ joinSymbol h δ (s, -x.2)) = fun s ↦ joinSymbol h δ (s, x.2) := by
    funext s
    simp only [joinSymbol, japaneseBracket_neg]
  have h₂ : (fun s ↦ joinError ρ h δ s (-x.2)) = fun s ↦ joinError ρ h δ s x.2 :=
    funext fun s ↦ (even_joinError he h δ s) x.2
  rw [joinLowSymbolDt, joinLowSymbolDt, joinSymbolDt, joinSymbolDt, h₁, h₂, map_add, Complex.conj_ofReal]
  have hre := ofReal_re_iteratedDeriv_joinError (h := h) (δ := δ) (a := x.1) he hr 1 x.2
  rw [iteratedDeriv_one] at hre
  rw [← hre, Complex.conj_ofReal]

/-- Reflection of the low pair and the complementary wave gives reflection of
the joined displacement and the product-rule velocity before the outer cutoff. -/
theorem graphJoin_uncutPair_reflection {a h δ : ℝ} {ρ : 𝓢(Space, ℂ)}
    (he : Function.Even ρ) (hr : ∀ x, (ρ x).im = 0)
    {w dw z dz w' dw' z' dz' : ST → ℂ}
    (hw : w' =ᵐ[sourceTailMeasure a] ref w) (hdw : dw' =ᵐ[sourceTailMeasure a] ref dw)
    (hz : z' =ᵐ[sourceTailMeasure a] ref z) (hdz : dz' =ᵐ[sourceTailMeasure a] ref dz) :
    (graphJoinUncutPair ρ h δ w' dw' z' dz').1 =ᵐ[sourceTailMeasure a]
      ref (graphJoinUncutPair ρ h δ w dw z dz).1 ∧
    (graphJoinUncutPair ρ h δ w' dw' z' dz').2 =ᵐ[sourceTailMeasure a]
      ref (graphJoinUncutPair ρ h δ w dw z dz).2 := by
  constructor
  · filter_upwards [hw, hz] with x h₁ h₂
    simp only [graphJoinUncutPair, jointHermitianReflect, map_add, map_mul, h₁, h₂,
      reflect_joinLowSymbol he hr]
  · filter_upwards [hw, hdw, hdz] with x h₁ h₂ h₃
    simp only [graphJoinUncutPair, jointHermitianReflect, map_add, map_mul, h₁, h₂, h₃,
      reflect_joinLowSymbol he hr, reflect_joinLowSymbolDt he hr]

section Selection

variable {h δ C : ℝ} {A t K : ℕ → ℝ}
variable (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)

local notation "H" => sourceScheduleScale h δ
local notation "ℒ" => sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hs
local notation "increments" => smoothStageIncrement A t δ
local notation "f" => sourceFullExponent ℒ increments (fun s ↦ 100 * δ * s)
local notation "Wsrc" => sourcePlusWeight ℒ K increments (fun s ↦ 100 * δ * s) H C
local notation "q" => (graphJoinDisplacement (h := h) (δ := δ) (C := C)
  (levels := ℒ) (K := K) (Δ := increments))
local notation "dq" => (graphJoinVelocity (h := h) (δ := δ) (C := C)
  (levels := ℒ) (K := K) (Δ := increments))

/-- A real outer cutoff preserves reflection on both encoded coordinates.
The branch-coordinate selection uses the resulting positive and negative eigenspace premises. -/
theorem exists_graphRegularSelection_of_reflected_branch_coordinates (a₀ : ℝ)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ)
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i) (ha₀ : 0 ≤ a₀)
    (Q V : ∀ a, E[a] →L[ℝ] E[a])
    {D : ℝ} (hD : 0 ≤ D)
    (hbound : ∀ᶠ a in atTop, ∀ F,
      ‖Q a F‖ + ‖V a F‖ ≤ D * sourceXNorm (sourceTailMeasure a) H f Wsrc F)
    (ψ ρ : 𝓢(Space, ℂ)) (hψ : ∀ x, (ψ x).im = 0)
    (hρe : Function.Even ρ) (hρr : ∀ x, (ρ x).im = 0)
    (low lowDt high highDt : ∀ a, E[a] → ST → ℂ) :
    let pre := fun a (F : E[a]) ↦ graphJoinUncutPair ρ h δ
      (low a F) (lowDt a F) (high a F) (highDt a F)
    let w := fun a (F : E[a]) ↦ joinRegularCutoff ψ (pre a F).1
    let dw := fun a (F : E[a]) ↦ joinRegularCutoff ψ (pre a F).2
    (∀ᶠ a in atTop, ∀ F, uncurry (q (Q a F)) =ᵐ[sourceTailMeasure a] w a F) →
    (∀ᶠ a in atTop, ∀ F, uncurry (dq (V a F)) =ᵐ[sourceTailMeasure a] dw a F) →
    (∀ᶠ a in atTop, ∀ F : E[a],
      low a (J[a] F) =ᵐ[sourceTailMeasure a] ref (low a F) ∧
      lowDt a (J[a] F) =ᵐ[sourceTailMeasure a] ref (lowDt a F) ∧
      high a (J[a] F) =ᵐ[sourceTailMeasure a] ref (high a F) ∧
      highDt a (J[a] F) =ᵐ[sourceTailMeasure a] ref (highDt a F)) →
    (∀ᶠ a in atTop, ∀ F (φ : ℝ → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
      ∀ (η : Space → ℂ), ContDiff ℝ ∞ η → HasCompactSupport η →
        (∫ x : ST, deriv φ x.1 • inner ℂ (η x.2) (w a F x) ∂sourceTailMeasure a) =
          -(∫ x : ST, φ x.1 • inner ℂ (η x.2) (dw a F x) ∂sourceTailMeasure a)) →
    (∀ᶠ a in atTop, ∀ F : E[a],
      Q a (J[a] F) = J[a] (Q a F) ∧ V a (J[a] F) = J[a] (V a F)) ∧
    ∃ b ≥ a₀, ∃ sel : GraphRegularSelection h δ C b ℒ K increments,
      sel.Q = Q ∧ ∀ a ≥ b, ∀ F,
        uncurry (sel.q a F) =ᵐ[sourceTailMeasure a] w a F ∧
        uncurry (sel.q' a F) =ᵐ[sourceTailMeasure a] dw a F := by
  intro pre w dw hQ hV hreflect htest
  have hcoords : ∀ᶠ a in atTop, ∀ F : E[a],
      Q a (J[a] F) = J[a] (Q a F) ∧ V a (J[a] F) = J[a] (V a F) := by
    filter_upwards [hQ, hV, hreflect] with a hq hv hr
    have hq' (F : E[a]) : Q a F =ᵐ[sourceTailMeasure a]
        joinRegularProfile hs t K (100 * δ) h δ (4 * C) 0 (w a F) := by
      filter_upwards [hq F] with x hx
      rw [← graphJoinDisplacement_reencode (h := h) (δ := δ) (C := C)
        (levels := ℒ) (K := K) (Δ := increments) (Q a F) x]
      change q (Q a F) x.1 x.2 = w a F x at hx
      rw [hx]
      simp only [joinRegularProfile, sourceTemporalWeightedProfile, smoothScheduleWeight,
        thresholdWeightOut, d4, thresholdD4, pow_zero, mul_one, smul_smul]
      rw [mul_comm]
    have hv' (F : E[a]) : V a F =ᵐ[sourceTailMeasure a]
        joinRegularProfile hs t K (100 * δ) h δ (4 * C) 1 (dw a F) := by
      filter_upwards [hv F] with x hx
      rw [← graphJoinVelocity_reencode (δ := δ) (C := C)
        (levels := ℒ) (K := K) (Δ := increments) hh (V a F) x]
      change dq (V a F) x.1 x.2 = dw a F x at hx
      rw [hx]
      simp only [joinRegularProfile, sourceTemporalWeightedProfile, smoothScheduleWeight,
        thresholdWeightOut, sourceTemporalMultiplier, d4, thresholdD4, pow_one, smul_smul]
      rw [mul_left_comm, ← mul_assoc]
    intro F
    obtain ⟨hl, hld, hhg, hhgd⟩ := hr F
    obtain ⟨hp, hpd⟩ := graphJoin_uncutPair_reflection hρe hρr hl hld hhg hhgd
    exact ⟨graphJoin_regularCoordinate_reflection hs ψ hψ 0 hp (hq' F) (hq' (J[a] F)),
      graphJoin_regularCoordinate_reflection hs ψ hψ 1 hpd (hv' F) (hv' (J[a] F))⟩
  have he := hcoords.mono fun a ha ↦
    graphJoin_regularCoordinate_eigenspaces (Q a) (fun F ↦ (ha F).1)
  exact ⟨hcoords, exists_graphRegularSelection_of_branch_coordinates hs a₀ hh hh₁ hδ ht hA ha₀
    Q V w dw hD hbound hQ hV (he.mono fun _ h ↦ h.1) (he.mono fun _ h ↦ h.2) htest⟩

end Selection

end NLW
