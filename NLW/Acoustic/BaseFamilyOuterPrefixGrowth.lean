module

public import NLW.Acoustic.BaseFamilyOuterPrefixReference
public import NLW.Acoustic.BaseFamilyOuterPrefixEmbedding
public import NLW.Acoustic.BaseFamilyOuterPrefixBulk
import all NLW.Acoustic.BaseFamilyOuterPrefixReference
import all NLW.Acoustic.BaseFamilyOuterPrefixEmbedding
import all NLW.Acoustic.BaseFamilyOuterPrefixEnergy
import all NLW.Acoustic.BaseFamilyOuterPrefixBulk
import all NLW.Acoustic.FinitePhysicalMixedTame
import all NLW.Acoustic.FinitePhysicalDiskEnergy

/-! # Growth of the weighted energy of the outgoing comparison system

Section 6.2, Proposition 6.3. The sum of the energies of the weighted mixed words through order `l`
has `E' ≤ K W` plus a multiple of the squared residual, `W` the weighted word square, at every time
at which all words of the difference through order `low` are at most `κ`, where `κ ≤ 1`, `κ ≤ r` and
`θ⁻² (D_l + D_low) κ ≤ C w₀` (`D` the difference constants). No energy threshold is stated; passing
from the energy to this short-word condition costs the radius `J` and is done elsewhere. The rate
constant `K` depends only on `l` and on the constant of the reference coefficients.
-/

public section

namespace NLW

open Filter Function MeasureTheory Set
open scoped ContDiff Matrix Topology

local notation "X" => OuterTorus × UnitSphere
local notation "μ" => outerTransverseMeasure
local notation "L" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ
local notation "MixedLetter" => AcousticMixedLetter
local notation "Jet" => AcousticJet
local notation "mixedJet" => finiteAcousticMixedJet
local notation "mixedSource" => finiteAcousticMixedSource
local notation "ω" => mixedWordWeight
local notation "toL2" => shiftedAcousticArrayToL2
local notation "𝒲" => graphWordsThrough MixedLetter

local instance instCompactSpaceUnitSphereBaseFamilyOuterPrefixGrowth :
    CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

/-- Section 6.2: the sum over all mixed words through order `l` of the energy of the weighted word
in the actual mass matrix. -/
noncomputable def outgoingPrefixEnergy {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ θ lam tau a b : ℝ) (l : ℕ)
    (B : ℝ → C(X, FiniteAcousticBackground)) (G : List L → ℝ → C(X, Vec)) (s : ℝ) : ℝ :=
  ∑ v ∈ 𝒲 l, ∫ x, finiteAcousticDiskDensity
    ((finiteAcousticSectionCoefficientsOfPoint .outgoing hε α ℓ δ γ
      ((B s).prodMk (G [] s))).1 x) (weightedMixedWord θ lam tau a b G v s x) ∂μ

/-- The total mass of the torus times the sphere. -/
noncomputable def outerTransverseVolume : ℝ := (μ).real univ

theorem outerTransverseVolume_nonneg : 0 ≤ outerTransverseVolume := measureReal_nonneg

private theorem continuous_growthDensity (M : C(X, Mat)) (u : C(X, Vec)) :
    Continuous (fun x ↦ finiteAcousticDiskDensity (M x) (u x)) := by
  simp only [finiteAcousticDiskDensity, dotProduct, Matrix.mulVec, Matrix.of_apply]
  fun_prop

section Evolution

variable {ε : ℝ} {hε : ε ≠ 0} {α ℓ δ γ J : ℝ} {Ω : ℝ × ℝ}
  {B : ℝ → C(X, FiniteAcousticBackground)} {a b c D : ℝ} {k M : ℕ} {g : C(X, Vec)}
  {G : List L → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
  {C m₀ Λ lam tau θ r ρ : ℝ} {bg : Jet FiniteAcousticBackground} {A₀ R₀ : Jet Mat}
  {S₀ : L → Jet Mat} {f₀ : Jet Vec}

/-- The square integrals of the weighted words are controlled by the energy,
with the inverse of the lower bound for the mass. -/
theorem BaseFamilyOuterReferenceEstimates.weightedWordSquare_le
    (hE : BaseFamilyOuterReferenceEstimates M C m₀ Λ lam tau θ r ρ ε α ℓ δ γ J Ω B a D
      bg A₀ R₀ S₀ f₀)
    (hL : FiniteAcousticLocalEvolution .outgoing hε α ℓ δ γ J Ω B a b c k g G V)
    {l : ℕ} {t : ℝ} (ht : t ∈ Icc a b) (htD : t ∈ Ioo a D) (hu : ∀ x, ‖G [] t x‖ ≤ r) :
    m₀ * t * weightedWordSquare θ lam tau a b l G t ≤
      outgoingPrefixEnergy hε α ℓ δ γ θ lam tau a b l B G t := by
  unfold weightedWordSquare outgoingPrefixEnergy
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  rw [norm_sq_shiftedAcousticArrayToL2, ← integral_const_mul]
  refine integral_mono (integrable_of_continuous_outerTransverse (by fun_prop))
    (integrable_of_continuous_outerTransverse (continuous_growthDensity _ _)) fun x ↦ ?_
  have eq := finiteAcousticSectionCoefficientsOfPoint_apply .outgoing hε α ℓ δ γ
    ((B t).prodMk (G [] t)) (fun y ↦ ((hL.2.2.2.2 t ht).2 y).1) x
  have h := hE.mass_lower t htD x (G [] t x) (hu x) (weightedMixedWord θ lam tau a b G v t x)
  have e₁ := congrArg Prod.fst eq
  dsimp only at e₁
  change _ ≤ finiteAcousticDiskDensity _ _
  rw [e₁]
  exact h

/-- Section 6.2, Proposition 6.3: the differential inequality for the summed energy at a time where
the short words are at most `κ`. -/
theorem BaseFamilyOuterReferenceEstimates.outgoingPrefixEnergy_deriv_le
    (hE : BaseFamilyOuterReferenceEstimates M C m₀ Λ lam tau θ r ρ ε α ℓ δ γ J Ω B a D
      bg A₀ R₀ S₀ f₀)
    (hL : FiniteAcousticLocalEvolution .outgoing hε α ℓ δ γ J Ω B a b c k g G V)
    (hc : 0 < c) (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (x : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), x) = F (t, (θ, x)))
    (hab : a < b) (hbD : b ≤ D) (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hl : 0 < lam) (hτ : 0 < tau) (hl₁ : lam ≤ 1) (hτ₁ : tau ≤ 1)
    (hJ : 1 ≤ J) (hC : 0 ≤ C) (hΛ : 1 ≤ Λ) (hr : 0 ≤ r) {w₀ : ℝ} (hw₀ : 0 < w₀) (hw₁ : w₀ ≤ 1)
    {l low : ℕ} (hω : ∀ p : List MixedLetter, p.length ≤ l → w₀ ≤ ω lam tau p)
    (hl₂ : 1 ≤ l) (hlow : 1 ≤ low) (hlowl : low ≤ l) (hcount : l + 1 < 2 * (low + 1))
    (hlM : l ≤ M) (hlk : l + 1 ≤ k) :
    ContinuousOn (outgoingPrefixEnergy hε α ℓ δ γ θ lam tau a b l B G) (Icc a b) ∧
    ∃ E' : ℝ → ℝ, ∀ t ∈ Ioo a b,
      HasDerivAt (outgoingPrefixEnergy hε α ℓ δ γ θ lam tau a b l B G) (E' t) t ∧
      ∀ κ : ℝ, 0 ≤ κ → κ ≤ 1 → κ ≤ r →
        θ⁻¹ ^ 2 * (outgoingDifferenceConstant Λ l + outgoingDifferenceConstant Λ low) * κ ≤
          C * w₀ →
        (∀ p, p.length ≤ low → ∀ x, ‖mixedJet 1 G p t x‖ ≤ κ) →
        E' t ≤ outgoingPrefixRate l C * weightedWordSquare θ lam tau a b l G t +
          outgoingPrefixRate l C * ρ ^ 2 * outerTransverseVolume := by
  obtain ⟨A, R, T, f, hjets⟩ := hL.exists_coefficientJets hc F hF hB
  have hword (v : List MixedLetter) (hv : v ∈ 𝒲 l) :=
    hL.weighted_word_energy hc F hF hB hab hjets hθ lam tau v
      (by have := mem_graphWordsThrough.mp hv; omega)
  let e (v : List MixedLetter) (s : ℝ) := ∫ x, finiteAcousticDiskDensity
    ((finiteAcousticSectionCoefficientsOfPoint .outgoing hε α ℓ δ γ
      ((B s).prodMk (G [] s))).1 x) (weightedMixedWord θ lam tau a b G v s x) ∂μ
  have hsumfun : outgoingPrefixEnergy hε α ℓ δ γ θ lam tau a b l B G =
      fun s ↦ ∑ v ∈ 𝒲 l, e v s := rfl
  refine ⟨?_, fun t ↦ ∑ v ∈ 𝒲 l, deriv (e v) t, fun t ht ↦ ⟨?_, ?_⟩⟩
  · rw [hsumfun]
    exact continuousOn_finsetSum _ fun v hv ↦ (hword v hv).2.1
  · rw [hsumfun]
    exact HasDerivAt.fun_sum fun v hv ↦ ((hword v hv).2.2 t ht).2.1
  intro κ hκ hκ₁ hκr hsmall hlo
  let U (v : List MixedLetter) : C(X, Vec) := weightedMixedWord θ lam tau a b G v t
  let Rs : Jet Mat := fun p s y ↦ outgoingScaleMat θ (R p s y)
  let fs : Jet Vec := fun p s y ↦ outgoingScaleVec θ (f p s y)
  let us : Jet Vec := fun p s y ↦ outgoingScaleVec θ (mixedJet 1 G p s y)
  let q (v : List MixedLetter) (x : X) := finiteAcousticDiskDensity (A [none] t x) (U v x) +
    (∑ j, finiteAcousticDiskDensity (T j [some j] t x) (U v x)) +
    2 * finiteAcousticDiskDensity (Rs [] t x) (U v x) +
    2 * (U v x ⬝ᵥ (ω lam tau v • mixedSource A Rs T fs us v t x))
  have hqc (v : List MixedLetter) (hv : v ∈ 𝒲 l) : Continuous (q v) := ((hword v hv).2.2 t ht).1
  have hqd (v : List MixedLetter) (hv : v ∈ 𝒲 l) : deriv (e v) t ≤ ∫ x, q v x ∂μ :=
    ((hword v hv).2.2 t ht).2.2
  have hΛ₀ : 0 ≤ Λ := zero_le_one.trans hΛ
  have hd₁ := outgoingDifferenceConstant_nonneg hΛ₀ l
  have hd₂ := outgoingDifferenceConstant_nonneg hΛ₀ low
  set Ds := outgoingDifferenceConstant Λ l + outgoingDifferenceConstant Λ low with hDs
  have hDs₀ : 0 ≤ Ds := add_nonneg hd₁ hd₂
  have hθi : 1 ≤ θ⁻¹ := (one_le_inv₀ hθ).mpr hθ₁
  have hθi₀ : 0 ≤ θ⁻¹ := zero_le_one.trans hθi
  have hsc {P Q : Mat} {y : ℝ} (h : ‖P - Q‖ ≤ y) :
      ‖outgoingScaleMat θ P - outgoingScaleMat θ Q‖ ≤ θ⁻¹ * y := by
    rw [← map_sub]
    exact (norm_outgoingScaleMat_le hθ hθ₁ _).trans (mul_le_mul_of_nonneg_left h hθi₀)
  have hUx (v : List MixedLetter) (x : X) : U v x = ω lam tau v • us v t x :=
    weightedMixedWord_apply θ lam tau G v ht x
  have hpoint (x : X) : (∑ v ∈ 𝒲 l, q v x) ≤
      outgoingPrefixRate l C * (∑ v ∈ 𝒲 l, ∑ i, U v x i ^ 2) +
        outgoingPrefixRate l C * ρ ^ 2 := by
    have htD : t ∈ Ioo a D := ⟨ht.1, ht.2.trans_le hbD⟩
    have hw := hE.words t htD x
    have hw' : OutgoingReferenceWordBounds lam tau C J l A₀
        (fun p s y ↦ outgoingScaleMat θ (R₀ p s y)) S₀ t x :=
      ⟨fun p h h' ↦ hw.mass p h (h'.trans hlM), fun j p h h' ↦ hw.flux j p h (h'.trans hlM),
        fun p h ↦ hw.reaction p (h.trans hlM), hw.rotation⟩
    have hlo₁ (p : List MixedLetter) (hp : p.length ≤ low) : ‖mixedJet 1 G p t x‖ ≤ 1 :=
      (hlo p hp x).trans hκ₁
    have hr' : ‖mixedJet 1 G [] t x‖ ≤ r := (hlo [] (Nat.zero_le _) x).trans hκr
    have h := sum_weighted_bulk_le (A := A) (A₀ := A₀) (R := Rs)
      (R₀ := fun p s y ↦ outgoingScaleMat θ (R₀ p s y)) (S := T) (S₀ := S₀)
      (f := fs) (u := us) (t := t) (x := x) (D := θ⁻¹ ^ 2 * Ds) (ρ := ρ) hl hτ hl₁ hτ₁ hJ hC
      (by positivity) hκ hw₀ hw₁ hω hl₂ hlow hcount hsmall hw'
      (fun N hN hhi ↦ by
        have hhi' (p : List MixedLetter) (hp : p.length ≤ l) :
            ‖mixedJet 1 G p t x‖ ≤ θ⁻¹ * N := by
          rw [inv_mul_eq_div, le_div_iff₀ hθ, mul_comm]
          exact (mul_norm_le_norm_outgoingScaleVec hθ hθ₁ _).trans (hhi p hp)
        have hhigh := hE.coefficient_sub_le hL hc F hF hB hjets hΛ hr hbD hlM (by omega)
          (low := low) (by omega) ht x hr' hlo₁ (mul_nonneg hθi₀ hN) hhi'
        have hlows := hE.coefficient_sub_le hL hc F hF hB hjets hΛ hr hbD (hlowl.trans hlM)
          (by omega) (low := low) (by omega) ht x hr' hlo₁ hκ (fun p hp ↦ hlo p hp x)
        have hone {y : ℝ} (hy : 0 ≤ y) : y ≤ θ⁻¹ * y := le_mul_of_one_le_left hy hθi
        have h₁ : θ⁻¹ * (outgoingDifferenceConstant Λ l * (θ⁻¹ * N)) ≤ θ⁻¹ ^ 2 * Ds * N := by
          have h := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hd₂ : _ ≤ Ds)
            (by positivity : 0 ≤ θ⁻¹ ^ 2 * N)
          linarith only [h]
        have h₂ : θ⁻¹ * (outgoingDifferenceConstant Λ low * κ) ≤ θ⁻¹ ^ 2 * Ds * κ := by
          have h := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hd₁ : _ ≤ Ds) hκ
          have h' := mul_le_mul_of_nonneg_left h hθi₀
          have h'' := hone (by positivity : 0 ≤ θ⁻¹ * (Ds * κ))
          linarith only [h', h'']
        have h₁' := (hone (by positivity)).trans h₁
        have h₂' := (hone (by positivity)).trans h₂
        exact ⟨⟨fun p hp ↦ (hlows p hp).1.trans h₂', fun p hp ↦ (hhigh p hp).1.trans h₁'⟩,
          ⟨fun p hp ↦ (hsc (hlows p hp).2.1).trans h₂,
            fun p hp ↦ (hsc (hhigh p hp).2.1).trans h₁⟩,
          fun j ↦ ⟨fun p hp ↦ ((hlows p hp).2.2 j).trans h₂',
            fun p hp ↦ ((hhigh p hp).2.2 j).trans h₁'⟩⟩)
      (fun p hp ↦ (norm_outgoingScaleVec_le hθ hθ₁ _).trans (hlo p hp x))
      (fun p hp ↦ by
        refine (norm_outgoingScaleVec_le hθ hθ₁ _).trans ?_
        rw [hE.forcing_eq hL hjets hbD hlM (by omega) p hp ht x]
        exact hE.residual t htD x p (hp.trans hlM))
      (fun w hw N hN hz j ↦ hL.norm_mixedJet_reorder_le_of_weight hc F hF hB
        (zero_lt_one.trans_le hJ) (outgoingScaleVec θ) w (by omega) ht x hN hz j)
    simpa only [q, hUx] using h
  have hi (v : List MixedLetter) : Integrable (fun x ↦ ∑ i, U v x i ^ 2) μ :=
    integrable_of_continuous_outerTransverse (by fun_prop)
  calc
    (∑ v ∈ 𝒲 l, deriv (e v) t) ≤ ∑ v ∈ 𝒲 l, ∫ x, q v x ∂μ := Finset.sum_le_sum hqd
    _ = ∫ x, ∑ v ∈ 𝒲 l, q v x ∂μ := (integral_finsetSum _ fun v hv ↦
      integrable_of_continuous_outerTransverse (hqc v hv)).symm
    _ ≤ ∫ x, (outgoingPrefixRate l C * (∑ v ∈ 𝒲 l, ∑ i, U v x i ^ 2) +
        outgoingPrefixRate l C * ρ ^ 2) ∂μ :=
      integral_mono (integrable_of_continuous_outerTransverse (continuous_finsetSum _ hqc))
        (((integrable_finsetSum _ fun v _ ↦ hi v).const_mul _).add (integrable_const _)) hpoint
    _ = _ := by
      rw [integral_add ((integrable_finsetSum _ fun v _ ↦ hi v).const_mul _) (integrable_const _),
        integral_const_mul, integral_finsetSum _ fun v _ ↦ hi v, integral_const]
      unfold weightedWordSquare
      simp_rw [norm_sq_shiftedAcousticArrayToL2]
      simp only [smul_eq_mul, outerTransverseVolume, U]
      ring

end Evolution

end NLW
