module

public import NLW.Acoustic.OuterExactReference
public import NLW.Acoustic.OuterExactWeight
public import NLW.Acoustic.BaseFamilyOuterPrefixGrowth
import all NLW.Acoustic.BaseFamilyOuterPrefixGrowth
import all NLW.Acoustic.BaseFamilyOuterPrefixReference
import all NLW.Acoustic.BaseFamilyOuterPrefixEmbedding
import all NLW.Acoustic.BaseFamilyOuterPrefixEnergy
import all NLW.Acoustic.BaseFamilyOuterPrefixBulk
import all NLW.Acoustic.FinitePhysicalMixedTame
import all NLW.Acoustic.FinitePhysicalDiskEnergy

/-! # Growth of the localized energies

Section 6.2, Proposition 6.3, for the energies localized at an arbitrary center of the sphere of
radius `J`. As long as the short words are below a power of `ε`, the energy at each center satisfies
`E' ≤ (K / m₀(s)) E + K ε⁻² ρ²`. The constant `K` depends only on the order and on the constant of
the comparison coefficients. It does not depend on the radius `J`: only the integral of the
localizing weight enters.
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
local notation "𝒲" => graphWordsThrough MixedLetter

local instance instCompactSpaceUnitSphereOuterExactGrowth : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

/-- Section 6.2: the energy localized at `p`, summed over all weighted mixed words through order
`l`, in the actual time matrix. -/
noncomputable def outerExactEnergy (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ J θ lam tau a b : ℝ) (l : ℕ) (B : ℝ → C(X, FiniteAcousticBackground))
    (G : List L → ℝ → C(X, Vec)) (p : UnitSphere) (s : ℝ) : ℝ :=
  ∑ v ∈ 𝒲 l, ∫ x, outerExactWeight ε J p x * finiteAcousticDiskDensity
    ((finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ
      ((B s).prodMk (G [] s))).1 x) (weightedMixedWord θ lam tau a b G v s x) ∂μ

/-- The localized square integral of all weighted mixed words through order
`l`. -/
noncomputable def outerExactSquare (ε J θ lam tau a b : ℝ) (l : ℕ)
    (G : List L → ℝ → C(X, Vec)) (p : UnitSphere) (s : ℝ) : ℝ :=
  ∑ v ∈ 𝒲 l, ∫ x, outerExactWeight ε J p x *
    ∑ i, weightedMixedWord θ lam tau a b G v s x i ^ 2 ∂μ

theorem outerExactSquare_nonneg (ε J θ lam tau a b : ℝ) (l : ℕ)
    (G : List L → ℝ → C(X, Vec)) (p : UnitSphere) (s : ℝ) :
    0 ≤ outerExactSquare ε J θ lam tau a b l G p s :=
  Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun x ↦
    mul_nonneg (outerExactWeight_nonneg ε J p x) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The constant in the differential inequality for the localized energies.
The second term comes from the slope of the localizing weight. -/
noncomputable def outerExactRate (l : ℕ) (C : ℝ) : ℝ := outgoingPrefixRate l C + 432 * C

theorem outerExactRate_nonneg (l : ℕ) {C : ℝ} (hC : 0 ≤ C) : 0 ≤ outerExactRate l C := by
  have := six_le_outgoingPrefixRate l hC
  unfold outerExactRate
  linarith only [this, hC]

/-- Section 6.2: the slope of the localizing weight times the fluxes. The factor `ε` of the slope
pays for the coefficient of the rotations. -/
private theorem slope_flux_le {ε J C E : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hJ : 0 < J)
    (hE : E ≤ C) (p : UnitSphere) (x : X) {S S₀ : L → Mat}
    (hS₀ : ∀ j : Fin 3, ε * ‖S₀ (.inr j)‖ ≤ C) (hS : ∀ j, ‖S j - S₀ j‖ ≤ E) (z : Vec) :
    (∑ j, outerExactSlope ε J p j x * finiteAcousticDiskDensity (S j) z) ≤
      432 * C * ∑ i, z i ^ 2 := by
  have hz : 0 ≤ ∑ i, z i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hE₀ : 0 ≤ E := (norm_nonneg _).trans (hS (.inl 0))
  have hd (M : Mat) : |finiteAcousticDiskDensity M z| ≤ 36 * ‖M‖ * ∑ i, z i ^ 2 := by
    refine abs_le.mpr ⟨?_, disk_density_le_norm M z⟩
    have h := disk_density_le_norm (-M) z
    have hn : finiteAcousticDiskDensity (-M) z = -finiteAcousticDiskDensity M z := by
      unfold finiteAcousticDiskDensity
      rw [show Matrix.of (-M) = -Matrix.of M from rfl, Matrix.neg_mulVec, dotProduct_neg]
    rw [hn, norm_neg] at h
    linarith only [h]
  have hj (j : Fin 3) : outerExactSlope ε J p (.inr j) x *
      finiteAcousticDiskDensity (S (.inr j)) z ≤ 144 * C * ∑ i, z i ^ 2 := by
    have h₁ : ‖S (.inr j)‖ ≤ ‖S₀ (.inr j)‖ + E :=
      (norm_le_norm_add_norm_sub' _ _).trans (add_le_add le_rfl (hS _))
    have h₂ : ε * ‖S (.inr j)‖ ≤ 2 * C := by
      calc
        _ ≤ ε * (‖S₀ (.inr j)‖ + E) := mul_le_mul_of_nonneg_left h₁ hε
        _ = ε * ‖S₀ (.inr j)‖ + ε * E := mul_add _ _ _
        _ ≤ C + 1 * C := add_le_add (hS₀ j)
          (mul_le_mul hε₁ hE hE₀ zero_le_one)
        _ = _ := by ring
    calc
      _ ≤ |outerExactSlope ε J p (.inr j) x| * |finiteAcousticDiskDensity (S (.inr j)) z| := by
        rw [← abs_mul]
        exact le_abs_self _
      _ ≤ (2 * ε) * (36 * ‖S (.inr j)‖ * ∑ i, z i ^ 2) :=
        mul_le_mul (abs_outerExactSlope_le hε hJ p _ x) (hd _) (abs_nonneg _) (by positivity)
      _ = 72 * (ε * ‖S (.inr j)‖) * ∑ i, z i ^ 2 := by ring
      _ ≤ 72 * (2 * C) * ∑ i, z i ^ 2 := by gcongr
      _ = _ := by ring
  rw [Fintype.sum_sum_type]
  simp only [outerExactSlope_inl, zero_mul, Finset.sum_const_zero, zero_add]
  refine (Finset.sum_le_sum fun j _ ↦ hj j).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

section Evolution

variable {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0} {α ℓ δ γ J : ℝ} {Ω : ℝ × ℝ}
  {B : ℝ → C(X, FiniteAcousticBackground)} {a b c D : ℝ} {k M : ℕ} {g : C(X, Vec)}
  {G : List L → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
  {C Λ lam tau θ r ρ : ℝ} {m₀ : ℝ → ℝ} {bg : Jet FiniteAcousticBackground} {A₀ R₀ : Jet Mat}
  {S₀ : L → Jet Mat} {f₀ : Jet Vec}

/-- The localized square integrals are controlled by the localized energy
wherever the time matrix has a lower bound. -/
private theorem mul_outerExactSquare_le
    (hL : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V)
    {l : ℕ} {t m : ℝ} (ht : t ∈ Icc a b)
    (hm : ∀ x (z : Vec), m * (∑ i, z i ^ 2) ≤ z ⬝ᵥ
      (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ (B t x, G [] t x)).1 *ᵥ z))
    (p : UnitSphere) :
    m * outerExactSquare ε J θ lam tau a b l G p t ≤
      outerExactEnergy mode hε α ℓ δ γ J θ lam tau a b l B G p t := by
  unfold outerExactSquare outerExactEnergy
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  rw [← integral_const_mul]
  refine integral_mono (integrable_of_continuous_outerTransverse (by fun_prop))
    (integrable_of_continuous_outerTransverse
      ((outerExactWeight ε J p).continuous.mul (continuous_growthDensity _ _))) fun x ↦ ?_
  have eq := finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ
    ((B t).prodMk (G [] t)) (fun y ↦ ((hL.2.2.2.2 t ht).2 y).1) x
  have h := hm x (weightedMixedWord θ lam tau a b G v t x)
  have e₁ := congrArg Prod.fst eq
  dsimp only at e₁
  have h' := mul_le_mul_of_nonneg_left h (outerExactWeight_nonneg ε J p x)
  change m * (_ * _) ≤ _ * finiteAcousticDiskDensity _ _
  rw [e₁]
  exact (by ring : _ = _).trans_le h'

/-- Section 6.2: the localized square integrals are controlled by the energy, with the inverse of
the lower bound for the time matrix of the comparison. -/
theorem OuterExactReference.mul_square_le
    (hE : OuterExactReference mode M C m₀ Λ lam tau θ r ρ ε α ℓ δ γ J Ω B a D
      bg A₀ R₀ S₀ f₀)
    (hL : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V)
    {l : ℕ} {t : ℝ} (ht : t ∈ Icc a b) (htD : t ∈ Ioo a D) (hu : ∀ x, ‖G [] t x‖ ≤ r)
    (p : UnitSphere) :
    m₀ t * outerExactSquare ε J θ lam tau a b l G p t ≤
      outerExactEnergy mode hε α ℓ δ γ J θ lam tau a b l B G p t :=
  mul_outerExactSquare_le hL ht (fun x z ↦ hE.mass_lower t htD x _ (hu x) z) p

/-- The margin of an evolution controls the localized square integrals. -/
theorem FiniteAcousticLocalEvolution.margin_mul_outerExactSquare_le
    (hL : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V)
    {l : ℕ} {t : ℝ} (ht : t ∈ Icc a b) (p : UnitSphere) :
    c * outerExactSquare ε J θ lam tau a b l G p t ≤
      outerExactEnergy mode hε α ℓ δ γ J θ lam tau a b l B G p t := by
  refine mul_outerExactSquare_le hL ht (fun x z ↦ ?_) p
  have eq := finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ
    ((B t).prodMk (G [] t)) (fun y ↦ ((hL.2.2.2.2 t ht).2 y).1) x
  have e₁ := congrArg Prod.fst eq
  dsimp only at e₁
  have h := ((hL.2.2.2.2 t ht).2 x).2.1 z
  rwa [e₁] at h

/-- Section 6.2: along a solution whose short words are at most `κ`, the coefficient words differ
from those of the comparison by one factor `κ` at low orders and are linear in the words at high
orders. -/
theorem OuterExactReference.coefficient_difference
    (hE : OuterExactReference mode M C m₀ Λ lam tau θ r ρ ε α ℓ δ γ J Ω B a D
      bg A₀ R₀ S₀ f₀)
    (hL : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V)
    (hc : 0 < c) (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (x : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), x) = F (t, (θ, x)))
    {A R : Jet Mat} {T : L → Jet Mat} {f : Jet Vec}
    (hjets : EvolutionCoefficientJets mode hε α ℓ δ γ J Ω B a b k G A R T f)
    (hbD : b ≤ D) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hΛ : 1 ≤ Λ) (hr : 0 ≤ r)
    {l low : ℕ} (hlowl : low ≤ l) (hcount : l + 1 < 2 * (low + 1))
    (hlM : l ≤ M) (hlk : l + 1 ≤ k) {t : ℝ} (ht : t ∈ Ioo a b)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (hκr : κ ≤ r) (x : X)
    (hlo : ∀ p, p.length ≤ low → ‖mixedJet 1 G p t x‖ ≤ κ) {N : ℝ} (hN : 0 ≤ N)
    (hhi : ∀ p, p.length ≤ l → ‖outgoingScaleVec θ (mixedJet 1 G p t x)‖ ≤ N) :
    let E := θ⁻¹ ^ 2 * (outgoingDifferenceConstant Λ l + outgoingDifferenceConstant Λ low)
    OutgoingCoefficientWordDifference E κ N low l A A₀ t x ∧
      OutgoingCoefficientWordDifference E κ N low l (fun p s y ↦ outgoingScaleMat θ (R p s y))
        (fun p s y ↦ outgoingScaleMat θ (R₀ p s y)) t x ∧
      ∀ j, OutgoingCoefficientWordDifference E κ N low l (T j) (S₀ j) t x := by
  intro E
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
  have hlo₁ (p : List MixedLetter) (hp : p.length ≤ low) : ‖mixedJet 1 G p t x‖ ≤ 1 :=
    (hlo p hp).trans hκ₁
  have hr' : ‖mixedJet 1 G [] t x‖ ≤ r := (hlo [] (Nat.zero_le _)).trans hκr
  have hhi' (p : List MixedLetter) (hp : p.length ≤ l) :
      ‖mixedJet 1 G p t x‖ ≤ θ⁻¹ * N := by
    rw [inv_mul_eq_div, le_div_iff₀ hθ, mul_comm]
    exact (mul_norm_le_norm_outgoingScaleVec hθ hθ₁ _).trans (hhi p hp)
  have hhigh := fun (p : List MixedLetter) (hp : p.length ≤ l) ↦
    hE.coefficient_sub_le_of_order hL hc F hF hB hjets hΛ hr hbD hlM (by omega) (low := low)
      (by omega) ht x hr' p hp (fun q hq _ ↦ hlo₁ q hq) (mul_nonneg hθi₀ hN)
      (fun q hq _ ↦ hhi' q hq)
  have hlows := fun (p : List MixedLetter) (hp : p.length ≤ low) ↦
    hE.coefficient_sub_le_of_order hL hc F hF hB hjets hΛ hr hbD (hlowl.trans hlM) (by omega)
      (low := low) (by omega) ht x hr' p hp (fun q hq _ ↦ hlo₁ q hq) hκ (fun q hq _ ↦ hlo q hq)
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
      fun p hp ↦ ((hhigh p hp).2.2 j).trans h₁'⟩⟩

/-- Section 6.2: the pointwise bulk bound behind the differential inequality, summed over all
weighted words, with the slope of the localizing weight. -/
theorem OuterExactReference.bulk_le
    (hE : OuterExactReference mode M C m₀ Λ lam tau θ r ρ ε α ℓ δ γ J Ω B a D
      bg A₀ R₀ S₀ f₀)
    (hL : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V)
    (hc : 0 < c) (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (x : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), x) = F (t, (θ, x)))
    {A R : Jet Mat} {T : L → Jet Mat} {f : Jet Vec}
    (hjets : EvolutionCoefficientJets mode hε α ℓ δ γ J Ω B a b k G A R T f)
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hbD : b ≤ D) (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hl : 0 < lam) (hτ : 0 < tau) (hl₁ : lam ≤ 1) (hτ₁ : tau ≤ 1)
    (hJ : 1 ≤ J) (hC : 0 ≤ C) (hΛ : 1 ≤ Λ) (hr : 0 ≤ r) {w₀ : ℝ} (hw₀ : 0 < w₀) (hw₁ : w₀ ≤ 1)
    {l low : ℕ} (hω : ∀ p : List MixedLetter, p.length ≤ l → w₀ ≤ ω lam tau p)
    (hl₂ : 1 ≤ l) (hlow : 1 ≤ low) (hlowl : low ≤ l) (hcount : l + 1 < 2 * (low + 1))
    (hlM : l ≤ M) (hlk : l + 1 ≤ k) (c₀ : UnitSphere) {t : ℝ} (ht : t ∈ Ioo a b)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (hκr : κ ≤ r)
    (hsmall : θ⁻¹ ^ 2 * (outgoingDifferenceConstant Λ l + outgoingDifferenceConstant Λ low) * κ ≤
      C * w₀) (x : X)
    (hlo : ∀ p, p.length ≤ low → ‖mixedJet 1 G p t x‖ ≤ κ) :
    let Rs : Jet Mat := fun p s y ↦ outgoingScaleMat θ (R p s y)
    let fs : Jet Vec := fun p s y ↦ outgoingScaleVec θ (f p s y)
    let us : Jet Vec := fun p s y ↦ outgoingScaleVec θ (mixedJet 1 G p s y)
    let U (v : List MixedLetter) : Vec := ω lam tau v • us v t x
    (∑ v ∈ 𝒲 l, (finiteAcousticDiskDensity (A [none] t x) (U v) +
      (∑ j, finiteAcousticDiskDensity (T j [some j] t x) (U v)) +
      2 * finiteAcousticDiskDensity (Rs [] t x) (U v) +
      2 * (U v ⬝ᵥ (ω lam tau v • mixedSource A Rs T fs us v t x)) +
      ∑ j, outerExactSlope ε J c₀ j x * finiteAcousticDiskDensity (T j [] t x) (U v))) ≤
      outerExactRate l C * (∑ v ∈ 𝒲 l, ∑ i, U v i ^ 2) + outerExactRate l C * ρ ^ 2 := by
  intro Rs fs us U
  have htD : t ∈ Ioo a D := ⟨ht.1, ht.2.trans_le hbD⟩
  have hΛ₀ : 0 ≤ Λ := zero_le_one.trans hΛ
  have hDs₀ : 0 ≤ outgoingDifferenceConstant Λ l + outgoingDifferenceConstant Λ low :=
    add_nonneg (outgoingDifferenceConstant_nonneg hΛ₀ l) (outgoingDifferenceConstant_nonneg hΛ₀ low)
  have hdiff := fun (N : ℝ) (hN : 0 ≤ N) hhi ↦ hE.coefficient_difference hL hc F hF hB hjets hbD
    hθ hθ₁ hΛ hr hlowl hcount hlM hlk ht hκ hκ₁ hκr x hlo hN hhi
  have hw := hE.words t htD x
  have hw' : OutgoingReferenceWordBounds lam tau C J l A₀
      (fun p s y ↦ outgoingScaleMat θ (R₀ p s y)) S₀ t x :=
    ⟨fun p h h' ↦ hw.mass p h (h'.trans hlM), fun j p h h' ↦ hw.flux j p h (h'.trans hlM),
      fun p h ↦ hw.reaction p (h.trans hlM), hw.rotation⟩
  have h := sum_weighted_bulk_le (f := fs) (u := us) (ρ := ρ) hl hτ hl₁ hτ₁ hJ hC
    (by positivity) hκ hw₀ hw₁ hω hl₂ hlow hcount hsmall hw' hdiff
    (fun p hp ↦ (norm_outgoingScaleVec_le hθ hθ₁ _).trans (hlo p hp))
    (fun p hp ↦ by
      refine (norm_outgoingScaleVec_le hθ hθ₁ _).trans ?_
      rw [hE.forcing_eq hL hjets hbD hlM (by omega) p hp ht x]
      exact hE.residual t htD x p (hp.trans hlM))
    (fun w hw N hN hz j ↦ hL.outerExact_reorder_le hc F hF hB
      (zero_lt_one.trans_le hJ) (outgoingScaleVec θ) w (by omega) ht x hN hz j)
  have hslope (v : List MixedLetter) : (∑ j, outerExactSlope ε J c₀ j x *
      finiteAcousticDiskDensity (T j [] t x) (U v)) ≤ 432 * C * ∑ i, U v i ^ 2 :=
    slope_flux_le hε₀.le hε₁ (zero_lt_one.trans_le hJ)
      (hsmall.trans (mul_le_of_le_one_right hC hw₁)) c₀ x
      (S₀ := fun j ↦ S₀ j [] t x) (fun j ↦ hE.angular t htD x j)
      (fun j ↦ ((hdiff _ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun p hp ↦
        Finset.single_le_sum (f := fun p ↦ ‖us p t x‖) (fun _ _ ↦ norm_nonneg _)
          (mem_graphWordsThrough.mpr hp)).2.2 j).low_le [] (Nat.zero_le _)) _
  have hsl := Finset.sum_le_sum fun v (_ : v ∈ 𝒲 l) ↦ hslope v
  rw [← Finset.mul_sum] at hsl
  have hρ₀ : 0 ≤ 432 * C * ρ ^ 2 := by positivity
  rw [Finset.sum_add_distrib, outerExactRate]
  linarith only [h, hsl, hρ₀]

/-- Section 6.2, Proposition 6.3: the differential inequality for the energy localized at any center
`p`, at a time where the short words are at most `κ` everywhere. The residual enters with the
integral of the localizing weight. -/
theorem OuterExactReference.energy_deriv_le
    (hE : OuterExactReference mode M C m₀ Λ lam tau θ r ρ ε α ℓ δ γ J Ω B a D
      bg A₀ R₀ S₀ f₀)
    (hL : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V)
    (hc : 0 < c) (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (x : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), x) = F (t, (θ, x)))
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hab : a < b) (hbD : b ≤ D) (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hl : 0 < lam) (hτ : 0 < tau) (hl₁ : lam ≤ 1) (hτ₁ : tau ≤ 1)
    (hJ : 1 ≤ J) (hC : 0 ≤ C) (hΛ : 1 ≤ Λ) (hr : 0 ≤ r) {w₀ : ℝ} (hw₀ : 0 < w₀) (hw₁ : w₀ ≤ 1)
    {l low : ℕ} (hω : ∀ p : List MixedLetter, p.length ≤ l → w₀ ≤ ω lam tau p)
    (hl₂ : 1 ≤ l) (hlow : 1 ≤ low) (hlowl : low ≤ l) (hcount : l + 1 < 2 * (low + 1))
    (hlM : l ≤ M) (hlk : l + 1 ≤ k) (c₀ : UnitSphere) :
    ContinuousOn (outerExactEnergy mode hε α ℓ δ γ J θ lam tau a b l B G c₀) (Icc a b) ∧
    ∃ E' : ℝ → ℝ, ∀ t ∈ Ioo a b,
      HasDerivAt (outerExactEnergy mode hε α ℓ δ γ J θ lam tau a b l B G c₀) (E' t) t ∧
      ∀ κ : ℝ, 0 ≤ κ → κ ≤ 1 → κ ≤ r →
        θ⁻¹ ^ 2 * (outgoingDifferenceConstant Λ l + outgoingDifferenceConstant Λ low) * κ ≤
          C * w₀ →
        (∀ p, p.length ≤ low → ∀ x, ‖mixedJet 1 G p t x‖ ≤ κ) →
        E' t ≤ outerExactRate l C * outerExactSquare ε J θ lam tau a b l G c₀ t +
          outerExactRate l C * ρ ^ 2 * ((ε ^ 2)⁻¹ / 2) := by
  obtain ⟨A, R, T, f, hjets⟩ := hL.exists_coefficientJets hc F hF hB
  have hword (v : List MixedLetter) (hv : v ∈ 𝒲 l) :=
    hL.outerExact_word_energy hc F hF hB hab (ϱ := outerExactWeight ε J c₀)
      (β := outerExactSlope ε J c₀) (outerExactWeight_nonneg ε J c₀)
      (hasDerivAt_outerExactWeight ε J c₀) hjets hθ lam tau v
      (by have := mem_graphWordsThrough.mp hv; omega)
  let e (v : List MixedLetter) (s : ℝ) := ∫ x, outerExactWeight ε J c₀ x * finiteAcousticDiskDensity
    ((finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ
      ((B s).prodMk (G [] s))).1 x) (weightedMixedWord θ lam tau a b G v s x) ∂μ
  have hsumfun : outerExactEnergy mode hε α ℓ δ γ J θ lam tau a b l B G c₀ =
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
    2 * (U v x ⬝ᵥ (ω lam tau v • mixedSource A Rs T fs us v t x)) +
    ∑ j, outerExactSlope ε J c₀ j x * finiteAcousticDiskDensity (T j [] t x) (U v x)
  have hqc (v : List MixedLetter) (hv : v ∈ 𝒲 l) : Continuous (q v) := ((hword v hv).2.2 t ht).1
  have hqd (v : List MixedLetter) (hv : v ∈ 𝒲 l) : deriv (e v) t ≤ ∫ x, outerExactWeight ε J c₀ x * q v x ∂μ :=
    ((hword v hv).2.2 t ht).2.2
  have hUx (v : List MixedLetter) (x : X) : U v x = ω lam tau v • us v t x :=
    weightedMixedWord_apply θ lam tau G v ht x
  have hpoint (x : X) : (∑ v ∈ 𝒲 l, q v x) ≤
      outerExactRate l C * (∑ v ∈ 𝒲 l, ∑ i, U v x i ^ 2) +
        outerExactRate l C * ρ ^ 2 := by
    have h := hE.bulk_le hL hc F hF hB hjets hε₀ hε₁ hbD hθ hθ₁ hl hτ hl₁ hτ₁ hJ hC hΛ hr hw₀ hw₁
      hω hl₂ hlow hlowl hcount hlM hlk c₀ ht hκ hκ₁ hκr hsmall x fun p hp ↦ hlo p hp x
    simpa only [q, hUx] using h
  have hϱ (x : X) : 0 ≤ outerExactWeight ε J c₀ x := outerExactWeight_nonneg ε J c₀ x
  have hi (v : List MixedLetter) :
      Integrable (fun x ↦ outerExactWeight ε J c₀ x * ∑ i, U v x i ^ 2) μ :=
    integrable_of_continuous_outerTransverse (by fun_prop)
  have hK := outerExactRate_nonneg l hC
  calc
    (∑ v ∈ 𝒲 l, deriv (e v) t) ≤ ∑ v ∈ 𝒲 l, ∫ x, outerExactWeight ε J c₀ x * q v x ∂μ :=
      Finset.sum_le_sum hqd
    _ = ∫ x, ∑ v ∈ 𝒲 l, outerExactWeight ε J c₀ x * q v x ∂μ :=
      (integral_finsetSum _ fun v hv ↦ integrable_of_continuous_outerTransverse
        ((outerExactWeight ε J c₀).continuous.mul (hqc v hv))).symm
    _ ≤ ∫ x, (outerExactRate l C * (∑ v ∈ 𝒲 l, outerExactWeight ε J c₀ x * ∑ i, U v x i ^ 2) +
        outerExactRate l C * ρ ^ 2 * outerExactWeight ε J c₀ x) ∂μ := by
      refine integral_mono (integrable_of_continuous_outerTransverse
        (continuous_finsetSum _ fun v hv ↦ (outerExactWeight ε J c₀).continuous.mul (hqc v hv)))
        (((integrable_finsetSum _ fun v _ ↦ hi v).const_mul _).add
          (integrable_of_continuous_outerTransverse (by fun_prop))) fun x ↦ ?_
      have h := mul_le_mul_of_nonneg_left (hpoint x) (hϱ x)
      dsimp only
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      exact h.trans_eq (by ring)
    _ = outerExactRate l C * outerExactSquare ε J θ lam tau a b l G c₀ t +
        outerExactRate l C * ρ ^ 2 * ∫ x, outerExactWeight ε J c₀ x ∂μ := by
      rw [integral_add ((integrable_finsetSum _ fun v _ ↦ hi v).const_mul _)
        (integrable_of_continuous_outerTransverse (by fun_prop)),
        integral_const_mul, integral_finsetSum _ fun v _ ↦ hi v, integral_const_mul]
      rfl
    _ ≤ _ := by
      gcongr
      exact integral_outerExactWeight_le hε₀ J c₀

end Evolution

end NLW
