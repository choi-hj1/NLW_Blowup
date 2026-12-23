module

public import NLW.Acoustic.OuterExactExistence
import NLW.Acoustic.OuterExactBudget
import all NLW.Acoustic.OuterExactBudget
import all NLW.Acoustic.BaseFamilyOuterPrefixSource
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The exact comparison for all small `ε`

Section 6.3, the layer and the region beyond `s₀`. A comparison with polynomial bounds, whose
residual is a sufficiently high power of `ε`, and initial data which differ from it by such a power,
give the exact solution on the whole interval, within a prescribed power of `ε` of the comparison.
The required power depends on the orders and on the fixed constants. It does not depend on the
radius `J` of the sphere, on which nothing is assumed except `J ≥ 4`.

For the transition the evolution parameter is `r = s / ε²` on the tilted graphs
`κ = B(ε² r)`, from a graph inside the region of exactness of the interior
solution to `R₀`. The time matrix is bounded below by a constant there. The
interval has length of order `log (1 / ε)`, so the growth is a fixed power of
`ε⁻¹`. For the outgoing interval the lower bound is a multiple of `s`.
-/

public section

namespace NLW

open Filter Function MeasureTheory Set
open scoped ContDiff Matrix Topology

local notation "X" => OuterTorus × UnitSphere
local notation "L" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ
local notation "MixedLetter" => AcousticMixedLetter
local notation "Jet" => AcousticJet
local notation "mixedJet" => finiteAcousticMixedJet
local notation "ω" => mixedWordWeight
local notation "𝒲" => graphWordsThrough MixedLetter

local instance instCompactSpaceUnitSphereOuterExactSmall : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

/-- The initial data of the exact evolution: a section with continuous
tangential words through the finite order `n`, all at most `σ`. -/
structure OuterExactData (J σ : ℝ) (n : ℕ) (g : C(X, Vec)) (g₀ : List L → C(X, Vec)) : Prop where
  nil : g₀ [] = g
  words : ∀ q : List L, q.length < n → ∀ (j : L) (s : ℝ),
    HasDerivAt (fun r ↦ (g₀ q).comp (finiteAcousticTangentialFlow J j r))
      ((g₀ (j :: q)).comp (finiteAcousticTangentialFlow J j s)) s
  small : ∀ q : List L, q.length ≤ n → ‖g₀ q‖ ≤ σ

/-- Section 6.3: the tube of radius `r` about the background `B` on the closed interval `[a, D]`, in
which the actual equation is nondegenerate and its time matrix is at least `c`. -/
def OuterExactTube (mode : FiniteGraphNormalization) (ε α ℓ δ γ : ℝ)
    (B : ℝ → C(X, FiniteAcousticBackground)) (a D c r : ℝ) : Prop :=
  ∀ t ∈ Icc a D, ∀ x (u : Vec), ‖u‖ ≤ r → (B t x, u) ∈ finiteAcousticPointDomain mode ε α ℓ γ ∧
    ∀ z : Vec, c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ
      (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ (B t x, u)).1 *ᵥ z)

private theorem eventually_le_inv_pow {P : ℕ} (hP : 1 ≤ P) (y : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), y ≤ (ε ^ P)⁻¹ := by
  have h : Tendsto (fun ε : ℝ ↦ ε ^ P) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h := ((continuous_pow P).tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [zero_pow (by omega)] at h
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact pow_pos hε P
  exact (tendsto_inv_nhdsGT_zero.comp h).eventually_ge_atTop y

/-- Section 6.3, the exact solution for all small `ε`, in either normalization. The constant `C` of
the comparison coefficients is fixed. The remaining quantities have polynomial bounds with exponent
`p`, and the growth factor of the energies is at most `(ε ^ p₁)⁻¹`. The exponent `N` for the
residual and for the data depends only on the orders, on `p`, `p₁` and on the prescribed accuracy
`B₀`. Nothing is assumed on the radius `J` except `4 ≤ J`. -/
theorem eventually_outerExact_evolution {m : ℕ} (hm : 12 ≤ m) {C : ℝ} (hC : 0 < C) {p : ℕ}
    (hp : 1 ≤ p) (p₁ B₀ : ℕ) :
    ∃ N : ℕ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (hε : 0 < ε) {mode : FiniteGraphNormalization}
      {α ℓ δ γ J : ℝ} {Ω : ℝ × ℝ} {B : ℝ → C(X, FiniteAcousticBackground)} {a c D : ℝ}
      {g : C(X, Vec)} {g₀ : List L → C(X, Vec)} {lam tau θ : ℝ} {m₀ Ψ : ℝ → ℝ}
      {bg : Jet FiniteAcousticBackground} {A₀ R₀ : Jet Mat} {S₀ : L → Jet Mat} {f₀ : Jet Vec},
    4 ≤ J → a < D → D - a ≤ (ε ^ p)⁻¹ →
    ε ^ p ≤ c → ε ^ p ≤ lam → lam ≤ 1 → ε ^ p ≤ tau → tau ≤ 1 → ε ^ p ≤ θ → θ ≤ 1 →
    OuterExactReference mode (2 * (m - 1)) C m₀ (ε ^ p)⁻¹ lam tau θ (ε ^ p) (ε ^ N)
      ε α ℓ δ γ J Ω B a D bg A₀ R₀ S₀ f₀ →
    ∀ (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground), ContDiff ℝ ∞ F →
    (∀ (t : ℝ) (θ : ℝ × ℝ) (x : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), x) = F (t, (θ, x))) →
    OuterExactTube mode ε α ℓ δ γ B a D c (ε ^ p) →
    (∀ t ∈ Ioo a D, 0 < m₀ t) → ContinuousOn Ψ (Icc a D) →
    (∀ t ∈ Ioo a D, HasDerivAt Ψ (m₀ t)⁻¹ t) →
    (∀ t ∈ Icc a D, Real.exp (outerExactRate (m - 1) C * (Ψ t - Ψ a)) ≤ (ε ^ p₁)⁻¹) →
    OuterExactData J (ε ^ N) (2 * m + 3) g g₀ →
    ∃ (G : List L → ℝ → C(X, Vec)) (V : ℝ → C(X, Vec)),
      FiniteAcousticLocalEvolution mode hε.ne' α ℓ δ γ J Ω B a D c (2 * (m - 1)) g G V ∧
      (∀ t ∈ Icc a D, ∀ w : List L, w.length ≤ m - 5 → ‖G w t‖ ≤ ε ^ B₀) ∧
      ∀ t ∈ Ioo a D, ∀ v : List MixedLetter, v.length ≤ m - 5 → ∀ x,
        ‖mixedJet 1 G v t x‖ ≤ ε ^ B₀ := by
  obtain ⟨K, hK, hex⟩ := exists_outerExact_evolution
  set M := 2 * (m - 1) with hM
  let P := (p + p₁) * (M + 1)
  let N := P * outerExactLoss M B₀
  have hP : 1 ≤ P := Nat.mul_pos (by omega) (Nat.succ_pos M)
  have hlarge := eventually_le_inv_pow hP
  refine ⟨N, ?_⟩
  filter_upwards [hlarge 24, hlarge C, hlarge C⁻¹, hlarge K,
    hlarge (mixedCompositionCount M), hlarge (mixedCompositionCount (m - 1)),
    hlarge (mixedCompositionCount (m - 5)), hlarge ((M : ℝ) + 1),
    hlarge (mixedCommutatorConstant M + 6 + 18 * (Fintype.card L : ℝ)),
    hlarge ((𝒲 (m - 1)).card : ℝ), hlarge ((𝒲 (m - 5)).card : ℝ),
    hlarge (outerExactRate (m - 1) C),
    nhdsWithin_le_nhds (eventually_lt_nhds (zero_lt_one' ℝ))]
    with ε hZ hCZ hCi hKZ hcM hcl hclow hMZ hcomm hcard hcard' hrate hε₁
  intro hε mode α ℓ δ γ J Ω B a c D g g₀ lam tau θ m₀ Ψ bg A₀ R₀ S₀ f₀ hJ haD hT hcε hlε hl₁ hτε
    hτ₁ hθε hθ₁ hE F hF hB hTube hm₀ hΨ hΨd hGr hg
  set Z := (ε ^ P)⁻¹ with hZ_def
  have hs : 0 < ε ^ p := pow_pos hε p
  have hs₁ : ε ^ p ≤ 1 := pow_le_one₀ hε.le hε₁.le
  have hεZ {i : ℕ} (hi : i ≤ P) : (ε ^ i)⁻¹ ≤ Z :=
    inv_anti₀ (pow_pos hε P) (pow_le_pow_of_le_one hε.le hε₁.le hi)
  have hpP : p ≤ P := (Nat.le_add_right p p₁).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos M))
  have hp₁P : p₁ ≤ P := (Nat.le_add_left p₁ p).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos M))
  have hc : 0 < c := hs.trans_le hcε
  have hθ : 0 < θ := hs.trans_le hθε
  have hw₀ : 0 < (ε ^ p) ^ (M + 1) := pow_pos hs _
  have hwZ : ((ε ^ p) ^ (M + 1))⁻¹ ≤ Z := by
    rw [← pow_mul]
    exact hεZ (Nat.mul_le_mul_right _ (Nat.le_add_right p p₁))
  have hω (q : List MixedLetter) (hq : q.length ≤ M) :
      (ε ^ p) ^ (M + 1) ≤ θ * ω lam tau q := by
    rw [pow_succ']
    exact mul_le_mul hθε (pow_le_mixedWordWeight hs hs₁ hlε hτε q hq) (pow_nonneg hs.le M) hθ.le
  have hZi (i : ℕ) : (Z ^ i)⁻¹ = ε ^ (P * i) := by
    rw [hZ_def, inv_pow, inv_inv, ← pow_mul]
  have hζ₀ : 0 < ε ^ N := pow_pos hε N
  have hζ : ε ^ N ≤ (Z ^ outerExactLoss M B₀)⁻¹ := (hZi _).ge
  obtain ⟨hκ, hκ₁, hκr, hκB, b₁, b₂, b₃, b₄, b₅⟩ := outerExact_budget (Λ := (ε ^ p)⁻¹) (C := C)
    (w₀ := (ε ^ p) ^ (M + 1)) (c := c) (r := ε ^ p) (θ := θ) (Gr := (ε ^ p₁)⁻¹) (T := D - a)
    (K := K) (M := M) (l := m - 1) (low := m - 5) (B₀ := B₀) hZ hε
    (by simpa only [pow_one] using hεZ hP) (inv_nonneg.mpr hs.le) (hεZ hpP) hC hCZ hCi hw₀ hwZ hc
    ((inv_anti₀ hs hcε).trans (hεZ hpP)) hs (hεZ hpP) hθ ((inv_anti₀ hs hθε).trans (hεZ hpP))
    (sub_nonneg.mpr haD.le) (hT.trans (hεZ hpP)) (hεZ hp₁P) hK hKZ (by omega) (by omega) hcM hcl
    hclow hMZ hcomm hcard hcard' hrate hζ₀.le hζ
  obtain ⟨G, V, hG, h₁, h₂⟩ := hex hε.ne' hm hE hc F hF hB hTube hε hε₁.le haD hJ hC.le
    ((one_le_inv₀ hs).mpr hs₁) hs.le hζ₀.le hθ hθ₁ (hs.trans_le hlε) hl₁ (hs.trans_le hτε) hτ₁ hw₀
    (pow_le_one₀ hs.le hs₁) hω hm₀ hΨ hΨd hGr hζ₀ hg.nil hg.words hg.small hκ hκ₁ hκr b₁ b₂ b₃ b₄ b₅
  have hκε : (Z ^ outerExactShortExponent M B₀)⁻¹ ≤ ε ^ B₀ := by
    refine hκB.trans ?_
    rw [hZi]
    exact pow_le_pow_of_le_one hε.le hε₁.le (Nat.le_mul_of_pos_left B₀ hP)
  exact ⟨G, V, hG, fun t ht w hw ↦ (h₁ t ht w hw).trans hκε,
    fun t ht v hv x ↦ (h₂ t ht v hv x).trans hκε⟩

end NLW
