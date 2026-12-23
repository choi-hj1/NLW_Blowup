module

public import NLW.Acoustic.OuterDampingComposition
public import NLW.Acoustic.BaseFamilyOuterPrefixReference
import NLW.Acoustic.BaseFamilyInteriorDamping
import NLW.Acoustic.BaseFamilyOuterPrefixScaling
import all NLW.Acoustic.BaseFamilyOuterPrefixReference
import all NLW.Acoustic.FinitePhysicalMixedTame
import all NLW.Acoustic.FiniteNonlinearOverlap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Comparison estimates near an exact background

The limit `δ → 0` in Corollary 6.4, with the comparison estimates of Section 6.2, (6.9), at fixed
parameters. Let the undamped system at an exact background of finite regularity have zero forcing
and a positive time matrix on the closed slab. Every background whose words through order `M` are
close to those of the exact one satisfies the comparison estimates with the same constants, and its
residual is as small as prescribed. No lower bound of the time matrix by the evolution parameter is
used, only its positivity on the slab.

The results summarized here hold under the hypotheses of `exists_outerDamping_referenceEstimates`.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ContDiff Matrix Topology

namespace NLW

local notation "X" => OuterTorus × UnitSphere
local notation "L" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ
local notation "MixedLetter" => AcousticMixedLetter
local notation "Jet" => AcousticJet
local notation "Point" => FiniteAcousticPoint

local instance instCompactSpaceUnitSphereOuterDampingReference : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

/-- The coefficients of the outer system are affine in the damping. -/
theorem outgoingGeneratorCoefficients_damping {ε α ℓ : ℝ} (Ω : ℝ × ℝ) (δ : ℝ) {p : Point}
    (hp : p ∈ finiteAcousticPointDomain .outgoing ε α ℓ 0) :
    outgoingGeneratorCoefficients ε α ℓ δ 0 Ω p = outgoingGeneratorCoefficients ε α ℓ 0 0 Ω p +
      δ • (outgoingGeneratorCoefficients ε α ℓ 1 0 Ω p -
        outgoingGeneratorCoefficients ε α ℓ 0 0 Ω p) := by
  obtain ⟨h1, h2, h3, h4⟩ := finiteAcousticPointCoefficients_damping .outgoing δ hp
  obtain ⟨k1, k2, -, -⟩ := finiteAcousticPointCoefficients_damping .outgoing 1 hp
  unfold outgoingGeneratorCoefficients
  simp only
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, h1, k1, sub_self, smul_zero, add_zero]
  · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, h2, k2, sub_self, smul_zero, add_zero]
  · simpa only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub] using h3
  · simpa only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub] using h4

/-- A lower bound of the time matrix at a point persists nearby with half the
constant. -/
theorem eventually_finiteAcoustic_mass_half {ε α ℓ : ℝ} (hε : ε ≠ 0) {c : ℝ} (hc : 0 < c)
    {p : Point} (hp : p ∈ finiteAcousticPointDomain .outgoing ε α ℓ 0)
    (hm : ∀ z : Vec, c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ
      (Matrix.of (finiteAcousticPointCoefficients .outgoing ε α ℓ 0 0 p).1 *ᵥ z)) :
    ∀ᶠ q in 𝓝 p, ∀ z : Vec, c / 2 * (∑ i, z i ^ 2) ≤ z ⬝ᵥ
      (Matrix.of (finiteAcousticPointCoefficients .outgoing ε α ℓ 0 0 q).1 *ᵥ z) := by
  let A (q : Point) : Mat := (finiteAcousticPointCoefficients .outgoing ε α ℓ 0 0 q).1
  have hA : ContinuousAt A p :=
    ((contDiffOn_finiteAcousticPointCoefficients .outgoing hε α ℓ 0 0).continuousOn.continuousAt
      ((isOpen_finiteAcousticPointDomain .outgoing hε α ℓ 0).mem_nhds hp)).fst
  have hball : ∀ᶠ q in 𝓝 p, dist (A q) (A p) ≤ c / 12 :=
    hA.eventually (Metric.closedBall_mem_nhds (A p) (by positivity : 0 < c / 12))
  filter_upwards [hball] with q hq z
  have hent (i j : Fin 6) : |(A q - A p) i j| ≤ c / 12 := by
    rw [dist_eq_norm] at hq
    exact ((norm_le_pi_norm ((A q - A p) i) j).trans (norm_le_pi_norm (A q - A p) i)).trans hq
  have h := matrix_quadratic_lower (A q - A p) z (by positivity) hent
  have hsplit : z ⬝ᵥ (Matrix.of (A q) *ᵥ z) =
      z ⬝ᵥ (Matrix.of (A p) *ᵥ z) + z ⬝ᵥ (Matrix.of (A q - A p) *ᵥ z) := by
    rw [← dotProduct_add, ← Matrix.add_mulVec]
    congr 2
    ext i j
    simp only [Matrix.add_apply, Matrix.of_apply, Pi.sub_apply, add_sub_cancel]
  change _ ≤ z ⬝ᵥ (Matrix.of (A q) *ᵥ z)
  have hm' : c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of (A p) *ᵥ z) := hm z
  rw [hsplit]
  linarith only [h, hm']

/-- Section 6.2, (6.9), and the limit `δ → 0` in Corollary 6.4, at fixed parameters. The background
`b₀` has continuous mixed words through order `M` on the closed slab, its points with zero
difference lie in the domain of the coefficients, the time matrix is at least `c`, and the undamped
forcing vanishes. Then there are constants such that for every prescribed residual `ρ` all
backgrounds with words `η`-close to those of `b₀` and all dampings `|δ| ≤ η` satisfy the comparison
estimates with these constants. The domain and the time matrix are controlled on the tube of radius
`r ≤ r₀` up to the ends of the slab. -/
theorem exists_outerDamping_referenceEstimates {M : ℕ} {ε α ℓ J a D c r₀ : ℝ} {Ω : ℝ × ℝ}
    (hε : ε ≠ 0) (ha : 0 < a) (haD : a < D) (hc : 0 < c) (hr₀ : 0 < r₀)
    {b₀ : Jet FiniteAcousticBackground} (hjet : HasMixedJets 1 J a D M b₀)
    (hcont : ∀ p : List MixedLetter, p.length ≤ M →
      ContinuousOn (fun q : ℝ × X ↦ b₀ p q.1 q.2) (Icc a D ×ˢ univ))
    (hdom : ∀ t ∈ Icc a D, ∀ x, (b₀ [] t x, (0 : Vec)) ∈
      finiteAcousticPointDomain .outgoing ε α ℓ 0)
    (hmass : ∀ t ∈ Icc a D, ∀ x, ∀ z : Vec, c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ
      (Matrix.of (finiteAcousticPointCoefficients .outgoing ε α ℓ 0 0 (b₀ [] t x, 0)).1 *ᵥ z))
    (hzero : ∀ t ∈ Ioo a D, ∀ x,
      (finiteAcousticPointCoefficients .outgoing ε α ℓ 0 0 (b₀ [] t x, 0)).2.2.2 = 0) :
    ∃ C₀ > (0 : ℝ), ∃ Λ ≥ (1 : ℝ), ∃ r > (0 : ℝ), r ≤ r₀ ∧ ∀ ρ > (0 : ℝ), ∃ η > (0 : ℝ),
      ∀ {B : ℝ → C(X, FiniteAcousticBackground)} {b : Jet FiniteAcousticBackground} {δ : ℝ},
      HasMixedJets 1 J a D M b → (∀ t ∈ Ioo a D, ∀ x, b [] t x = B t x) →
      (∀ t ∈ Ioo a D, ∀ x, ∀ p : List MixedLetter, p.length ≤ M →
        ‖b p t x - b₀ p t x‖ ≤ η) →
      (∀ t ∈ Icc a D, ∀ x, ‖B t x - b₀ [] t x‖ ≤ η) → |δ| ≤ η →
      (∃ (A₀ Rr : Jet Mat) (S₀ : L → Jet Mat) (f₀ : Jet Vec),
        BaseFamilyOuterReferenceEstimates M C₀ (c / (2 * D)) Λ 1 1 1 r ρ ε α ℓ δ 0 J Ω B a D
          b A₀ Rr S₀ f₀) ∧
      ∀ t ∈ Icc a D, ∀ (x : X) (u : Vec), ‖u‖ ≤ r →
        (B t x, u) ∈ finiteAcousticPointDomain .outgoing ε α ℓ 0 ∧
        ∀ z : Vec, c / 2 * (∑ i, z i ^ 2) ≤ z ⬝ᵥ
          (Matrix.of (finiteAcousticPointCoefficients .outgoing ε α ℓ δ 0 (B t x, u)).1 *ᵥ z) := by
  have hD : 0 < D := ha.trans haD
  let U := finiteAcousticPointDomain .outgoing ε α ℓ 0
  have hU : IsOpen U := isOpen_finiteAcousticPointDomain .outgoing hε α ℓ 0
  let f (δ : ℝ) := outgoingGeneratorCoefficients ε α ℓ δ 0 Ω
  let g (δ : ℝ) : Point → Vec := fun p ↦ (f δ p).2.2.2
  have hf (δ : ℝ) : ContDiffOn ℝ ∞ (f δ) U := contDiffOn_outgoingGeneratorCoefficients hε
  have hg (δ : ℝ) : ContDiffOn ℝ ∞ (g δ) U := (hf δ).snd.snd.snd
  have haff (δ : ℝ) (z : Point) (hz : z ∈ U) : f δ z = f 0 z + δ • (f 1 z - f 0 z) :=
    outgoingGeneratorCoefficients_damping Ω δ hz
  have hgaff (δ : ℝ) (z : Point) (hz : z ∈ U) : g δ z = g 0 z + δ • (g 1 z - g 0 z) :=
    congrArg (fun T : Mat × (L → Mat) × Mat × Vec ↦ T.2.2.2) (haff δ z hz)
  -- The words of the exact background with zero difference.
  let S : Set (ℝ × X) := Icc a D ×ˢ univ
  have hS : IsCompact S := isCompact_Icc.prod isCompact_univ
  let u₀ : Jet Point := fun p t x ↦ (b₀ p t x, 0)
  have hu₀ : HasMixedJets 1 J a D M u₀ := fun p hp j t ht x ↦
    (hjet p hp j t ht x).prodMk (hasDerivAt_const _ _)
  have hu₀c (p : List MixedLetter) (hp : p.length ≤ M) :
      ContinuousOn (fun q : ℝ × X ↦ u₀ p q.1 q.2) (Icc a D ×ˢ univ) :=
    (hcont p hp).prodMk continuousOn_const
  obtain ⟨η₁, hη₁, C, hC, hbound⟩ := exists_compositionJet_bound hU (hf 0) (hf 1) haff hu₀c hdom
  -- The tube around the exact points.
  let K₀ : Set Point := (fun q : ℝ × X ↦ (b₀ [] q.1 q.2, (0 : Vec))) '' S
  have hK₀ : IsCompact K₀ := hS.image_of_continuousOn
    ((hcont [] (Nat.zero_le _)).prodMk continuousOn_const)
  have hK₀U : K₀ ⊆ U := by
    rintro _ ⟨q, hq, rfl⟩
    exact hdom q.1 hq.1 q.2
  have hder (δ : ℝ) (i : ℕ) : ContinuousOn (iteratedFDeriv ℝ i (f δ)) U := fun z hz ↦ by
    have h : ContDiffAt ℝ i (f δ) z :=
      ((hf δ z hz).contDiffAt (hU.mem_nhds hz)).of_le (by simp)
    exact (h.iteratedFDeriv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hbd (δ : ℝ) (i : ℕ) : ∃ E, ∀ z ∈ K₀, ‖iteratedFDeriv ℝ i (f δ) z‖ ≤ E :=
    hK₀.exists_bound_of_continuousOn ((hder δ i).mono hK₀U)
  choose E hE using hbd
  let E' := ∑ i ∈ Finset.range (M + 2), (|E 0 i| + |E 1 i| + 1)
  have hE'₀ : 0 ≤ E' := Finset.sum_nonneg fun i _ ↦ by positivity
  have hE' (i : ℕ) (hi : i ≤ M + 1) : |E 0 i| + |E 1 i| + 1 ≤ E' :=
    Finset.single_le_sum (f := fun i ↦ |E 0 i| + |E 1 i| + 1) (fun i _ ↦ by positivity)
      (Finset.mem_range.mpr (by omega))
  have htube : ∀ y ∈ K₀, ∀ᶠ z in 𝓝 y, z ∈ U ∧
      (∀ w : Vec, c / 2 * (∑ i, w i ^ 2) ≤ w ⬝ᵥ
        (Matrix.of (finiteAcousticPointCoefficients .outgoing ε α ℓ 0 0 z).1 *ᵥ w)) ∧
      ∀ i ∈ Finset.range (M + 2), ‖iteratedFDeriv ℝ i (f 0) z‖ ≤ E' ∧
        ‖iteratedFDeriv ℝ i (f 1) z‖ ≤ E' := by
    intro y hy
    have hyU := hK₀U hy
    have hyn : ∀ᶠ z in 𝓝 y, z ∈ U := hU.mem_nhds hyU
    refine hyn.and (Eventually.and ?_ ?_)
    · obtain ⟨q, hq, rfl⟩ := hy
      exact eventually_finiteAcoustic_mass_half hε hc hyU (hmass q.1 hq.1 q.2)
    · refine (Finset.eventually_all _).mpr fun i hi ↦ ?_
      have hi' := hE' i (by have := Finset.mem_range.mp hi; omega)
      have hlt (δ : ℝ) (h : E δ i < E') : ∀ᶠ z in 𝓝 y, ‖iteratedFDeriv ℝ i (f δ) z‖ ≤ E' :=
        (((hder δ i).continuousAt (hU.mem_nhds hyU)).norm.eventually
          (Iio_mem_nhds ((hE δ i y hy).trans_lt h))).mono fun z hz ↦ le_of_lt hz
      have h0 := le_abs_self (E 0 i)
      have h1 := le_abs_self (E 1 i)
      have h2 := abs_nonneg (E 0 i)
      have h3 := abs_nonneg (E 1 i)
      exact (hlt 0 (by linarith only [hi', h0, h3])).and (hlt 1 (by linarith only [hi', h1, h2]))
  obtain ⟨r₁, hr₁, htube⟩ := exists_dist_le_of_eventually_nhds hK₀ htube
  -- The words of the exact background are bounded.
  have hbg (p : List MixedLetter) : ∃ E, p.length ≤ M → ∀ q ∈ S, ‖b₀ p q.1 q.2‖ ≤ E := by
    by_cases hp : p.length ≤ M
    · obtain ⟨E, hE⟩ := hS.exists_bound_of_continuousOn (hcont p hp)
      exact ⟨E, fun _ ↦ hE⟩
    · exact ⟨0, fun h ↦ absurd h hp⟩
  choose H hH using hbg
  let H' := ∑ p ∈ graphWordsThrough MixedLetter M, |H p|
  have hH'₀ : 0 ≤ H' := Finset.sum_nonneg fun p _ ↦ abs_nonneg _
  have hH' (p : List MixedLetter) (hp : p.length ≤ M) (q : ℝ × X) (hq : q ∈ S) :
      ‖b₀ p q.1 q.2‖ ≤ H' :=
    ((hH p hp q hq).trans (le_abs_self _)).trans (Finset.single_le_sum (f := fun p ↦ |H p|)
      (fun p _ ↦ abs_nonneg _) (mem_graphWordsThrough.mpr hp))
  let T := ‖(outgoingScaleMat 1 : Mat →L[ℝ] Mat)‖
  let C₀ := (1 + T + |J⁻¹|) * C + 1
  have hT : 0 ≤ T := norm_nonneg _
  have hC₁ : C ≤ C₀ := by
    have h : 0 ≤ (T + |J⁻¹|) * C := by positivity
    simp only [C₀]
    linarith only [h]
  let r := min r₀ r₁
  have hr : 0 < r := lt_min hr₀ hr₁
  refine ⟨C₀, by positivity, max 1 (H' + 1 + 3 * E'), le_max_left _ _, r, hr, min_le_left _ _, ?_⟩
  intro ρ hρ
  obtain ⟨η₂, hη₂, hsmall⟩ := exists_compositionJet_small hU (hg 0) (hg 1) hgaff haD hu₀ hu₀c
    hdom hzero hρ
  let η := min (min η₁ η₂) (min 1 r₁)
  have hη : 0 < η := lt_min (lt_min hη₁ hη₂) (lt_min one_pos hr₁)
  have h₁ : η ≤ η₁ := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : η ≤ η₂ := (min_le_left _ _).trans (min_le_right _ _)
  have h₃ : η ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have h₄ : η ≤ r₁ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η, hη, ?_⟩
  intro B b δ hb hnil hclose hcloseB hδ
  have hδ₁ : |δ| ≤ 1 := hδ.trans h₃
  have hpt {t : ℝ} (ht : t ∈ Icc a D) (x : X) {u : Vec} (hu : ‖u‖ ≤ r) :=
    htube (b₀ [] t x, 0) ⟨(t, x), ⟨ht, mem_univ _⟩, rfl⟩ (B t x, u) (by
      rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, sub_zero]
      exact max_le ((hcloseB t ht x).trans h₄) (hu.trans (min_le_right _ _)))
  have hAδ {p : Point} (hp : p ∈ U) :
      (finiteAcousticPointCoefficients .outgoing ε α ℓ δ 0 p).1 =
        (finiteAcousticPointCoefficients .outgoing ε α ℓ 0 0 p).1 :=
    (finiteAcousticPointCoefficients_damping .outgoing δ hp).1
  have htubeB : ∀ t ∈ Icc a D, ∀ (x : X) (u : Vec), ‖u‖ ≤ r →
      (B t x, u) ∈ finiteAcousticPointDomain .outgoing ε α ℓ 0 ∧
      ∀ z : Vec, c / 2 * (∑ i, z i ^ 2) ≤ z ⬝ᵥ
        (Matrix.of (finiteAcousticPointCoefficients .outgoing ε α ℓ δ 0 (B t x, u)).1 *ᵥ z) := by
    intro t ht x u hu
    obtain ⟨h1, h2, -⟩ := hpt ht x hu
    refine ⟨h1, fun z ↦ ?_⟩
    rw [hAδ h1]
    exact h2 z
  refine ⟨?_, htubeB⟩
  let u : Jet Point := fun p t x ↦ (b p t x, 0)
  have hu : HasMixedJets 1 J a D M u := fun p hp j t ht x ↦
    (hb p hp j t ht x).prodMk (hasDerivAt_const _ _)
  have hzr : ‖(0 : Vec)‖ ≤ r := by rw [norm_zero]; exact hr.le
  have huU (t : ℝ) (ht : t ∈ Ioo a D) (x : X) : u [] t x ∈ U := by
    change (b [] t x, (0 : Vec)) ∈ U
    rw [hnil t ht x]
    exact (hpt (Ioo_subset_Icc_self ht) x hzr).1
  let W := finiteAcousticCompositionJet (f δ) u
  let W' := finiteAcousticCompositionJet (g δ) u
  have hW : HasMixedJets 1 J a D M W := hu.comp fun t ht x ↦
    ((hf δ) _ (huU t ht x)).contDiffAt (hU.mem_nhds (huU t ht x))
  have hW' : HasMixedJets 1 J a D M W' := hu.comp fun t ht x ↦
    ((hg δ) _ (huU t ht x)).contDiffAt (hU.mem_nhds (huU t ht x))
  have hdist (t : ℝ) (ht : t ∈ Ioo a D) (x : X) (p : List MixedLetter) (hp : p.length ≤ M) :
      ‖u p t x - u₀ p t x‖ ≤ η := by
    refine norm_prod_le_iff.mpr ⟨hclose t ht x p hp, ?_⟩
    simpa only [u, u₀, Prod.snd_sub, sub_self, norm_zero] using hη.le
  have hWle (t : ℝ) (ht : t ∈ Ioo a D) (x : X) (p : List MixedLetter) (hp : p.length ≤ M) :
      ‖W p t x‖ ≤ C :=
    hbound u (Ioo_subset_Icc_self ht) (fun p hp ↦ (hdist t ht x p hp).trans h₁) δ hδ₁ p hp
  have hW'le (t : ℝ) (ht : t ∈ Ioo a D) (x : X) (p : List MixedLetter) (hp : p.length ≤ M) :
      ‖W' p t x‖ ≤ ρ :=
    hsmall u (Ioo_subset_Icc_self ht) (fun p hp ↦ (hdist t ht x p hp).trans h₂) δ
      (hδ.trans h₂) p hp
  have hWn (t : ℝ) (ht : t ∈ Ioo a D) (x : X) : W [] t x = f δ (B t x, 0) := by
    rw [show W [] t x = f δ (u [] t x) from finiteAcousticCompositionJet_nil (f δ) u t x]
    change f δ (b [] t x, 0) = _
    rw [hnil t ht x]
  have hW'n (t : ℝ) (ht : t ∈ Ioo a D) (x : X) : W' [] t x = g δ (B t x, 0) := by
    rw [show W' [] t x = g δ (u [] t x) from finiteAcousticCompositionJet_nil (g δ) u t x]
    change g δ (b [] t x, 0) = _
    rw [hnil t ht x]
  let c₁ := ContinuousLinearMap.fst ℝ Mat ((L → Mat) × Mat × Vec)
  let r₁' := ContinuousLinearMap.snd ℝ Mat ((L → Mat) × Mat × Vec)
  let c₂ := (ContinuousLinearMap.fst ℝ (L → Mat) (Mat × Vec)).comp r₁'
  let r₂ := (ContinuousLinearMap.snd ℝ (L → Mat) (Mat × Vec)).comp r₁'
  let c₃ := (ContinuousLinearMap.fst ℝ Mat Vec).comp r₂
  have hone (p : List MixedLetter) : mixedWordWeight 1 1 p = 1 := by
    induction p with
    | nil => rfl
    | cons j p ih => cases j <;> simp only [mixedWordWeight, ih, one_mul]
  have hfst (T : Mat × (L → Mat) × Mat × Vec) : ‖T.1‖ ≤ ‖T‖ := norm_fst_le T
  have hflux (T : Mat × (L → Mat) × Mat × Vec) (j : L) : ‖T.2.1 j‖ ≤ ‖T‖ :=
    ((norm_le_pi_norm T.2.1 j).trans (norm_fst_le T.2)).trans (norm_snd_le T)
  have hreac (T : Mat × (L → Mat) × Mat × Vec) : ‖T.2.2.1‖ ≤ ‖T‖ :=
    ((norm_fst_le T.2.2).trans (norm_snd_le T.2)).trans (norm_snd_le T)
  refine ⟨fun w t x ↦ (W w t x).1, fun w t x ↦ (W w t x).2.2.1, fun j w t x ↦ (W w t x).2.1 j,
    W', ?_⟩
  exact
    { background := hb
      background_nil := hnil
      background_le := fun t ht x p hp ↦ by
        have h := norm_le_norm_add_norm_sub' (b p t x) (b₀ p t x)
        have h' := hH' p hp (t, x) ⟨Ioo_subset_Icc_self ht, mem_univ _⟩
        have h'' := (hclose t ht x p hp).trans h₃
        refine le_trans ?_ (le_max_right _ _)
        have h₅ : ‖b₀ p t x‖ ≤ H' := h'
        linarith only [h, h₅, h'', hE'₀]
      mass_jets := hW.clm c₁
      reaction_jets := hW.clm c₃
      flux_jets := fun j ↦
        hW.clm ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : L ↦ Mat) j).comp c₂)
      forcing_jets := hW'
      read := fun t ht x ↦ by
        rw [hW'n t ht x]
        change ((W [] t x).1, (W [] t x).2.1, (W [] t x).2.2.1, g δ (B t x, 0)) = _
        rw [hWn t ht x]
      words := fun t ht x ↦
        { mass := fun p _ hp ↦ by
            rw [hone, one_mul, mul_one]
            exact ((hfst _).trans (hWle t ht x p hp)).trans hC₁
          flux := fun j p _ hp ↦ by
            rw [hone, one_mul, mul_one]
            exact ((hflux _ j).trans (hWle t ht x p hp)).trans hC₁
          reaction := fun p hp ↦ by
            rw [hone, one_mul]
            refine ((outgoingScaleMat 1).le_opNorm _).trans ?_
            have h : T * ‖(W p t x).2.2.1‖ ≤ T * C :=
              mul_le_mul_of_nonneg_left ((hreac _).trans (hWle t ht x p hp)) hT
            refine h.trans ?_
            have h' : 0 ≤ (1 + |J⁻¹|) * C := by positivity
            simp only [C₀]
            linarith only [h']
          rotation := fun j ↦ by
            have h := (hflux (W [] t x) (.inr j)).trans (hWle t ht x [] (Nat.zero_le _))
            have h' : J⁻¹ * ‖(W [] t x).2.1 (.inr j)‖ ≤ |J⁻¹| * C :=
              mul_le_mul (le_abs_self _) h (norm_nonneg _) (abs_nonneg _)
            refine h'.trans ?_
            have h'' : 0 ≤ (1 + T) * C := by positivity
            simp only [C₀]
            linarith only [h''] }
      residual := fun t ht x p hp ↦ hW'le t ht x p hp
      domain := fun t ht x u hu ↦ (htubeB t (Ioo_subset_Icc_self ht) x u hu).1
      derivative_le := fun t ht x u hu i hi ↦ by
        obtain ⟨h1, -, h3⟩ := hpt (Ioo_subset_Icc_self ht) x hu
        obtain ⟨k0, k1⟩ := h3 i (Finset.mem_range.mpr (by omega))
        change ‖iteratedFDeriv ℝ i (f δ) (B t x, u)‖ ≤ _
        rw [iteratedFDeriv_damping_affine hU (hf 0) (hf 1) haff δ i h1]
        refine le_trans ?_ (le_max_right _ _)
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs]
        have hs := norm_sub_le (iteratedFDeriv ℝ i (f 1) (B t x, u))
          (iteratedFDeriv ℝ i (f 0) (B t x, u))
        have hs' := mul_le_mul hδ₁ hs (norm_nonneg _) zero_le_one
        linarith only [k0, k1, hs', hH'₀]
      mass_lower := fun t ht x u hu z ↦ by
        have h := (htubeB t (Ioo_subset_Icc_self ht) x u hu).2 z
        refine le_trans (mul_le_mul_of_nonneg_right ?_
          (Finset.sum_nonneg fun i _ ↦ sq_nonneg (z i))) h
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
        nlinarith only [ht.2, hc] }

end NLW
