module

public import NLW.Acoustic.BaseFamilyOuterPrefixSource
public import NLW.Acoustic.BaseFamilyOuterPrefixScaling
import all NLW.Acoustic.BaseFamilyOuterPrefixSource
import all NLW.Acoustic.BaseFamilyOuterPrefixScaling
import all NLW.Acoustic.FinitePhysicalMixedTame
import all NLW.Acoustic.FinitePhysicalMixedWords
import all NLW.Acoustic.FinitePhysicalDiskEnergy
import all NLW.Acoustic.FiniteNonlinearUniqueness
import NLW.Acoustic.FinitePhysicalCommutedWeighted

/-! # Energies of weighted mixed words on the whole torus times sphere

Section 6.2, Proposition 6.3. The energy inequality for one weighted mixed word, with the
coefficient derivatives and the commuted source read from the same mixed jets. There is no boundary
term, because the clamped cap systems are solved on the whole compact space.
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
local notation "flow" => finiteAcousticTangentialFlow
local notation "MixedLetter" => AcousticMixedLetter
local notation "Jet" => AcousticJet
local notation "mixedJet" => finiteAcousticMixedJet
local notation "mixedSource" => finiteAcousticMixedSource
local notation "ω" => mixedWordWeight

local instance instCompactSpaceUnitSphereBaseFamilyOuterPrefixEnergy : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

/-- Section 6.2: the weighted mixed word of a family of sections, with the weight `θ` on the
potential, continuous up to the ends of the time interval. -/
noncomputable def weightedMixedWord (θ lam tau a b : ℝ) (G : List L → ℝ → C(X, Vec))
    (v : List MixedLetter) (s : ℝ) : C(X, Vec) :=
  ω lam tau v • ContinuousLinearMap.compLeftContinuous ℝ X (outgoingScaleVec θ)
    (iteratedDerivWithin (mixedTime v) (G (mixedSpace v)) (Icc a b) s)

theorem weightedMixedWord_apply (θ lam tau : ℝ) {a b t : ℝ} (G : List L → ℝ → C(X, Vec))
    (v : List MixedLetter) (ht : t ∈ Ioo a b) (x : X) :
    weightedMixedWord θ lam tau a b G v t x =
      ω lam tau v • outgoingScaleVec θ (mixedJet 1 G v t x) := by
  have hn : Icc a b =ᶠ[𝓝 t] (univ : Set ℝ) := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
    exact iff_true_intro hr
  have he : iteratedDerivWithin (mixedTime v) (G (mixedSpace v)) (Icc a b) t =
      iteratedDeriv (mixedTime v) (G (mixedSpace v)) t := by
    simp only [iteratedDerivWithin, iteratedDeriv, iteratedFDerivWithin_congr_set hn,
      iteratedFDerivWithin_univ]
  simp only [weightedMixedWord, finiteAcousticMixedJet, one_pow, one_smul, he,
    smul_apply]
  rfl

/-- The mixed-jet form of the coefficients along an evolution: mass,
generator fluxes, reaction and forcing. -/
structure EvolutionCoefficientJets (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ J : ℝ) (Ω : ℝ × ℝ) (B : ℝ → C(X, FiniteAcousticBackground)) (a b : ℝ) (k : ℕ)
    (G : List L → ℝ → C(X, Vec)) (A R : Jet Mat) (T : L → Jet Mat) (f : Jet Vec) : Prop where
  mass : HasMixedJets 1 J a b k A
  reaction : HasMixedJets 1 J a b k R
  flux : ∀ j, HasMixedJets 1 J a b k (T j)
  forcing : HasMixedJets 1 J a b k f
  read : ∀ t ∈ Icc a b, ∀ x, (A [] t x, (fun j ↦ T j [] t x), R [] t x, f [] t x) =
    let C := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B t).prodMk (G [] t))
    (C.1 x, (fun j ↦ finiteAcousticGeneratorFlux Ω C.2.1 j x), C.2.2.1 x, C.2.2.2 x)

section Evolution

variable {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0} {α ℓ δ γ J : ℝ} {Ω : ℝ × ℝ}
  {B : ℝ → C(X, FiniteAcousticBackground)} {a b c : ℝ} {k : ℕ} {g : C(X, Vec)}
  {G : List L → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
  (hL : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V)
  (hc : 0 < c) (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground)
  (hF : ContDiff ℝ ∞ F)
  (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (x : UnitSphere),
    B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), x) = F (t, (θ, x)))

include hL hc F hF hB

theorem FiniteAcousticLocalEvolution.exists_coefficientJets :
    ∃ (A R : Jet Mat) (T : L → Jet Mat) (f : Jet Vec),
      EvolutionCoefficientJets mode hε α ℓ δ γ J Ω B a b k G A R T f := by
  obtain ⟨A, R, T, f, hA, hR, hT, hf, hread⟩ := hL.exists_mixed_coefficient_jets hc F hF hB
  exact ⟨A, R, T, f, hA, hR, hT, hf, hread⟩

theorem FiniteAcousticLocalEvolution.hasMixedJets_words :
    HasMixedJets 1 J a b k (mixedJet 1 G) := fun p hp j _ ht x ↦ hasDerivAt_mixedJet
  (hL.contDiffOn_words hc F hF hB)
  (fun s hs v hv i r y ↦
    (ContinuousMap.evalCLM ℝ y : C(X, Vec) →L[ℝ] Vec).hasFDerivAt.comp_hasDerivAt r
      (hL.2.2.2.1 s (Ioo_subset_Icc_self hs) v hv i r)) p hp j ht x

omit hc F hF hB in
/-- The exact system for the undifferentiated words, read from the jets. -/
private theorem FiniteAcousticLocalEvolution.jet_equation {A R : Jet Mat} {T : L → Jet Mat}
    {f : Jet Vec} (h : EvolutionCoefficientJets mode hε α ℓ δ γ J Ω B a b k G A R T f)
    (t : ℝ) (ht : t ∈ Ioo a b) (x : X) :
    Matrix.of (A [] t x) *ᵥ mixedJet 1 G [none] t x +
      (∑ j, Matrix.of (T j [] t x) *ᵥ mixedJet 1 G [some j] t x) =
      Matrix.of (R [] t x) *ᵥ mixedJet 1 G [] t x + f [] t x := by
  have e := h.read t (Ioo_subset_Icc_self ht) x
  have hv := ((hL.2.2.2.2 t (Ioo_subset_Icc_self ht)).1.hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)).deriv
  have h' := ((hL.2.2.2.2 t (Ioo_subset_Icc_self ht)).2 x).2.2
  rw [sum_physicalFlux_eq_generator] at h'
  dsimp only at e
  have ea := congrArg Prod.fst e
  have er := congrArg (fun z ↦ z.2.2.1) e
  have ef := congrArg (fun z ↦ z.2.2.2) e
  have et (j : L) := congrFun (congrArg (fun z ↦ z.2.1) e) j
  dsimp only at ea er ef et
  rw [ea, er, ef]
  simp_rw [et]
  simpa only [finiteAcousticMixedJet, mixedTime, mixedSpace, List.filterMap_cons,
    List.filterMap_nil, id_eq, one_pow, one_smul, zero_add, iteratedDeriv_one,
    iteratedDeriv_zero, hv] using h'

omit hL hc F hF hB in
private theorem mixedJet_append_none (v : List MixedLetter) (t : ℝ) (x : X) :
    mixedJet 1 G (v ++ [none]) t x = mixedJet 1 G (none :: v) t x := by
  have ht₁ : mixedTime (v ++ [none]) = mixedTime (none :: v) := by
    rw [mixedTime_append]; rfl
  have hs₁ : mixedSpace (v ++ [none]) = mixedSpace (none :: v) := by
    rw [mixedSpace_append]; exact List.append_nil _
  simp only [finiteAcousticMixedJet, ht₁, hs₁]

/-- Section 4.4, (4.29), for an arbitrary ordered mixed word: the exact symmetric system with the
commuted source. -/
theorem FiniteAcousticLocalEvolution.mixed_equation {A R : Jet Mat} {T : L → Jet Mat}
    {f : Jet Vec} (h : EvolutionCoefficientJets mode hε α ℓ δ γ J Ω B a b k G A R T f)
    (v : List MixedLetter) (hv : v.length + 1 ≤ k) {t : ℝ} (ht : t ∈ Ioo a b) (x : X) :
    Matrix.of (A [] t x) *ᵥ mixedJet 1 G (none :: v) t x +
      (∑ j, Matrix.of (T j [] t x) *ᵥ mixedJet 1 G (some j :: v) t x) =
    Matrix.of (R [] t x) *ᵥ mixedJet 1 G v t x + mixedSource A R T f (mixedJet 1 G) v t x := by
  have hu := hL.hasMixedJets_words hc F hF hB
  have eq := mixed_equation_of_jets
    (fun q hq ↦ h.mass q (by omega)) (fun q hq ↦ h.reaction q (by omega))
    (fun j q hq ↦ h.flux j q (by omega)) (fun q hq ↦ h.forcing q (by omega))
    (k := k - 1) (fun q hq ↦ hu q (by omega)) (hL.jet_equation h) v (by omega) t ht x
  rw [mixedJet_append_none] at eq
  exact eq

/-- The commuted system for the words with weight `θ` on the potential: the
mass and the fluxes are unchanged and the reaction is conjugated. -/
theorem FiniteAcousticLocalEvolution.scaled_mixed_equation {A R : Jet Mat} {T : L → Jet Mat}
    {f : Jet Vec} (h : EvolutionCoefficientJets mode hε α ℓ δ γ J Ω B a b k G A R T f)
    {θ : ℝ} (hθ : 0 < θ)
    (v : List MixedLetter) (hv : v.length + 1 ≤ k) {t : ℝ} (ht : t ∈ Ioo a b) (x : X) :
    Matrix.of (A [] t x) *ᵥ outgoingScaleVec θ (mixedJet 1 G (none :: v) t x) +
      (∑ j, Matrix.of (T j [] t x) *ᵥ outgoingScaleVec θ (mixedJet 1 G (some j :: v) t x)) =
    Matrix.of (outgoingScaleMat θ (R [] t x)) *ᵥ outgoingScaleVec θ (mixedJet 1 G v t x) +
      mixedSource A (fun p s y ↦ outgoingScaleMat θ (R p s y)) T
        (fun p s y ↦ outgoingScaleVec θ (f p s y))
        (fun p s y ↦ outgoingScaleVec θ (mixedJet 1 G p s y)) v t x := by
  have hu := (hL.hasMixedJets_words hc F hF hB).clm (outgoingScaleVec θ)
  have hR := h.reaction.clm (outgoingScaleMat θ)
  have hf := h.forcing.clm (outgoingScaleVec θ)
  have hbase (t : ℝ) (ht : t ∈ Ioo a b) (x : X) :
      Matrix.of (A [] t x) *ᵥ outgoingScaleVec θ (mixedJet 1 G [none] t x) +
        (∑ j, Matrix.of (T j [] t x) *ᵥ outgoingScaleVec θ (mixedJet 1 G [some j] t x)) =
      Matrix.of (outgoingScaleMat θ (R [] t x)) *ᵥ outgoingScaleVec θ (mixedJet 1 G [] t x) +
        outgoingScaleVec θ (f [] t x) := by
    have eq := congrArg (outgoingScaleVec θ) (hL.jet_equation h t ht x)
    have hp := outgoingScaleMat_principal hθ mode ε α ℓ δ γ Ω (B t x, G [] t x)
    have hx := finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ
      ((B t).prodMk (G [] t))
      (fun y ↦ ((hL.2.2.2.2 t (Ioo_subset_Icc_self ht)).2 y).1) x
    have e := (h.read t (Ioo_subset_Icc_self ht) x).trans
      ((expandAcousticPointCoefficients_readback Ω _ x).symm.trans
        (congrArg (expandAcousticPointCoefficients Ω) hx))
    have ea : A [] t x = (finiteAcousticPointCoefficients mode ε α ℓ δ γ (B t x, G [] t x)).1 :=
      congrArg Prod.fst e
    have et (j : L) : T j [] t x = finiteAcousticGeneratorFlux Ω
        (finiteAcousticPointCoefficients mode ε α ℓ δ γ (B t x, G [] t x)).2.1 j :=
      congrFun (congrArg (fun z ↦ z.2.1) e) j
    have hA : outgoingScaleMat θ (A [] t x) = A [] t x := by rw [ea]; exact hp.1
    have hT (j : L) : outgoingScaleMat θ (T j [] t x) = T j [] t x := by rw [et j]; exact hp.2 j
    simp only [map_add, map_sum, ← outgoingScaleMat_mulVec hθ, hA, hT] at eq
    exact eq
  have eq := mixed_equation_of_jets (R := fun p s y ↦ outgoingScaleMat θ (R p s y))
    (f := fun p s y ↦ outgoingScaleVec θ (f p s y))
    (u := fun p s y ↦ outgoingScaleVec θ (mixedJet 1 G p s y))
    (fun q hq ↦ h.mass q (by omega)) (fun q hq ↦ hR q (by omega))
    (fun j q hq ↦ h.flux j q (by omega)) (fun q hq ↦ hf q (by omega))
    (k := k - 1) (fun q hq ↦ hu q (by omega)) hbase v (by omega) t ht x
  rw [mixedJet_append_none] at eq
  exact eq

/-- Section 6.2, Proposition 6.3: the energy inequality `E' ≤ ∫ Q` for one weighted mixed word. The
bulk `Q` is read from the mixed jets of the coefficients. -/
theorem FiniteAcousticLocalEvolution.weighted_word_energy (hab : a < b)
    {A R : Jet Mat} {T : L → Jet Mat} {f : Jet Vec}
    (h : EvolutionCoefficientJets mode hε α ℓ δ γ J Ω B a b k G A R T f)
    {θ : ℝ} (hθ : 0 < θ) (lam tau : ℝ) (v : List MixedLetter) (hv : v.length + 1 ≤ k) :
    let U := weightedMixedWord θ lam tau a b G v
    let E (s : ℝ) := ∫ x, finiteAcousticDiskDensity
      ((finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B s).prodMk (G [] s))).1 x)
      (U s x) ∂μ
    ContinuousOn U (Icc a b) ∧ ContinuousOn E (Icc a b) ∧ ∀ t ∈ Ioo a b,
      let Q (x : X) := finiteAcousticDiskDensity (A [none] t x) (U t x) +
        (∑ j, finiteAcousticDiskDensity (T j [some j] t x) (U t x)) +
        2 * finiteAcousticDiskDensity (outgoingScaleMat θ (R [] t x)) (U t x) +
        2 * (U t x ⬝ᵥ (ω lam tau v • mixedSource A (fun p s y ↦ outgoingScaleMat θ (R p s y)) T
          (fun p s y ↦ outgoingScaleVec θ (f p s y))
          (fun p s y ↦ outgoingScaleVec θ (mixedJet 1 G p s y)) v t x))
      Continuous Q ∧ HasDerivAt E (deriv E t) t ∧ deriv E t ≤ ∫ x, Q x ∂μ := by
  intro U E
  let C (t : ℝ) := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B t).prodMk (G [] t))
  let S (j : L) (t : ℝ) := finiteAcousticGeneratorFlux Ω (C t).2.1 j
  have hk : 1 ≤ k := by omega
  have ho := mixed_order v
  obtain ⟨BW, hBW, hBWt, hBWs⟩ := exists_backgroundWords J B F hF hB
  have hBc : ContDiff ℝ 1 B := (finiteAcousticBackground_regular_of_ambient J B F hF hB).1.of_le
    (by simp)
  obtain ⟨At, Sx, _, _, hAc, hAtc, hAd, hSx, _⟩ := hL.exists_disk_coefficient_bounds
    hk hBc (Bx := fun j ↦ BW [j]) (fun j ↦ (hBWt [j]).continuous.continuousOn)
    (fun t _ j s x ↦ by simpa only [← hBW] using hBWs t [] j s x)
  obtain ⟨hu, hw, hud, hux⟩ := hL.scaled_mixed_word_regular hc F hF hB hab
    (mixedTime v) (mixedSpace v) (by omega)
  let r : ℝ := ω lam tau v * (ε ^ (2 * mixedTime v))⁻¹
  have hp : ε ^ (2 * mixedTime v) ≠ 0 := pow_ne_zero _ hε
  let Pc : C(X, Vec) →L[ℝ] C(X, Vec) :=
    ContinuousLinearMap.compLeftContinuous ℝ X (outgoingScaleVec θ)
  let W (p : List L) (m : ℕ) (s : ℝ) := ω lam tau v • Pc (iteratedDerivWithin m (G p) (Icc a b) s)
  have hW (p : List L) (m : ℕ) (s : ℝ) :
      r • Pc (ε ^ (2 * mixedTime v) • iteratedDerivWithin m (G p) (Icc a b) s) = W p m s := by
    rw [map_smul, smul_smul, inv_mul_cancel_right₀ hp]
  have hWx (p : List L) (m : ℕ) (s : ℝ) (x : X) :
      r • outgoingScaleVec θ
        ((ε ^ (2 * mixedTime v) • iteratedDerivWithin m (G p) (Icc a b) s) x) = W p m s x :=
    congrArg (fun z : C(X, Vec) ↦ z x) (hW p m s)
  have hUc : ContinuousOn U (Icc a b) :=
    ((Pc.continuous.comp_continuousOn hu).const_smul r).congr fun s _ ↦ (hW _ _ s).symm
  have hWc : ContinuousOn (W (mixedSpace v) (mixedTime v + 1)) (Icc a b) :=
    ((Pc.continuous.comp_continuousOn hw).const_smul r).congr fun s _ ↦ (hW _ _ s).symm
  have hUd (t : ℝ) (ht : t ∈ Ioo a b) (x : X) :
      HasDerivAt (fun s ↦ U s x) (W (mixedSpace v) (mixedTime v + 1) t x) t := by
    have hd := ((outgoingScaleVec θ).hasFDerivAt.comp_hasDerivAt t
      (hud t ht x)).fun_const_smul r
    simp only [Function.comp_def, hWx] at hd
    exact hd
  have hUx (t : ℝ) (ht : t ∈ Ioo a b) (j : L) (s : ℝ) (x : X) :
      HasDerivAt (fun q ↦ U t (flow J j q x)) (W (j :: mixedSpace v) (mixedTime v) t
        (flow J j s x)) s := by
    have hd := ((outgoingScaleVec θ).hasFDerivAt.comp_hasDerivAt s
      (hux t ht j s x)).fun_const_smul r
    simp only [Function.comp_def, hWx] at hd
    exact hd
  have hsym (t : ℝ) (ht : t ∈ Ioo a b) (x : X) :
      (Matrix.of ((C t).1 x)).IsSymm ∧ ∀ j, (Matrix.of (S j t x)).IsSymm := by
    have hp := finite_point_coefficients_symmetric mode ε α ℓ δ γ (B t x, G [] t x)
    have eq := finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ
      ((B t).prodMk (G [] t))
      (fun y ↦ ((hL.2.2.2.2 t (Ioo_subset_Icc_self ht)).2 y).1) x
    refine ⟨?_, disk_generator_symmetric (C := C t) (Ω := Ω) (x := x) fun j ↦ ?_⟩
    · exact (show (C t).1 x = _ from congrArg Prod.fst eq) ▸ hp.1
    · exact (show (C t).2.1 j x = _ from congrArg (fun z : Coefficients ↦ z.2.1 j) eq) ▸ hp.2 j
  have hread (t : ℝ) (ht : t ∈ Icc a b) (x : X) : A [] t x = (C t).1 x ∧
      (∀ j, T j [] t x = S j t x) ∧ R [] t x = (C t).2.2.1 x := by
    have e := h.read t ht x
    exact ⟨congrArg Prod.fst e, fun j ↦ congrFun (congrArg (fun z ↦ z.2.1) e) j,
      congrArg (fun z ↦ z.2.2.1) e⟩
  let Rs (t : ℝ) : C(X, Mat) :=
    ContinuousLinearMap.compLeftContinuous ℝ X (outgoingScaleMat θ) (C t).2.2.1
  let q (t : ℝ) : X → Vec := fun x ↦
    Matrix.of ((C t).1 x) *ᵥ W (mixedSpace v) (mixedTime v + 1) t x +
      (∑ j, Matrix.of (S j t x) *ᵥ W (j :: mixedSpace v) (mixedTime v) t x) -
      Matrix.of (Rs t x) *ᵥ U t x
  have hq (t : ℝ) : Continuous (q t) := by
    dsimp only [q]
    fun_prop
  let f' (t : ℝ) : C(X, Vec) := ⟨q t, hq t⟩
  have hWj (p : List MixedLetter) (t : ℝ) (ht : t ∈ Ioo a b) (x : X) :
      W (mixedSpace p) (mixedTime p) t x =
        ω lam tau v • outgoingScaleVec θ (mixedJet 1 G p t x) := by
    have h₁ := weightedMixedWord_apply θ 1 1 G p ht x
    have h₂ : ω 1 1 p = 1 := le_antisymm
      (mixedWordWeight_le_one one_pos one_pos le_rfl le_rfl p)
      (by simpa only [one_pow] using pow_le_mixedWordWeight one_pos le_rfl le_rfl le_rfl p le_rfl)
    simp only [weightedMixedWord, h₂, one_smul] at h₁
    change ω lam tau v •
      (Pc (iteratedDerivWithin (mixedTime p) (G (mixedSpace p)) (Icc a b) t)) x = _
    rw [h₁]
  have hf' (t : ℝ) (ht : t ∈ Ioo a b) (x : X) :
      f' t x = ω lam tau v • mixedSource A (fun p s y ↦ outgoingScaleMat θ (R p s y)) T
        (fun p s y ↦ outgoingScaleVec θ (f p s y))
        (fun p s y ↦ outgoingScaleVec θ (mixedJet 1 G p s y)) v t x := by
    have eq := hL.scaled_mixed_equation hc F hF hB h hθ v hv ht x
    obtain ⟨ea, es, er⟩ := hread t (Ioo_subset_Icc_self ht) x
    rw [ea, er] at eq
    simp only [es] at eq
    have hnone : W (mixedSpace v) (mixedTime v + 1) t x = _ := hWj (none :: v) t ht x
    have hsome (j : L) : W (j :: mixedSpace v) (mixedTime v) t x = _ := hWj (some j :: v) t ht x
    have hUv : U t x = _ := hWj v t ht x
    change Matrix.of ((C t).1 x) *ᵥ W (mixedSpace v) (mixedTime v + 1) t x +
      (∑ j, Matrix.of (S j t x) *ᵥ W (j :: mixedSpace v) (mixedTime v) t x) -
      Matrix.of (outgoingScaleMat θ ((C t).2.2.1 x)) *ᵥ U t x = _
    rw [hnone, hUv]
    simp_rw [hsome]
    simp only [Matrix.mulVec_smul, ← Finset.smul_sum, ← smul_add, ← smul_sub]
    rw [eq, add_sub_cancel_left]
  have hAt (t : ℝ) (ht : t ∈ Ioo a b) (x : X) : At t x = A [none] t x := by
    have h₁ := h.mass [] hk none t ht x
    have h₂ : HasDerivAt (fun s : ℝ ↦ t + 1 * s) 1 0 := by
      simpa only [id_eq, mul_one] using (((hasDerivAt_id (0 : ℝ)).const_mul 1).const_add t)
    have h₃ := hAd t ht x
    rw [show t = t + 1 * (0 : ℝ) by ring] at h₃
    have h₄ := h₃.scomp 0 h₂
    rw [one_smul, show t + 1 * (0 : ℝ) = t by ring] at h₄
    refine (h₄.congr_of_eventuallyEq ?_).unique h₁
    filter_upwards [mixedCurve_eventually (σ := 1) (J := J) ht none x] with s hs
    exact (hread _ (Ioo_subset_Icc_self hs) x).1
  have hSx' (t : ℝ) (ht : t ∈ Ioo a b) (j : L) (x : X) : Sx j t x = T j [some j] t x := by
    have h₁ := h.flux j [] hk (some j) t ht x
    have h₂ := hSx t ht j 0 x
    simp only [finiteAcousticTangentialFlow_zero, ContinuousMap.id_apply] at h₂
    refine (h₂.congr_of_eventuallyEq ?_).unique h₁
    exact Eventually.of_forall fun s ↦ (hread t (Ioo_subset_Icc_self ht) _).2.1 j
  have hχ (s : ℝ) (x : X) : finiteAcousticDiskCutoff 1 (fun _ ↦ (-1 : ℝ)) (fun _ : X ↦ (0 : ℝ))
      s x = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have hdens : Continuous (fun y : Mat × Vec ↦ finiteAcousticDiskDensity y.1 y.2) := by
    simp only [finiteAcousticDiskDensity, dotProduct, Matrix.mulVec, Matrix.of_apply]
    fun_prop
  have hEc : ContinuousOn E (Icc a b) := by
    have he : ContinuousOn (uncurry fun s x ↦ finiteAcousticDiskDensity ((C s).1 x) (U s x))
        (Icc a b ×ˢ (univ : Set X)) :=
      hdens.comp_continuousOn ((disk_continuousOn_eval hAc).prodMk (disk_continuousOn_eval hUc))
    have h := disk_cutoff_continuousOn (H := fun _ ↦ (-1 : ℝ)) (height := fun _ : X ↦ (0 : ℝ))
      continuous_const continuous_const he 1
    simpa only [hχ, one_mul] using h
  refine ⟨hUc, hEc, fun t ht ↦ ?_⟩
  have hen := finiteAcousticDisk_commuted_weighted_energy (a := a) (b := b) (J := J)
    (H := fun _ ↦ (-1 : ℝ)) contDiff_const (height := fun _ : X ↦ (0 : ℝ)) continuous_const
    (hx := fun _ _ ↦ (0 : ℝ)) (fun _ ↦ continuous_const) (fun _ _ _ ↦ hasDerivAt_const _ _)
    (ρ := fun _ ↦ (1 : ℝ)) (β := fun _ _ ↦ (0 : ℝ)) continuous_const (fun _ ↦ zero_le_one)
    (fun _ ↦ continuous_const) (fun _ _ _ ↦ by simpa using hasDerivAt_const _ (1 : ℝ))
    (A := fun s ↦ (C s).1) (S := S) (R := Rs) (u := U)
    (v := W (mixedSpace v) (mixedTime v + 1)) (ux := fun j ↦ W (j :: mixedSpace v) (mixedTime v))
    (f := f') hAc hAtc hUc hWc hAd hUd hSx hUx hsym
    (fun s hs x ↦ (add_sub_cancel (Matrix.of (Rs s x) *ᵥ U s x)
      (Matrix.of ((C s).1 x) *ᵥ W (mixedSpace v) (mixedTime v + 1) s x +
        (∑ j, Matrix.of (S j s x) *ᵥ W (j :: mixedSpace v) (mixedTime v) s x))).symm)
    (fun s hs x hx z ↦ by simp) 1 ht
  simp only [hχ, one_mul, zero_mul, add_zero] at hen
  have hQ (x : X) : finiteAcousticDiskDensity (At t x) (U t x) +
      (∑ j, finiteAcousticDiskDensity (Sx j t x) (U t x)) +
      2 * finiteAcousticDiskDensity (Rs t x) (U t x) + 2 * (U t x ⬝ᵥ f' t x) =
      finiteAcousticDiskDensity (A [none] t x) (U t x) +
        (∑ j, finiteAcousticDiskDensity (T j [some j] t x) (U t x)) +
        2 * finiteAcousticDiskDensity (outgoingScaleMat θ (R [] t x)) (U t x) +
        2 * (U t x ⬝ᵥ (ω lam tau v • mixedSource A (fun p s y ↦ outgoingScaleMat θ (R p s y)) T
          (fun p s y ↦ outgoingScaleVec θ (f p s y))
          (fun p s y ↦ outgoingScaleVec θ (mixedJet 1 G p s y)) v t x)) := by
    have hRs : Rs t x = outgoingScaleMat θ (R [] t x) := by
      rw [(hread t (Ioo_subset_Icc_self ht) x).2.2]
      rfl
    rw [hAt t ht x, hf' t ht x, hRs]
    simp_rw [hSx' t ht]
  have hQc : Continuous (fun x ↦ finiteAcousticDiskDensity (At t x) (U t x) +
      (∑ j, finiteAcousticDiskDensity (Sx j t x) (U t x)) +
      2 * finiteAcousticDiskDensity (Rs t x) (U t x) + 2 * (U t x ⬝ᵥ f' t x)) := by
    have hd (M : C(X, Mat)) : Continuous (fun x ↦ finiteAcousticDiskDensity (M x) (U t x)) :=
      hdens.comp (M.continuous.prodMk (U t).continuous)
    have huf : Continuous (fun x ↦ U t x ⬝ᵥ f' t x) := by
      simp only [dotProduct]
      fun_prop
    exact (((hd _).add (continuous_finsetSum _ fun j _ ↦ hd _)).add
      (continuous_const.mul (hd _))).add (continuous_const.mul huf)
  simp_rw [hQ] at hen hQc
  exact ⟨hQc, hen⟩

end Evolution

end NLW
