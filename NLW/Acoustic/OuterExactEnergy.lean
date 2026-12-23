module

public import NLW.Acoustic.BaseFamilyOuterPrefixEnergy
import all NLW.Acoustic.BaseFamilyOuterPrefixEnergy
import all NLW.Acoustic.BaseFamilyOuterPrefixSource
import all NLW.Acoustic.BaseFamilyOuterPrefixScaling
import all NLW.Acoustic.FinitePhysicalMixedTame
import all NLW.Acoustic.FinitePhysicalMixedWords
import all NLW.Acoustic.FinitePhysicalDiskEnergy
import all NLW.Acoustic.FiniteNonlinearUniqueness
import NLW.Acoustic.FinitePhysicalCommutedWeighted

/-! # Localized energies of weighted mixed words

Section 6.2, the energy `E` in Step 3 of the proof of Proposition 6.3. A differential energy
inequality for one weighted mixed word on the whole torus times the sphere, integrated against a
nonnegative stationary weight. Integration by parts puts the logarithmic slope of the weight on the
fluxes. There is no other boundary contribution.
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

local instance instCompactSpaceUnitSphereOuterExactEnergy : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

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

/-- Section 6.2: the energy of one weighted mixed word of length at most `k - 1`, localized by a
nonnegative stationary weight `ϱ` with logarithmic slopes `β` along the tangential letters. At
interior times the energy is differentiable and its derivative is at most `∫ ϱ Q`: the bulk `Q` is
read from the mixed jets of the coefficients, and the weight adds only its slope times the fluxes.
Only the inequality is stated. -/
theorem FiniteAcousticLocalEvolution.outerExact_word_energy (hab : a < b)
    {ϱ : C(X, ℝ)} {β : L → C(X, ℝ)} (hϱ : ∀ x, 0 ≤ ϱ x)
    (hϱd : ∀ j s x, HasDerivAt (fun r ↦ ϱ (flow J j r x))
      (ϱ (flow J j s x) * β j (flow J j s x)) s)
    {A R : Jet Mat} {T : L → Jet Mat} {f : Jet Vec}
    (h : EvolutionCoefficientJets mode hε α ℓ δ γ J Ω B a b k G A R T f)
    {θ : ℝ} (hθ : 0 < θ) (lam tau : ℝ) (v : List MixedLetter) (hv : v.length + 1 ≤ k) :
    let U := weightedMixedWord θ lam tau a b G v
    let E (s : ℝ) := ∫ x, ϱ x * finiteAcousticDiskDensity
      ((finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B s).prodMk (G [] s))).1 x)
      (U s x) ∂μ
    ContinuousOn U (Icc a b) ∧ ContinuousOn E (Icc a b) ∧ ∀ t ∈ Ioo a b,
      let Q (x : X) := finiteAcousticDiskDensity (A [none] t x) (U t x) +
        (∑ j, finiteAcousticDiskDensity (T j [some j] t x) (U t x)) +
        2 * finiteAcousticDiskDensity (outgoingScaleMat θ (R [] t x)) (U t x) +
        2 * (U t x ⬝ᵥ (ω lam tau v • mixedSource A (fun p s y ↦ outgoingScaleMat θ (R p s y)) T
          (fun p s y ↦ outgoingScaleVec θ (f p s y))
          (fun p s y ↦ outgoingScaleVec θ (mixedJet 1 G p s y)) v t x)) +
        ∑ j, β j x * finiteAcousticDiskDensity (T j [] t x) (U t x)
      Continuous Q ∧ HasDerivAt E (deriv E t) t ∧ deriv E t ≤ ∫ x, ϱ x * Q x ∂μ := by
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
    have he : ContinuousOn (uncurry fun s x ↦ ϱ x * finiteAcousticDiskDensity ((C s).1 x) (U s x))
        (Icc a b ×ˢ (univ : Set X)) :=
      (ϱ.continuous.comp continuous_snd).continuousOn.mul
        (hdens.comp_continuousOn ((disk_continuousOn_eval hAc).prodMk (disk_continuousOn_eval hUc)))
    have h := disk_cutoff_continuousOn (H := fun _ ↦ (-1 : ℝ)) (height := fun _ : X ↦ (0 : ℝ))
      continuous_const continuous_const he 1
    simpa only [hχ, one_mul] using h
  refine ⟨hUc, hEc, fun t ht ↦ ?_⟩
  have hen := finiteAcousticDisk_commuted_weighted_energy (a := a) (b := b) (J := J)
    (H := fun _ ↦ (-1 : ℝ)) contDiff_const (height := fun _ : X ↦ (0 : ℝ)) continuous_const
    (hx := fun _ _ ↦ (0 : ℝ)) (fun _ ↦ continuous_const) (fun _ _ _ ↦ hasDerivAt_const _ _)
    (ρ := ϱ) (β := fun j ↦ β j) ϱ.continuous hϱ (fun j ↦ (β j).continuous) hϱd
    (A := fun s ↦ (C s).1) (S := S) (R := Rs) (u := U)
    (v := W (mixedSpace v) (mixedTime v + 1)) (ux := fun j ↦ W (j :: mixedSpace v) (mixedTime v))
    (f := f') hAc hAtc hUc hWc hAd hUd hSx hUx hsym
    (fun s hs x ↦ (add_sub_cancel (Matrix.of (Rs s x) *ᵥ U s x)
      (Matrix.of ((C s).1 x) *ᵥ W (mixedSpace v) (mixedTime v + 1) s x +
        (∑ j, Matrix.of (S j s x) *ᵥ W (j :: mixedSpace v) (mixedTime v) s x))).symm)
    (fun s hs x hx z ↦ by simp) 1 ht
  simp only [hχ, one_mul] at hen
  have hQ (x : X) : finiteAcousticDiskDensity (At t x) (U t x) +
      (∑ j, (finiteAcousticDiskDensity (Sx j t x) (U t x) +
        β j x * finiteAcousticDiskDensity (S j t x) (U t x))) +
      2 * finiteAcousticDiskDensity (Rs t x) (U t x) + 2 * (U t x ⬝ᵥ f' t x) =
      finiteAcousticDiskDensity (A [none] t x) (U t x) +
        (∑ j, finiteAcousticDiskDensity (T j [some j] t x) (U t x)) +
        2 * finiteAcousticDiskDensity (outgoingScaleMat θ (R [] t x)) (U t x) +
        2 * (U t x ⬝ᵥ (ω lam tau v • mixedSource A (fun p s y ↦ outgoingScaleMat θ (R p s y)) T
          (fun p s y ↦ outgoingScaleVec θ (f p s y))
          (fun p s y ↦ outgoingScaleVec θ (mixedJet 1 G p s y)) v t x)) +
        ∑ j, β j x * finiteAcousticDiskDensity (T j [] t x) (U t x) := by
    have hRs : Rs t x = outgoingScaleMat θ (R [] t x) := by
      rw [(hread t (Ioo_subset_Icc_self ht) x).2.2]
      rfl
    rw [hAt t ht x, hf' t ht x, hRs, Finset.sum_add_distrib]
    simp_rw [hSx' t ht, (hread t (Ioo_subset_Icc_self ht) x).2.1]
    ring
  have hQc : Continuous (fun x ↦ finiteAcousticDiskDensity (At t x) (U t x) +
      (∑ j, (finiteAcousticDiskDensity (Sx j t x) (U t x) +
        β j x * finiteAcousticDiskDensity (S j t x) (U t x))) +
      2 * finiteAcousticDiskDensity (Rs t x) (U t x) + 2 * (U t x ⬝ᵥ f' t x)) := by
    have hd (M : C(X, Mat)) : Continuous (fun x ↦ finiteAcousticDiskDensity (M x) (U t x)) :=
      hdens.comp (M.continuous.prodMk (U t).continuous)
    have huf : Continuous (fun x ↦ U t x ⬝ᵥ f' t x) := by
      simp only [dotProduct]
      fun_prop
    have hSc (j : L) : Continuous (fun x ↦ finiteAcousticDiskDensity (S j t x) (U t x)) :=
      hdens.comp ((S j t).continuous.prodMk (U t).continuous)
    exact (((hd _).add (continuous_finsetSum _ fun j _ ↦
      (hd _).add ((β j).continuous.mul (hSc j)))).add
      (continuous_const.mul (hd _))).add (continuous_const.mul huf)
  simp_rw [hQ] at hen hQc
  exact ⟨hQc, hen⟩

end Evolution

end NLW
