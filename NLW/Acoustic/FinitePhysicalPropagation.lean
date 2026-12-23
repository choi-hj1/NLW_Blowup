module

public import NLW.Acoustic.FinitePhysicalReach
import all NLW.Acoustic.FiniteNonlinearOverlap
import all NLW.Acoustic.FiniteNonlinearUniqueness
import all NLW.Acoustic.FiniteNonlinearEvolution
import all NLW.Acoustic.FiniteNonlinearCauchy
import all NLW.Acoustic.FiniteNonlinearTrace
import all NLW.Acoustic.ShiftedWordLimitAssembly
import all NLW.Acoustic.AcousticOverlapEnergy
import all NLW.Acoustic.TorusSphereProjectionSobolev

public section

namespace NLW

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff InnerProductSpace Matrix NNReal Topology

local notation "X" => OuterTorus × UnitSphere
local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ
local notation "mult" => continuousMatrixMultiplier (ν := outerTransverseMeasure)
local notation "flow" => finiteAcousticTangentialFlow

local instance : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

/-- Local uniqueness on the cap shrunk by a prescribed displacement. The
pointwise flux condition uses the actual coefficients of the first evolution
and is required only on the original cap. -/
theorem finiteAcousticLocalEvolution_eq_on_shrinking_cap_variableSpeed
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ J : ℝ) (Ω : ℝ × ℝ)
    {a b c₁ c₂ R R₀ : ℝ} (hab : a ≤ b) (hc : 0 < c₁) (hR : R < R₀)
    (pole : UnitSphere) {k : ℕ} (hk : 1 ≤ k)
    {B₁ B₂ : ℝ → C(X, FiniteAcousticBackground)} (hB₁ : ContDiff ℝ 1 B₁)
    {Bx : Letter → ℝ → C(X, FiniteAcousticBackground)}
    (hBxc : ∀ j, ContinuousOn (Bx j) (Icc a b))
    (hBx : ∀ t ∈ Icc a b, ∀ j, HasDerivAt (fun s => (B₁ t).comp (flow J j s)) (Bx j t) 0)
    {g₁ g₂ : C(X, Vec)} {G₁ G₂ : List Letter → ℝ → C(X, Vec)} {V₁ V₂ : ℝ → C(X, Vec)}
    (h₁ : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B₁ a b c₁ k g₁ G₁ V₁)
    (h₂ : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B₂ a b c₂ k g₂ G₂ V₂)
    (hcompat : ∀ t ∈ Icc a b, ∀ x : X, acousticChordSq pole x < R₀ →
      (B₁ t x, G₂ [] t x) ∈ finiteAcousticPointDomain mode ε α ℓ γ ∧
        finiteAcousticPointCoefficients mode ε α ℓ δ γ (B₁ t x, G₂ [] t x) =
          finiteAcousticPointCoefficients mode ε α ℓ δ γ (B₂ t x, G₂ [] t x))
    (D σ : ℝ → ℝ) (hD_initial : D a = 0)
    (hD_nonneg : ∀ t ∈ Icc a b, 0 ≤ D t)
    (hD_deriv : ∀ t ∈ Icc a b, HasDerivAt D (σ t) t)
    (q : Letter → ℝ → C(X, ℝ))
    (hqc : ∀ j, Continuous (fun p : ℝ × X => q j p.1 p.2))
    (hq : ∀ j s x, HasDerivAt (fun r => acousticChordSq pole (flow J j r x)) (q j s x) s)
    (hspeed : ∀ t ∈ Ioo a b, ∀ x : X, acousticChordSq pole x + D t < R → ∀ z : Vec,
      let Ct := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ
        ((B₁ t).prodMk (G₁ [] t))
      0 ≤ z ⬝ᵥ (Matrix.of
        (σ t • Ct.1 x + ∑ j, q j 0 x • finiteAcousticGeneratorFlux Ω Ct.2.1 j x) *ᵥ z))
    (hinit : ∀ x : X, acousticChordSq pole x < R₀ → g₁ x = g₂ x) :
    ∀ t ∈ Icc a b, ∀ x : X,
      acousticChordSq pole x + D t < R → G₁ [] t x = G₂ [] t x := by
  let I := Icc a b
  let u := G₁ []
  let v := G₂ []
  let ux (j : Letter) := G₁ [j]
  let vx (j : Letter) := G₂ [j]
  let P (w : ℝ → C(X, Vec)) (t : ℝ) := (B₁ t).prodMk (w t)
  let C (t : ℝ) := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ (P u t)
  let C₂ (t : ℝ) := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B₂ t).prodMk (v t))
  have hu := h₁.2.2.1 [] (Nat.zero_le _)
  have hv := h₂.2.2.1 [] (Nat.zero_le _)
  have hut (t : ℝ) (ht : t ∈ I) := (h₁.2.2.2.2 t ht).1
  have hvt (t : ℝ) (ht : t ∈ I) := (h₂.2.2.2.2 t ht).1
  have hux (t : ℝ) (ht : t ∈ I) (j : Letter) :
      HasDerivAt (fun s => (u t).comp (flow J j s)) (ux j t) 0 := by
    simpa only [finiteAcousticTangentialFlow_zero, ContinuousMap.comp_id] using
      h₁.2.2.2.1 t ht [] (show 0 < k by omega) j 0
  have hvx (t : ℝ) (ht : t ∈ I) (j : Letter) :
      HasDerivAt (fun s => (v t).comp (flow J j s)) (vx j t) 0 := by
    simpa only [finiteAcousticTangentialFlow_zero, ContinuousMap.comp_id] using
      h₂.2.2.2.1 t ht [] (show 0 < k by omega) j 0
  have hPc (w : ℝ → C(X, Vec)) (hw : ContinuousOn w I) : ContinuousOn (P w) I :=
    section_pair_continuousOn hB₁.continuous.continuousOn hw
  have hpu (t : ℝ) (ht : t ∈ I) (x : X) :
      P u t x ∈ finiteAcousticPointDomain mode ε α ℓ γ := ((h₁.2.2.2.2 t ht).2 x).1
  have hpv (t : ℝ) (ht : t ∈ I) (x : X) :
      ((B₂ t).prodMk (v t)) x ∈ finiteAcousticPointDomain mode ε α ℓ γ := ((h₂.2.2.2.2 t ht).2 x).1
  let cap := {y : I × X | acousticChordSq pole y.2 ≤ R}
  have hcap : IsCompact cap :=
    (isClosed_le ((acousticChordSq pole).continuous.comp continuous_snd) continuous_const).isCompact
  let p (w : ℝ → C(X, Vec)) (y : I × X) : FiniteAcousticPoint := P w y.1 y.2
  have hpc (w : ℝ → C(X, Vec)) (hw : ContinuousOn w I) : Continuous (p w) :=
    continuous_section_eval (hPc w hw)
  let K := range (p u) ∪ p v '' cap
  have hK : IsCompact K := (isCompact_range (hpc u hu)).union (hcap.image (hpc v hv))
  have hKU : K ⊆ finiteAcousticPointDomain mode ε α ℓ γ := by
    rintro _ (⟨⟨t, x⟩, rfl⟩ | ⟨⟨t, x⟩, hx, rfl⟩)
    · exact hpu t t.property x
    · exact (hcompat t t.property x (lt_of_le_of_lt (show acousticChordSq pole x ≤ R from hx) hR)).1
  obtain ⟨N, _, hKN, F₀, hF₀, hFN⟩ := exists_smooth_eqOn_open_near_compact
    (isOpen_finiteAcousticPointDomain mode hε α ℓ γ) hK hKU
    (contDiffOn_finiteAcousticPointCoefficients mode hε α ℓ δ γ)
  have hFu₀ (t : ℝ) (ht : t ∈ I) (x : X) :
      F₀ (P u t x) = ((C t).1 x, fun j => (C t).2.1 j x, (C t).2.2.1 x, (C t).2.2.2 x) := by
    have he : P u t x ∈ K := Or.inl (mem_range_self (f := p u) (⟨t, ht⟩, x))
    exact (hFN (hKN he)).trans
      (finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ (P u t) (hpu t ht) x).symm
  have hFv₀ (t : ℝ) (ht : t ∈ I) (x : X) (hx : acousticChordSq pole x ≤ R) :
      F₀ (P v t x) = ((C₂ t).1 x, fun j => (C₂ t).2.1 j x, (C₂ t).2.2.1 x, (C₂ t).2.2.2 x) := by
    have hkv : P v t x ∈ K := Or.inr (mem_image_of_mem (p v) (show (⟨t, ht⟩, x) ∈ cap from hx))
    exact ((hFN (hKN hkv)).trans (hcompat t ht x (hx.trans_lt hR)).2).trans
      (finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ
        ((B₂ t).prodMk (v t)) (hpv t ht) x).symm
  let s₁ (t : ℝ) := finiteAcousticGeneratorFlux Ω (C t).2.1
  let s₂ (t : ℝ) := finiteAcousticGeneratorFlux Ω (C₂ t).2.1
  let F := expandAcousticPointCoefficients Ω ∘ F₀
  have hF₁ : ContDiff ℝ 1 F := (contDiff_expandAcousticPointCoefficients Ω).comp (hF₀.of_le (by simp))
  have hFu (t : ℝ) (ht : t ∈ I) (x : X) :
      F (P u t x) = ((C t).1 x, fun j => s₁ t j x, (C t).2.2.1 x, (C t).2.2.2 x) := by
    change expandAcousticPointCoefficients Ω (F₀ (P u t x)) = _
    rw [hFu₀ t ht x]
    exact expandAcousticPointCoefficients_readback Ω (C t) x
  have hFv (t : ℝ) (ht : t ∈ I) (x : X) (hx : acousticChordSq pole x ≤ R) :
      F (P v t x) = ((C₂ t).1 x, fun j => s₂ t j x, (C₂ t).2.2.1 x, (C₂ t).2.2.2 x) := by
    change expandAcousticPointCoefficients Ω (F₀ (P v t x)) = _
    rw [hFv₀ t ht x hx]
    exact expandAcousticPointCoefficients_readback Ω (C₂ t) x
  let pt (t : ℝ) := (deriv B₁ t).prodMk (V₁ t)
  let px (j : Letter) (t : ℝ) := (Bx j t).prodMk (ux j t)
  have hpt (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt (P u) (pt t) t :=
    section_pair_derivative (hB₁.differentiable one_ne_zero t).hasDerivAt
      ((hut t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  have hpx (t : ℝ) (ht : t ∈ I) (j : Letter) :
      HasDerivAt (fun s => (P u t).comp (flow J j s)) (px j t) 0 :=
    section_pair_derivative (hBx t ht j) (hux t ht j)
  obtain ⟨A, A', S, S', M, B, hA, hS, hAc, hAd, hSd, hM, hB, hAb, hSb⟩ :=
    coefficient_operators hF₁ (hPc u hu) hpt hpx
      (section_pair_continuousOn (hB₁.continuous_deriv le_rfl).continuousOn h₁.2.1)
      (fun j => section_pair_continuousOn (hBxc j) (h₁.2.2.1 [j] hk))
      (fun t ht x => congrArg Prod.fst (hFu t ht x))
      (fun t ht j x => congrArg (fun z : GeneratorCoefficients => z.2.1 j) (hFu t ht x))
  let rest (w : ℝ → C(X, Vec)) (y : I × X) :
      FiniteAcousticPoint × (Vec × (Letter → Vec)) :=
    (P w y.1 y.2, V₂ y.1 y.2, fun j => vx j y.1 y.2)
  have hrest (w : ℝ → C(X, Vec)) (hw : ContinuousOn w I) : Continuous (rest w) :=
    (hpc w hw).prodMk ((continuous_section_eval h₂.2.1).prodMk
      (continuous_pi fun j => continuous_section_eval (h₂.2.2.1 [j] hk)))
  let K' := range (rest u) ∪ range (rest v)
  have hK' : IsCompact K' := (isCompact_range (hrest u hu)).union (isCompact_range (hrest v hv))
  have hrC : Continuous (point_residual F) := (contDiff_point_residual hF₁).continuous
  have hloc : LocallyLipschitzOn K' (point_residual F) := by
    intro x _
    obtain ⟨L, Z, hZ, hLip⟩ := ((contDiff_point_residual hF₁).contDiffAt
      (x := x)).exists_lipschitzOnWith
    exact ⟨L, Z, mem_nhdsWithin_of_mem_nhds hZ, hLip⟩
  obtain ⟨L, hLip⟩ := hloc.exists_lipschitzOnWith_of_compact hK'
  let r (t : ℝ) : C(X, Vec) :=
    ⟨fun x => point_residual F (P u t x, V₂ t x, fun j => vx j t x) -
      point_residual F (P v t x, V₂ t x, fun j => vx j t x),
      (hrC.comp ((P u t).continuous.prodMk ((V₂ t).continuous.prodMk
        (continuous_pi fun j => (vx j t).continuous)))).sub
      (hrC.comp ((P v t).continuous.prodMk ((V₂ t).continuous.prodMk
        (continuous_pi fun j => (vx j t).continuous))))⟩
  have hr (t : ℝ) (ht : t ∈ I) (x : X) : ‖r t x‖ ≤ (L : ℝ) * ‖(u t - v t) x‖ := by
    let y : I × X := (⟨t, ht⟩, x)
    have hl := hLip.dist_le_mul (x := rest u y) (y := rest v y)
      (Or.inl (mem_range_self y)) (Or.inr (mem_range_self y))
    change dist (point_residual F (rest u y)) (point_residual F (rest v y)) ≤ (L : ℝ) *
      dist ((B₁ t x, u t x), V₂ t x, fun j => vx j t x)
        ((B₁ t x, v t x), V₂ t x, fun j => vx j t x) at hl
    rw [dist_eq_norm, Prod.dist_eq, Prod.dist_eq, dist_self, dist_self,
      max_eq_right dist_nonneg, max_eq_left dist_nonneg, dist_eq_norm] at hl
    exact hl
  have heq (t : ℝ) (ht : t ∈ I) (x : X) (hx : acousticChordSq pole x < R) :
      Matrix.of ((C t).1 x) *ᵥ (V₁ t - V₂ t) x +
        ∑ j, Matrix.of (s₁ t j x) *ᵥ (ux j t - vx j t) x = r t x := by
    change _ = point_residual F (P u t x, V₂ t x, fun j => vx j t x) -
      point_residual F (P v t x, V₂ t x, fun j => vx j t x)
    have huE := ((h₁.2.2.2.2 t ht).2 x).2.2
    have hvE := ((h₂.2.2.2.2 t ht).2 x).2.2
    change Matrix.of ((C t).1 x) *ᵥ V₁ t x +
      (∑ j, Matrix.of ((C t).2.1 j x) *ᵥ finiteAcousticClockDirections Ω (fun i => ux i t x) j) =
      Matrix.of ((C t).2.2.1 x) *ᵥ u t x + (C t).2.2.2 x at huE
    change Matrix.of ((C₂ t).1 x) *ᵥ V₂ t x +
      (∑ j, Matrix.of ((C₂ t).2.1 j x) *ᵥ finiteAcousticClockDirections Ω (fun i => vx i t x) j) =
      Matrix.of ((C₂ t).2.2.1 x) *ᵥ v t x + (C₂ t).2.2.2 x at hvE
    rw [sum_physicalFlux_eq_generator Ω _ (fun i => ux i t x) x] at huE
    rw [sum_physicalFlux_eq_generator Ω _ (fun i => vx i t x) x] at hvE
    simp only [point_residual, hFu t ht x, hFv t ht x hx.le, sub_apply, Matrix.mulVec_sub,
      Finset.sum_sub_distrib]
    change _ = (Matrix.of ((C t).2.2.1 x) *ᵥ u t x + (C t).2.2.2 x -
        (Matrix.of ((C t).1 x) *ᵥ V₂ t x + ∑ j, Matrix.of (s₁ t j x) *ᵥ vx j t x)) -
      (Matrix.of ((C₂ t).2.2.1 x) *ᵥ v t x + (C₂ t).2.2.2 x -
        (Matrix.of ((C₂ t).1 x) *ᵥ V₂ t x + ∑ j, Matrix.of (s₂ t j x) *ᵥ vx j t x))
    rw [← huE, ← hvE]
    abel
  have hMass (t : ℝ) (ht : t ∈ I) (x : X) (z : Vec) :
      c₁ * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of ((C t).1 x) *ᵥ z) := ((h₁.2.2.2.2 t ht).2 x).2.1 z
  have hcoer (t : ℝ) (ht : t ∈ I) (z : H) : c₁ * ‖z‖ ^ 2 ≤ inner ℝ z (mult (C t).1 z) := by
    apply finiteAcousticSectionCoefficientsOfPoint_coercive mode hε α ℓ δ γ (P u t) (hpu t ht)
    intro x y
    rw [← congrArg Prod.fst (finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ
      (P u t) (hpu t ht) x)]
    exact hMass t ht x y
  have hms (t : ℝ) (ht : t ∈ I) := actual_section_symmetry mode hε α ℓ δ γ Ω (P u t) (hpu t ht)
  have huniq := chordCutoff_hilbert_variableSpeed pole hab hc hM hB L.coe_nonneg
    D σ hD_initial hD_nonneg hD_deriv q hqc hq
    (fun t => u t - v t) (fun t => V₁ t - V₂ t) r (fun j t => ux j t - vx j t)
    (fun t => (C t).1) (fun j t => s₁ t j) A' S' (hu.sub hv)
    (hAc.congr fun t ht => (hA t ht).symm)
    (fun t ht => ((hut t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).sub
      ((hvt t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)))
    (fun t ht => (hAd t ht).congr_of_eventuallyEq
      (mem_of_superset (Icc_mem_nhds ht.1 ht.2) fun s hs => (hA s hs).symm))
    hcoer (fun t ht => (hms t (Ioo_subset_Icc_self ht)).1)
    (fun t ht => (hms t (Ioo_subset_Icc_self ht)).2)
    (fun t ht j => hS t (Ioo_subset_Icc_self ht) j ▸ hSd t (Ioo_subset_Icc_self ht) j)
    (fun t ht j => (hux t (Ioo_subset_Icc_self ht) j).sub (hvx t (Ioo_subset_Icc_self ht) j))
    (fun t ht => hAb t (Ioo_subset_Icc_self ht))
    (fun t ht => hSb t (Ioo_subset_Icc_self ht))
    (fun t ht x hx => heq t (Ioo_subset_Icc_self ht) x hx)
    (fun t ht x _ => hr t (Ioo_subset_Icc_self ht) x)
    (fun t ht x hx z => hspeed t ht x hx z)
    (fun x hx => by
      change (G₁ [] a - G₂ [] a) x = 0
      rw [h₁.1, h₂.1, sub_apply, hinit x (hx.trans hR), sub_self])
  exact fun t ht x hx => sub_eq_zero.mp (huniq t ht x hx)

end NLW
