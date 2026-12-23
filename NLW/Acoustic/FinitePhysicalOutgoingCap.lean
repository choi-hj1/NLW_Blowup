module

public import NLW.Acoustic.FinitePhysicalRadius
public import NLW.Acoustic.FinitePhysicalFluxBound
import all NLW.Acoustic.FiniteNonlinearGalerkin
import all NLW.Acoustic.FiniteClock
import all NLW.Acoustic.FiniteNonlinearCompactness

public section

namespace NLW

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff InnerProductSpace Matrix NNReal Topology

local notation "X" => OuterTorus × UnitSphere
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ

local instance : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

private theorem section_mass_add_generator_flux
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ : ℝ) (p : C(X, FiniteAcousticPoint))
    (hp : ∀ x, p x ∈ finiteAcousticPointDomain mode ε α ℓ γ)
    (x : X) (Ω : ℝ × ℝ) (ξ : Letter → ℝ)
    (hphase : ∀ i : Fin 2, ξ (.inl i) = 0) (w : ℝ) :
    let P := acousticOuterPhysicalSignedPrincipal mode ε (p x).speed α ℓ
      (p x).height (finiteAcousticPointJet mode ε γ (p x))
      (p x).shear (Matrix.of (p x).frame)
    let M := finiteGraphComplete (shiftedRotationKernel (p x).sphere) P.2.2
    let Ct := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ p
    Matrix.of (w • Ct.1 x + ∑ j, ξ j • finiteAcousticGeneratorFlux Ω Ct.2.1 j x) =
      w • finiteGraphOverlapMass mode ε (p x).speed P.1 P.2.1 M +
        ∑ j, ξ j • finiteAcousticGeneratorFlux Ω
          (finiteGraphOverlapFlux mode ε (p x).speed P.1 P.2.1 M) j := by
  intro P M Ct
  have he := finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ p hp x
  have hm : Ct.1 x = finiteGraphOverlapMass mode ε (p x).speed P.1 P.2.1 M :=
    congrArg Prod.fst he
  have hf (j : Fin 4) :
      Ct.2.1 j x = finiteGraphOverlapFlux mode ε (p x).speed P.1 P.2.1 M j :=
    congrFun (congrArg Prod.fst (congrArg Prod.snd he)) j
  have hg (j : Letter) :
      ξ j • finiteAcousticGeneratorFlux Ω Ct.2.1 j x =
        ξ j • finiteAcousticGeneratorFlux Ω
          (finiteGraphOverlapFlux mode ε (p x).speed P.1 P.2.1 M) j := by
    cases j with
    | inl i => simp only [hphase i, zero_smul] <;> rfl
    | inr i => simp only [finiteAcousticGeneratorFlux_inr, hf] <;> rfl
  simp only [hm, hg] <;>
    ext i j <;>
    simp only [Matrix.of_apply, Matrix.sum_apply, Finset.sum_apply,
      Pi.smul_apply, Matrix.smul_apply, Pi.add_apply, Matrix.add_apply] <;>
    rfl

/-- Local uniqueness on the physical cap shrinking by the outgoing reach. -/
theorem finiteAcousticLocalEvolution_eq_on_shrinking_physical_cap_outgoingReach
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : 0 < ε)
    (α ℓ δ γ J : ℝ) (Ω : ℝ × ℝ) (hJ : 0 < J)
    {Rstart K C b c₁ c₂ R R₀ : ℝ}
    (hRstart : 0 < Rstart) (hC : 0 ≤ C) (hK : 16 ≤ K) (hKC : 3 * C ≤ K)
    (hab : ε ^ 2 * Rstart ≤ b) (hc : 0 < c₁)
    (hR : 0 < R) (hR₀ : (R / J) ^ 2 < R₀)
    (pole : UnitSphere) {k : ℕ} (hk : 1 ≤ k)
    {B₁ B₂ : ℝ → C(X, FiniteAcousticBackground)} (hB₁ : ContDiff ℝ 1 B₁)
    {Bx : Letter → ℝ → C(X, FiniteAcousticBackground)}
    (hBxc : ∀ j, ContinuousOn (Bx j) (Icc (ε ^ 2 * Rstart) b))
    (hBx : ∀ t ∈ Icc (ε ^ 2 * Rstart) b, ∀ j,
      HasDerivAt (fun s => (B₁ t).comp (finiteAcousticTangentialFlow J j s)) (Bx j t) 0)
    {g₁ g₂ : C(X, Vec)} {G₁ G₂ : List Letter → ℝ → C(X, Vec)}
    {V₁ V₂ : ℝ → C(X, Vec)}
    (h₁ : FiniteAcousticLocalEvolution mode (ne_of_gt hε) α ℓ δ γ J Ω B₁
      (ε ^ 2 * Rstart) b c₁ k g₁ G₁ V₁)
    (h₂ : FiniteAcousticLocalEvolution mode (ne_of_gt hε) α ℓ δ γ J Ω B₂
      (ε ^ 2 * Rstart) b c₂ k g₂ G₂ V₂)
    (hcompat : ∀ t ∈ Icc (ε ^ 2 * Rstart) b, ∀ x : X, acousticChordSq pole x < R₀ →
      (B₁ t x, G₂ [] t x) ∈ finiteAcousticPointDomain mode ε α ℓ γ ∧
        finiteAcousticPointCoefficients mode ε α ℓ δ γ (B₁ t x, G₂ [] t x) =
          finiteAcousticPointCoefficients mode ε α ℓ δ γ (B₂ t x, G₂ [] t x))
    (hd_le : ∀ t ∈ Icc (ε ^ 2 * Rstart) b, outgoingReach K ε Rstart t ≤ R)
    (hprincipal : ∀ t ∈ Ioo (ε ^ 2 * Rstart) b, ∀ x : X,
      acousticChordSq pole x < ((R - outgoingReach K ε Rstart t) / J) ^ 2 →
        let p : FiniteAcousticPoint := (B₁ t x, G₁ [] t x)
        let P := acousticOuterPhysicalSignedPrincipal mode ε p.speed α ℓ p.height
          (finiteAcousticPointJet mode ε γ p) p.shear (Matrix.of p.frame)
        let M := finiteGraphComplete (shiftedRotationKernel p.sphere) P.2.2
        let N := finiteGraphModifiedMatrix ε (mode.eta ε) P.1 (mode.b ε p.speed) P.2.1 M
        t / 3 ≤ P.1 ∧ |mode.b ε p.speed| ≤ 2 ∧ N.IsSymm ∧
          (∀ y : Fin 4 → ℝ, 0 ≤ y ⬝ᵥ (N *ᵥ y)) ∧
          (∀ u : Fin 3 → ℝ,
            (Fin.cases 0 u) ⬝ᵥ (N *ᵥ Fin.cases 0 u) ≤ 4 * ∑ i : Fin 3, u i ^ 2) ∧
          (∀ u : Fin 3 → ℝ,
            |∑ i : Fin 3, u i * P.2.1 i.succ| ≤
              C * ε * Real.sqrt (∑ i : Fin 3, u i ^ 2)))
    (hinit : ∀ x : X, acousticChordSq pole x < R₀ → g₁ x = g₂ x) :
    ∀ t ∈ Icc (ε ^ 2 * Rstart) b, ∀ x : X,
      acousticChordSq pole x < ((R - outgoingReach K ε Rstart t) / J) ^ 2 →
        G₁ [] t x = G₂ [] t x := by
  have ha : 0 < ε ^ 2 * Rstart := mul_pos (pow_pos hε 2) hRstart
  refine finiteAcousticLocalEvolution_eq_on_shrinking_physical_cap_variableSpeed
    mode (ne_of_gt hε) α ℓ δ γ J Ω hJ hab hc hR hR₀ pole hk hB₁ hBxc hBx h₁ h₂
    hcompat (outgoingReach K ε Rstart) (outgoingReachSpeed K ε) ?_ ?_ ?_ ?_ hinit
  · simp only [outgoingReach, div_self (ne_of_gt ha), Real.log_one, sub_self,
      mul_zero, add_zero]
  · intro t ht
    exact ⟨outgoingReach_nonneg ((show (0 : ℝ) ≤ 16 from by norm_num).trans hK)
      hε hRstart ht.1, hd_le t ht⟩
  · intro t ht
    exact hasDerivAt_outgoingReach hε hRstart (ha.trans_le ht.1)
  · intro t ht x
    dsimp only
    intro hx ξ hphase hξ z
    have htcc : t ∈ Icc (ε ^ 2 * Rstart) b := ⟨ht.1.le, ht.2.le⟩
    let r := (R - outgoingReach K ε Rstart t) / J
    have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr (hd_le t htcc)) hJ.le
    have hrad : 0 ≤ 2 * r / J := div_nonneg (mul_nonneg zero_le_two hr) hJ.le
    let p : C(X, FiniteAcousticPoint) := (B₁ t).prodMk (G₁ [] t)
    have hp (y : X) : p y ∈ finiteAcousticPointDomain mode ε α ℓ γ :=
      ((h₁.2.2.2.2 t htcc).2 y).1
    let P := acousticOuterPhysicalSignedPrincipal mode ε (p x).speed α ℓ
      (p x).height (finiteAcousticPointJet mode ε γ (p x))
      (p x).shear (Matrix.of (p x).frame)
    let M := finiteGraphComplete (shiftedRotationKernel (p x).sphere) P.2.2
    let N := finiteGraphModifiedMatrix ε (mode.eta ε) P.1 (mode.b ε (p x).speed) P.2.1 M
    have hbounds :
        t / 3 ≤ P.1 ∧ |mode.b ε (p x).speed| ≤ 2 ∧ N.IsSymm ∧
          (∀ y : Fin 4 → ℝ, 0 ≤ y ⬝ᵥ (N *ᵥ y)) ∧
          (∀ u : Fin 3 → ℝ,
            (Fin.cases 0 u) ⬝ᵥ (N *ᵥ Fin.cases 0 u) ≤ 4 * ∑ i : Fin 3, u i ^ 2) ∧
          (∀ u : Fin 3 → ℝ,
            |∑ i : Fin 3, u i * P.2.1 i.succ| ≤
              C * ε * Real.sqrt (∑ i : Fin 3, u i ^ 2)) :=
      hprincipal t ht x hx
    obtain ⟨hA, hb, hsymm, hnonneg, hang, hT⟩ := hbounds
    let Ct := finiteAcousticSectionCoefficientsOfPoint mode (ne_of_gt hε) α ℓ δ γ p
    change 0 ≤ z ⬝ᵥ (Matrix.of
      ((2 * r / J * outgoingReachSpeed K ε t) • Ct.1 x +
        ∑ j, ξ j • finiteAcousticGeneratorFlux Ω Ct.2.1 j x) *ᵥ z)
    rw [section_mass_add_generator_flux mode (ne_of_gt hε) α ℓ δ γ p hp x Ω ξ
      hphase (2 * r / J * outgoingReachSpeed K ε t)]
    exact finite_graph_overlap_mass_add_generator_flux_nonneg mode t ε (p x).speed
      P.1 (2 * r / J) C K P.2.1 M (ha.trans ht.1) hA hε.le hrad hC hb hK hKC
      z Ω ξ hphase hξ hsymm hnonneg hang hT

end NLW
