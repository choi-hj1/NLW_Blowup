module

public import NLW.Acoustic.FinitePhysicalOutgoingCap
public import NLW.Acoustic.FinitePhysicalDiskEnergy
import all NLW.Acoustic.FiniteNonlinearGalerkin
import all NLW.Acoustic.FiniteClock
import all NLW.Acoustic.FiniteNonlinearCompactness
import all NLW.Acoustic.FiniteTrialMultiplierDeriv
import all NLW.Acoustic.FiniteNonlinearCauchy
import all NLW.Acoustic.FinitePhysicalDiskEnergy

/-! # Finite propagation and localized energy on the outgoing caps

Section 4.4, Domains. The disk-energy theorem needs the inward normal speed of the disk to dominate
the actual normal symbol.  For the radius law `r(t) = (R - outgoingReach t) / J` of the chord caps,
taking the height `-acousticChordSq` and the threshold `-r(t)^2`, this is exactly the flux
inequality of the outgoing-cap module tested against the chord-gradient covector.  We conclude that
a solution with vanishing data and source on the cap vanishes on the shrinking caps.
-/

public section

namespace NLW

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff InnerProductSpace Matrix NNReal Topology

local notation "X" => OuterTorus × UnitSphere
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ
local notation "flow" => finiteAcousticTangentialFlow

local instance : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

private theorem reach_section_mass_add_generator_flux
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

/-- The flux inequality of the outgoing caps for a single evolution. -/
private theorem outgoingReach_flux_nonneg
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : 0 < ε)
    (α ℓ δ γ J : ℝ) (Ω : ℝ × ℝ) (pole : UnitSphere)
    {Rstart K C b c R : ℝ}
    (hRstart : 0 < Rstart) (hC : 0 ≤ C) (hK : 16 ≤ K) (hKC : 3 * C ≤ K)
    {k : ℕ} {B₁ : ℝ → C(X, FiniteAcousticBackground)}
    {g₁ : C(X, Vec)} {G₁ : List Letter → ℝ → C(X, Vec)} {V₁ : ℝ → C(X, Vec)}
    (h₁ : FiniteAcousticLocalEvolution mode (ne_of_gt hε) α ℓ δ γ J Ω B₁
      (ε ^ 2 * Rstart) b c k g₁ G₁ V₁)
    (hd_le : ∀ t ∈ Icc (ε ^ 2 * Rstart) b, outgoingReach K ε Rstart t ≤ R)
    (hJ : 0 < J)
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
              C * ε * Real.sqrt (∑ i : Fin 3, u i ^ 2))) :
    ∀ t ∈ Ioo (ε ^ 2 * Rstart) b, ∀ x : X,
      acousticChordSq pole x < ((R - outgoingReach K ε Rstart t) / J) ^ 2 →
        ∀ ξ : Letter → ℝ, (∀ i, ξ (.inl i) = 0) →
          (∑ i : Fin 3, (ξ (.inr i)) ^ 2) ≤
            (2 * ((R - outgoingReach K ε Rstart t) / J) / J) ^ 2 →
          ∀ z : Vec,
            let Ct := finiteAcousticSectionCoefficientsOfPoint mode (ne_of_gt hε) α ℓ δ γ
              ((B₁ t).prodMk (G₁ [] t))
            0 ≤ z ⬝ᵥ (Matrix.of
              ((2 * ((R - outgoingReach K ε Rstart t) / J) / J *
                  outgoingReachSpeed K ε t) • Ct.1 x +
                ∑ j, ξ j • finiteAcousticGeneratorFlux Ω Ct.2.1 j x) *ᵥ z) := by
  have ha : 0 < ε ^ 2 * Rstart := mul_pos (pow_pos hε 2) hRstart
  intro t ht x hx ξ hphase hξ z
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
  rw [reach_section_mass_add_generator_flux mode (ne_of_gt hε) α ℓ δ γ p hp x Ω ξ
    hphase (2 * r / J * outgoingReachSpeed K ε t)]
  exact finite_graph_overlap_mass_add_generator_flux_nonneg mode t ε (p x).speed
    P.1 (2 * r / J) C K P.2.1 M (ha.trans ht.1) hA hε.le hrad hC hb hK hKC
    z Ω ξ hphase hξ hsymm hnonneg hang hT

/-- A smooth positive time equal to `t` for `t ≥ a`. -/
private noncomputable def capSmoothTime (a t : ℝ) : ℝ :=
  a / 2 + Real.smoothTransition ((t - a / 2) / (a / 2)) * (t - a / 2)

private theorem capSmoothTime_contDiff (a : ℝ) : ContDiff ℝ ∞ (capSmoothTime a) :=
  contDiff_const.add ((Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)).mul (contDiff_id.sub contDiff_const))

private theorem capSmoothTime_pos {a : ℝ} (ha : 0 < a) (t : ℝ) : 0 < capSmoothTime a t := by
  unfold capSmoothTime
  have h2 : 0 < a / 2 := half_pos ha
  by_cases ht : a / 2 ≤ t
  · have := mul_nonneg (Real.smoothTransition.nonneg ((t - a / 2) / (a / 2)))
      (sub_nonneg.mpr ht)
    linarith only [this, h2]
  · have h0 : Real.smoothTransition ((t - a / 2) / (a / 2)) = 0 :=
      Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith only [ht]) h2.le)
    rw [h0, zero_mul, add_zero]
    exact h2

private theorem capSmoothTime_eq {a t : ℝ} (ha : 0 < a) (ht : a ≤ t) : capSmoothTime a t = t := by
  unfold capSmoothTime
  have h2 : 0 < a / 2 := half_pos ha
  have h1 : Real.smoothTransition ((t - a / 2) / (a / 2)) = 1 :=
    Real.smoothTransition.one_of_one_le
      ((one_le_div h2).mpr (by linarith only [ht]))
  rw [h1]
  ring

private theorem contDiffAt_outgoingReach {C ε R₀ s : ℝ} (hε : 0 < ε) (hR : 0 < R₀)
    (hs : 0 < s) : ContDiffAt ℝ 1 (outgoingReach C ε R₀) s := by
  have hc : ε ^ 2 * R₀ ≠ 0 := (mul_pos (pow_pos hε 2) hR).ne'
  have hlog : ContDiffAt ℝ 1 (fun s : ℝ => Real.log (s / (ε ^ 2 * R₀))) s :=
    (contDiffAt_id.div_const _).log (by simpa using div_ne_zero hs.ne' hc)
  have h : ContDiffAt ℝ 1 (fun s : ℝ => C * (Real.sqrt s - Real.sqrt (ε ^ 2 * R₀) +
      ε * Real.log (s / (ε ^ 2 * R₀)))) s :=
    contDiffAt_const.mul (((Real.contDiffAt_sqrt hs.ne').sub contDiffAt_const).add
      (contDiffAt_const.mul hlog))
  exact h

/-- The smoothed threshold `-r(t)^2` of the chord cap. -/
private noncomputable def capHeight (K ε Rstart R J t : ℝ) : ℝ :=
  -(((R - outgoingReach K ε Rstart (capSmoothTime (ε ^ 2 * Rstart) t)) / J) ^ 2)

private theorem capHeight_eq {K ε Rstart R J t : ℝ} (ha : 0 < ε ^ 2 * Rstart)
    (ht : ε ^ 2 * Rstart ≤ t) :
    capHeight K ε Rstart R J t = -(((R - outgoingReach K ε Rstart t) / J) ^ 2) := by
  unfold capHeight
  rw [capSmoothTime_eq ha ht]

private theorem capHeight_contDiff {K ε Rstart R J : ℝ} (hε : 0 < ε) (hRstart : 0 < Rstart) :
    ContDiff ℝ 1 (capHeight K ε Rstart R J) := by
  have ha : 0 < ε ^ 2 * Rstart := mul_pos (pow_pos hε 2) hRstart
  have hred : ContDiff ℝ 1 (fun t => outgoingReach K ε Rstart (capSmoothTime (ε ^ 2 * Rstart) t)) := by
    rw [contDiff_iff_contDiffAt]
    intro t
    exact (contDiffAt_outgoingReach hε hRstart (capSmoothTime_pos ha t)).comp t
      ((capSmoothTime_contDiff _).of_le (by simp)).contDiffAt
  exact (((contDiff_const.sub hred).div_const J).pow 2).neg

private theorem capHeight_deriv {K ε Rstart R J t : ℝ} (hε : 0 < ε) (hRstart : 0 < Rstart)
    (ht : ε ^ 2 * Rstart < t) :
    deriv (capHeight K ε Rstart R J) t =
      2 * ((R - outgoingReach K ε Rstart t) / J) / J * outgoingReachSpeed K ε t := by
  have ha : 0 < ε ^ 2 * Rstart := mul_pos (pow_pos hε 2) hRstart
  have hd := hasDerivAt_outgoingReach (C := K) hε hRstart (ha.trans ht)
  have h1 : HasDerivAt (fun s => -(((R - outgoingReach K ε Rstart s) / J) ^ 2))
      (2 * ((R - outgoingReach K ε Rstart t) / J) / J * outgoingReachSpeed K ε t) t := by
    refine ((((hasDerivAt_const t R).sub hd).div_const J).pow 2).neg.congr_deriv ?_
    norm_num <;> ring
  have h2 : HasDerivAt (capHeight K ε Rstart R J)
      (2 * ((R - outgoingReach K ε Rstart t) / J) / J * outgoingReachSpeed K ε t) t := by
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact capHeight_eq ha (le_of_lt hs)
  exact h2.deriv

private theorem sharp_cap_bound {D rr J : ℝ} (h : D < rr ^ 2) :
    J⁻¹ ^ 2 * D * (4 - D) ≤ (2 * rr / J) ^ 2 := by
  have h1 : D * (4 - D) ≤ 4 * rr ^ 2 := by nlinarith only [sq_nonneg D, h]
  calc J⁻¹ ^ 2 * D * (4 - D) = J⁻¹ ^ 2 * (D * (4 - D)) := mul_assoc _ _ _
    _ ≤ J⁻¹ ^ 2 * (4 * rr ^ 2) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ = (2 * rr / J) ^ 2 := by rw [div_eq_mul_inv]; ring

private theorem disk_neg_flux_le (σ : ℝ) (A : Mat) (S : Letter → Mat) (ξ : Letter → ℝ)
    (z : Vec)
    (h : 0 ≤ z ⬝ᵥ (Matrix.of (σ • A + ∑ j, ξ j • S j) *ᵥ z)) :
    ∑ j, (-ξ j) * finiteAcousticDiskDensity (S j) z ≤ σ * finiteAcousticDiskDensity A z := by
  have hm : Matrix.of (σ • A + ∑ j, ξ j • S j) = σ • Matrix.of A + ∑ j, ξ j • Matrix.of (S j) := by
    ext i k
    simp [Matrix.sum_apply, Finset.sum_apply]
  rw [hm, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_sum] at h
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at h
  have h3 : ∑ j, (-ξ j) * finiteAcousticDiskDensity (S j) z =
      -∑ j, ξ j * finiteAcousticDiskDensity (S j) z := by
    simp only [neg_mul, Finset.sum_neg_distrib]
  rw [h3]
  unfold finiteAcousticDiskDensity
  linarith only [h]

/-- Finite propagation on the outgoing caps (Section 4.4, Domains): if the initial data and the
source vanish on the chord cap of radius `R / J` resp. on the caps of radius `(R - outgoingReach t)
/ J`, and the principal bounds of the outward coefficient estimates hold there, then the finite
acoustic state vanishes on the shrinking caps.  The energy bound in the disk form is
`FiniteAcousticLocalEvolution.eq_zero_on_shrinking_disk` with height `-acousticChordSq`, threshold
`-(radius)^2` and speed `2 r / J * outgoingReachSpeed`. -/
theorem finiteAcousticLocalEvolution_eq_zero_on_shrinking_physical_cap_outgoingReach
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : 0 < ε)
    (α ℓ δ γ J : ℝ) (Ω : ℝ × ℝ) (hJ : 0 < J)
    {Rstart K C b c R : ℝ}
    (hRstart : 0 < Rstart) (hC : 0 ≤ C) (hK : 16 ≤ K) (hKC : 3 * C ≤ K)
    (hc : 0 < c) (pole : UnitSphere) {k : ℕ} (hk : 1 ≤ k)
    {B : ℝ → C(X, FiniteAcousticBackground)} (hB : ContDiff ℝ 1 B)
    {Bx : Letter → ℝ → C(X, FiniteAcousticBackground)}
    (hBxc : ∀ j, ContinuousOn (Bx j) (Icc (ε ^ 2 * Rstart) b))
    (hBx : ∀ t ∈ Icc (ε ^ 2 * Rstart) b, ∀ j s x,
      HasDerivAt (fun r => B t (flow J j r x)) (Bx j t (flow J j s x)) s)
    {g : C(X, Vec)} {G : List Letter → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
    (hL : FiniteAcousticLocalEvolution mode (ne_of_gt hε) α ℓ δ γ J Ω B
      (ε ^ 2 * Rstart) b c k g G V)
    (hd_le : ∀ t ∈ Icc (ε ^ 2 * Rstart) b, outgoingReach K ε Rstart t ≤ R)
    (hprincipal : ∀ t ∈ Ioo (ε ^ 2 * Rstart) b, ∀ x : X,
      acousticChordSq pole x < ((R - outgoingReach K ε Rstart t) / J) ^ 2 →
        let p : FiniteAcousticPoint := (B t x, G [] t x)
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
    (hsource : ∀ t ∈ Ioo (ε ^ 2 * Rstart) b, ∀ x : X,
      acousticChordSq pole x < ((R - outgoingReach K ε Rstart t) / J) ^ 2 →
        (finiteAcousticSectionCoefficientsOfPoint mode (ne_of_gt hε) α ℓ δ γ
          ((B t).prodMk (G [] t))).2.2.2 x = 0)
    (hinit : ∀ x : X, acousticChordSq pole x < (R / J) ^ 2 → g x = 0) :
    ∀ t ∈ Icc (ε ^ 2 * Rstart) b, ∀ x : X,
      acousticChordSq pole x < ((R - outgoingReach K ε Rstart t) / J) ^ 2 →
        G [] t x = 0 := by
  have ha : 0 < ε ^ 2 * Rstart := mul_pos (pow_pos hε 2) hRstart
  obtain ⟨At, Sx, M, hM, hAc, hAtc, hAt, hSx, hb⟩ :=
    hL.exists_disk_coefficient_bounds hk hB hBxc hBx
  obtain ⟨q, hqc, hq, hqsharp⟩ := exists_acousticChordSq_flow_derivative_sharp pole J
  have hflowd : ∀ j s x, HasDerivAt (fun r => -(acousticChordSq pole (flow J j r x)))
      (-(q j 0 (flow J j s x))) s := by
    intro j s x
    have hbase : HasDerivAt (fun r => acousticChordSq pole (flow J j r (flow J j s x)))
        (q j 0 (flow J j s x)) (s - s) := by
      rw [sub_self]
      exact hq j 0 (flow J j s x)
    have ht := hbase.comp_sub_const s s
    refine (ht.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)).neg
    change acousticChordSq pole (flow J j r x) =
      acousticChordSq pole (flow J j (r - s) (flow J j s x))
    have h := finite_trial_multiplier_flow_add J j (r - s) s x
    rw [sub_add_cancel] at h
    exact congrArg (acousticChordSq pole) h
  have hcap : ∀ t, ε ^ 2 * Rstart ≤ t → ∀ x : X,
      capHeight K ε Rstart R J t < -(acousticChordSq pole x) ↔
        acousticChordSq pole x < ((R - outgoingReach K ε Rstart t) / J) ^ 2 := by
    intro t ht x
    rw [capHeight_eq ha ht, neg_lt_neg_iff]
  have hflux := outgoingReach_flux_nonneg mode hε α ℓ δ γ J Ω pole hRstart hC hK hKC hL hd_le
    hJ hprincipal
  have key : ∀ t ∈ Ioo (ε ^ 2 * Rstart) b, ∀ x : X,
      capHeight K ε Rstart R J t < -(acousticChordSq pole x) → ∀ z : Vec,
      ∑ j, (-(q j 0 x)) * finiteAcousticDiskDensity (finiteAcousticGeneratorFlux Ω
          (finiteAcousticSectionCoefficientsOfPoint mode (ne_of_gt hε) α ℓ δ γ
            ((B t).prodMk (G [] t))).2.1 j x) z ≤
        (2 * ((R - outgoingReach K ε Rstart t) / J) / J * outgoingReachSpeed K ε t) *
          finiteAcousticDiskDensity ((finiteAcousticSectionCoefficientsOfPoint mode
            (ne_of_gt hε) α ℓ δ γ ((B t).prodMk (G [] t))).1 x) z := by
    intro t ht x hx z
    have hx' := (hcap t ht.1.le x).mp hx
    have hqb : (∑ i : Fin 3, (q (.inr i) 0 x) ^ 2) ≤
        (2 * ((R - outgoingReach K ε Rstart t) / J) / J) ^ 2 := by
      rw [(hqsharp x).2.2]
      exact sharp_cap_bound hx'
    have h0 := hflux t ht x hx' (fun j => q j 0 x) (hqsharp x).1 hqb z
    exact disk_neg_flux_le _ _ (fun j => finiteAcousticGeneratorFlux Ω
      (finiteAcousticSectionCoefficientsOfPoint mode (ne_of_gt hε) α ℓ δ γ
        ((B t).prodMk (G [] t))).2.1 j x) (fun j => q j 0 x) z h0
  have hfin := hL.eq_zero_on_shrinking_disk hk hc hM
    (H := capHeight K ε Rstart R J)
    (speed := fun t => 2 * ((R - outgoingReach K ε Rstart t) / J) / J * outgoingReachSpeed K ε t)
    (capHeight_contDiff hε hRstart)
    (fun t ht => (capHeight_deriv hε hRstart ht.1).ge)
    (height := fun x => -(acousticChordSq pole x)) (acousticChordSq pole).continuous.neg
    (hx := fun j y => -(q j 0 y)) (fun j => (q j 0).continuous.neg) hflowd
    At Sx hAc hAtc hAt hSx hb key
    (fun x hx => hinit x (by
      have := (hcap _ le_rfl x).mp hx
      simpa only [outgoingReach_initial, sub_zero] using this))
    (fun t ht x hx => hsource t ht x ((hcap t ht.1.le x).mp hx))
  intro t ht x hx
  exact hfin t ht x ((hcap t ht.1 x).mpr hx)

end NLW
