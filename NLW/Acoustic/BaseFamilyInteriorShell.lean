module

public import NLW.Acoustic.GraphTrialSeedSlots
public import NLW.Acoustic.SeedChirpContractionBounds
public import NLW.Acoustic.SeedPhysicalChartMatch
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The shell component of the interior equation

Section 6.1, (6.1). The interior construction reaches the null heights `κ₋ ≤ κ ≤ 1.1 K` through the
outer prescription of the trial operator: the principal coefficients are evaluated at the trial
endpoint and the derivatives of the coefficients are averaged on the segment from the approximation
`G^app` to `G^app + (ε/2) f`. At the fixed point, wherever the source and operator cutoffs are one,
this is the exact normalized difference, so the graph `G^app + (ε/2) f` solves the scaled equation.

The section jets are linear in the profile, the segment stays in the
nondegenerate domain by the radial and angular budgets, and the pointwise
trial equation is read from the slots of the joined operator equation.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Chart" => ℝ × ℝ × Space
local notation "Cover" => Angles × ℝ × Space

private theorem shell_fderiv_add_mul {G u : Chart → ℝ} {q : Chart}
    (hG : ContDiffAt ℝ 2 G q) (hu : ContDiffAt ℝ 2 u q) (c : ℝ) :
    fderiv ℝ (fun p ↦ G p + c * u p) q = fderiv ℝ G q + c • fderiv ℝ u q ∧
      fderiv ℝ (fderiv ℝ (fun p ↦ G p + c * u p)) q =
        fderiv ℝ (fderiv ℝ G) q + c • fderiv ℝ (fderiv ℝ u) q := by
  have h {p : Chart} (hg : ContDiffAt ℝ 2 G p) (hv : ContDiffAt ℝ 2 u p) :
      fderiv ℝ (fun p ↦ G p + c * u p) p = fderiv ℝ G p + c • fderiv ℝ u p := by
    have hv' := hv.differentiableAt (by simp)
    rw [fderiv_fun_add (hg.differentiableAt (by simp)) (hv'.const_mul c), fderiv_const_mul hv']
  refine ⟨h hG hu, ?_⟩
  have he : fderiv ℝ (fun p ↦ G p + c * u p) =ᶠ[𝓝 q]
      fun p ↦ fderiv ℝ G p + (c • fderiv ℝ u) p := by
    filter_upwards [hG.eventually (by simp), hu.eventually (by simp)] with p hg hv
    exact h hg hv
  have hu' := (hu.fderiv_right (m := 1) le_rfl).differentiableAt_one
  rw [he.fderiv_eq, fderiv_fun_add (hG.fderiv_right (m := 1) le_rfl).differentiableAt_one
    (hu'.const_smul c), fderiv_const_smul hu']

/-- Section 6.1: the scaled section jet is linear in the profile. -/
theorem acousticOuter_scaledAcousticGraphJet_add_mul {J a κ : ℝ} {y : UnitSphere}
    {G u : Chart → ℝ} (e : OrthonormalBasis (Fin 3) ℝ Space)
    (hG : ContDiffAt ℝ 2 G (a, κ, (y : Space))) (hu : ContDiffAt ℝ 2 u (a, κ, (y : Space)))
    (c : ℝ) :
    acousticOuterFirst (scaledAcousticGraphJet J (fun p ↦ G p + c * u p) a κ y e) =
        acousticOuterFirst (scaledAcousticGraphJet J G a κ y e) +
          c • acousticOuterFirst (scaledAcousticGraphJet J u a κ y e) ∧
      acousticOuterSecond (scaledAcousticGraphJet J (fun p ↦ G p + c * u p) a κ y e) =
        acousticOuterSecond (scaledAcousticGraphJet J G a κ y e) +
          c • acousticOuterSecond (scaledAcousticGraphJet J u a κ y e) := by
  obtain ⟨h₁, h₂⟩ := shell_fderiv_add_mul hG hu c
  constructor
  · simp only [acousticOuterFirst, scaledAcousticGraphJet, phaseGraphRadial, h₁,
      add_apply, smul_apply, smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk]
    refine Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ ?_)) <;> dsimp only <;> ring
  · funext i
    fin_cases i <;>
      simp [acousticOuterSecond, scaledAcousticGraphJet, h₁, h₂] <;> ring

/-- Lemma 6.2: with a lower radial bound `m` for the approximation, bounds `B` for the trial first
jet and a small angular and quadratic part, the whole segment from `p` to `p + c v` stays in the
domain of the scaled equation. -/
theorem mem_outerSeedChirpDomain_segment {α L κ c m M T A B : ℝ}
    {p v : AcousticOuterFirstJet} (hα : 0 ≤ α) (hκ : 0 ≤ κ) (hc : 0 ≤ c)
    (hd : 0 < 1 - α * L * κ)
    (hm : m ≤ p.1) (hM : |p.1| ≤ M) (hT : |p.2.1| ≤ T) (hA₁ : |p.2.2.1| ≤ A) (hA₂ : |p.2.2.2| ≤ A)
    (hv : |v.1| ≤ B) (hvT : |v.2.1| ≤ B) (hv₁ : |v.2.2.1| ≤ B) (hv₂ : |v.2.2.2| ≤ B)
    (htime : α * (T + c * B) ≤ 1 / 2)
    (hspace : α * κ * (M + c * B) ^ 2 +
      2 * (α * ScaledAcousticJet.angularCoeff α L κ * (A + c * B) ^ 2) < 2 * (m - c * B)) :
    ((κ, p), (0, v)) ∈ seedChirpSegmentDomain (outerSeedChirpDomain α L) c := by
  intro t ht
  have hstep {x w C : ℝ} (hx : |x| ≤ C) (hw : |w| ≤ B) : |x + t * (c * w)| ≤ C + c * B := by
    have h : |t * (c * w)| ≤ c * B := by
      rw [abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_nonneg hc]
      calc
        t * (c * |w|) ≤ 1 * (c * |w|) :=
          mul_le_mul_of_nonneg_right ht.2 (mul_nonneg hc (abs_nonneg w))
        _ ≤ c * B := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hw hc
    exact (abs_add_le _ _).trans (add_le_add hx h)
  have hR := hstep hM hv
  have hS := hstep hT hvT
  have hG₁ := hstep hA₁ hv₁
  have hG₂ := hstep hA₂ hv₂
  have hlow : m - c * B ≤ p.1 + t * (c * v.1) := by
    have h : |t * (c * v.1)| ≤ c * B := by
      have h₀ := hstep (x := 0) (C := 0) (by rw [abs_zero]) hv
      simpa only [zero_add] using h₀
    linarith only [hm, (abs_le.mp h).1]
  have hb : 0 ≤ ScaledAcousticJet.angularCoeff α L κ := by
    unfold ScaledAcousticJet.angularCoeff
    positivity
  have hsq {x C : ℝ} (hx : |x| ≤ C) : x * x ≤ C ^ 2 := by
    rw [← sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg x) hx 2
  refine ⟨?_, ?_, ?_⟩
  · change 1 - α * L * (κ + t * (c * 0)) ≠ 0
    rw [mul_zero, mul_zero, add_zero]
    exact hd.ne'
  · change acousticOuterNumerator α L (κ + t * (c * 0)) (p + t • c • v) ≠ 0
    rw [mul_zero, mul_zero, add_zero]
    change 2 * (p.1 + t * (c * v.1)) - α * κ * (p.1 + t * (c * v.1)) ^ 2 -
      α * ScaledAcousticJet.angularCoeff α L κ *
        ((p.2.2.1 + t * (c * v.2.2.1)) * (p.2.2.1 + t * (c * v.2.2.1)) +
          (p.2.2.2 + t * (c * v.2.2.2)) * (p.2.2.2 + t * (c * v.2.2.2))) ≠ 0
    have h₁ := mul_le_mul_of_nonneg_left (hsq hR) (mul_nonneg hα hκ)
    have h₂ := mul_le_mul_of_nonneg_left (add_le_add (hsq hG₁) (hsq hG₂)) (mul_nonneg hα hb)
    apply ne_of_gt
    nlinarith only [h₁, h₂, hlow, hspace]
  · change 1 + α * (p.2.1 + t * (c * v.2.1)) ≠ 0
    have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hS).1 hα
    apply ne_of_gt
    linarith only [h₁, htime]

/-- Section 6.1: the trial equation of the outer prescription at one point of the shell, at the
fixed point and with both cutoffs one, gives the scaled graph equation for the approximation plus
the scaled correction. The multiplier `μ` is the source normalization `d_b ε`. -/
theorem scaledAcousticGraphRhs_eq_zero_of_shell_trial
    {α L δ c μ a κ : ℝ} {y : UnitSphere} {Ga u : Chart → ℝ}
    (e : OrthonormalBasis (Fin 3) ℝ Space) (he : e 0 = (y : Space)) (hc : c ≠ 0) (hμ : μ ≠ 0)
    (hGa : ContDiffAt ℝ 2 Ga (a, κ, (y : Space))) (hu : ContDiffAt ℝ 2 u (a, κ, (y : Space))) :
    let J := nullSphereRadius (α * L)
    let p := acousticOuterFirst (scaledAcousticGraphJet J Ga a κ y e)
    let H := acousticOuterSecond (scaledAcousticGraphJet J Ga a κ y e)
    let v := acousticOuterFirst (scaledAcousticGraphJet J u a κ y e)
    let K := acousticOuterSecond (scaledAcousticGraphJet J u a κ y e)
    ((κ, p), (0, v)) ∈ seedChirpSegmentDomain (outerSeedChirpDomain α L) c →
    (μ * c) * (outerSeedTrialOperator α L κ c p v v H K +
      δ * seedChirpCoefficient (outerSeedChirp α L) c 1 1 (κ, p) (0, v) (0, v)) =
        -μ * acousticOuterResidual α L κ 0 p H +
          δ * seedChirpSource (outerSeedChirp α L) 1 μ (κ, p) →
    scaledAcousticGraphRhs α L δ (fun q ↦ Ga q + c * u q) a κ y = 0 := by
  intro J p H v K hz htrial
  let j := scaledAcousticGraphJet J (fun q ↦ Ga q + c * u q) a κ y e
  obtain ⟨hfirst, hsecond⟩ := acousticOuter_scaledAcousticGraphJet_add_mul (J := J) e hGa hu c
  have hfix : (μ * c) * (outerSeedTrialOperator α L κ c p v v H K +
      seedChirpCoefficient (outerSeedChirp α L) c δ 1 (κ, p) (0, v) (0, v)) =
        -μ * acousticOuterResidual α L κ δ p H := by
    have hcoef : seedChirpCoefficient (outerSeedChirp α L) c δ 1 (κ, p) (0, v) (0, v) =
        δ * seedChirpCoefficient (outerSeedChirp α L) c 1 1 (κ, p) (0, v) (0, v) := by
      simp only [seedChirpCoefficient, one_smul, smul_apply, smul_eq_mul]
    have hsrc := outer_seed_chirp_source_eq α L κ δ μ 1 p H
    have hs : seedChirpSource (outerSeedChirp α L) δ (1 * μ) (κ, p) =
        δ * seedChirpSource (outerSeedChirp α L) 1 μ (κ, p) := by
      simp only [seedChirpSource, one_mul, smul_eq_mul]
    rw [one_mul, one_mul, hs] at hsrc
    rw [hcoef, htrial, hsrc]
  have hzero := acousticOuter_seed_chirp_fixedPoint_residual_zero H K hc hμ hz hfix
  have hend := hz 1 ⟨zero_le_one, le_rfl⟩
  have hend' : ((κ, p) : ℝ × AcousticOuterFirstJet) + (1 : ℝ) • c • ((0, v) :
      ℝ × AcousticOuterFirstJet) = (κ, acousticOuterFirst j) := by
    rw [one_smul, show acousticOuterFirst j = p + c • v from hfirst]
    simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
  rw [hend'] at hend
  rw [← show acousticOuterFirst j = p + c • v from hfirst,
    ← show acousticOuterSecond j = H + c • K from hsecond] at hzero
  change (acousticOuterJet (acousticOuterFirst j) (acousticOuterSecond j)).scaledRhs
    α L κ δ = 0 at hzero
  rw [acousticOuterJet_split] at hzero
  exact (scaledAcousticGraphJet_scaledRhs_eq he (hGa.add (contDiffAt_const.mul hu))
    hend.1 hend.2.2).symm.trans hzero

section Readback

variable {V W Q X : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- Proposition 6.1: the shell slot of the joined operator equation. Both sides are identified with
continuous fields on the smooth core only. At a point with both cutoffs one, the equation in the
slot gives the scaled graph equation for `G^app + (ε/2) f`. This is the shell counterpart of
`seedBallGraph_residual_zero_of_dense_readback`. -/
theorem shellGraph_equation_of_dense_readback
    (jet : V →ₗ[ℝ] W) (π : Q → Lp ℝ 2 μ)
    (lhs rhs : joinedHigherSource jet → Q)
    (op src : joinedHigherSource jet → C(X, ℝ))
    (hlhs : Continuous (π ∘ lhs)) (hrhs : Continuous (π ∘ rhs))
    (hop : Continuous op) (hsrc : Continuous src)
    (hOpCore : ∀ v, π (lhs (joinedHigherSourceOf jet v)) =
      ContinuousMap.toLp (E := ℝ) 2 μ ℝ (op (joinedHigherSourceOf jet v)))
    (hSrcCore : ∀ v, π (rhs (joinedHigherSourceOf jet v)) =
      ContinuousMap.toLp (E := ℝ) 2 μ ℝ (src (joinedHigherSourceOf jet v)))
    (a κ : X → ℝ) (y : X → UnitSphere) (e : X → OrthonormalBasis (Fin 3) ℝ Space)
    (he : ∀ x, e x 0 = (y x : Space))
    (Ga : X → Chart → ℝ) (corr : joinedHigherSource jet → X → Chart → ℝ) (χo χs m : X → ℝ)
    {α L c δ : ℝ} (hc : c ≠ 0) :
    let J := nullSphereRadius (α * L)
    let p := fun x ↦ acousticOuterFirst (scaledAcousticGraphJet J (Ga x) (a x) (κ x) (y x) (e x))
    let H := fun x ↦ acousticOuterSecond (scaledAcousticGraphJet J (Ga x) (a x) (κ x) (y x) (e x))
    let v := fun u x ↦
      acousticOuterFirst (scaledAcousticGraphJet J (corr u x) (a x) (κ x) (y x) (e x))
    let K := fun u x ↦
      acousticOuterSecond (scaledAcousticGraphJet J (corr u x) (a x) (κ x) (y x) (e x))
    ∀ u x, lhs u = rhs u →
      op u x = χo x * ((m x * c) *
        (outerSeedTrialOperator α L (κ x) c (p x) (v u x) (v u x) (H x) (K u x) +
          δ * seedChirpCoefficient (outerSeedChirp α L) c 1 1 (κ x, p x) (0, v u x) (0, v u x))) →
      src u x = χs x * (-m x * acousticOuterResidual α L (κ x) 0 (p x) (H x) +
        δ * seedChirpSource (outerSeedChirp α L) 1 (m x) (κ x, p x)) →
      χo x = 1 → χs x = 1 → m x ≠ 0 →
      ContDiffAt ℝ 2 (Ga x) (a x, κ x, (y x : Space)) →
      ContDiffAt ℝ 2 (corr u x) (a x, κ x, (y x : Space)) →
      ((κ x, p x), (0, v u x)) ∈ seedChirpSegmentDomain (outerSeedChirpDomain α L) c →
      scaledAcousticGraphRhs α L δ (fun q ↦ Ga x q + c * corr u x q) (a x) (κ x) (y x) = 0 := by
  intro J p H v K u x hEq hOpEval hSrcEval hχo hχs hm hGa hu hz
  have hOp := seedSlot_projection_eq_of_core jet (π ∘ lhs) op hlhs hop hOpCore u
  have hSrc := seedSlot_projection_eq_of_core jet (π ∘ rhs) src hrhs hsrc hSrcCore u
  have hLp : ContinuousMap.toLp (E := ℝ) 2 μ ℝ (op u) =
      ContinuousMap.toLp (E := ℝ) 2 μ ℝ (src u) := by
    rw [← hOp, ← hSrc]
    exact congrArg π hEq
  have hpoint := congrArg (fun f : C(X, ℝ) ↦ f x) (eq_of_seedChart_toLp_eq hLp)
  change op u x = src u x at hpoint
  rw [hOpEval, hSrcEval, hχo, hχs, one_mul, one_mul] at hpoint
  exact scaledAcousticGraphRhs_eq_zero_of_shell_trial (e x) (he x) hc hm hGa hu hz hpoint

end Readback

/-- The approximation part of the outer seed on the clock orbit through `θ`:
the radial background and the tapered nonradial approximation. -/
@[expose] noncomputable def seedShellBase (K ε : ℝ) (Ω : Angles) (Gb : ℝ → ℝ) (P : Cover → ℝ)
    (θ : Angles) (q : Chart) : ℝ :=
  Gb q.2.1 + (1 - acousticRamp (K / 4) (K / 2) q.2.1) * P (q.1 • (ε⁻¹ • Ω) + θ, q.2)

/-- The correction of the outer seed on the clock orbit through `θ`, read from
the conjugated outer field `F`. -/
@[expose] noncomputable def seedShellCorrection (ε : ℝ) (Ω : Angles) (H d : ℝ → ℝ)
    (F : Cover → ℝ) (θ : Angles) (q : Chart) : ℝ :=
  (d q.2.1)⁻¹ * F (q.1 • (ε⁻¹ • Ω) + θ + (H q.2.1 / ε) • Ω, q.2.1, q.2.2)

/-- The outer seed on the cover (Section 6.1): background, tapered approximation, and `ε/2` times
the correction in the unshifted clock. -/
@[expose] noncomputable def seedShellProfile (K ε : ℝ) (Ω : Angles) (H d Gb : ℝ → ℝ)
    (P F : Cover → ℝ) (q : Cover) : ℝ :=
  Gb q.2.1 + (1 - acousticRamp (K / 4) (K / 2) q.2.1) * P q +
    (ε / 2) * ((d q.2.1)⁻¹ * F (q.1 + (H q.2.1 / ε) • Ω, q.2.1, q.2.2))

/-- On an orbit the outer seed is the approximation plus the scaled correction. -/
theorem seedShellProfile_orbit (K ε : ℝ) (Ω : Angles) (H d Gb : ℝ → ℝ) (P F : Cover → ℝ)
    (θ : Angles) :
    (fun q : Chart ↦ seedShellProfile K ε Ω H d Gb P F (q.1 • (ε⁻¹ • Ω) + θ, q.2)) =
      fun q ↦ seedShellBase K ε Ω Gb P θ q + (ε / 2) * seedShellCorrection ε Ω H d F θ q :=
  rfl

/-- Above `K/2` the nonradial approximation is switched off, and the outer
seed is the background plus the conjugated field. This is the overlap formula
of the scaled correction data. -/
theorem seedShellProfile_of_half_le {K ε : ℝ} (hK : 0 < K) (Ω : Angles) (H d Gb : ℝ → ℝ)
    (P F : Cover → ℝ) {θ : Angles} {κ : ℝ} (hκ : K / 2 ≤ κ) (y : Space) :
    seedShellProfile K ε Ω H d Gb P F (θ, κ, y) =
      Gb κ + (ε / 2) * (d κ)⁻¹ * F (θ + (H κ / ε) • Ω, κ, y) := by
  simp only [seedShellProfile, acousticRamp_eq_one (by linarith only [hK] : K / 4 < K / 2) hκ,
    sub_self, zero_mul, add_zero, mul_assoc]

end NLW
