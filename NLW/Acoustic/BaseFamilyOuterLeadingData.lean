module

public import NLW.Acoustic.FiniteNonlinearCauchy
import all NLW.Acoustic.FiniteNonlinearTrace
import all NLW.Acoustic.FiniteNonlinearCauchy
import all NLW.Acoustic.FiniteFlowCharts
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Small initial words from small jets of the data

Proposition 6.1 and Corollary 6.4: the traces of the exact solution and of the reference on the
initial section agree with all derivatives up to a high power of `ε`. Here the tangential words of a
section are bounded by the jets of its ambient formula, with a constant that does not depend on the
radius `J ≥ 1`. If a family of globally smooth ambient formulas has all jets continuous in the
damping and vanishes without damping, then its words are small for small damping. That the
difference of the exact data and a reference satisfies these hypotheses is not proved here.
-/

public section

noncomputable section

namespace NLW

open Filter Metric Set
open scoped BigOperators ContDiff Topology

local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "E" => (ℝ × ℝ) × Space
local notation "Letter" => ShiftedAcousticTangentialLetter

local instance instCompactSpaceUnitSphereBaseFamilyOuterLeadingData :
    CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

private def rotationGenerator (i : Fin 3) : Space →L[ℝ] Space :=
  (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space →L[ℝ] ℝ).smulRight
      (EuclideanSpace.basisFun (Fin 3) ℝ (i + 1)) -
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) (i + 1) : Space →L[ℝ] ℝ).smulRight
      (EuclideanSpace.basisFun (Fin 3) ℝ i)

private theorem norm_rotationGenerator_apply_le (i : Fin 3) (y : Space) :
    ‖rotationGenerator i y‖ ≤ 2 * ‖y‖ := by
  change ‖y i • EuclideanSpace.basisFun (Fin 3) ℝ (i + 1) -
    y (i + 1) • EuclideanSpace.basisFun (Fin 3) ℝ i‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one,
    (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one, mul_one, mul_one]
  linarith only [PiLp.norm_apply_le y i, PiLp.norm_apply_le y (i + 1)]

private def velocityConst : Letter → E
  | .inl i => (tracePhaseVelocity i, 0)
  | .inr _ => 0

private def velocityLinear (J : ℝ) : Letter → E →L[ℝ] E
  | .inl _ => 0
  | .inr i => (ContinuousLinearMap.inr ℝ (ℝ × ℝ) Space).comp
      ((J⁻¹ • rotationGenerator i).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) Space))

private theorem flowVelocity_affine (J : ℝ) (j : Letter) (p : E) :
    flowVelocity J p j = velocityConst j + velocityLinear J j p := by
  cases j with
  | inl i => exact (add_zero _).symm
  | inr i => exact (zero_add _).symm

private theorem norm_velocityConst_le (j : Letter) : ‖velocityConst j‖ ≤ 1 := by
  cases j with
  | inl i =>
      change ‖(tracePhaseVelocity i, (0 : Space))‖ ≤ 1
      unfold tracePhaseVelocity
      split_ifs <;> simp [Prod.norm_def]
  | inr i =>
      change ‖(0 : E)‖ ≤ 1
      rw [norm_zero]
      exact zero_le_one

private theorem norm_velocityLinear_apply_le {J : ℝ} (hJ : 1 ≤ J) (j : Letter) (p : E) :
    ‖velocityLinear J j p‖ ≤ 2 * ‖p.2‖ := by
  cases j with
  | inl i =>
      change ‖(0 : E)‖ ≤ _
      rw [norm_zero]
      positivity
  | inr i =>
      change ‖((0 : ℝ × ℝ), J⁻¹ • rotationGenerator i p.2)‖ ≤ _
      have hi : ‖J⁻¹‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hJ))]
        exact inv_le_one_of_one_le₀ hJ
      have h : ‖J⁻¹ • rotationGenerator i p.2‖ ≤ 2 * ‖p.2‖ := by
        rw [norm_smul]
        exact (mul_le_of_le_one_left (norm_nonneg _) hi).trans
          (norm_rotationGenerator_apply_le i p.2)
      refine norm_prod_le_iff.mpr ⟨?_, h⟩
      change ‖(0 : ℝ × ℝ)‖ ≤ _
      rw [norm_zero]
      positivity

private theorem contDiff_velocity (J : ℝ) (j : Letter) :
    ContDiff ℝ ∞ (fun p : E => velocityConst j + velocityLinear J j p) :=
  contDiff_const.add (velocityLinear J j).contDiff

private theorem norm_iteratedFDeriv_velocity_le {J : ℝ} (hJ : 1 ≤ J) (j : Letter) (n : ℕ)
    {p : E} (hp : ‖p.2‖ = 1) :
    ‖iteratedFDeriv ℝ n (fun p : E => velocityConst j + velocityLinear J j p) p‖ ≤ 4 := by
  have hT : ‖velocityLinear J j‖ ≤ 2 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun q =>
      (norm_velocityLinear_apply_le hJ j q).trans
        (mul_le_mul_of_nonneg_left (norm_snd_le q) zero_le_two)
  have hd : fderiv ℝ (fun p : E => velocityConst j + velocityLinear J j p) =
      fun _ => velocityLinear J j :=
    funext fun q => ((velocityLinear J j).hasFDerivAt.const_add (velocityConst j)).fderiv
  cases n with
  | zero =>
      rw [norm_iteratedFDeriv_zero]
      have h := norm_velocityLinear_apply_le hJ j p
      rw [hp] at h
      exact (norm_add_le _ _).trans (by linarith only [h, norm_velocityConst_le j])
  | succ n =>
      rw [← norm_iteratedFDeriv_fderiv, hd]
      cases n with
      | zero => rw [norm_iteratedFDeriv_zero]; linarith only [hT]
      | succ n =>
          simp only [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n), Pi.zero_apply, norm_zero]
          norm_num

/-- The derivative of an ambient formula along a flow is its differential in
the direction of the velocity. -/
private theorem traceAmbientDerivative_eq (J : ℝ) (j : Letter) {f : E → Vec}
    (hf : ContDiff ℝ ∞ f) :
    traceAmbientDerivative J j f =
      fun p => fderiv ℝ f p (velocityConst j + velocityLinear J j p) := by
  funext p
  have h1 := hasDerivAt_traceAmbientFlow_zero J j hf p
  have h2 : HasFDerivAt f (fderiv ℝ f p) (traceAmbientFlow J j 0 p) := by
    rw [traceAmbientFlow_zero]
    exact (hf.differentiable (by simp) p).hasFDerivAt
  rw [← flowVelocity_affine]
  exact h1.unique (h2.comp_hasDerivAt 0 (hasDerivAt_ambientFlow J p j))

private theorem norm_iteratedFDeriv_traceAmbientDerivative_le {J : ℝ} (hJ : 1 ≤ J) (j : Letter)
    {f : E → Vec} (hf : ContDiff ℝ ∞ f) {p : E} (hp : ‖p.2‖ = 1) {n : ℕ} {A : ℝ}
    (h : ∀ i ≤ n + 1, ‖iteratedFDeriv ℝ i f p‖ ≤ A) :
    ‖iteratedFDeriv ℝ n (traceAmbientDerivative J j f) p‖ ≤ 2 ^ n * (A * 4) := by
  have hA : 0 ≤ A := (norm_nonneg _).trans (h 0 (Nat.zero_le _))
  rw [traceAmbientDerivative_eq J j hf]
  refine (norm_iteratedFDeriv_clm_apply (N := ∞) (hf.fderiv_right (by simp))
    (contDiff_velocity J j) p (by simp)).trans ?_
  calc _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (A * 4) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ (norm_iteratedFDeriv_velocity_le hJ j _ hp)
          (norm_nonneg _) hA) (Nat.cast_nonneg _)
        rw [norm_iteratedFDeriv_fderiv]
        exact h (i + 1) (Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
    _ = _ := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose n

private def ambientWord (J : ℝ) (f : E → Vec) : List Letter → E → Vec
  | [] => f
  | j :: q => traceAmbientDerivative J j (ambientWord J f q)

private theorem contDiff_ambientWord (J : ℝ) {f : E → Vec} (hf : ContDiff ℝ ∞ f)
    (q : List Letter) : ContDiff ℝ ∞ (ambientWord J f q) := by
  induction q with
  | nil => exact hf
  | cons j q ih => exact contDiff_traceAmbientDerivative J j ih

private theorem norm_iteratedFDeriv_ambientWord_le {J : ℝ} (hJ : 1 ≤ J) {f : E → Vec}
    (hf : ContDiff ℝ ∞ f) {M : ℕ} {σ : ℝ} {p : E} (hp : ‖p.2‖ = 1)
    (h : ∀ i ≤ M, ‖iteratedFDeriv ℝ i f p‖ ≤ σ) (q : List Letter) :
    ∀ n, n + q.length ≤ M →
      ‖iteratedFDeriv ℝ n (ambientWord J f q) p‖ ≤ (2 ^ (M + 2)) ^ q.length * σ := by
  have hσ : 0 ≤ σ := (norm_nonneg _).trans (h 0 (Nat.zero_le _))
  induction q with
  | nil =>
      intro n hn
      rw [List.length_nil, pow_zero, one_mul]
      exact h n hn
  | cons j q ih =>
      intro n hn
      rw [List.length_cons] at hn
      refine (norm_iteratedFDeriv_traceAmbientDerivative_le hJ j (contDiff_ambientWord J hf q) hp
        (fun i hi => ih i (by omega))).trans ?_
      have h2 : (2 : ℝ) ^ n ≤ 2 ^ M := pow_le_pow_right₀ one_le_two (by omega)
      calc (2 : ℝ) ^ n * ((2 ^ (M + 2)) ^ q.length * σ * 4)
          ≤ 2 ^ M * ((2 ^ (M + 2)) ^ q.length * σ * 4) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = _ := by rw [List.length_cons]; ring

private theorem exists_ambientWord_sections (J : ℝ) (g : C(X, Vec)) {f : E → Vec}
    (hf : ContDiff ℝ ∞ f) (hg : ∀ p : TraceCover, g (traceCoverMap p) = f (traceCoverAmbient p)) :
    ∃ G : List Letter → C(X, Vec), G [] = g ∧
      (∀ (q : List Letter) (j : Letter) (s : ℝ),
        HasDerivAt (fun r => (G q).comp (finiteAcousticTangentialFlow J j r))
          ((G (j :: q)).comp (finiteAcousticTangentialFlow J j s)) s) ∧
      ∀ (q : List Letter) (p : TraceCover),
        G q (traceCoverMap p) = ambientWord J f q (traceCoverAmbient p) := by
  have hex (q : List Letter) : ∃ v : C(X, Vec), ∀ p : TraceCover,
      v (traceCoverMap p) = ambientWord J f q (traceCoverAmbient p) := by
    induction q with
    | nil => exact ⟨g, hg⟩
    | cons j q ih =>
        obtain ⟨v, hv⟩ := ih
        obtain ⟨v', hv', -⟩ := exists_shiftedAcousticTrace_derivative J j
          (contDiff_ambientWord J hf q) hv
        exact ⟨v', hv'⟩
  choose G hG using hex
  have huniq {u v : C(X, Vec)} (h : ∀ p : TraceCover, u (traceCoverMap p) = v (traceCoverMap p)) :
      u = v := by
    refine ContinuousMap.ext fun x => ?_
    obtain ⟨p, rfl⟩ := isOpenQuotientMap_traceCoverMap.surjective x
    exact h p
  refine ⟨G, huniq fun p => (hG [] p).trans (hg p).symm, fun q j s => ?_, hG⟩
  obtain ⟨v', hv', hd⟩ := exists_shiftedAcousticTrace_derivative J j
    (contDiff_ambientWord J hf q) (hG q)
  have he : v' = G (j :: q) := huniq fun p => (hv' p).trans (hG (j :: q) p).symm
  rw [← he]
  exact hd.hasDerivAt_continuous_flow s

private theorem exists_mem_Icc_coe_eq (a : UnitAddCircle) :
    ∃ s ∈ Icc (0 : ℝ) 1, (s : UnitAddCircle) = a := by
  have ha : a ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Icc 0 (0 + 1) := by
    rw [AddCircle.coe_image_Icc_eq]
    exact mem_univ a
  obtain ⟨s, hs, he⟩ := ha
  rw [zero_add] at hs
  exact ⟨s, hs, he⟩

private theorem exists_traceCover_mem_Icc (x : X) :
    ∃ p : TraceCover, p.1 ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ traceCoverMap p = x := by
  obtain ⟨s, hs, hsa⟩ := exists_mem_Icc_coe_eq x.1.1
  obtain ⟨t, ht, htb⟩ := exists_mem_Icc_coe_eq x.1.2
  exact ⟨((s, t), x.2), ⟨hs, ht⟩, Prod.ext (Prod.ext hsa htb) rfl⟩

private theorem norm_ambientWord_le {J : ℝ} (hJ : 1 ≤ J) {f : E → Vec}
    (hf : ContDiff ℝ ∞ f) {M : ℕ} {σ : ℝ} (hσ₀ : 0 ≤ σ) {p : E} (hp : ‖p.2‖ = 1)
    (h : ∀ i ≤ M, ‖iteratedFDeriv ℝ i f p‖ ≤ σ) {q : List Letter} (hq : q.length ≤ M) :
    ‖ambientWord J f q p‖ ≤ (2 ^ (M + 2)) ^ M * σ := by
  have hb := norm_iteratedFDeriv_ambientWord_le hJ hf hp h q 0 (by rwa [Nat.zero_add])
  rw [norm_iteratedFDeriv_zero] at hb
  have h1 : (1 : ℝ) ≤ 2 ^ (M + 2) := one_le_pow₀ one_le_two
  exact hb.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 hq) hσ₀)

private theorem norm_section_le_of_cover {v : C(X, Vec)} {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ p : TraceCover, p.1 ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 → ‖v (traceCoverMap p)‖ ≤ C) :
    ‖v‖ ≤ C := by
  refine (ContinuousMap.norm_le v hC).mpr fun x => ?_
  obtain ⟨p, hp, hpx⟩ := exists_traceCover_mem_Icc x
  rw [← hpx]
  exact hv p hp

private theorem norm_ambientWord_section_le {J : ℝ} (hJ : 1 ≤ J) {f : E → Vec}
    (hf : ContDiff ℝ ∞ f) {M : ℕ} {σ : ℝ} (hσ₀ : 0 ≤ σ)
    (hσ : ∀ i ≤ M, ∀ θ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ y : UnitSphere,
      ‖iteratedFDeriv ℝ i f (θ, (y : Space))‖ ≤ σ) {q : List Letter} (hq : q.length ≤ M)
    (p : TraceCover) (hp : p.1 ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    ‖ambientWord J f q (traceCoverAmbient p)‖ ≤ (2 ^ (M + 2)) ^ M * σ := by
  have hy : ‖((p.1, (p.2 : Space)) : E).2‖ = 1 := mem_sphere_zero_iff_norm.mp p.2.property
  have h (i : ℕ) (hi : i ≤ M) : ‖iteratedFDeriv ℝ i f (p.1, (p.2 : Space))‖ ≤ σ :=
    hσ i hi p.1 hp p.2
  have he : traceCoverAmbient p = (p.1, (p.2 : Space)) := rfl
  rw [he]
  exact norm_ambientWord_le hJ hf hσ₀ hy h hq

/-- Corollary 6.4, the initial data: a section with a smooth ambient formula has tangential words of
every order, and the words through order `M` are bounded by the jets of the formula on one period,
with a constant independent of `J ≥ 1`. -/
theorem exists_finiteAcoustic_initial_words {J : ℝ} (hJ : 1 ≤ J) (g : C(X, Vec)) (f : E → Vec)
    (hf : ContDiff ℝ ∞ f)
    (hg : ∀ (θ : ℝ × ℝ) (y : UnitSphere),
      g (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = f (θ, y)) :
    ∃ g₀ : List Letter → C(X, Vec), g₀ [] = g ∧
      (∀ (q : List Letter) (j : Letter) (s : ℝ),
        HasDerivAt (fun r => (g₀ q).comp (finiteAcousticTangentialFlow J j r))
          ((g₀ (j :: q)).comp (finiteAcousticTangentialFlow J j s)) s) ∧
      ∀ (M : ℕ) (σ : ℝ), 0 ≤ σ →
        (∀ i ≤ M, ∀ θ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ y : UnitSphere,
          ‖iteratedFDeriv ℝ i f (θ, (y : Space))‖ ≤ σ) →
        ∀ q : List Letter, q.length ≤ M → ‖g₀ q‖ ≤ (2 ^ (M + 2)) ^ M * σ := by
  obtain ⟨G, h₀, hd, hG⟩ := exists_ambientWord_sections J g hf (fun p => hg p.1 p.2)
  refine ⟨G, h₀, hd, fun M σ hσ₀ hσ q hq => ?_⟩
  refine norm_section_le_of_cover (mul_nonneg (pow_nonneg (pow_nonneg zero_le_two _) _) hσ₀)
    fun p hp => ?_
  rw [hG q p]
  exact norm_ambientWord_section_le hJ hf hσ₀ hσ hq p hp

/-- Corollary 6.4, the initial data. Assumed: a family `f δ` of ambient formulas on the whole of `(ℝ
× ℝ) × Space`, smooth of all orders for each `δ ∈ [0, cap]`, with jets of every order continuous in
`(δ, z)` up to `δ = 0`, and `f 0 = 0` everywhere. Then the words through order `M` are at most `τ`
for all small dampings. The threshold `δ₀` depends on `f`, `M` and `τ`, hence is chosen after the
family is fixed (including its dependence on `ε`); it is the same for all radii `J ≥ 1`. The paper
gives the exact data only finite regularity and matching on the initial section; that they satisfy
these hypotheses is not proved. -/
theorem exists_damping_initial_words_le {cap : ℝ} (hcap : 0 < cap) (f : ℝ → E → Vec)
    (hf : ∀ δ ∈ Icc 0 cap, ContDiff ℝ ∞ (f δ))
    (hjet : ∀ i : ℕ, ContinuousOn (fun z : ℝ × E => iteratedFDeriv ℝ i (f z.1) z.2)
      (Icc 0 cap ×ˢ univ))
    (hzero : f 0 = 0) (M : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ δ₀ > (0 : ℝ), δ₀ ≤ cap ∧ ∀ δ ∈ Icc 0 δ₀, ∀ {J : ℝ}, 1 ≤ J → ∀ g : C(X, Vec),
      (∀ (θ : ℝ × ℝ) (y : UnitSphere),
        g (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = f δ (θ, y)) →
      ∃ g₀ : List Letter → C(X, Vec), g₀ [] = g ∧
        (∀ (q : List Letter) (j : Letter) (s : ℝ),
          HasDerivAt (fun r => (g₀ q).comp (finiteAcousticTangentialFlow J j r))
            ((g₀ (j :: q)).comp (finiteAcousticTangentialFlow J j s)) s) ∧
        ∀ q : List Letter, q.length ≤ M → ‖g₀ q‖ ≤ τ := by
  set K : Set E := (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ sphere (0 : Space) 1 with hK
  have hKc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod (isCompact_sphere 0 1)
  set σ : ℝ := τ / (2 ^ (M + 2)) ^ M with hσd
  have hσ : 0 < σ := by positivity
  have hone (i : ℕ) : ∃ δ₁ > (0 : ℝ), ∀ δ ∈ Icc 0 cap, δ ≤ δ₁ → ∀ z ∈ K,
      ‖iteratedFDeriv ℝ i (f δ) z‖ ≤ σ := by
    have hu := (isCompact_Icc.prod hKc).uniformContinuousOn_of_continuous
      ((hjet i).mono (prod_mono_right (subset_univ K)))
    obtain ⟨d, hd, h⟩ := Metric.uniformContinuousOn_iff.mp hu σ hσ
    refine ⟨d / 2, half_pos hd, fun δ hδ hδd z hz => ?_⟩
    have h1 := h (δ, z) ⟨hδ, hz⟩ (0, z) ⟨⟨le_rfl, hcap.le⟩, hz⟩ (by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_zero,
        abs_of_nonneg hδ.1]
      linarith only [hδd, hd])
    have h0 : iteratedFDeriv ℝ i (f 0) z = 0 := by
      rw [hzero, iteratedFDeriv_zero]
      rfl
    dsimp only at h1
    rw [h0, dist_zero_right] at h1
    exact h1.le
  choose d hd h using hone
  obtain ⟨δ₁, hδ₁, hmin⟩ : ∃ δ₁ > (0 : ℝ), ∀ i ≤ M, δ₁ ≤ d i := by
    refine ⟨(Finset.range (M + 1)).inf' ⟨0, by simp⟩ d, ?_, fun i hi => ?_⟩
    · exact (Finset.lt_inf'_iff _).mpr fun i _ => hd i
    · exact Finset.inf'_le d (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  refine ⟨min δ₁ cap, lt_min hδ₁ hcap, min_le_right _ _, fun δ hδ J hJ g hg => ?_⟩
  have hδc : δ ∈ Icc 0 cap := ⟨hδ.1, hδ.2.trans (min_le_right _ _)⟩
  obtain ⟨g₀, h₀, hder, hb⟩ := exists_finiteAcoustic_initial_words hJ g (f δ) (hf δ hδc) hg
  refine ⟨g₀, h₀, hder, fun q hq => (hb M σ hσ.le (fun i hi θ hθ y => ?_) q hq).trans_eq ?_⟩
  · exact h i δ hδc ((hδ.2.trans (min_le_left _ _)).trans (hmin i hi)) _ ⟨hθ, y.property⟩
  · rw [hσd]
    exact mul_div_cancel₀ _ (by positivity)

end NLW
