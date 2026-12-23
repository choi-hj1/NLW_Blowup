module

public import NLW.Acoustic.BaseFamilySeedCoreAssembly
public import NLW.Acoustic.OuterDampingSeedBase
public import NLW.Acoustic.OuterDampingCoreOrder
import NLW.Acoustic.OuterDampingSeedEquation
import NLW.Acoustic.BaseFamilySeedInputsAssembly
import NLW.Angular.ConeSurface
import all NLW.Acoustic.BaseFamilySeedCoreAssembly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The fixed points of the contraction for small damping

Proposition 6.1, the limit `δ → 0`. At small damping `δ` the fixed point `f.mid (u δ)` differs from
`f.mid (u 0)` by `O(δ)` in the intermediate norm, with corresponding bounds for the readout. This
file collects all properties of the fixed points which are used for the damping family. The outer
region does not enter.
-/

public section

noncomputable section

open Filter Function Metric MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "ST" => ℝ × Space
local notation "Slow" => Angles × Space
local notation "Chart" => ℝ × ℝ × Space
local notation "Cover" => Angles × ℝ × Space
local notation "Torus[" L₁ "," L₂ "]" => (AddCircle L₁ × AddCircle L₂)

variable {S I Lo M G Gm Q V : Type*} [Fintype S] {X : S → Type*} {E : S → Type*}
  [∀ i, MeasurableSpace (X i)] [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] {μ : (i : S) → Measure (X i)}
  {ν : I → (i : S) → Measure (X i)}
  [NormedAddCommGroup Lo] [NormedSpace ℝ Lo] [NormedAddCommGroup M] [InnerProductSpace ℝ M]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup Gm] [NormedSpace ℝ Gm]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [AddCommGroup V] [Module ℝ V]

/-- The contraction in the proof of Proposition 6.1: the corrections `rd (w δ)` of the fixed points
for the dampings `0 ≤ δ ≤ cap`. In the intermediate norm `w δ` differs from `w 0` by at most `Λ δ`,
and the readout `rd` is bounded with the constant `C` through the order of the base family. On the
ball `κ ≥ K` they have the budget `B` of the first derivatives and solve the interior equation at
the points `y ≠ 0`. The undamped seed is exact for `low < κ < K` with `k'` derivatives. For every
height `low₁` with `low ≤ low₁ < K` the seeds form a `DampingSeedFamily` of every order `k` between
`dampingCoreOrder` and `k'`. -/
structure DampingFixedFamily {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (α L K ε low B C Λ cap : ℝ) (k' : ℕ) (Ω : Angles) (g : ℝ → ℝ) (P : Cover → ℝ)
    (rd : W →ₗ[ℝ] (Torus[(1 : ℝ),(1 : ℝ)] × Space → ℝ)) (w : ℝ → W) : Prop where
  cap_pos : 0 < cap
  const_nonneg : 0 ≤ C
  lip_nonneg : 0 ≤ Λ
  lipschitz : ∀ δ ∈ Icc 0 cap, ‖w δ - w 0‖ ≤ Λ * δ
  regular : ∀ v, ContDiff ℝ (trialWaveBallOrder 2 + 3 : ℕ) (graphTrialSeedLift (rd v))
  bound : ∀ v, ∀ i ≤ trialWaveBallOrder 2 + 3, ∀ z,
    ‖iteratedFDeriv ℝ i (graphTrialSeedLift (rd v)) z‖ ≤ C * ‖v‖
  first : ∀ δ ∈ Icc 0 cap, ∀ θ : Angles, ∀ y : Space, ‖y‖ ≤ interiorSimilarityRadius α L K →
    let corr := fun q : ST ↦ graphTrialSeedLift (rd (w δ)) (q.1 • (ε⁻¹ • Ω) + θ, q.2)
    let x := similarityToHyperboloid y
    ‖hyperboloidDualVector x (gradient (fun w ↦ corr (0, w)) x)‖ ≤ B ∧
      |fderiv ℝ corr (0, x) (1, 0)| ≤ B
  ball : ∀ δ ∈ Icc 0 cap, ∀ θ : Angles, ∀ y : Space, y ≠ 0 →
    ‖y‖ ≤ interiorSimilarityRadius α L K → ∃ b : OrthonormalBasis (Fin 3) ℝ Space,
      let corr := fun q : ST ↦ graphTrialSeedLift (rd (w δ)) (q.1 • (ε⁻¹ • Ω) + θ, q.2)
      let x := similarityToHyperboloid y
      let graph := seedBallGraph α ε (hyperboloidReferenceHeight g) corr
      acousticInteriorResidual α δ (acousticInteriorCartesianFirst b graph (0, x))
        (acousticInteriorCartesianSecond b graph (0, x)) = 0
  seed_exact : DampingSeedExact ε α L K low Ω k'
    (dampingSeed α L K ε (seedRadialPotential α L g) P (graphTrialSeedLift (rd (w 0))))
  family : ∀ low₁, low ≤ low₁ → low₁ < K → ∀ k, dampingCoreOrder ≤ k → k ≤ k' →
    DampingSeedFamily α L K ε low₁ cap (C * Λ) k (trialWaveBallOrder 2 + 3) Ω
      (seedRadialPotential α L g) P (fun δ ↦ graphTrialSeedLift (rd (w δ)))

/-- Proposition 6.1, the limit `δ → 0`: the fixed points of the contraction for all small dampings
and the properties of their seeds. The hypotheses on the smooth core are those of
`SeedCoreEstimatesOrder` for an order `k' ≥ dampingCoreOrder`, and the residual slots are the
blended prescriptions of the operator (6.1) for the readout. The radial derivative and first jet
bounds `hbase` of the approximation and the listed smallness conditions on the parameters are also
assumed. No information about the outer region is used. The readout `rd` is bounded with two
derivatives by the intermediate norm, so it is continuous on the limits of smooth fields. -/
theorem SeedCoreEstimatesOrder.exists_fixedFamily [∀ i, CompleteSpace (E i)]
    [CompleteSpace Lo] [CompleteSpace M] {jet : V →ₗ[ℝ] SeedJoinedSlots E μ}
    {f : SeedCoreSolver E μ ν (joinedHigherSource jet) Lo M G Gm Q}
    {α L K ε low ρ B Bo : ℝ} {k' : ℕ} {Ω : Angles} {g : ℝ → ℝ}
    {P : Cover → ℝ} {val : V →ₗ[ℝ] (Torus[1,1] × Space → ℝ)}
    (hE : SeedCoreEstimatesOrder k' jet f α L K ε low ρ B Bo Ω P val) (hk' : dampingCoreOrder ≤ k')
    (hbase : ∃ (m M : ℝ → ℝ) (Tm A : ℝ), α * (Tm + ε / 2 * Bo) ≤ 1 / 2 ∧
      ∀ κ ∈ Ioo low (3 / 2 * K),
        α * κ * (M κ + ε / 2 * Bo) ^ 2 + 2 * (α * ScaledAcousticJet.angularCoeff α L κ *
          (A + ε / 2 * Bo) ^ 2) < 2 * (m κ - ε / 2 * Bo) ∧
        ∀ (θ : Angles) (y : UnitSphere) (e : OrthonormalBasis (Fin 3) ℝ Space),
          e 0 = (y : Space) →
          let p := acousticOuterFirst (scaledAcousticGraphJet (nullSphereRadius (α * L))
            (seedShellBase K ε Ω (seedRadialPotential α L g) P θ) 0 κ y e)
          m κ ≤ p.1 ∧ |p.1| ≤ M κ ∧ |p.2.1| ≤ Tm ∧ |p.2.2.1| ≤ A ∧ |p.2.2.2| ≤ A)
    (hα : 0 < α) (hL : 0 < L) (hαL : α * L < 1) (hK : 0 < K) (hcut : α * L * K ≤ 1 / 2)
    (hε : 0 < ε) (hB : 0 ≤ B) (hsmall : ε * B ≤ 1 / 3) (hbudget : α * ε * B ≤ 1)
    (hlow : 0 < low) (hlow' : low < K / 2) (hρ : Real.sinh (radialXi α L low) < ρ)
    (hg : ContDiff ℝ ∞ g) (hge : Function.Even g)
    (hgap : ∀ x, α ≤ 1 - ‖hyperboloidDualVector x (gradient (hyperboloidReferenceHeight g) x)‖ ^ 2)
    {J : Type*} (Y : J → Type*) [∀ j, TopologicalSpace (Y j)]
    [∀ j, MeasurableSpace (Y j)] [∀ j, OpensMeasurableSpace (Y j)]
    (m : (j : J) → Measure (Y j)) [∀ j, (m j).IsOpenPosMeasure] :
    ∃ rd : M →ₗ[ℝ] (Torus[1,1] × Space → ℝ),
      (∀ v, ∀ z : Slow, ‖z.2‖ ≤ Real.sinh (radialXi α L low) →
        graphTrialSeedLift (rd (f.mid (jet v))) z = graphTrialSeedLift (val v) z) ∧
      (∀ u, ContDiff ℝ k' (graphTrialSeedLift (rd u))) ∧
      (∃ C : ℝ, ∀ u, ∀ i ≤ 2, ∀ z : Slow,
        ‖iteratedFDeriv ℝ i (graphTrialSeedLift (rd u)) z‖ ≤ C * ‖u‖) ∧
      (SeedCoreResidualSlots f jet rd α L K ε low Ω g P Y m →
        ∃ (u : ℝ → SeedJoinedSlots E μ) (cap C Λ : ℝ), (∀ δ ∈ Icc 0 cap, u δ ∈ f.ball) ∧
          f.operator 0 (u 0) (u 0) = f.inject f.source ∧
          DampingFixedFamily α L K ε low B C Λ cap k' Ω g P rd (fun δ ↦ f.mid (u δ))) := by
  have h := hE.core
  unfold dampingCoreOrder at hk'
  obtain ⟨C₁, hC₁, hsob⟩ := hE.sobolev
  have hk2 : 2 ≤ k' := le_trans (by omega) hk'
  have hkN : trialWaveBallOrder 2 + 3 ≤ k' := le_trans (by omega) hk'
  have hlowK : low < K := by linarith only [hlow', hK]
  have hsmallκ {κ : ℝ} (hκ : κ < 3 / 2 * K) : α * L * κ < 1 := by
    have h1 := mul_lt_mul_of_pos_left hκ (mul_pos hα hL)
    linarith only [h1, hcut]
  have hρ₀ : 0 < Real.sinh (radialXi α L low) := Real.sinh_pos_iff.mpr
    (radialXi_pos hα hL hlow (hsmallκ (by linarith only [hlowK, hK])))
  obtain ⟨rd, C, hC, hval, -, hs, hb, -⟩ :=
    exists_seedInputs_global_readout ((f.mid : SeedJoinedSlots E μ →ₗ[ℝ] M) ∘ₗ jet) val _ hρ₀ hρ
      hC₁ hE.field_smooth hsob
  replace hval : ∀ v, ∀ z : Slow, ‖z.2‖ ≤ Real.sinh (radialXi α L low) →
      graphTrialSeedLift (rd (f.mid (jet v))) z = graphTrialSeedLift (val v) z := hval
  refine ⟨rd, hval, hs, ⟨C, fun u i hi z ↦ hb u i (hi.trans hk2) z⟩, fun slots ↦ ?_⟩
  obtain ⟨Ci, hCi, hCiB, hfirst⟩ := h.interior_first
  obtain ⟨Cs, hCs, hCsB, hshell⟩ := h.shell_first
  obtain ⟨mb, Mb, Tb, Ab, htime, hspace⟩ := hbase
  have hs2 (u : M) : ContDiff ℝ 2 (graphTrialSeedLift (rd u)) :=
    (hs u).of_le (by exact_mod_cast hk2)
  have hv2 (v : V) : ContDiff ℝ 2 (graphTrialSeedLift (val v)) :=
    (h.field_smooth v).of_le (by exact_mod_cast (by unfold trialWaveBallOrder; omega :
      2 ≤ trialWaveBallOrder 2 + 3))
  have hb2 (u : M) (i : ℕ) (hi : i ≤ 2) (z : Slow) :
      ‖iteratedFDeriv ℝ i (graphTrialSeedLift (rd u)) z‖ ≤ C * ‖u‖ := hb u i (by omega) z
  have hKlow : Real.sinh (radialXi α L K) < Real.sinh (radialXi α L low) :=
    sinh_radialXi_lt hα hL hlow hlowK
  -- Approximation of a field of the ball by the smooth core.
  have happrox {u : SeedJoinedSlots E μ} (hu : u ∈ f.ball) : ∃ v : ℕ → V,
      Tendsto (fun k ↦ jet (v k)) atTop (𝓝 u) ∧ ∀ z : Slow,
        ‖z.2‖ < Real.sinh (radialXi α L low) →
          Tendsto (fun k ↦ fderiv ℝ (graphTrialSeedLift (val (v k))) z) atTop
              (𝓝 (fderiv ℝ (graphTrialSeedLift (rd (f.mid u))) z)) ∧
            Tendsto (fun k ↦ fderiv ℝ (fderiv ℝ (graphTrialSeedLift (val (v k)))) z) atTop
              (𝓝 (fderiv ℝ (fderiv ℝ (graphTrialSeedLift (rd (f.mid u)))) z)) := by
    obtain ⟨s, hsm, hlim⟩ :=
      mem_closure_iff_seq_limit.mp (show u ∈ closure (Set.range jet) from hu.1)
    choose v hv using hsm
    have hjet : Tendsto (fun k ↦ jet (v k)) atTop (𝓝 u) := by simpa only [hv] using hlim
    refine ⟨v, hjet, fun z hz ↦ ?_⟩
    obtain ⟨d1, d2⟩ := seedInputs_readout_tendsto rd hs2 hb2
      ((f.mid.continuous.tendsto u).comp hjet) z
    have hgerm (k : ℕ) : graphTrialSeedLift (rd (f.mid (jet (v k)))) =ᶠ[𝓝 z]
        graphTrialSeedLift (val (v k)) := by
      have ho : IsOpen {w : Slow | ‖w.2‖ < Real.sinh (radialXi α L low)} :=
        isOpen_lt continuous_snd.norm continuous_const
      filter_upwards [ho.mem_nhds hz] with q hq
      exact hval (v k) q (le_of_lt hq)
    exact ⟨d1.congr fun k ↦ (hgerm k).fderiv_eq, d2.congr fun k ↦ (hgerm k).fderiv.fderiv_eq⟩
  have hcenter {u : SeedJoinedSlots E μ} {v : ℕ → V}
      (hv : Tendsto (fun k ↦ jet (v k)) atTop (𝓝 u)) (i : I) (c : ℝ) :
      Tendsto (fun k ↦ c * seedJoinedCenterNorm f.weight i (jet (v k))) atTop
        (𝓝 (c * seedJoinedCenterNorm f.weight i u)) :=
    (((continuous_seedJoinedCenterNorm f.weight i).tendsto u).comp hv).const_mul c
  -- First derivatives on the ball of null height `K`.
  have hfirst' {u : SeedJoinedSlots E μ} (hu : u ∈ f.ball) (θ : Angles) (x : Space)
      (hx : ‖x‖ ≤ Real.sinh (radialXi α L K)) :
      let corr := fun q : ST ↦ graphTrialSeedLift (rd (f.mid u)) (q.1 • (ε⁻¹ • Ω) + θ, q.2)
      ‖hyperboloidDualVector x (gradient (fun w ↦ corr (0, w)) x)‖ ≤ B ∧
        |fderiv ℝ corr (0, x) (1, 0)| ≤ B := by
    obtain ⟨v, hv, hlim⟩ := happrox hu
    obtain ⟨i, hi⟩ := hfirst θ x hx
    have hle : Ci * seedJoinedCenterNorm f.weight i u ≤ B :=
      (mul_le_mul_of_nonneg_left (hu.2 i) hCi).trans hCiB
    obtain ⟨h1, h2⟩ := seedCore_first_le_of_tendsto (ε := ε) Ω θ
      (fun k ↦ (hv2 (v k)).differentiable (by simp) (θ, x))
      ((hs2 (f.mid u)).differentiable (by simp) (θ, x)) (hlim (θ, x) (hx.trans_lt hKlow)).1
      (hcenter hv i Ci) (fun k ↦ hi (v k))
    exact ⟨h1.trans hle, h2.trans hle⟩
  -- The trial segment on the shell.
  have hseg {u : SeedJoinedSlots E μ} (hu : u ∈ f.ball) (θ : Angles) (κ : ℝ)
      (hκ : κ ∈ Ioo low (3 / 2 * K)) (y : UnitSphere) (e : OrthonormalBasis (Fin 3) ℝ Space)
      (he : e 0 = (y : Space)) :
      let jt := fun U : Chart → ℝ ↦ scaledAcousticGraphJet (nullSphereRadius (α * L)) U 0 κ y e
      ((κ, acousticOuterFirst (jt (seedShellBase K ε Ω (seedRadialPotential α L g) P θ))),
        ((0 : ℝ), acousticOuterFirst (jt (seedInputsNullField α L ε Ω
          (graphTrialSeedLift (rd (f.mid u))) θ)))) ∈
            seedChirpSegmentDomain (outerSeedChirpDomain α L) (ε / 2) := by
    intro jt
    have hκ₀ : 0 < κ := hlow.trans hκ.1
    have hx : ‖Real.sinh (radialXi α L κ) • (y : Space)‖ < Real.sinh (radialXi α L low) := by
      rw [norm_smul, mem_sphere_zero_iff_norm.mp y.property, mul_one, Real.norm_of_nonneg
        (Real.sinh_pos_iff.mpr (radialXi_pos hα hL hκ₀ (hsmallκ hκ.2))).le]
      exact sinh_radialXi_lt hα hL hlow hκ.1
    obtain ⟨v, hv, hlim⟩ := happrox hu
    obtain ⟨i, hi⟩ := hshell θ κ hκ y e he
    obtain ⟨d1, d2⟩ := hlim (θ, Real.sinh (radialXi α L κ) • (y : Space)) hx
    have hv := ((seedCore_outerFirst_le_of_tendsto (ε := ε) hα hL hκ₀ Ω θ y (fun k ↦ hv2 (v k))
      (hs2 (f.mid u)) d1 d2 e (hcenter hv i Cs) (fun k ↦ hi (v k))).trans
        (mul_le_mul_of_nonneg_left (hu.2 i) hCs)).trans hCsB
    obtain ⟨hsp, hbase⟩ := hspace κ hκ
    obtain ⟨b1, b2, b3, b4, b5⟩ := hbase θ y e he
    have n1 := (norm_fst_le _).trans hv
    have n2 := (norm_snd_le _).trans hv
    exact mem_outerSeedChirpDomain_segment hα.le hκ₀.le (half_pos hε).le
      (sub_pos.mpr (hsmallκ hκ.2)) b1 b2 b3 b4 b5 n1 ((norm_fst_le _).trans n2)
      ((norm_fst_le _).trans ((norm_snd_le _).trans n2))
      ((norm_snd_le _).trans ((norm_snd_le _).trans n2)) htime hsp
  -- The exact equation.
  have hreal {δ : ℝ} {u : SeedJoinedSlots E μ} (hu : u ∈ f.ball)
      (heq : f.operator δ u u = f.inject (f.source + δ • f.chirp)) :=
    slots.realization hα hL hαL hK hε hB hsmall hbudget hg hge hgap hs2 hb2 h.base_regular
      hu hu.1 heq
      (fun θ x hx ↦ hfirst' hu θ x (norm_le_sinh_of_le_seedInputsHeight hα hL hK hx)) (hseg hu)
  obtain ⟨cap, hcap, u, Λ, hΛ, hfix, hdiff⟩ := f.exists_fixedPoints
  -- The trial equation on the shell.
  have hshellEq : ∀ δ ∈ Icc 0 cap, ∀ θ : Angles, ∀ κ ∈ Ioo low K, ∀ y : UnitSphere,
      ∃ e : OrthonormalBasis (Fin 3) ℝ Space, e 0 = (y : Space) ∧
        let J := nullSphereRadius (α * L)
        let Ga := seedShellBase K ε Ω (seedRadialPotential α L g) P θ
        let corr := seedInputsNullField α L ε Ω (graphTrialSeedLift (rd (f.mid (u δ)))) θ
        let p := acousticOuterFirst (scaledAcousticGraphJet J Ga 0 κ y e)
        let p₂ := acousticOuterSecond (scaledAcousticGraphJet J Ga 0 κ y e)
        let v := acousticOuterFirst (scaledAcousticGraphJet J corr 0 κ y e)
        let v₂ := acousticOuterSecond (scaledAcousticGraphJet J corr 0 κ y e)
        ((κ, p), (0, v)) ∈ seedChirpSegmentDomain (outerSeedChirpDomain α L) (ε / 2) ∧
        (1 * (ε / 2)) * (outerSeedTrialOperator α L κ (ε / 2) p v v p₂ v₂ +
          δ * seedChirpCoefficient (outerSeedChirp α L) (ε / 2) 1 1 (κ, p) (0, v) (0, v)) =
            -1 * acousticOuterResidual α L κ 0 p p₂ +
              δ * seedChirpSource (outerSeedChirp α L) 1 1 (κ, p) := by
    intro δ hδ θ κ hκ y
    obtain ⟨e, he⟩ := exists_acoustic_orthonormalBasis_radial y
    have hκ₀ : 0 < κ := hlow.trans hκ.1
    have hκ₂ : κ < 3 / 2 * K := hκ.2.trans (by linarith only [hK])
    have hsinh := Real.sinh_pos_iff.mpr (radialXi_pos hα hL hκ₀ (hsmallκ hκ₂))
    have hheight := seedInputsHeight_sinh_smul hα hL hκ₀ (hsmallκ hκ₂) y
    have hdir := sphereNormalize_pos_smul y hsinh
    have hy : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
    have hz : ((θ, Real.sinh (radialXi α L κ) • (y : Space)) : Slow) ∈
        seedInputsRegion α L low := by
      refine ⟨smul_ne_zero hsinh.ne' (norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero)), ?_⟩
      change ‖Real.sinh (radialXi α L κ) • (y : Space)‖ < _
      rw [norm_smul, hy, mul_one, Real.norm_of_nonneg hsinh.le]
      exact sinh_radialXi_lt hα hL hlow hκ.1
    have hfin := (hreal (hfix δ hδ).1 (hfix δ hδ).2 _ hz).2 (hheight.trans_lt hκ₂) e
      (he.trans (by rw [hdir]))
    refine ⟨e, he, hseg (hfix δ hδ).1 θ κ ⟨hκ.1, hκ₂⟩ y e he, ?_⟩
    simp only [seedInputsOuterTrial, seedInputsOuterSource, hheight, hdir] at hfin
    rw [one_mul, neg_one_mul]
    exact hfin
  have h0 : (0 : ℝ) ∈ Icc 0 cap := ⟨le_rfl, hcap.le⟩
  have hsource : f.operator 0 (u 0) (u 0) = f.inject f.source := by
    have h' := (hfix 0 h0).2
    rwa [zero_smul, add_zero] at h'
  let S (δ : ℝ) : Slow → ℝ := graphTrialSeedLift (rd (f.mid (u δ)))
  have hSper (δ : ℝ) (i : Fin 2) (z : Slow) :
      S δ (z.1 + Fin.cases (1, 0) (fun _ ↦ (0, 1)) i, z.2) = S δ z := by
    obtain ⟨p₁, p₂⟩ := graphTrialSeedLift_periodic (rd (f.mid (u δ)))
    refine Fin.cases ?_ (fun _ ↦ ?_) i
    · have h' := p₁ z
      rwa [show z + (((1 : ℝ), (0 : ℝ)), (0 : Space)) = (z.1 + (1, 0), z.2) from
        Prod.ext rfl (add_zero _)] at h'
    · have h' := p₂ z
      rwa [show z + (((0 : ℝ), (1 : ℝ)), (0 : Space)) = (z.1 + (0, 1), z.2) from
        Prod.ext rfl (add_zero _)] at h'
  have hseedEq (δ : ℝ) (hδ : δ ∈ Icc 0 cap) (θ : Angles) (κ : ℝ) (hκ : κ ∈ Ioo low K)
      (y : UnitSphere) := dampingSeed_equation hα hL hK hε hg (hs2 (f.mid (u δ))) θ
    (hlow.trans hκ.1) y (h.base_regular θ κ hκ y) (hshellEq δ hδ θ κ hκ y)
  have hexact : DampingSeedExact ε α L K low Ω k'
      (dampingSeed α L K ε (seedRadialPotential α L g) P (S 0)) :=
    dampingSeedExact_of_data hα hL hK (fun κ hκ ↦ contDiffAt_seedRadialPotential hα hL hκ hg)
      hE.approx_smooth hE.approx_periodic (hs _) (hSper 0) hlow (hseedEq 0 h0)
  have hfam : ∀ low₁, low ≤ low₁ → low₁ < K → ∀ k, dampingCoreOrder ≤ k → k ≤ k' →
      DampingSeedFamily α L K ε low₁ cap (C * Λ) k (trialWaveBallOrder 2 + 3) Ω
        (seedRadialPotential α L g) P S := by
    intro low₁ hll hlK₁ k hk hkk
    unfold dampingCoreOrder at hk
    exact
      { alpha_pos := hα
        scale_pos := hL
        cut_pos := hK
        scale_cut := hcut
        low_pos := hlow.trans_le hll
        low_lt := hlK₁
        cap_pos := hcap
        const_nonneg := mul_nonneg hC hΛ
        order := by omega
        order_le := le_trans (by omega) hk
        background_smooth := fun κ hκ ↦ contDiffAt_seedRadialPotential hα hL hκ hg
        approx_smooth := fun q hq hq0 ↦ (hE.approx_smooth q ⟨hll.trans_lt hq.1, hq.2⟩ hq0).of_le
          (by exact_mod_cast hkN)
        approx_periodic := hE.approx_periodic
        smooth := fun δ _ ↦ (hs _).of_le (by exact_mod_cast hkk)
        periodic := fun δ _ i z ↦ hSper δ i z
        lipschitz := fun δ hδ i hi z ↦ by
          have he : (fun z ↦ S δ z - S 0 z) =
              graphTrialSeedLift (rd (f.mid (u δ) - f.mid (u 0))) := by
            funext z
            simp only [S, graphTrialSeedLift, map_sub, Pi.sub_apply]
          rw [he]
          refine (hb _ i (hi.trans hkk) z).trans ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left ((map_sub f.mid (u δ) (u 0)) ▸ hdiff δ hδ) hC
        equation := fun δ hδ θ κ hκ y ↦ hseedEq δ hδ θ κ ⟨hll.trans_lt hκ.1, hκ.2⟩ y }
  -- The equation on the ball.
  have hballEq : ∀ δ ∈ Icc 0 cap, ∀ θ : Angles, ∀ y : Space, y ≠ 0 →
      ‖y‖ ≤ interiorSimilarityRadius α L K → ∃ b : OrthonormalBasis (Fin 3) ℝ Space,
        let corr := fun q : ST ↦ graphTrialSeedLift (rd (f.mid (u δ))) (q.1 • (ε⁻¹ • Ω) + θ, q.2)
        let x := similarityToHyperboloid y
        let graph := seedBallGraph α ε (hyperboloidReferenceHeight g) corr
        acousticInteriorResidual α δ (acousticInteriorCartesianFirst b graph (0, x))
          (acousticInteriorCartesianSecond b graph (0, x)) = 0 := by
    intro δ hδ θ y hy hyr
    refine ⟨slots.basis, ?_⟩
    have hxK := norm_similarityToHyperboloid_le_sinh hα hL hK hyr
    have hy1 : ‖y‖ < 1 := hyr.trans_lt (by
      have hpK : 0 < α * L * K := by positivity
      rw [interiorSimilarityRadius, div_lt_one (by positivity)]
      linarith only [hpK])
    have hx : similarityToHyperboloid y ≠ 0 := by
      have h1 : 0 < 1 - ‖y‖ ^ 2 :=
        sub_pos.mpr (pow_lt_one₀ (norm_nonneg y) hy1 two_ne_zero)
      exact smul_ne_zero (inv_ne_zero (Real.sqrt_pos.mpr h1).ne') hy
    have hκ : K ≤ seedInputsHeight α L (similarityToHyperboloid y) := by
      by_contra hn
      have h1 := sinh_radialXi_lt hα hL (seedInputsHeight_pos hα hL _) (not_le.mp hn)
      rw [radialXi_seedInputsHeight hα hL, Real.sinh_arsinh] at h1
      exact (hxK.trans_lt h1).false
    exact (hreal (hfix δ hδ).1 (hfix δ hδ).2 (θ, similarityToHyperboloid y)
      ⟨hx, hxK.trans_lt hKlow⟩).1 hκ
  exact ⟨u, cap, C, Λ, fun δ hδ ↦ (hfix δ hδ).1, hsource,
    { cap_pos := hcap
      const_nonneg := hC
      lip_nonneg := hΛ
      lipschitz := fun δ hδ ↦ (map_sub f.mid (u δ) (u 0)) ▸ hdiff δ hδ
      regular := fun v ↦ (hs v).of_le (by exact_mod_cast hkN)
      bound := fun v i hi z ↦ hb v i (hi.trans hkN) z
      first := fun δ hδ θ y hy ↦ hfirst' (hfix δ hδ).1 θ _
        (norm_similarityToHyperboloid_le_sinh hα hL hK hy)
      ball := hballEq
      seed_exact := hexact
      family := hfam }⟩

end NLW
