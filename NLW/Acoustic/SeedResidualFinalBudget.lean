module

public import NLW.Acoustic.SeedResidualFinalInstance
public import NLW.Acoustic.BaseFamilySeedCoreAssembly
public import NLW.Acoustic.JoinedLinearSeedRead
import all NLW.Acoustic.BaseFamilySeedCoreAssembly
import NLW.Acoustic.BaseFamilySeedInputsAssembly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The segments of the trial fields

The contraction in the proof of Proposition 6.1. Let the estimates `SeedCoreEstimates` on the smooth
core hold, and let `rd` be a readout of the intermediate slots with its values on the smooth fields,
two continuous derivatives and the bound of the derivatives of order at most two. For a field in the
trial ball the first derivatives of its readout satisfy the bounds `B` for `κ ≥ K` and `Bo` for `low
< κ < 3 K / 2`, because it is a limit of smooth fields. Under the listed smallness conditions on the
parameters and the bounds of the first derivatives of the approximation, the segments of the two
prescriptions are nondegenerate, which is `SeedResidualFinalSegments`.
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
local notation "Torus" => (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))
local notation "stdBasis" => EuclideanSpace.basisFun (Fin 3) ℝ

open JoinedParams (SeedTheory)

variable {S I Lo M G Gm Q V : Type*} [Fintype S] {X : S → Type*} {E : S → Type*}
  [∀ i, MeasurableSpace (X i)] [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] {μ : (i : S) → Measure (X i)}
  {ν : I → (i : S) → Measure (X i)}
  [NormedAddCommGroup Lo] [NormedSpace ℝ Lo] [NormedAddCommGroup M] [InnerProductSpace ℝ M]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup Gm] [NormedSpace ℝ Gm]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [AddCommGroup V] [Module ℝ V]

/-- The contraction in the proof of Proposition 6.1: the first derivatives of the readout of a field
`u` in the trial ball, for `κ ≥ K` in the physical chart and for `low < κ < 3 K / 2` in the null
chart. -/
theorem SeedCoreEstimates.seedResidual_first_le {jet : V →ₗ[ℝ] SeedJoinedSlots E μ}
    {f : SeedCoreSolver E μ ν (joinedHigherSource jet) Lo M G Gm Q} {α L K ε low ρ B Bo : ℝ}
    {Ω : Angles} {P : Cover → ℝ} {val : V →ₗ[ℝ] (Torus × Space → ℝ)}
    (h : SeedCoreEstimates jet f α L K ε low ρ B Bo Ω P val) (hα : 0 < α) (hL : 0 < L)
    (hcut : α * L * K ≤ 1 / 2) (hlow : 0 < low) (hlowK : low < K) {rd : M →ₗ[ℝ] (Torus × Space → ℝ)}
    (hval : ∀ v, ∀ z : Slow, ‖z.2‖ ≤ Real.sinh (radialXi α L low) →
      graphTrialSeedLift (rd (f.mid (jet v))) z = graphTrialSeedLift (val v) z)
    (hs : ∀ u, ContDiff ℝ 2 (graphTrialSeedLift (rd u)))
    (hb : ∃ C : ℝ, ∀ u, ∀ i ≤ 2, ∀ z : Slow,
      ‖iteratedFDeriv ℝ i (graphTrialSeedLift (rd u)) z‖ ≤ C * ‖u‖)
    {u : SeedJoinedSlots E μ} (hu : u ∈ f.ball) :
    (∀ (θ : Angles) (x : Space), ‖x‖ ≤ Real.sinh (radialXi α L K) →
      let corr := fun q : ST => graphTrialSeedLift (rd (f.mid u)) (q.1 • (ε⁻¹ • Ω) + θ, q.2)
      ‖hyperboloidDualVector x (gradient (fun w => corr (0, w)) x)‖ ≤ B ∧
        |fderiv ℝ corr (0, x) (1, 0)| ≤ B) ∧
    ∀ (θ : Angles), ∀ κ ∈ Ioo low (3 / 2 * K),
        ∀ (y : UnitSphere) (e : OrthonormalBasis (Fin 3) ℝ Space),
      e 0 = (y : Space) → ‖acousticOuterFirst (scaledAcousticGraphJet (nullSphereRadius (α * L))
        (seedInputsNullField α L ε Ω (graphTrialSeedLift (rd (f.mid u))) θ) 0 κ y e)‖ ≤ Bo := by
  obtain ⟨C, hb⟩ := hb
  obtain ⟨Ci, hCi, hCiB, hfirst⟩ := h.interior_first
  obtain ⟨Cs, hCs, hCsB, hshell⟩ := h.shell_first
  have hv2 (v : V) : ContDiff ℝ 2 (graphTrialSeedLift (val v)) :=
    (h.field_smooth v).of_le (by exact_mod_cast (by unfold trialWaveBallOrder; omega :
      2 ≤ trialWaveBallOrder 2 + 3))
  have hKlow : Real.sinh (radialXi α L K) < Real.sinh (radialXi α L low) :=
    sinh_radialXi_lt hα hL hlow hlowK
  have hsmallκ {κ : ℝ} (hκ : κ < 3 / 2 * K) : α * L * κ < 1 := by
    have h1 := mul_lt_mul_of_pos_left hκ (mul_pos hα hL)
    linarith only [h1, hcut]
  -- smooth fields whose derivatives converge
  obtain ⟨s, hsm, hlim⟩ := mem_closure_iff_seq_limit.mp (show u ∈ closure (Set.range jet) from hu.1)
  choose v hv using hsm
  have hjet : Tendsto (fun k => jet (v k)) atTop (𝓝 u) := by simpa only [hv] using hlim
  have hconv (z : Slow) (hz : ‖z.2‖ < Real.sinh (radialXi α L low)) :
      Tendsto (fun k => fderiv ℝ (graphTrialSeedLift (val (v k))) z) atTop
          (𝓝 (fderiv ℝ (graphTrialSeedLift (rd (f.mid u))) z)) ∧
        Tendsto (fun k => fderiv ℝ (fderiv ℝ (graphTrialSeedLift (val (v k)))) z) atTop
          (𝓝 (fderiv ℝ (fderiv ℝ (graphTrialSeedLift (rd (f.mid u)))) z)) := by
    obtain ⟨d1, d2⟩ := seedInputs_readout_tendsto rd hs hb
      ((f.mid.continuous.tendsto u).comp hjet) z
    have hgerm (k : ℕ) : graphTrialSeedLift (rd (f.mid (jet (v k)))) =ᶠ[𝓝 z]
        graphTrialSeedLift (val (v k)) := by
      have ho : IsOpen {w : Slow | ‖w.2‖ < Real.sinh (radialXi α L low)} :=
        isOpen_lt continuous_snd.norm continuous_const
      filter_upwards [ho.mem_nhds hz] with q hq
      exact hval (v k) q (le_of_lt hq)
    exact ⟨d1.congr fun k => (hgerm k).fderiv_eq, d2.congr fun k => (hgerm k).fderiv.fderiv_eq⟩
  have hcenter (i : I) (c : ℝ) :
      Tendsto (fun k => c * seedJoinedCenterNorm f.weight i (jet (v k))) atTop
        (𝓝 (c * seedJoinedCenterNorm f.weight i u)) :=
    (((continuous_seedJoinedCenterNorm f.weight i).tendsto u).comp hjet).const_mul c
  constructor
  · intro θ x hx
    obtain ⟨i, hi⟩ := hfirst θ x hx
    have hle : Ci * seedJoinedCenterNorm f.weight i u ≤ B :=
      (mul_le_mul_of_nonneg_left (hu.2 i) hCi).trans hCiB
    obtain ⟨h1, h2⟩ := seedCore_first_le_of_tendsto (ε := ε) Ω θ
      (fun k => (hv2 (v k)).differentiable (by simp) (θ, x))
      ((hs (f.mid u)).differentiable (by simp) (θ, x)) (hconv (θ, x) (hx.trans_lt hKlow)).1
      (hcenter i Ci) (fun k => hi (v k))
    exact ⟨h1.trans hle, h2.trans hle⟩
  · intro θ κ hκ y e he
    have hκ₀ : 0 < κ := hlow.trans hκ.1
    have hx : ‖Real.sinh (radialXi α L κ) • (y : Space)‖ < Real.sinh (radialXi α L low) := by
      rw [norm_smul, mem_sphere_zero_iff_norm.mp y.property, mul_one, Real.norm_of_nonneg
        (Real.sinh_pos_iff.mpr (radialXi_pos hα hL hκ₀ (hsmallκ hκ.2))).le]
      exact sinh_radialXi_lt hα hL hlow hκ.1
    obtain ⟨i, hi⟩ := hshell θ κ hκ y e he
    obtain ⟨d1, d2⟩ := hconv (θ, Real.sinh (radialXi α L κ) • (y : Space)) hx
    exact ((seedCore_outerFirst_le_of_tendsto (ε := ε) hα hL hκ₀ Ω θ y (fun k => hv2 (v k))
      (hs (f.mid u)) d1 d2 e (hcenter i Cs) (fun k => hi (v k))).trans
        (mul_le_mul_of_nonneg_left (hu.2 i) hCs)).trans hCsB

/-- The contraction in the proof of Proposition 6.1: the segments of the readouts of the trial ball
are nondegenerate. The bounds `hbase` of the first derivatives of the approximation, and the
smallness conditions, are those of `SeedCoreEstimatesOrder.exists_fixedFamily`. -/
theorem seedResidual_segments {q : JoinedParams} {P₁ : joinedSmoothAlgebra (ℝ × Slow)} {m mid c : ℕ}
    {y₀ : UnitSphere}
    {Ev Ed : q.FieldSlots m (some y₀) → q.Field 32 (some y₀) →L[ℝ] q.SourceSlots 0 (some y₀)}
    {src chirp : q.SupSource m y₀} {r cap t t' d b : ℝ}
    {h : SeedTheory q P₁ m mid c y₀ Ev Ed src chirp r cap t t' d b} {low ρ B Bo : ℝ} {P : Cover → ℝ}
    (hest : SeedCoreEstimates (q.fieldJet m (some y₀)) h.solver q.α q.L q.K q.ε low ρ B Bo q.Ω P
        q.seedValue)
    {rd : q.FieldSlots mid (some y₀) →ₗ[ℝ] (Torus × Space → ℝ)}
        (hrd : SeedResidualFinalReadout h low rd)
    {g : ℝ → ℝ} (hg : SeedTrialOpProfile q g)
    (hgap : ∀ x, q.α ≤ 1 -
        ‖hyperboloidDualVector x (gradient (hyperboloidReferenceHeight g) x)‖ ^ 2)
    (hbase : ∃ (mb Mb : ℝ → ℝ) (Tb Ab : ℝ), q.α * (Tb + q.ε / 2 * Bo) ≤ 1 / 2 ∧
      ∀ κ ∈ Ioo low (3 / 2 * q.K),
        q.α * κ * (Mb κ + q.ε / 2 * Bo) ^ 2 + 2 * (q.α * ScaledAcousticJet.angularCoeff q.α q.L κ *
          (Ab + q.ε / 2 * Bo) ^ 2) < 2 * (mb κ - q.ε / 2 * Bo) ∧
        ∀ (θ : Angles) (y : UnitSphere) (e : OrthonormalBasis (Fin 3) ℝ Space),
          e 0 = (y : Space) →
          let p := acousticOuterFirst (scaledAcousticGraphJet (nullSphereRadius (q.α * q.L))
            (seedShellBase q.K q.ε q.Ω (seedRadialPotential q.α q.L g) P θ) 0 κ y e)
          mb κ ≤ p.1 ∧ |p.1| ≤ Mb κ ∧ |p.2.1| ≤ Tb ∧ |p.2.2.1| ≤ Ab ∧ |p.2.2.2| ≤ Ab)
    (hB : 0 ≤ B) (hsmall : q.ε * B ≤ 1 / 3) (hbudget : q.α * q.ε * B ≤ 1) (hlow : 0 < low)
    (hlowK : low < q.K) :
    SeedResidualFinalSegments q g P low
      {f | ∃ v ∈ h.solver.ball, f = graphTrialSeedLift (rd (h.solver.mid v))} := by
  have hα := q.alpha_pos
  have hL := q.L_pos
  have hK := q.K_pos
  have hε := q.eps_pos
  have hcut : q.α * q.L * q.K ≤ 1 / 2 := by
    have h₁ : q.α * q.L * (3 * q.K) < 1 := q.cap
    have h₂ : 0 < q.α * q.L * q.K := mul_pos (mul_pos hα hL) hK
    linarith only [h₁, h₂]
  have hval (v : q.fieldSpace) (z : Slow) (hz : ‖z.2‖ ≤ Real.sinh (radialXi q.α q.L low)) :
      graphTrialSeedLift (rd (h.solver.mid (q.fieldJet m (some y₀) v))) z =
        graphTrialSeedLift (q.seedValue v) z :=
    (hrd.value v z hz).trans (congrFun (q.lift_seedValue v) z).symm
  constructor
  · rintro f ⟨v, hv, rfl⟩ z hz
    obtain ⟨g₁, g₂⟩ := (hest.seedResidual_first_le hα hL hcut hlow hlowK hval hrd.smooth
        hrd.bounded
      hv).1 z.1 z.2 (norm_le_sinh_of_le_seedInputsHeight hα hL hK hz)
    exact seedInputsBall_segment hα hε hB hsmall hbudget hg.smooth hg.even (hrd.smooth _) stdBasis
      (hgap z.2) g₁ g₂
  · rintro f ⟨v, hv, rfl⟩ z hz hκ e he
    have hlowz : low < seedInputsHeight q.α q.L z.2 := lt_seedInputsHeight hα hL hz.2
    have hv := (hest.seedResidual_first_le hα hL hcut hlow hlowK hval hrd.smooth hrd.bounded
      hv).2 z.1 _ ⟨hlowz, hκ⟩ (sphereNormalize z.2) e he
    obtain ⟨mb, Mb, Tb, Ab, htime, hspace⟩ := hbase
    obtain ⟨hsp, hb⟩ := hspace _ ⟨hlowz, hκ⟩
    obtain ⟨b1, b2, b3, b4, b5⟩ := hb z.1 (sphereNormalize z.2) e he
    have n1 := (norm_fst_le _).trans hv
    have n2 := (norm_snd_le _).trans hv
    exact mem_outerSeedChirpDomain_segment hα.le (hlow.trans hlowz).le (half_pos hε).le
      (sub_pos.mpr (mul_seedInputsHeight_lt_one hα hL hz.1)) b1 b2 b3 b4 b5 n1
          ((norm_fst_le _).trans n2)
      ((norm_fst_le _).trans ((norm_snd_le _).trans n2))
      ((norm_snd_le _).trans ((norm_snd_le _).trans n2)) htime hsp

end NLW
