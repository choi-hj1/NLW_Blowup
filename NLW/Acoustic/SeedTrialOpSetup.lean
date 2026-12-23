module

public import NLW.Acoustic.SeedTrialOpActualBase
public import NLW.Acoustic.SeedTrialOpArgument
import NLW.Acoustic.SeedTrialOpChart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The trial ball satisfies the assumptions of the coefficient estimates

Proof of Lemma 6.2 in the ball. At every point of the ball with `ρ ≤ ρ_+ + 1`, in the hyperbolic
chart recentered at the point, for all small `ε`, the actual radial background and two trial fields
whose first derivatives have derivatives through order `m` at most one satisfy the assumptions of
the comparison of the operators: polynomial bounds of the jets of the background, of `α / W_b` and
of the normalized contraction of the Hessian, and nondegenerate denominators on the trial segments.
-/

public section

set_option linter.concreteInstances false

open Filter Set
open scoped BigOperators ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "ST" => ℝ × Space
local notation "Slow" => Angles × Space

variable {g : ℝ → ℝ}

/-- The time slope of the background is zero in every chart. -/
theorem seedTrialOpChartBase_time (b : OrthonormalBasis (Fin 3) ℝ Space)
    (hg : ContDiff ℝ ∞ g) (hge : Function.Even g) (x : Space) (z : ST) :
    (acousticInteriorCartesianFirst b (seedTrialOpChartBase g x) z).1 = 0 := by
  let F : Space → ℝ := fun y => hyperboloidReferenceHeight g (joinedHyperboloidBoost y (-x))
  have hF : ContDiff ℝ ∞ F := (contDiff_hyperboloidReferenceHeight hg hge).comp
    (contDiff_joinedHyperboloidBoost_fixed (-x))
  have h : HasFDerivAt (seedTrialOpChartBase g x) _ z :=
    HasFDerivAt.comp (g := F) z (hF.differentiable (by simp) z.2).hasFDerivAt hasFDerivAt_snd
  change fderiv ℝ (seedTrialOpChartBase g x) z ((1 : ℝ), (0 : Space)) = 0
  rw [h.fderiv]
  exact map_zero (fderiv ℝ F z.2)

/-- In the trial ball the two normalized denominators stay above one half. -/
theorem seedTrialOpGap_of_small {n : ℕ} {α ε B : ℝ} {p v : SeedFirstJet n} (hα : 0 < α) (hα₁ : α ≤ 1)
    (hε : 0 < ε) (hB : 0 ≤ B) (hεB : ε * ((n + 1) * B) ≤ 1 / 3) (hp : p.1 = 0)
    (hW : α ≤ seedSpacelike p) (ht : |v.1| ≤ B) (hs : ∀ i, |v.2 i| ≤ B) :
    ∀ t ∈ Icc (0 : ℝ) 1, SeedTrialOpGap α (α * ε / 2) p v t := by
  intro t ht'
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hBB : B ≤ (n + 1) * B := le_mul_of_one_le_left hB (by linarith)
  have hsum : ∑ i, v.2 i ^ 2 ≤ ((n + 1) * B) ^ 2 := by
    calc ∑ i, v.2 i ^ 2 ≤ ∑ _i : Fin n, B ^ 2 :=
        Finset.sum_le_sum fun i _ => sq_le_sq' (abs_le.mp (hs i)).1 (abs_le.mp (hs i)).2
      _ = n * B ^ 2 := by simp
      _ ≤ ((n + 1) * B) ^ 2 := by nlinarith [sq_nonneg B, mul_nonneg hn (sq_nonneg B)]
  have hbudget : α * ε * ((n + 1) * B) ≤ min 1 2 := by
    rw [min_eq_left one_le_two, mul_assoc]
    have h0 : 0 ≤ ε * ((n + 1) * B) := by positivity
    calc α * (ε * ((n + 1) * B)) ≤ 1 * (1 / 3) := mul_le_mul hα₁ hεB h0 zero_le_one
      _ ≤ 1 := by norm_num
  obtain ⟨h1, h2⟩ := seed_normalized_gap_lower_bounds (w₀ := 1) (κ := 1) hα hε
    (by positivity) one_pos (by rw [seedSlope, hp, add_zero]) (by rwa [one_mul]) (ht.trans hBB)
    hsum hεB hbudget ht'
  exact ⟨h2.trans (le_abs_self _), h1.trans (le_abs_self _)⟩

/-- The first jets along the clock orbits, at the points of the chart recentered at `x`,
of a field on the ball. -/
@[expose] noncomputable def seedTrialOpChartFirst (ε : ℝ) (Ω : Angles)
    (b : OrthonormalBasis (Fin 3) ℝ Space) (x : Space) (v : Slow → ℝ) (z : Slow) :
    SeedFirstJet 3 :=
  acousticInteriorCartesianFirst b (seedInputsOrbit ε Ω (seedBoostField x v) z.1) (0, z.2)

/-- The covariant second jets along the clock orbits, at the points of the chart
recentered at `x`, of a field on the ball. -/
@[expose] noncomputable def seedTrialOpChartSecond (ε : ℝ) (Ω : Angles)
    (b : OrthonormalBasis (Fin 3) ℝ Space) (x : Space) (v : Slow → ℝ) (z : Slow) :
    SeedHessianJet 3 :=
  acousticInteriorCartesianSecond b (seedInputsOrbit ε Ω (seedBoostField x v) z.1) (0, z.2)

/-- The first jet in the chart is linear in the field. -/
theorem seedTrialOpChartFirst_sub (ε : ℝ) (Ω : Angles) (b : OrthonormalBasis (Fin 3) ℝ Space) (x : Space)
    {v w : Slow → ℝ} (hv : ContDiff ℝ 1 v) (hw : ContDiff ℝ 1 w) (z : Slow) :
    seedTrialOpChartFirst ε Ω b x (v - w) z =
      seedTrialOpChartFirst ε Ω b x v z - seedTrialOpChartFirst ε Ω b x w z := by
  have hsV := contDiff_seedBoostField x (n := 1) (by simp) hv
  have hsW := contDiff_seedBoostField x (n := 1) (by simp) hw
  have h : seedBoostField x (v - w) = seedBoostField x v - seedBoostField x w := rfl
  have hVW : ContDiff ℝ 1 (seedBoostField x v - seedBoostField x w) := hsV.sub hsW
  rw [seedTrialOpChartFirst, seedTrialOpChartFirst, seedTrialOpChartFirst, h,
    acousticInteriorCartesianFirst_seedInputsOrbit b ε Ω hVW,
    acousticInteriorCartesianFirst_seedInputsOrbit b ε Ω hsV,
    acousticInteriorCartesianFirst_seedInputsOrbit b ε Ω hsW,
    fderiv_sub (hsV.differentiable one_ne_zero z) (hsW.differentiable one_ne_zero z)]
  rfl

/-- The derivatives through order `m` of the first derivatives of a field, along the clock and along
the frame, in the chart recentered at `x` are at most `η` at `θ`. For a general weight the bound of
the order `i` is `η * weight i`. The norm `𝒳_m` controls exactly these derivatives. -/
structure SeedTrialOpChartJets [SeedTrialOpWeight] (m : ℕ) (η ε : ℝ) (Ω : Angles)
    (b : OrthonormalBasis (Fin 3) ℝ Space) (v : Slow → ℝ) (θ : Angles) (x : Space) : Prop where
  time : SeedTrialOpJet m (fun z => (seedTrialOpChartFirst ε Ω b x v z).1) (θ, 0) η
  space : ∀ j, SeedTrialOpJet m (fun z => (seedTrialOpChartFirst ε Ω b x v z).2 j) (θ, 0) η

theorem SeedTrialOpChartJets.mono [SeedTrialOpWeight] {m : ℕ} {η η' ε : ℝ} {Ω : Angles}
    {b : OrthonormalBasis (Fin 3) ℝ Space} {v : Slow → ℝ} {θ : Angles} {x : Space}
    (h : SeedTrialOpChartJets m η ε Ω b v θ x) (hη : η ≤ η') : SeedTrialOpChartJets m η' ε Ω b v θ x :=
  ⟨h.time.mono hη, fun j => (h.space j).mono hη⟩

theorem SeedTrialOpChartJets.zero [SeedTrialOpWeight] (m : ℕ) {η : ℝ} (hη : 0 ≤ η) (ε : ℝ) (Ω : Angles)
    (b : OrthonormalBasis (Fin 3) ℝ Space) (θ : Angles) (x : Space) :
    SeedTrialOpChartJets m η ε Ω b 0 θ x := by
  have h (z : Slow) : seedTrialOpChartFirst ε Ω b x 0 z = 0 := by
    have h₀ : ContDiff ℝ 1 (0 : Slow → ℝ) := contDiff_const
    have h := seedTrialOpChartFirst_sub ε Ω b x h₀ h₀ z
    rwa [sub_self, sub_self] at h
  have h₀ : SeedTrialOpJet m (fun _ : Slow => (0 : ℝ)) (θ, 0) η := .const (by rwa [abs_zero])
  constructor
  · simp only [h]
    exact h₀
  · simp only [h]
    exact fun _ => h₀

/-- The bounds of two trial fields and of their difference. -/
theorem SeedTrialOpChartJets.first [SeedTrialOpWeight] {m : ℕ} {η ε : ℝ} {Ω : Angles}
    {b : OrthonormalBasis (Fin 3) ℝ Space} {v w : Slow → ℝ} {θ : Angles} {x : Space}
    (hv' : ContDiff ℝ 1 v) (hw' : ContDiff ℝ 1 w) (hv : SeedTrialOpChartJets m 1 ε Ω b v θ x)
    (hw : SeedTrialOpChartJets m 1 ε Ω b w θ x) (hd : SeedTrialOpChartJets m η ε Ω b (v - w) θ x) (Λ : ℝ) :
    SeedTrialOpFirst m Λ η 0 (seedTrialOpChartFirst ε Ω b x v) (seedTrialOpChartFirst ε Ω b x w) (θ, 0) := by
  have h₁ {f : Slow → ℝ} (hf : SeedTrialOpJet m f (θ, 0) 1) : SeedTrialOpJet m f (θ, 0) (Λ ^ 0) := by
    rwa [pow_zero]
  have h₂ {f g : Slow → ℝ} (hf : SeedTrialOpJet m f (θ, 0) η) (h : ∀ z, g z = f z) :
      SeedTrialOpJet m g (θ, 0) (Λ ^ 0 * η) := by
    rw [pow_zero, one_mul, show g = f from funext h]
    exact hf
  exact ⟨⟨h₁ hv.time, h₁ hw.time, h₂ hd.time fun z =>
      (congrArg Prod.fst (seedTrialOpChartFirst_sub ε Ω b x hv' hw' z)).symm⟩,
    fun j => ⟨h₁ (hv.space j), h₁ (hw.space j), h₂ (hd.space j) fun z =>
      (congrArg (fun P => P.2 j) (seedTrialOpChartFirst_sub ε Ω b x hv' hw' z)).symm⟩⟩

/-- Proof of Lemma 6.2 in the ball: the assumptions of the coefficient estimates at one point. The
exponent `k` depends only on `m`. The assumptions on the trial fields are bounds for the derivatives
through order `m` of their first derivatives in the chart at the point, with an arbitrary weight. -/
theorem exists_seedTrialOp_setup (m : ℕ) : ∃ k : ℕ, ∀ C₀ ℓ Ω₀ : ℝ, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      let α : ℝ := 2 / ((p : ℝ) - 1)
      let L := ε ^ 2 * ℓ
      C₀ ≤ ε⁻¹ ∧ 0 < α ∧ ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → Function.Even g →
        (∀ x ≠ 0, HasDerivAt (deriv g) (radialField α x (deriv g x)) x) →
        ∀ (b : OrthonormalBasis (Fin 3) ℝ Space) (Ω : Angles), ‖Ω‖ ≤ Ω₀ →
        ∀ v w : Slow → ℝ, ContDiff ℝ (m + 1 : ℕ) v → ContDiff ℝ (m + 1 : ℕ) w →
        ∀ (θ : Angles) (x : Space), Real.arsinh ‖x‖ ≤ radialXi α L (radialCut ε) + 1 →
        ∀ [SeedTrialOpWeight], SeedTrialOpChartJets m 1 ε Ω b v θ x →
        SeedTrialOpChartJets m 1 ε Ω b w θ x →
        ∀ η : ℝ, SeedTrialOpChartJets m η ε Ω b (v - w) θ x →
        SeedTrialOpScale m 3 ε⁻¹ η α ε ∧
          SeedTrialOpBase m k ε⁻¹ α
            (fun z : Slow => acousticInteriorCartesianFirst b (seedTrialOpChartBase g x) (0, z.2))
            (fun z => acousticInteriorCartesianSecond b (seedTrialOpChartBase g x) (0, z.2))
            (θ, 0) ∧
          SeedTrialOpFirst m ε⁻¹ η k (seedTrialOpChartFirst ε Ω b x v)
            (seedTrialOpChartFirst ε Ω b x w) (θ, 0) ∧
          (∀ t ∈ Icc (0 : ℝ) 1, SeedTrialOpGap α (α * ε / 2)
            (acousticInteriorCartesianFirst b (seedTrialOpChartBase g x) (0, (0 : Space)))
            (seedTrialOpChartFirst ε Ω b x v (θ, 0)) t) ∧
          ∀ t ∈ Icc (0 : ℝ) 1, SeedTrialOpGap α (α * ε / 2)
            (acousticInteriorCartesianFirst b (seedTrialOpChartBase g x) (0, (0 : Space)))
            (seedTrialOpChartFirst ε Ω b x w (θ, 0)) t := by
  obtain ⟨k, hbase⟩ := eventually_seedTrialOpBase_actual m
  refine ⟨k, fun C₀ ℓ Ω₀ hℓ => ?_⟩
  have hinf : Tendsto (fun ε : ℝ => ε⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  filter_upwards [self_mem_nhdsWithin, hbase ℓ hℓ,
    nhdsWithin_le_nhds (Iio_mem_nhds (one_pos : (0 : ℝ) < 1)),
    hinf.eventually_ge_atTop (12 + seedTrialOpThreshold m + 3 + |C₀|)]
    with ε hε hbaseε hε₁ hbig
  intro p hp hround α L
  have hε' : 0 < ε := hε
  have hε₁' : ε ≤ 1 := le_of_lt hε₁
  have hthr := two_le_seedTrialOpThreshold m
  have habs' := abs_nonneg C₀
  obtain ⟨hα, hαε, hrad⟩ := hbaseε p hp hround
  refine ⟨(le_abs_self C₀).trans (by linarith), hα, ?_⟩
  intro g hg hge hode b Ω _ v w hv hw θ x hx _ hv1 hw1 η hη
  obtain ⟨hgap, hB⟩ := hrad g hg hge hode
  have hα₁ : α ≤ 1 := hαε.trans (pow_le_one₀ hε'.le hε₁')
  have h1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε').mpr hε₁'
  have hη0 : 0 ≤ η := hη.time.nonneg
  have hv' : ContDiff ℝ 1 v := hv.of_le (by exact_mod_cast Nat.le_add_left 1 m)
  have hw' : ContDiff ℝ 1 w := hw.of_le (by exact_mod_cast Nat.le_add_left 1 m)
  have hsize {f : Slow → ℝ} (hf1 : SeedTrialOpChartJets m 1 ε Ω b f θ x) :
      ∀ t ∈ Icc (0 : ℝ) 1, SeedTrialOpGap α (α * ε / 2)
        (acousticInteriorCartesianFirst b (seedTrialOpChartBase g x) (0, (0 : Space)))
        (seedTrialOpChartFirst ε Ω b x f (θ, 0)) t := by
    refine seedTrialOpGap_of_small (B := 1) hα hα₁ hε' zero_le_one ?_
      (seedTrialOpChartBase_time b hg hge x _) ?_ hf1.time.abs_le fun i => (hf1.space i).abs_le
    · push_cast
      have h6 : ε * 12 ≤ ε * ε⁻¹ := mul_le_mul_of_nonneg_left (by linarith) hε'.le
      rw [mul_inv_cancel₀ hε'.ne'] at h6
      linarith
    · rw [seedSpacelike_seedTrialOpChartBase b hg hge x]
      exact hgap _
  exact ⟨⟨by linarith, by push_cast; linarith, hη0, hα.le, hα₁, hε'.le, hε₁'⟩,
    (hB b θ x hx).weighted, (hv1.first hv' hw' hw1 hη _).mono h1 hη0 (Nat.zero_le k), hsize hv1, hsize hw1⟩

end NLW
