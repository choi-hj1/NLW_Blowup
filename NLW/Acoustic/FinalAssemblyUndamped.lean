module

public import NLW.Acoustic.GraphJoinDampingFamily
import NLW.Acoustic.GraphTrialAcousticDamping
import all NLW.Acoustic.GraphTrialFrozenBase
import all NLW.Acoustic.GraphTrialInverseNormalization
import all NLW.Acoustic.GraphTrialReflectedCancellation
import NLW.Acoustic.GraphTrialFiniteTaylor
import NLW.Acoustic.TiltedTimeBase
import NLW.Acoustic.ShiftedCloseInterior
import Mathlib.Tactic.Linarith

/-! # The equation of the undamped member of the base family

Corollary 6.4, the limit `δ → 0`. The members `base δ` of a base family solve the phase equation
with the damping `δ`, for all small `δ > 0`, and converge to `base 0` in `C⁴⁸` along the orbit of
the clock. Hence `base 0` solves the undamped equation along the orbit. The bounds of the graph
condition and of the slope pass to `base 0` at all angles.
-/

public section

open Filter Function Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "ST" => ℝ × Space
local notation "Point" => ST × ℝ
local notation "Jet" => ℝ × (Fin 4 → ℝ) × (Fin 4 → Fin 4 → ℝ)
local notation "clockRate" => (fun i : Fin 4 ↦ Prod.fst (spacetimeBasisDirection i))
local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- The two-jet of a graph in the coordinate directions. -/
private noncomputable def twoJet (g : ST → ℝ) (z : ST) : Jet :=
  (g z, fun i ↦ fderiv ℝ g z (spacetimeBasisDirection i),
    fun i j ↦ fderiv ℝ (fderiv ℝ g) z (spacetimeBasisDirection i) (spacetimeBasisDirection j))

/-- The jet of the clock fields without damping of a graph which does not depend on the scale. -/
private theorem clockJet_zero {g : ST → ℝ} (hg : ContDiff ℝ 2 g) (z : ST) :
    trialClockJet 0 clockRate trialChartDirection (fun q : Point ↦ g q.1) (z, 0) = twoJet g z := by
  have hd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hd₂ : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h₁ (j : Fin 4) : acousticFieldDeriv (trialClockField 0 (clockRate j) (trialChartDirection j))
      (fun q : Point ↦ g q.1) = fun q : Point ↦ fderiv ℝ g q.1 (spacetimeBasisDirection j) := by
    funext q
    have h := ((hd q.1).hasFDerivAt.comp q (hasFDerivAt_fst (𝕜 := ℝ) (p := q))).fderiv
    change fderiv ℝ (g ∘ Prod.fst) q _ = _
    rw [h]
    rfl
  refine Prod.ext rfl (Prod.ext (funext fun i ↦ congrFun (h₁ i) (z, 0)) (funext fun i ↦ funext fun j ↦ ?_))
  change acousticFieldDeriv _ (acousticFieldDeriv _ _) _ = _
  rw [h₁ j]
  have h := ((((hd₂ z).hasFDerivAt.clm_apply (hasFDerivAt_const (spacetimeBasisDirection j) z)).comp
    (z, (0 : ℝ)) (hasFDerivAt_fst (𝕜 := ℝ) (p := (z, (0 : ℝ))))).fderiv)
  change fderiv ℝ ((fun x ↦ fderiv ℝ g x (spacetimeBasisDirection j)) ∘ Prod.fst) (z, 0) _ = _
  rw [h]
  simp [trialClockField, trialChartDirection, twoJet]

/-- The two-jets of the members of the family converge along the orbit. -/
private theorem tendsto_twoJet {rate : Angles} {r : ℝ} {base : ℝ → Slow → ℝ}
    (hlim : GraphJoinBaseFamilyC48Limit rate r base) {z : ST} (hz : ‖z.2‖ < r) :
    Tendsto (fun δ ↦ twoJet (fun z : ST ↦ base δ (z.1 • rate, z.2)) z) (𝓝[>] 0)
      (𝓝 (twoJet (fun z : ST ↦ base 0 (z.1 • rate, z.2)) z)) := by
  set Φ : ℝ → ST → ℝ := fun δ z ↦ base δ (z.1 • rate, z.2) with hΦ
  have hΦ₀ : ContDiff ℝ 2 (Φ 0) :=
    (contDiff_graphJoinBaseFamily_reference hlim.1).of_le (by norm_num)
  have hS : IsOpen ((univ : Set ℝ) ×ˢ ball (0 : Space) r) := isOpen_univ.prod isOpen_ball
  have hzS : z ∈ (univ : Set ℝ) ×ˢ ball (0 : Space) r := ⟨mem_univ _, mem_ball_zero_iff.2 hz⟩
  have key (τ : ℝ) (hτ : 0 < τ) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖Φ δ z - Φ 0 z‖ ≤ τ ∧
      ‖fderiv ℝ (Φ δ) z - fderiv ℝ (Φ 0) z‖ ≤ τ ∧
        ‖fderiv ℝ (fderiv ℝ (Φ δ)) z - fderiv ℝ (fderiv ℝ (Φ 0)) z‖ ≤ τ := by
    obtain ⟨δ₀, hδ₀, h⟩ := hlim.2 τ hτ
    filter_upwards [Ioc_mem_nhdsGT hδ₀] with δ hδ
    obtain ⟨hc, hj⟩ := h δ hδ
    have hΦδ : ContDiff ℝ 2 (Φ δ) :=
      (contDiff_graphJoinBaseFamily_reference hc).of_le (by norm_num)
    have hj' (j : ℕ) (hj₁ : j ≤ 48) : ‖iteratedFDeriv ℝ j (Φ δ - Φ 0) z‖ ≤ τ := by
      rw [← iteratedFDerivWithin_of_isOpen j hS hzS]
      exact hj j hj₁ z hzS
    have hd (ψ : ST → ℝ) (hψ : ContDiff ℝ 2 ψ) : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
    have hd₂ (ψ : ST → ℝ) (hψ : ContDiff ℝ 2 ψ) : Differentiable ℝ (fderiv ℝ ψ) :=
      (hψ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
    have hsub : fderiv ℝ (Φ δ - Φ 0) = fderiv ℝ (Φ δ) - fderiv ℝ (Φ 0) :=
      funext fun x ↦ fderiv_sub (hd _ hΦδ x) (hd _ hΦ₀ x)
    refine ⟨?_, ?_, ?_⟩
    · have h₀ := hj' 0 (by norm_num)
      rwa [norm_iteratedFDeriv_zero] at h₀
    · have h₁ := hj' 1 (by norm_num)
      rwa [norm_iteratedFDeriv_one, hsub] at h₁
    · have h₂ := hj' 2 (by norm_num)
      rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, hsub] at h₂
      rwa [fderiv_sub (hd₂ _ hΦδ z) (hd₂ _ hΦ₀ z)] at h₂
  have hlim₁ {X : Type} [NormedAddCommGroup X] {f : ℝ → X} {a : X}
      (h : ∀ τ > (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖f δ - a‖ ≤ τ) : Tendsto f (𝓝[>] 0) (𝓝 a) := by
    rw [Metric.tendsto_nhds]
    intro τ hτ
    filter_upwards [h (τ / 2) (half_pos hτ)] with δ hδ
    rw [dist_eq_norm]
    exact hδ.trans_lt (half_lt_self hτ)
  have h₀ := hlim₁ (f := fun δ ↦ Φ δ z) (a := Φ 0 z) fun τ hτ ↦ (key τ hτ).mono fun _ h ↦ h.1
  have h₁ := hlim₁ (f := fun δ ↦ fderiv ℝ (Φ δ) z) (a := fderiv ℝ (Φ 0) z)
    fun τ hτ ↦ (key τ hτ).mono fun _ h ↦ h.2.1
  have h₂ := hlim₁ (f := fun δ ↦ fderiv ℝ (fderiv ℝ (Φ δ)) z) (a := fderiv ℝ (fderiv ℝ (Φ 0)) z)
    fun τ hτ ↦ (key τ hτ).mono fun _ h ↦ h.2.2
  have ev₁ (v : ST) : Continuous fun ℓ : ST →L[ℝ] ℝ ↦ ℓ v := continuous_id.clm_apply continuous_const
  have ev₂ (v w : ST) : Continuous fun ℓ : ST →L[ℝ] ST →L[ℝ] ℝ ↦ ℓ v w :=
    (continuous_id.clm_apply continuous_const).clm_apply continuous_const
  exact h₀.prodMk_nhds ((tendsto_pi_nhds.2 fun i ↦ ((ev₁ _).tendsto _).comp h₁).prodMk_nhds
    (tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ((ev₂ _ _).tendsto _).comp h₂))

/-- The two-jet of the slice through the angle `t • rate` is the two-jet along the orbit. -/
private theorem twoJet_slice (rate : Angles) (f : Slow → ℝ) (t : ℝ) (y : Space) :
    twoJet (graphTrialBallSlowSlice rate (t • rate) f) (0, y) =
      twoJet (fun z : ST ↦ f (z.1 • rate, z.2)) (t, y) := by
  set Φ : ST → ℝ := fun z ↦ f (z.1 • rate, z.2)
  have hg : graphTrialBallSlowSlice rate (t • rate) f = fun z ↦ Φ (z + (t, 0)) := by
    funext z
    change f (z.1 • rate + t • rate, z.2) = f ((z.1 + t) • rate, z.2 + 0)
    rw [add_smul, add_zero]
  have hz : ((0, y) : ST) + (t, 0) = (t, y) := by simp
  have h₁ : fderiv ℝ (fun z ↦ Φ (z + (t, 0))) = fun z ↦ fderiv ℝ Φ (z + (t, 0)) :=
    funext fun z ↦ fderiv_comp_add_right _
  have h₂ : fderiv ℝ (fun z ↦ fderiv ℝ Φ (z + (t, 0))) (0, y) = fderiv ℝ (fderiv ℝ Φ) (t, y) := by
    rw [fderiv_comp_add_right (f := fderiv ℝ Φ) (t, 0), hz]
  simp only [twoJet, hg, h₁, h₂, hz]

/-- The graph condition and the slope of the undamped member at all angles, from the limit
in `C⁴⁸`, the inequalities of the damped members with one margin, and the density of the orbit
of a clock with irrational slope. -/
theorem finalAssembly_undamped_bounds {p : ℕ} {rate : Angles} (h₁ : rate.1 ≠ 0)
    (hirr : Irrational (rate.2 / rate.1)) {L₁ L₂ R ε : ℝ} {base : ℝ → Slow → ℝ} (hR : 1 < R)
    (hlim : GraphJoinBaseFamilyC48Limit rate (conditionalBlowupRadius R) base)
    (hbase : ∃ δ₁ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₁, GraphJoinBaseInputs p rate L₁ L₂ δ R ε (base δ))
    (hp₁ : Periodic (base 0) ((1, 0), 0)) (hp₂ : Periodic (base 0) ((0, 1), 0)) (θ : Angles)
    {y : Space} (hy : ‖y‖ ≤ conditionalBlowupRadius R) :
    (let u := gradient (fun x ↦ base 0 (θ, x)) y
     ‖u‖ + ε ≤ 1 - ⟪u, y⟫) ∧
      1 / 2 ≤ phaseGraphSlope 1 (graphTrialBallSlowSlice rate θ (base 0)) (0, y) := by
  obtain ⟨hs, hc⟩ := outwardFoliationCone_baseZero_all h₁ hirr hR hlim hbase hp₁ hp₂ (θ, y) hy
  have hd : Differentiable ℝ (base 0) := hlim.1.differentiable (by norm_num)
  have hu (w : Space) : ⟪gradient (fun x ↦ base 0 (θ, x)) y, w⟫ =
      fderiv ℝ (base 0) (θ, y) ((0 : Angles), w) := by
    rw [inner_gradient_left]
    have h := ((hd (θ, y)).hasFDerivAt.comp y ((hasFDerivAt_const θ y).prodMk (hasFDerivAt_id y))).fderiv
    change fderiv ℝ (base 0 ∘ fun x ↦ (θ, x)) y w = _
    rw [show (fun x : Space ↦ (θ, x)) = fun x ↦ ((fun _ ↦ θ) x, id x) from rfl]
    erw [h]
    rfl
  constructor
  · intro u
    have hw : ‖(‖u‖⁻¹ • u : Space)‖ ≤ 1 := by
      rw [norm_smul, norm_inv, norm_norm]
      exact inv_mul_le_one
    have h := hc _ hw
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      zero_smul, ← hu] at h
    change ⟪u, ‖u‖⁻¹ • u⟫ + ⟪u, y⟫ + ε ≤ 1 at h
    rw [inner_smul_right, real_inner_self_eq_norm_sq] at h
    have hn : ‖u‖⁻¹ * ‖u‖ ^ 2 = ‖u‖ := by
      rcases eq_or_ne ‖u‖ 0 with h0 | h0
      · simp [h0]
      · field_simp
    rw [hn] at h
    linarith only [h]
  · have h : fderiv ℝ (graphTrialBallSlowSlice rate θ (base 0)) (0, y) (1, 0) =
        fderiv ℝ (base 0) (θ, y) (rate, 0) := by
      have hl : HasFDerivAt (fun z : ST ↦ ((z.1 • rate + θ, z.2) : Slow))
          (((ContinuousLinearMap.fst ℝ ℝ Space).smulRight rate).prod (ContinuousLinearMap.snd ℝ ℝ Space))
            (0, y) :=
        (((ContinuousLinearMap.fst ℝ ℝ Space).smulRight rate).hasFDerivAt.add_const θ).prodMk
          (ContinuousLinearMap.snd ℝ ℝ Space).hasFDerivAt
      have h0 : (((0 : ℝ), y).1 • rate + θ, ((0 : ℝ), y).2) = ((θ, y) : Slow) := by simp
      have h' := (HasFDerivAt.comp ((0 : ℝ), y) (by rw [h0]; exact (hd (θ, y)).hasFDerivAt) hl).fderiv
      change fderiv ℝ (base 0 ∘ fun z : ST ↦ ((z.1 • rate + θ, z.2) : Slow)) (0, y) (1, 0) = _
      rw [h']
      simp
    simp only [phaseGraphSlope, one_mul, h]
    simpa using hs

/-- Corollary 6.4, the limit `δ → 0`: the undamped member of a base family solves the phase equation
without damping along the orbit of the clock, on the ball of radius `conditionalBlowupRadius R`. The
hypotheses are the limit in `C⁴⁸` and the base inputs of the damped members with one margin. -/
theorem finalAssembly_undamped_equation {p : ℕ} {rate : Angles} (h₁ : rate.1 ≠ 0)
    (hirr : Irrational (rate.2 / rate.1)) {L₁ L₂ R ε : ℝ} {base : ℝ → Slow → ℝ} (hR : 1 < R)
    (hlim : GraphJoinBaseFamilyC48Limit rate (conditionalBlowupRadius R) base)
    (hbase : ∃ δ₁ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₁, GraphJoinBaseInputs p rate L₁ L₂ δ R ε (base δ))
    (hp₁ : Periodic (base 0) ((1, 0), 0)) (hp₂ : Periodic (base 0) ((0, 1), 0)) (t : ℝ)
    {y : Space} (hy : ‖y‖ < conditionalBlowupRadius R) :
    graphTrialAcoustic (2 / ((p : ℝ) - 1)) 0
      (fun s : Point ↦ base 0 (s.1.1 • rate, s.1.2)) ((t, y), 0) = 0 := by
  set α : ℝ := 2 / ((p : ℝ) - 1)
  set r := conditionalBlowupRadius R with hr
  have hr₀ : 0 < r := zero_lt_one.trans (one_lt_conditionalBlowupRadius hR)
  have hrR : r < R := conditionalBlowupRadius_lt hR
  obtain ⟨δ₁, hδ₁, hin⟩ := hbase
  have hε : 0 < ε := (hin δ₁ ⟨hδ₁, le_rfl⟩).2.2.2.2.1
  let g : ℝ → ST → ℝ := fun δ ↦ graphTrialBallSlowSlice rate (t • rate) (base δ)
  have hg₀ : ContDiff ℝ 2 (g 0) :=
    contDiff_graphTrialBallSlowSlice (hlim.1.of_le (by norm_num)) rate _
  have hzero (δ : ℝ) : (fun u ↦ g δ (0, u)) = fun u ↦ base δ (t • rate, u) :=
    graphTrialBallSlowSlice_zero_slice rate (t • rate) (base δ)
  -- the jets of a member which satisfies the two inequalities
  have hbr {ψ : ST → ℝ} (hψ : ContDiff ℝ 2 ψ) {x : Space}
      (hgap : ‖gradient (fun u ↦ ψ (0, u)) x‖ + ε ≤ 1 - ⟪gradient (fun u ↦ ψ (0, u)) x, x⟫)
      (hs : 1 / 2 ≤ phaseGraphSlope 1 ψ (0, x)) :
      0 < graphTrialSlope 0 (fun w : Point ↦ ψ w.1) ((0, x), 0) ∧
        0 < graphTrialMassSq 0 (fun w : Point ↦ ψ w.1) ((0, x), 0) := by
    have hd := hψ.differentiable (by norm_num) ((0 : ℝ), x)
    have hpos : 0 < phaseGraphSlope 1 ψ (0, x) := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hs
    refine ⟨(graphTrialFrozen_slope 0 hd).symm ▸ hpos, graphTrialFrozen_mass_pos 0 hd hpos ?_⟩
    exact sub_pos.2 (pow_lt_pow_left₀ ((lt_add_of_pos_right _ hε).trans_le hgap) (norm_nonneg _)
      two_ne_zero)
  have hmap {ψ : ST → ℝ} (hψ : ContDiff ℝ 2 ψ) {x : Space}
      (h : 0 < graphTrialSlope 0 (fun w : Point ↦ ψ w.1) ((0, x), 0) ∧
        0 < graphTrialMassSq 0 (fun w : Point ↦ ψ w.1) ((0, x), 0)) :
      graphTrialAcoustic α 0 (fun w : Point ↦ ψ w.1) ((0, x), 0) =
        graphTrialAcousticJetMap α 0 (0, x) (twoJet ψ (0, x)) := by
    rw [← clockJet_zero hψ]
    exact graphTrialAcoustic_eq_jetMap α 0 (hψ.contDiffAt.comp _ contDiffAt_fst) h.1.ne' h.2.ne'
  have hb₀ (x : Space) (hx : ‖x‖ ≤ r) :
      ‖gradient (fun u ↦ g 0 (0, u)) x‖ + ε ≤ 1 - ⟪gradient (fun u ↦ g 0 (0, u)) x, x⟫ ∧
        1 / 2 ≤ phaseGraphSlope 1 (g 0) (0, x) := by
    rw [hzero]
    exact finalAssembly_undamped_bounds h₁ hirr hR hlim ⟨δ₁, hδ₁, hin⟩ hp₁ hp₂ (t • rate) hx
  -- the equation at the points off the axis
  have hoff (x : Space) (hx : x ∈ ball (0 : Space) r) (hx₀ : x ≠ 0) :
      graphTrialAcoustic α 0 (fun w : Point ↦ g 0 w.1) ((0, x), 0) = 0 := by
    have hx' : ‖x‖ < r := mem_ball_zero_iff.1 hx
    have h0 := hbr hg₀ (hb₀ x hx'.le).1 (hb₀ x hx'.le).2
    rw [hmap hg₀ h0]
    have hjet : Tendsto (fun δ ↦ twoJet (g δ) (0, x)) (𝓝[>] 0) (𝓝 (twoJet (g 0) (0, x))) := by
      simp only [g, twoJet_slice]
      exact tendsto_twoJet hlim hx'
    have hcont : ContinuousAt (graphTrialAcousticJetMap α 0 (0, x)) (twoJet (g 0) (0, x)) := by
      refine (analyticAt_graphTrialAcousticJetMap α 0 (0, x) _ ?_ ?_).continuousAt
      · have h := h0.1.ne'
        rw [graphTrialFrozen_slope 0 (hg₀.differentiable (by norm_num) _)] at h
        simpa [twoJet, phaseGraphSlope, spacetimeBasisDirection_zero] using h
      · have h := clockJet_mass 0 (fun w : Point ↦ g 0 w.1) (0, x)
        simp only [clockJet_zero hg₀] at h
        rw [h]
        exact h0.2.ne'
    have hval : ∀ᶠ δ in 𝓝[>] (0 : ℝ), graphTrialAcousticJetMap α 0 (0, x) (twoJet (g δ) (0, x)) =
        -((1 + 2 * α) * δ) := by
      filter_upwards [Ioc_mem_nhdsGT hδ₁] with δ hδ
      obtain ⟨-, -, -, -, -, hc, -, hb, heq⟩ := hin δ hδ
      have hgδ : ContDiff ℝ 2 (g δ) := contDiff_graphTrialBallSlowSlice (hc.of_le (by
        exact_mod_cast (by unfold trialWaveBallOrder; omega : 2 ≤ trialWaveBallOrder 2 + 3))) rate _
      have hxR : x ∈ ball (0 : Space) R := mem_ball_zero_iff.2 (hx'.trans hrR)
      have hb' := hb (t • rate) x hxR
      rw [← hmap hgδ (hbr hgδ (by rw [hzero]; exact hb'.1) hb'.2)]
      have h := heq (t • rate) x hxR hx₀
      rw [graphTrialAcoustic_eq_add_damping α δ (g δ) ((0, x), 0)] at h
      linarith only [h]
    have hright : Tendsto (fun δ : ℝ ↦ -((1 + 2 * α) * δ)) (𝓝[>] 0) (𝓝 0) := by
      have h : Continuous fun δ : ℝ ↦ -((1 + 2 * α) * δ) := by fun_prop
      have h' := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using h'
    exact tendsto_nhds_unique ((hcont.tendsto.comp hjet).congr' hval) hright
  have hall := graphTrialFrozen_closedBall (δ := 0) (a := 0) hr₀ hε (fun x _ ↦ hg₀.contDiffAt)
    (fun x hx ↦ (hb₀ x (mem_ball_zero_iff.1 hx).le).1)
    (fun x hx ↦ (hb₀ x (mem_ball_zero_iff.1 hx).le).2) hoff
  obtain ⟨hs, hm, he⟩ := hall y (mem_closedBall_zero_iff.2 hy.le)
  -- the translation of the time
  have hcomp : (fun s : Point ↦ base 0 (s.1.1 • rate, s.1.2)) ∘ trialGraphTimeShift t =
      fun w : Point ↦ g 0 w.1 := by
    funext w
    change base 0 ((w.1.1 + t) • rate, w.1.2 + 0) = base 0 (w.1.1 • rate + t • rate, w.1.2)
    rw [add_smul, add_zero]
  have hnear : ∀ᶠ w in 𝓝 (((0, y), 0) : Point),
      0 < graphTrialMassSq 0 (fun w : Point ↦ g 0 w.1) w := by
    refine ContinuousAt.eventually_lt continuousAt_const ?_ hm
    exact (contDiffAt_graphTrialMassSq_finite (n := 0) fun v ↦ contDiffAt_graphTrialVector_finite
      ((hg₀.of_le (by norm_num)).contDiffAt.comp _ contDiffAt_fst) hs.ne' v).continuousAt
  have h := reflected_acoustic_timeShift α t 0 (fun s : Point ↦ base 0 (s.1.1 • rate, s.1.2))
    ((0, y), 0) (by rw [hcomp]; exact hnear)
  rw [hcomp, he] at h
  simpa [trialGraphTimeShift] using h

end NLW
