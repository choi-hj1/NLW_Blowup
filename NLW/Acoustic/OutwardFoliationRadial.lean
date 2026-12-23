module

public import NLW.Acoustic.OutwardFoliationSymbol
public import NLW.Acoustic.ShiftedCloseGraphGlue
public import NLW.Acoustic.TimeLineOutwardContForward
public import NLW.Acoustic.TimeLineCloseProfileBounds

import all NLW.Acoustic.TimeLineClosePerturbed
import all NLW.Acoustic.TimeLineTransference
import all NLW.Acoustic.TimeLineOutwardContForward
import all NLW.Acoustic.TimeLineCloseProfileBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Spacelike levels at the light cone

Lemma 6.5 and Theorem 3, continuation across the light cone; Section 4.1, Lemma 4.2. The evolution
foliation has to have spacelike levels from the initial graph on. By the explicit principal form of
`OutwardFoliationSymbol`, the levels of `τ = ‖y‖²` are uniformly spacelike for `1 - η ≤ ‖y‖² ≤ R²`,
where `η` depends only on `α` and on a bound for the gradient of the graph. The collar `1 - η ≤ ‖y‖²
≤ 1` has width of order `α`. Only the timelike gradient and the positive slope of the graph are
used, so one lemma serves the torus inverse and the time line.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Jet" => ℝ × (Fin 4 → ℝ) × (Fin 4 → Fin 4 → ℝ)
local notation "rateST" => (fun i : Fin 4 ↦ Prod.fst (spacetimeBasisDirection i))
local notation "Ω[" R "]" => SProd.sprod (Set.univ : Set ℝ) (Metric.ball (0 : Space) R)

section Pointwise

/-- The width of the collar inside the light cone in which the radial levels
are spacelike, when `l₁ ≥ 1` bounds `1 - ⟪∇ψ, y⟫`. -/
@[expose] def outwardFoliationCollar (α l₁ : ℝ) : ℝ :=
  min (1 / (2 * l₁)) (α / (4 * l₁ ^ 2))

theorem outwardFoliationCollar_pos {α l₁ : ℝ} (hα : 0 < α) (hl₁ : 1 ≤ l₁) :
    0 < outwardFoliationCollar α l₁ := by
  have : 0 < l₁ := zero_lt_one.trans_le hl₁
  exact lt_min (by positivity) (by positivity)

theorem outwardFoliationCollar_lt_one {α l₁ : ℝ} (hl₁ : 1 ≤ l₁) :
    outwardFoliationCollar α l₁ < 1 := by
  refine (min_le_left _ _).trans_lt ?_
  rw [div_lt_one (by linarith)]
  linarith

private theorem outwardFoliation_scalar_le {α s s₀ l l₁ N q : ℝ} (hα : 0 < α) (hs₀ : 0 < s₀)
    (hs : s₀ ≤ s) (hl : 0 < l) (hl₁ : l ≤ l₁) (h1 : 1 ≤ l₁) (hN : 0 < N) (hNl : N ≤ l ^ 2)
    (hq0 : 0 ≤ q) (hq : 1 - outwardFoliationCollar α l₁ ≤ q) :
    -(4 * s / N * (q * (q - 1) + 2 * α * (1 + (q - 1) * l) ^ 2 / N)) ≤
      -(s₀ * α / l₁ ^ 4) := by
  have hl₁0 : 0 < l₁ := zero_lt_one.trans_le h1
  have hη₁ : outwardFoliationCollar α l₁ ≤ 1 / (2 * l₁) := min_le_left _ _
  have hη₂ : outwardFoliationCollar α l₁ ≤ α / (4 * l₁ ^ 2) := min_le_right _ _
  have hη0 := outwardFoliationCollar_pos hα h1
  have hNl₁ : N ≤ l₁ ^ 2 := hNl.trans (pow_le_pow_left₀ hl.le hl₁ 2)
  have hhalf : 1 / (2 * l₁) * l₁ = 1 / 2 := by field_simp
  have hbase : 1 / 2 ≤ 1 + (q - 1) * l := by
    rcases le_total 1 q with h | h
    · nlinarith
    · have h₁ : (1 - q) * l ≤ 1 / (2 * l₁) * l₁ :=
        mul_le_mul (by linarith) hl₁ hl.le (by positivity)
      nlinarith
  have hsq : 1 / 4 ≤ (1 + (q - 1) * l) ^ 2 := by nlinarith
  have hfirst : -(α / (4 * l₁ ^ 2)) ≤ q * (q - 1) := by
    rcases le_total 1 q with h | h
    · have : 0 ≤ q * (q - 1) := mul_nonneg hq0 (by linarith)
      have : 0 < α / (4 * l₁ ^ 2) := by positivity
      linarith
    · nlinarith
  have hsecond : α / (2 * l₁ ^ 2) ≤ 2 * α * (1 + (q - 1) * l) ^ 2 / N := by
    rw [div_le_div_iff₀ (by positivity) hN]
    have h₁ : α * N ≤ α * l₁ ^ 2 := mul_le_mul_of_nonneg_left hNl₁ hα.le
    have h₂ : 2 * α * (1 / 4) * (2 * l₁ ^ 2) ≤
        2 * α * (1 + (q - 1) * l) ^ 2 * (2 * l₁ ^ 2) := by gcongr
    linarith
  have hsplit : α / (2 * l₁ ^ 2) = α / (4 * l₁ ^ 2) + α / (4 * l₁ ^ 2) := by
    field_simp
    ring
  have hB : α / (4 * l₁ ^ 2) ≤ q * (q - 1) + 2 * α * (1 + (q - 1) * l) ^ 2 / N := by linarith
  have hA : 4 * s₀ / l₁ ^ 2 ≤ 4 * s / N :=
    div_le_div₀ (by linarith) (by linarith) hN hNl₁
  have hprod := mul_le_mul hA hB (by positivity) (hs₀.le.trans hs |> fun h ↦ by positivity)
  have hval : 4 * s₀ / l₁ ^ 2 * (α / (4 * l₁ ^ 2)) = s₀ * α / l₁ ^ 4 := by
    field_simp
  linarith

/-- The strict graph condition for a covector `ℓ` at the point `y`: the slope
is at least `s`, and `|∇| + e ≤ 1 - ⟪∇, y⟫` for the spatial part `∇`. -/
@[expose] def OutwardFoliationCone (ℓ : ST →L[ℝ] ℝ) (y : Space) (s e : ℝ) : Prop :=
  s ≤ 1 + ℓ (1, 0) ∧ ∀ w : Space, ‖w‖ ≤ 1 → ℓ (0, w) + ℓ (0, y) + e ≤ 1

/-- The graph condition is stable under small changes of the covector. -/
theorem OutwardFoliationCone.of_norm_sub_le {ℓ ℓ' : ST →L[ℝ] ℝ} {y : Space} {s e d ρ : ℝ}
    (h : OutwardFoliationCone ℓ y s e) (hd : ‖ℓ' - ℓ‖ ≤ d) (hy : ‖y‖ ≤ ρ) :
    OutwardFoliationCone ℓ' y (s - d) (e - d * (1 + ρ)) := by
  have hd0 : 0 ≤ d := (norm_nonneg _).trans hd
  have happ (v : ST) : |ℓ' v - ℓ v| ≤ d * ‖v‖ := by
    simpa using ((ℓ' - ℓ).le_opNorm v).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg v))
  constructor
  · have h₁ := happ (1, 0)
    rw [show ‖((1, 0) : ST)‖ = 1 by simp] at h₁
    linarith [h.1, (abs_le.1 h₁).1]
  · intro w hw
    have h₁ := happ (0, w)
    have h₂ := happ (0, y)
    rw [show ‖((0, w) : ST)‖ = ‖w‖ by simp] at h₁
    rw [show ‖((0, y) : ST)‖ = ‖y‖ by simp] at h₂
    have h₃ : d * ‖w‖ ≤ d * 1 := mul_le_mul_of_nonneg_left hw hd0
    have h₄ : d * ‖y‖ ≤ d * ρ := mul_le_mul_of_nonneg_left hy hd0
    linarith [h.2 w hw, (abs_le.1 h₁).2, (abs_le.1 h₂).2]

private theorem outwardFoliation_sum_apply (ℓ : ST →L[ℝ] ℝ) (y : Space) :
    ∑ j : Fin 3, y j * ℓ (spacetimeBasisDirection j.succ) = ℓ (0, y) := by
  have hy : ((0, y) : ST) = ∑ j : Fin 3, y j • spacetimeBasisDirection j.succ := by
    refine Prod.ext (by simp [Prod.fst_sum]) ?_
    ext k
    fin_cases k <;> simp [Fin.sum_univ_three]
  rw [hy, map_sum]
  simp only [map_smul, smul_eq_mul]

/-- The graph condition makes the gradient timelike. -/
theorem OutwardFoliationCone.radicand_pos {ℓ : ST →L[ℝ] ℝ} {y : Space} {s e : ℝ}
    (h : OutwardFoliationCone ℓ y s e) (he : 0 < e) :
    0 < 1 - ℓ (0, y) ∧ 0 < (1 - ℓ (0, y)) ^ 2 -
      ∑ j : Fin 3, ℓ (spacetimeBasisDirection j.succ) ^ 2 := by
  let g : Space := WithLp.toLp 2 fun j ↦ ℓ (spacetimeBasisDirection j.succ)
  have hg : ‖g‖ ^ 2 = ∑ j : Fin 3, ℓ (spacetimeBasisDirection j.succ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
  have hgg : ℓ (0, g) = ‖g‖ ^ 2 := by
    rw [← outwardFoliation_sum_apply, hg]
    exact Finset.sum_congr rfl fun j _ ↦ (sq _).symm
  have hlt : ‖g‖ + e ≤ 1 - ℓ (0, y) := by
    rcases eq_or_ne g 0 with h0 | h0
    · have := h.2 0 (by simp)
      rw [show ((0, 0) : ST) = 0 from rfl, map_zero] at this
      rw [h0, norm_zero]
      linarith
    · have hn : 0 < ‖g‖ := norm_pos_iff.2 h0
      have hw := h.2 (‖g‖⁻¹ • g) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
      rw [show ((0, ‖g‖⁻¹ • g) : ST) = ‖g‖⁻¹ • (0, g) by simp, map_smul, hgg, smul_eq_mul,
        sq, inv_mul_cancel_left₀ hn.ne'] at hw
      linarith
  have hn := norm_nonneg g
  refine ⟨by linarith, ?_⟩
  rw [← hg]
  nlinarith

/-- Sections 4.1, 6.2 and 6.5: the radial covector is uniformly spacelike in the collar at the light
cone and outside it, for every graph satisfying the graph condition. -/
theorem outwardFoliation_radial_covector_le {α δ s₀ e l₁ : ℝ} (hα : 0 < α) (hs₀ : 0 < s₀)
    (he : 0 < e) (h1 : 1 ≤ l₁) (z : ST) (J : Jet) (ℓ : ST →L[ℝ] ℝ)
    (hJ : ∀ i, J.2.1 i = ℓ (spacetimeBasisDirection i))
    (hcone : OutwardFoliationCone ℓ z.2 s₀ e) (hl₁ : 1 - ℓ (0, z.2) ≤ l₁)
    (hz : 1 - outwardFoliationCollar α l₁ ≤ ‖z.2‖ ^ 2) :
    fderiv ℝ (graphTrialAcousticJetMap α δ z) J (0, 0, fun i j ↦
        (Fin.cons 0 (fun k ↦ 2 * z.2 k) : Fin 4 → ℝ) i *
          (Fin.cons 0 (fun k ↦ 2 * z.2 k) : Fin 4 → ℝ) j) ≤ -(s₀ * α / l₁ ^ 4) := by
  obtain ⟨hl, hN⟩ := hcone.radicand_pos he
  have hs : s₀ ≤ 1 + ℓ (1, 0) := hcone.1
  have hlsum : 1 - ℓ (0, z.2) = 1 - ∑ j : Fin 3, z.2 j * J.2.1 j.succ := by
    simp only [hJ, outwardFoliation_sum_apply]
  rw [fderiv_graphTrialAcousticJetMap_radial α δ z J (s := 1 + ℓ (1, 0))
    (l := 1 - ℓ (0, z.2)) (N := (1 - ℓ (0, z.2)) ^ 2 -
      ∑ j : Fin 3, ℓ (spacetimeBasisDirection j.succ) ^ 2) (q := ‖z.2‖ ^ 2)
    (by rw [hJ 0, spacetimeBasisDirection_zero]) hlsum (by simp only [hJ])
    (EuclideanSpace.real_norm_sq_eq _) (hs₀.trans_le hs).ne' hN.ne']
  exact outwardFoliation_scalar_le hα hs₀ hs hl hl₁ h1 hN
    (sub_le_self _ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (sq_nonneg _) hz

end Pointwise

section Levels

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial foliation function on `E × Space`. -/
@[expose] def outwardFoliationRadius (z : E × Space) : ℝ := ‖z.2‖ ^ 2

theorem contDiff_outwardFoliationRadius {n : ℕ∞ω} :
    ContDiff ℝ n (outwardFoliationRadius (E := E)) :=
  contDiff_snd.norm_sq ℝ

omit [NormedSpace ℝ E] in
theorem periodic_outwardFoliationRadius(c : E) :
    Periodic (outwardFoliationRadius (E := E)) (c, 0) := fun z ↦ by
  simp [outwardFoliationRadius]

theorem fderiv_outwardFoliationRadius (z v : E × Space) :
    fderiv ℝ (outwardFoliationRadius (E := E)) z v = 2 * ⟪z.2, v.2⟫_ℝ := by
  have h : HasFDerivAt (outwardFoliationRadius (E := E)) _ z :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).norm_sq
  rw [h.fderiv]
  simp

/-- Every derivative of the radial foliation function is bounded on cylinders
over balls. -/
theorem exists_bound_iteratedFDeriv_outwardFoliationRadius (n : ℕ) (ρ : ℝ) :
    ∃ M : ℝ, ∀ j ≤ n, ∀ z : E × Space, ‖z.2‖ ≤ ρ →
      ‖iteratedFDeriv ℝ j (outwardFoliationRadius (E := E)) z‖ ≤ M := by
  have hf : ContDiff ℝ ∞ (fun y : Space ↦ ‖y‖ ^ 2) := contDiff_id.norm_sq ℝ
  have h (j : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ z : E × Space, ‖z.2‖ ≤ ρ →
      ‖iteratedFDeriv ℝ j (outwardFoliationRadius (E := E)) z‖ ≤ M := by
    have hj : (j : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Space) ρ).exists_bound_of_continuousOn
      (hf.continuous_iteratedFDeriv hj).continuousOn
    let L := ContinuousLinearMap.snd ℝ E Space
    refine ⟨|M| * ‖L‖ ^ j, by positivity, fun z hz ↦ ?_⟩
    rw [show outwardFoliationRadius (E := E) = (fun y : Space ↦ ‖y‖ ^ 2) ∘ L from rfl,
      L.iteratedFDeriv_comp_right hf z hj]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right ((hM z.2 (by simpa using hz)).trans (le_abs_self M))
      (by positivity)
  choose M hM0 hM using h
  refine ⟨∑ j ∈ Finset.range (n + 1), M j, fun j hj z hz ↦ (hM j z hz).trans ?_⟩
  exact Finset.single_le_sum (fun i _ ↦ hM0 i) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The levels of the radial foliation function separate spheres. -/
theorem outwardFoliationRadius_lt {r a : ℝ} (hra : r ^ 2 < a) {z : E × Space}
    (hz : ‖z.2‖ ≤ r) : outwardFoliationRadius z < a :=
  (pow_le_pow_left₀ (norm_nonneg _) hz 2).trans_lt hra

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem lt_outwardFoliationRadius{r a : ℝ} (hr : 0 ≤ r) (hra : a < r ^ 2) {z : E × Space}
    (hz : r ≤ ‖z.2‖) : a < outwardFoliationRadius z :=
  hra.trans_le (pow_le_pow_left₀ hr hz 2)

private theorem outwardFoliation_radius_covector (z : E × Space) (e : E) :
    (fun i : Fin 4 ↦ fderiv ℝ (outwardFoliationRadius (E := E)) z
      ((spacetimeBasisDirection i).1 • e, (spacetimeBasisDirection i).2)) =
      Fin.cons 0 (fun k ↦ 2 * z.2 k) := by
  funext i
  rw [fderiv_outwardFoliationRadius]
  refine Fin.cases (by simp) (fun k ↦ ?_) i
  simp [EuclideanSpace.inner_single_right]

end Levels

section Torus

/-- The strict graph margin and the slope bound of `GraphJoinBaseInputs`, read
on the derivative of the graph along the slow orbit. They extend to the closed
ball by continuity. -/
theorem GraphJoinBaseInputs.outwardFoliationCone {p : ℕ} {rate : Angles} {L₁ L₂ δ R ε : ℝ}
    {base : Slow → ℝ} (h : GraphJoinBaseInputs p rate L₁ L₂ δ R ε base) (z : Slow)
    (hz : ‖z.2‖ ≤ R) :
    OutwardFoliationCone ((fderiv ℝ base z).comp
      (((ContinuousLinearMap.fst ℝ ℝ Space).smulRight rate).prod
        (ContinuousLinearMap.snd ℝ ℝ Space))) z.2 (1 / 2) ε := by
  obtain ⟨-, -, -, hR, -, hb, -, hgeom, -⟩ := h
  have hR0 : R ≠ 0 := (zero_lt_one.trans hR).ne'
  have hb1 : ContDiff ℝ 1 base := hb.of_le
    (by exact_mod_cast (show 1 ≤ trialWaveBallOrder 2 + 3 by omega))
  have hd : Differentiable ℝ base := hb1.differentiable (by simp)
  have hc : Continuous (fderiv ℝ base) := hb1.continuous_fderiv (by simp)
  obtain ⟨θ, y⟩ := z
  have hy : y ∈ closure (ball (0 : Space) R) := by
    rw [closure_ball _ hR0]
    simpa using hz
  have hcy (v : Space → Slow) (hv : Continuous v) :
      Continuous fun x : Space ↦ fderiv ℝ base (θ, x) (v x) :=
    (hc.comp (by fun_prop)).clm_apply hv
  have hslope (x : Space) (hx : x ∈ ball (0 : Space) R) :
      1 / 2 ≤ 1 + fderiv ℝ base (θ, x) (rate, 0) := by
    have h₁ := (hgeom θ x hx).2
    have hT : HasFDerivAt (fun p : ST ↦ (p.1 • rate + θ, p.2))
        (((ContinuousLinearMap.fst ℝ ℝ Space).smulRight rate).prod
          (ContinuousLinearMap.snd ℝ ℝ Space)) (0, x) :=
      (((ContinuousLinearMap.fst ℝ ℝ Space).smulRight rate).hasFDerivAt.add_const θ).prodMk
        (ContinuousLinearMap.snd ℝ ℝ Space).hasFDerivAt
    have hx0 : (((0 : ℝ), x).1 • rate + θ, ((0 : ℝ), x).2) = (θ, x) := by simp
    have h₂ : HasFDerivAt (graphTrialBallSlowSlice rate θ base) _ (0, x) :=
      HasFDerivAt.comp (0, x) (f := fun p : ST ↦ (p.1 • rate + θ, p.2))
        (hd _).hasFDerivAt hT
    rw [phaseGraphSlope, h₂.fderiv, hx0] at h₁
    simpa using h₁
  have hgap (x : Space) (hx : x ∈ ball (0 : Space) R) (w : Space) (hw : ‖w‖ ≤ 1) :
      fderiv ℝ base (θ, x) (0, w) + fderiv ℝ base (θ, x) (0, x) + ε ≤ 1 := by
    have h₁ := (hgeom θ x hx).1
    have hin (v : Space) : ⟪gradient (fun x ↦ base (θ, x)) x, v⟫_ℝ =
        fderiv ℝ base (θ, x) (0, v) := by
      have h : HasFDerivAt (fun x ↦ base (θ, x))
          ((fderiv ℝ base (θ, x)).comp (ContinuousLinearMap.inr ℝ Angles Space)) x :=
        (hd (θ, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right θ x)
      rw [gradient, h.fderiv, InnerProductSpace.toDual_symm_apply]
      rfl
    dsimp only at h₁
    have h₂ := real_inner_le_norm (gradient (fun x ↦ base (θ, x)) x) w
    have h₃ := mul_le_mul_of_nonneg_left hw (norm_nonneg (gradient (fun x ↦ base (θ, x)) x))
    rw [hin] at h₁ h₂
    linarith
  constructor
  · have hcl : IsClosed {x : Space | 1 / 2 ≤ 1 + fderiv ℝ base (θ, x) (rate, 0)} :=
      isClosed_le continuous_const (continuous_const.add (hcy _ continuous_const))
    simpa using closure_minimal (fun x hx ↦ hslope x hx) hcl hy
  · intro w hw
    have hcl : IsClosed {x : Space |
        fderiv ℝ base (θ, x) (0, w) + fderiv ℝ base (θ, x) (0, x) + ε ≤ 1} :=
      isClosed_le (((hcy _ continuous_const).add (hcy _ (by fun_prop))).add continuous_const)
        continuous_const
    simpa using closure_minimal (fun x hx ↦ hgap x hx w hw) hcl hy

/-- Section 6.5, Theorem 3(i): for the actual base the levels of `‖y‖²` are uniformly spacelike in a
collar at the light cone and up to the closed ball of radius `R`. -/
theorem GraphJoinBaseInputs.exists_shiftedCloseGraphSpacelike {p : ℕ} (hp : 1 < p)
    {rate : Angles} {L₁ L₂ δ R ε : ℝ} {base : Slow → ℝ}
    (h : GraphJoinBaseInputs p rate L₁ L₂ δ R ε base) :
    ∃ η ∈ Ioo (0 : ℝ) 1, ∃ μ₀ > (0 : ℝ), ∀ a, 1 - η ≤ a → ∀ r₀,
      ShiftedCloseGraphSpacelike (2 / ((p : ℝ) - 1)) δ rate base outwardFoliationRadius
        r₀ a R μ₀ := by
  have hα : 0 < 2 / ((p : ℝ) - 1) := div_pos two_pos (sub_pos.2 (by exact_mod_cast hp))
  have hcone := h.outwardFoliationCone
  obtain ⟨hL₁, hL₂, -, hR, hε, hb, hper, -, -⟩ := h
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hb2 : ContDiff ℝ 2 base := hb.of_le
    (by exact_mod_cast (show 2 ≤ trialWaveBallOrder 2 + 3 by simp [trialWaveBallOrder]))
  have hfper {c : Slow} (hc : Periodic base c) : Periodic (fderiv ℝ base) c := fun x ↦ by
    rw [← fderiv_comp_add_right]
    exact congrArg (fun f ↦ fderiv ℝ f x) (funext hc)
  obtain ⟨M, hM0, hM⟩ := exists_bound_of_periodic_slow (hb2.continuous_fderiv (by simp))
    hL₁ hL₂ (hfper (hper _ (by simp))) (hfper (hper _ (by simp))) R
  set l₁ : ℝ := 1 + M * R with hl₁
  have h1 : 1 ≤ l₁ := by
    have : 0 ≤ M * R := by positivity
    linarith
  have hl₁0 : 0 < l₁ := zero_lt_one.trans_le h1
  refine ⟨outwardFoliationCollar (2 / ((p : ℝ) - 1)) l₁,
    ⟨outwardFoliationCollar_pos hα h1, outwardFoliationCollar_lt_one h1⟩,
    1 / 2 * (2 / ((p : ℝ) - 1)) / l₁ ^ 4, by positivity, fun a ha r₀ z _ hzR haz ↦ ?_⟩
  have hcollar : 1 - outwardFoliationCollar (2 / ((p : ℝ) - 1)) l₁ ≤ ‖z.2‖ ^ 2 := ha.trans haz
  constructor
  · rw [fderiv_outwardFoliationRadius, real_inner_self_eq_norm_sq]
    have := outwardFoliationCollar_lt_one (α := 2 / ((p : ℝ) - 1)) h1
    linarith
  have hslice {f : Slow → ℝ} (hf : DifferentiableAt ℝ f z) (v : ST) :
      fderiv ℝ (graphTrialBallSlowSlice rate z.1 f) (0, z.2) v =
        fderiv ℝ f z (v.1 • rate, v.2) := by
    have hT : HasFDerivAt (fun p : ST ↦ (p.1 • rate + z.1, p.2))
        (((ContinuousLinearMap.fst ℝ ℝ Space).smulRight rate).prod
          (ContinuousLinearMap.snd ℝ ℝ Space)) (0, z.2) :=
      (((ContinuousLinearMap.fst ℝ ℝ Space).smulRight rate).hasFDerivAt.add_const z.1).prodMk
        (ContinuousLinearMap.snd ℝ ℝ Space).hasFDerivAt
    have hz0 : (((0 : ℝ), z.2).1 • rate + z.1, ((0 : ℝ), z.2).2) = z := by simp
    have h₂ : HasFDerivAt (graphTrialBallSlowSlice rate z.1 f) _ (0, z.2) :=
      HasFDerivAt.comp (0, z.2) (f := fun p : ST ↦ (p.1 • rate + z.1, p.2))
        (hz0.symm ▸ hf.hasFDerivAt) hT
    rw [h₂.fderiv, hz0]
    rfl
  have hξ : (fun i : Fin 4 ↦ acousticFieldDeriv (trialChartDirection i)
      (graphTrialBallSlowSlice rate z.1 outwardFoliationRadius) (0, z.2)) =
        Fin.cons 0 (fun k ↦ 2 * z.2 k) := by
    rw [← outwardFoliation_radius_covector z rate]
    funext i
    exact hslice ((contDiff_outwardFoliationRadius (n := 1)).differentiable (by simp) z) _
  have hsym : shiftedCloseGraphSymbol (2 / ((p : ℝ) - 1)) δ rate base outwardFoliationRadius z =
      fderiv ℝ (graphTrialAcousticJetMap (2 / ((p : ℝ) - 1)) δ (0, z.2))
        (trialDegreeJet δ rateST trialChartDirection 0 (graphTrialBallSlowSlice rate z.1 base)
          (0, z.2)) (0, 0, fun i j ↦ (Fin.cons 0 (fun k ↦ 2 * z.2 k) : Fin 4 → ℝ) i *
            (Fin.cons 0 (fun k ↦ 2 * z.2 k) : Fin 4 → ℝ) j) := by
    rw [← hξ]
    rfl
  rw [hsym]
  refine outwardFoliation_radial_covector_le hα one_half_pos hε h1 (0, z.2) _ _ (fun i ↦ ?_)
    (hcone z hzR) ?_ hcollar
  · rw [trialDegreeJet_zero_fst_eq_fderiv,
      hslice ((hb2.differentiable (by simp)) z) (spacetimeBasisDirection i)]
    rfl
  · have h₁ : |fderiv ℝ base z (0, z.2)| ≤ M * R := by
      refine ((fderiv ℝ base z).le_opNorm _).trans ?_
      rw [show ‖((0, z.2) : Slow)‖ = ‖z.2‖ by simp]
      exact mul_le_mul (hM z hzR) hzR (norm_nonneg _) hM0
    have h₂ : ((fderiv ℝ base z).comp
        (((ContinuousLinearMap.fst ℝ ℝ Space).smulRight rate).prod
          (ContinuousLinearMap.snd ℝ ℝ Space))) (0, z.2) = fderiv ℝ base z (0, z.2) := by
      simp
    change 1 - ((fderiv ℝ base z).comp _) (0, z.2) ≤ l₁
    rw [h₂]
    linarith [(abs_le.1 h₁).1]

end Torus

section Line

/-- The principal form of the time-line operator on `dτ` is the derivative of
the jet map in the direction `dτ ⊗ dτ`. -/
theorem timeLineOutwardContSymbol_eq_fderiv (α δ γ : ℝ) (ψ τ : ST → ℝ) (z : ST) :
    timeLineOutwardContSymbol α δ γ ψ τ z =
      fderiv ℝ (graphTrialAcousticJetMap α δ z)
        (trialDegreeJet δ rateST trialChartDirection 0 ψ z)
          (0, 0, fun i j ↦ spacetimeBasisPartial i τ z * spacetimeBasisPartial j τ z) := by
  have hdir : ((0, 0, fun i j ↦ spacetimeBasisPartial i τ z * spacetimeBasisPartial j τ z) :
      Jet) = ∑ i, ∑ j, (spacetimeBasisPartial i τ z * spacetimeBasisPartial j τ z) •
        shiftedAcousticTubeJetBasis γ (some (.inr (i, j))) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [Prod.fst_sum, shiftedAcousticTubeJetBasis]
    · simp [Prod.fst_sum, Prod.snd_sum, shiftedAcousticTubeJetBasis]
    · funext k l
      simp [Prod.snd_sum, shiftedAcousticTubeJetBasis, Finset.sum_apply, Pi.single_apply]
  rw [hdir, map_sum]
  simp only [map_sum, map_smul, smul_eq_mul]
  unfold timeLineOutwardContSymbol graphTrialTimeLineCoefficient
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Section 6.5, Theorem 3(ii): a profile with bounded gradient satisfying the strict graph
condition uniformly has uniformly spacelike radial levels at the light cone, also after a small
perturbation of the graph. -/
theorem exists_timeLineOutwardContSpacelike_of_cone {α R P s₀ e δ₀ : ℝ}
    {profile : ℝ → ST → ℝ} (hα : 0 < α) (hR : 1 < R) (hP : 0 ≤ P) (hs₀ : 0 < s₀) (he : 0 < e)
    (hδ₀ : 0 < δ₀)
    (hreg : ∀ δ ∈ Icc 0 δ₀, ContDiffOn ℝ (2 : ℕ) (profile δ) (Ω[R]))
    (hbd : ∀ δ ∈ Icc 0 δ₀, ∀ z ∈ Ω[R], ‖fderiv ℝ (profile δ) z‖ ≤ P)
    (hcone : ∀ δ ∈ Icc 0 δ₀, ∀ z ∈ Ω[R],
      OutwardFoliationCone (fderiv ℝ (profile δ) z) z.2 s₀ e) :
    ∃ η ∈ Ioo (0 : ℝ) 1, ∃ μ₀ > (0 : ℝ), ∀ a, 1 - η ≤ a →
      TimeLineOutwardContSpacelike α a R μ₀ outwardFoliationRadius profile := by
  set d : ℝ := min (s₀ / 2) (e / (2 * (1 + R))) with hd
  have hd0 : 0 < d := lt_min (by positivity) (by positivity)
  have hds : d ≤ s₀ / 2 := min_le_left _ _
  have hde : d * (1 + R) ≤ e / 2 := by
    calc d * (1 + R) ≤ e / (2 * (1 + R)) * (1 + R) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = e / 2 := by field_simp
  set l₁ : ℝ := 1 + (P + d) * R with hl₁
  have h1 : 1 ≤ l₁ := by
    have : 0 ≤ (P + d) * R := by positivity
    linarith
  have hl₁0 : 0 < l₁ := zero_lt_one.trans_le h1
  refine ⟨outwardFoliationCollar α l₁,
    ⟨outwardFoliationCollar_pos hα h1, outwardFoliationCollar_lt_one h1⟩,
    s₀ / 2 * α / l₁ ^ 4, by positivity, fun a ha ↦
      ⟨δ₀, hδ₀, 1, one_pos, d, hd0, fun δ hδ γ _ ψ hψ hclose z hz haz ↦ ?_⟩⟩
  have hzR : ‖z.2‖ ≤ R := by
    have : ‖z.2‖ < R := by simpa using hz.2
    exact this.le
  have hdiff : ‖fderiv ℝ ψ z - fderiv ℝ (profile δ) z‖ ≤ d :=
    norm_fderiv_sub_le_of_iteratedFDerivWithin hψ (hreg δ hδ) hclose hz
  have hc := (hcone δ hδ z hz).of_norm_sub_le hdiff hzR
  have hc' : OutwardFoliationCone (fderiv ℝ ψ z) z.2 (s₀ / 2) (e / 2) :=
    ⟨by linarith [hc.1], fun w hw ↦ by linarith [hc.2 w hw]⟩
  have hξ : (fun i ↦ spacetimeBasisPartial i (outwardFoliationRadius (E := ℝ)) z) =
      Fin.cons 0 (fun k ↦ 2 * z.2 k) := by
    rw [← outwardFoliation_radius_covector z (1 : ℝ)]
    funext i
    simp [spacetimeBasisPartial]
  rw [timeLineOutwardContSymbol_eq_fderiv]
  have hdir : (fun i j ↦ spacetimeBasisPartial i (outwardFoliationRadius (E := ℝ)) z *
      spacetimeBasisPartial j (outwardFoliationRadius (E := ℝ)) z) =
      fun i j ↦ (Fin.cons 0 (fun k ↦ 2 * z.2 k) : Fin 4 → ℝ) i *
        (Fin.cons 0 (fun k ↦ 2 * z.2 k) : Fin 4 → ℝ) j := by
    rw [← hξ]
  rw [hdir]
  refine outwardFoliation_radial_covector_le hα (half_pos hs₀) (half_pos he) h1 z _
    (fderiv ℝ ψ z) (fun i ↦ trialDegreeJet_zero_fst_eq_fderiv δ ψ z i) hc' ?_ (ha.trans haz)
  have hn : ‖fderiv ℝ ψ z‖ ≤ P + d := by
    calc ‖fderiv ℝ ψ z‖ = ‖fderiv ℝ (profile δ) z +
          (fderiv ℝ ψ z - fderiv ℝ (profile δ) z)‖ := by rw [add_sub_cancel]
      _ ≤ P + d := (norm_add_le _ _).trans (add_le_add (hbd δ hδ z hz) hdiff)
  have h₁ : |fderiv ℝ ψ z (0, z.2)| ≤ (P + d) * R := by
    refine ((fderiv ℝ ψ z).le_opNorm _).trans ?_
    rw [show ‖((0, z.2) : ST)‖ = ‖z.2‖ by simp]
    exact mul_le_mul hn hzR (norm_nonneg _) (by positivity)
  linarith [(abs_le.1 h₁).1]

/-- Section 6.5, Theorem 3(ii): the graph condition of the undamped profile, from the base inputs at
small positive damping and the `C⁴⁸` limit of the family. -/
theorem outwardFoliationCone_baseZero {p : ℕ} {rate : Angles} {L₁ L₂ R ε : ℝ}
    {base : ℝ → Slow → ℝ} (hR : 1 < R)
    (hlim : GraphJoinBaseFamilyC48Limit rate (conditionalBlowupRadius R) base)
    (hbase : ∃ δ₁ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₁, GraphJoinBaseInputs p rate L₁ L₂ δ R ε (base δ))
    {z : ST} (hz : z ∈ Ω[conditionalBlowupRadius R]) :
    OutwardFoliationCone (fderiv ℝ (fun z : ST ↦ base 0 (z.1 • rate, z.2)) z) z.2 (1 / 2) ε := by
  obtain ⟨δ₁, hδ₁, hin⟩ := hbase
  obtain ⟨hb0, hconv⟩ := hlim
  have hzR : ‖z.2‖ ≤ R := by
    have : ‖z.2‖ < conditionalBlowupRadius R := by simpa using hz.2
    exact (this.trans (conditionalBlowupRadius_lt hR)).le
  have key (t : ℝ) (ht : 0 < t) :
      OutwardFoliationCone (fderiv ℝ (fun z : ST ↦ base 0 (z.1 • rate, z.2)) z) z.2
        (1 / 2 - t) (ε - t * (1 + R)) := by
    obtain ⟨δ₀, hδ₀, hcl⟩ := hconv t ht
    have hδ : 0 < min δ₁ δ₀ := lt_min hδ₁ hδ₀
    obtain ⟨hbδ, hclose⟩ := hcl _ ⟨hδ, min_le_right _ _⟩
    have hψδ : ContDiff ℝ (48 : ℕ) (fun z : ST ↦ base (min δ₁ δ₀) (z.1 • rate, z.2)) :=
      contDiff_graphJoinBaseFamily_reference hbδ
    have hψ : ContDiff ℝ (48 : ℕ) (fun z : ST ↦ base 0 (z.1 • rate, z.2)) :=
      contDiff_graphJoinBaseFamily_reference hb0
    have hd := norm_fderiv_sub_le_of_iteratedFDerivWithin hψδ.contDiffOn
      (hψ.of_le (by norm_num)).contDiffOn hclose hz
    rw [norm_sub_rev] at hd
    have hc := (hin _ ⟨hδ, min_le_left _ _⟩).outwardFoliationCone (z.1 • rate, z.2) hzR
    have hf : fderiv ℝ (fun z : ST ↦ base (min δ₁ δ₀) (z.1 • rate, z.2)) z =
        (fderiv ℝ (base (min δ₁ δ₀)) (z.1 • rate, z.2)).comp
          (((ContinuousLinearMap.fst ℝ ℝ Space).smulRight rate).prod
            (ContinuousLinearMap.snd ℝ ℝ Space)) :=
      (((hbδ.differentiable (by norm_num)) _).hasFDerivAt.comp z
        (((ContinuousLinearMap.fst ℝ ℝ Space).smulRight rate).prod
          (ContinuousLinearMap.snd ℝ ℝ Space)).hasFDerivAt).fderiv
    rw [← hf] at hc
    exact hc.of_norm_sub_le hd hzR
  have hR1 : 0 < 1 + R := by linarith
  constructor
  · refine le_of_forall_pos_le_add fun t ht ↦ ?_
    linarith [(key t ht).1]
  · intro w hw
    refine le_of_forall_pos_le_add fun t ht ↦ ?_
    have h := (key (t / (1 + R)) (by positivity)).2 w hw
    rw [div_mul_cancel₀ _ hR1.ne'] at h
    linarith

/-- Section 6.5, Theorem 3(ii): for the undamped base profile the levels of `‖y‖²` are uniformly
spacelike in a collar at the light cone and outside it, for every nearby graph. -/
theorem exists_timeLineOutwardContSpacelike_baseZero {p : ℕ} {rate : Angles} {L₁ L₂ R ε α : ℝ}
    {base : ℝ → Slow → ℝ} (hα : 0 < α) (hR : 1 < R)
    (hlim : GraphJoinBaseFamilyC48Limit rate (conditionalBlowupRadius R) base)
    (hbase : ∃ δ₁ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₁, GraphJoinBaseInputs p rate L₁ L₂ δ R ε (base δ)) :
    ∃ η ∈ Ioo (0 : ℝ) 1, ∃ μ₀ > (0 : ℝ), ∀ a, 1 - η ≤ a →
      TimeLineOutwardContSpacelike α a (conditionalBlowupRadius R) μ₀ outwardFoliationRadius
        (fun _ z ↦ base 0 (z.1 • rate, z.2)) := by
  obtain ⟨P₁, P₂, m₂, -, hψ, hb⟩ := exists_baseZero_timeLine_profile_bounds hR hlim hbase
  have hε : 0 < ε := by
    obtain ⟨δ₁, hδ₁, hin⟩ := hbase
    exact (hin δ₁ ⟨hδ₁, le_rfl⟩).2.2.2.2.1
  exact exists_timeLineOutwardContSpacelike_of_cone (P := max P₁ 0) hα
    (one_lt_conditionalBlowupRadius hR) (le_max_right _ _) one_half_pos hε
    one_pos (fun _ _ ↦ (hψ.of_le (by norm_num)).contDiffOn)
    (fun _ _ z hz ↦ (hb z hz).1.trans (le_max_left _ _))
    (fun _ _ z hz ↦ outwardFoliationCone_baseZero hR hlim hbase hz)

end Line

end NLW
