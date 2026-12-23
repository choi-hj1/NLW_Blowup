module

public import NLW.Acoustic.VanishCloseRayGeomSmall
public import NLW.Acoustic.VanishCloseRayGeomExitSign
public import NLW.Acoustic.VanishCloseRayGeomLift
public import NLW.Acoustic.VanishCloseLowCopyWindow

import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Class (ii) paths are transversal at the packets

Lemma 7.5 for class (ii): along a complete path of the resolved field, with magnitudes at most `M`
and with control `±1 + O(α)` below the threshold, the outer cosine satisfies `|n| > 1/8` wherever `κ
≤ 2`. For `k ≥ c₅` this is the argument on a window outside the packets (steps 2 and 3 of the proof
of Lemma 7.5); for `k < c₅`, including `k = 0`, it is the exit argument (step 1). The statement
assumes `RayGeomPhaseData`, `α ≤ ε ^ 6`, `α L K < 1` and `K ≥ A₀`, and takes `Λ` large and `ε`
small.

* `rayGeomTransverseStates`: the low states which are transversal at the packets.
* `exists_eventually_confined`: complete class (ii) paths stay in this set.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "RayT" => TorusRayPhase Space
local notation "RayR" => ResolvedRayPhase Space
local notation "Base" => TorusPhase × Space
local notation "Angles" => ℝ × ℝ
local notation "Seed" => Angles × ℝ × Space

/-- The states over the ball with magnitude at most `M` whose outer cosine is larger than `n₀` in
absolute value if `κ ≤ 2`. -/
@[expose] def rayGeomTransverseStates {R : ℝ} (S : GraphJoinPlateauLimitSymbols R) (f : Base → ℝ)
    (α L M n₀ : ℝ) : Set RayR :=
  {x | x ∈ vanishCloseLowStates S M ∧ (rayGeomKappa α L x.2.1 ≤ 2 →
    n₀ < |S.pathCosine (pathOuterCoordinate f) (resolvedRayUnit x)|)}

/-- The transversal states have magnitude at most `M`; this is the field `states_subset` of
`GraphJoinPlateauHighFaceData`. -/
theorem rayGeomTransverseStates_subset {R : ℝ} (S : GraphJoinPlateauLimitSymbols R) (f : Base → ℝ)
    (α L M n₀ : ℝ) : rayGeomTransverseStates S f α L M n₀ ⊆ vanishCloseLowStates S M :=
  fun _ hx ↦ hx.1

/-- For fixed constants `D` the quantity `D √α` is small. -/
private theorem eventually_sqrt_small (D : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ α : ℝ, α ≤ ε ^ 6 → D * √α ≤ 1 / 4 := by
  have h : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 / (4 * (|D| + 1)) :=
    nhdsWithin_le_nhds (gt_mem_nhds (by positivity))
  filter_upwards [h, eventually_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
    with ε hε hpos hε₁ α hα
  have hp : (0 : ℝ) < ε := hpos
  have hroot : √α ≤ ε ^ 3 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hα.trans (le_of_eq (by ring))⟩
  have h₁ : ε ^ 3 ≤ ε := pow_le_of_le_one hp.le hε₁.le (by norm_num)
  have h₂ : (|D| + 1) * ε ≤ 1 / 4 := by
    have h₃ := (lt_div_iff₀ (by positivity)).1 hε
    linarith only [h₃]
  calc D * √α ≤ (|D| + 1) * √α := by
        gcongr
        exact (le_abs_self D).trans (le_add_of_nonneg_right zero_le_one)
    _ ≤ (|D| + 1) * ε := by gcongr; exact hroot.trans h₁
    _ ≤ 1 / 4 := h₂

/-- The control of a class (ii) path is close to `±1` on the intervals below the threshold. -/
private theorem classTwo_control_sign {R : ℝ} {S : GraphJoinPlateauLimitSymbols R}
    {M C₀ w b δ c α V : ℝ} {x : ℝ → RayR} {v : ℝ → ℝ}
    (hpath : is_classTwoPath (vanishCloseLowStates S M) (resolvedRayAmbientMagnitude S.k) M C₀ w b
      (resolvedRayActionField S.k S.mom S.Ω δ c) x v)
    (hwb : |w - 1| + b ≤ V * α) {I : Set ℝ} (hI : IsPreconnected I)
    (hin : ∀ t ∈ I, resolvedRayMagnitude S.k (x t) < 1 / 8) :
    (∀ᵐ t ∂volume.restrict I, |v t + 1| ≤ V * α) ∨
      ∀ᵐ t ∂volume.restrict I, |v t - 1| ≤ V * α := by
  obtain ⟨_, -, -, -, -, hsign⟩ := hpath.2.2.2.2.2.2
  obtain ⟨a, ha, h⟩ := hsign I hI fun t ht ↦ by
    rw [resolved_rayAmbientMagnitude_eq (hpath.1 (mem_univ t)).1]
    exact hin t ht
  rcases ha with rfl | rfl
  · refine .inr (h.mono fun t ht ↦ ?_)
    have e : v t - 1 = (v t - a) + (a - 1) := by ring
    rw [e]
    linarith only [abs_add_le (v t - a) (a - 1), ht.1, hwb]
  · refine .inl (h.mono fun t ht ↦ ?_)
    have e : v t + 1 = (v t - -w) - (w - 1) := by ring
    rw [e]
    linarith only [abs_sub (v t - -w) (w - 1), ht.1, hwb]

/-- **Lemma 7.5 for class (ii).** For constants `C`, `C₀`, `Cb`, `M`, for `Λ` large depending on
them and on `d`, for `ε` small, `α ≤ ε ^ 6`, `L ≤ 1`, `α L K < 1`, `K ≥ A₀` (with `A₀` depending on
`C`, `C₀`, `Cb`, `M`) and `|δ| ≤ 1`, every complete class (ii) path with magnitudes at most `M' ≤
M`, controls at most `C₀`, and controls within `b ≤ Cb α` of `±w`, `|w - 1| ≤ α`, below the
threshold satisfies `|n| > 1/8` wherever `κ ≤ 2`. The input on the phase is `RayGeomPhaseData`, that
is, the acoustic symbols of a phase whose outer profile satisfies the inequalities of Theorem 2. -/
theorem exists_eventually_confined {C C₀ Cb M : ℝ} (hC : 1 ≤ C) (hC₀ : 0 ≤ C₀) (hCb : 0 ≤ Cb)
    (hM : 0 < M) :
    ∃ A₀ : ℝ, ∀ d : ℝ, 0 < d → ∃ Λ₀ : ℝ, 1 ≤ Λ₀ ∧ ∀ Λ : ℝ, Λ₀ ≤ Λ → ∀ c : ℝ, 0 < c →
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ α : ℝ, 0 < α → α ≤ ε ^ 6 → ∀ L K : ℝ, 0 < L → L ≤ 1 →
        α * L * K < 1 → A₀ ≤ K →
        ∀ {R : ℝ} {ι : Type*} {S : GraphJoinPlateauLimitSymbols R} {f : Base → ℝ} {q δ : ℝ}
          {rate : Angles} {center : ι → Metric.sphere (0 : Space) (nullSphereRadius (α * L))}
          {Gc : Seed → ℝ},
          RayGeomPhaseData S f q α L K ε Λ d C c rate center Gc → |δ| ≤ 1 →
          ∀ {c' w b M' : ℝ}, M' ≤ M → |w - 1| ≤ α → b ≤ Cb * α →
            vanishCloseLowConfined S M' δ c' C₀ w b
              (rayGeomTransverseStates S f α L M' (1 / 8)) := by
  let V := C₀ + Cb + 1
  have hV : 0 ≤ V := by positivity
  have hC₀V : C₀ ≤ V := by
    change C₀ ≤ C₀ + Cb + 1
    linarith only [hCb]
  set Q := rayExitConst V C 3 with hQ
  set c₅ := exitSmall Q with hc₅def
  have hc₅ : 0 < c₅ := exitSmall_pos Q
  obtain ⟨A₀, hA₀⟩ := exists_eventually_half_lt_abs_cosine hC hV hM hc₅
  refine ⟨max 3 A₀, fun d hd ↦ ?_⟩
  obtain ⟨Λ₀, hΛ₀, h₁⟩ := hA₀ d hd
  refine ⟨Λ₀, hΛ₀, fun Λ hΛ c hc ↦ ?_⟩
  filter_upwards [h₁ Λ hΛ c hc, eventually_rayGeomRange hC (by norm_num : (2 : ℝ) ≤ 3)
    (hΛ₀.trans hΛ) hc, eventually_sqrt_small ((Q / exitFloor Q + Q ^ 3) * exitTime Q)]
    with ε htan hrange hsm α hα hαε L K hL hL₁ hcore hK R ι S f q δ rate center Gc hdata hδ
      c' w b M' hM' hw hb x v hpath t
  have hr := hrange α hα hαε L K hL hL₁ hcore ((le_max_left _ _).trans hK)
  have hsmall := hsm α hαε
  have hwb : |w - 1| + b ≤ V * α := by
    have h₂ : 0 ≤ C₀ * α := by positivity
    have e : V * α = C₀ * α + Cb * α + α := by ring
    linarith only [h₂, e, hw, hb]
  refine ⟨hpath.1 (mem_univ t), fun hκ ↦ ?_⟩
  have widen {γ : ℝ → RayT} (h : RayGeomMotion S δ C₀ γ v) : RayGeomMotion S δ V γ v :=
    ⟨h.phase, h.position, h.magnitude_pos, h.ac, h.motion, h.control.mono fun _ g ↦ g.trans hC₀V⟩
  rcases classTwo_magnitude_pos_or_zero S hpath with hpos | hzero
  · obtain ⟨hγ₀, hk, hrad⟩ := rayGeomMotion_of_classTwo_pos S hpath hpos
    have hγ := widen hγ₀
    rw [← pathCosine_torusRayFiberScale S _ (hrad t), ← resolvedRayBlowDown_eq_scale]
    rcases le_total c₅ (S.k (resolvedRayBlowDown (x t))) with hlarge | hsmallk
    · have hmax (s : ℝ) : S.k (resolvedRayBlowDown (x s)) ≤ M := by
        rw [hk]
        exact (hpath.1 (mem_univ s)).2.2.trans hM'
      have h := htan α hα hαε L K hL hL₁ hcore ((le_max_right _ _).trans hK) hdata hδ
        (hγ.toControlled hmax) t hκ hlarge
      exact lt_trans (by norm_num) h
    · exact hγ.eighth_lt_abs_cosine_of_small hdata hr hδ hV hsmall (fun I hI hin ↦
        classTwo_control_sign hpath hwb hI fun s hs ↦ (hk s).symm.trans_lt (hin s hs)) hκ hsmallk
  · -- a direction copy: the auxiliary magnitude is `c₅` at the parameter `t`
    obtain ⟨hcontrol, γ, hγ₀, hk, hunit⟩ := rayGeomMotion_of_classTwo_zero S hpath hzero hc₅ t
    have hγ := widen hγ₀
    obtain ⟨r, hr₀, hγt⟩ := hunit t
    rw [← pathCosine_torusRayFiberScale S _ hr₀, ← hγt]
    have hκ' : rayGeomKappa α L (γ t).2.1 ≤ 2 := by
      rw [hγt]
      exact hκ
    refine hγ.eighth_lt_abs_cosine_of_small hdata hr hδ hV hsmall (fun I hI _ ↦
      classTwo_control_sign hpath hwb hI fun s _ ↦ ?_) hκ' hk.le
    rw [hzero s]
    norm_num

end NLW
