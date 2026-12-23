module

public import NLW.Acoustic.OuterPhaseExpandAmbient
import NLW.Acoustic.OuterPhaseExpandTwo
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From derivatives on moving graphs to derivatives at fixed height

Proof of Theorem 2 (Section 6.4). A function `U` of the slow time `a`, of `κ` and of the position is
known on the graphs `κ = b(a, s, y)` (`κ = B(s)` in (4.8)) through its trace `u` and through the
trace `V` of `2 ∂_κ U`, with derivatives at fixed `s`. Its first two derivatives at fixed `κ` follow
by implicit differentiation. The derivative of the height in the slow time and in the position is
`O(ε)`, its second derivatives are bounded, and `∂_s b` is bounded away from zero.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Profile" => ℝ × ℝ × Space

/-- The point of the graph over `(a, s, y)`. -/
@[expose] def outerPhaseExpandGraph (b : Profile → ℝ) (q : Profile) : Profile := (q.1, b q, q.2.2)

/-- The bounds at one point `p = (a, s, y)` of a height `b`, of the trace `u` of a function on the graphs and of
the trace `V` of twice its derivative in `κ`. The directions `(t, 0, J⁻¹ v)` are those at fixed `s`. The
number `τ` bounds the difference and `B` the height. -/
structure OuterPhaseExpandTrace (J ε B τ : ℝ) (b u V : Profile → ℝ) (p : Profile) : Prop where
  height : ContDiffAt ℝ 2 b p
  speed : 1 / 2 ≤ |fderiv ℝ b p (0, 1, 0)|
  height_first : ∀ (t : ℝ) (v : Space), |fderiv ℝ b p (t, 0, J⁻¹ • v)| ≤ B * ε * (|t| + ‖v‖)
  height_second : ∀ (t t' : ℝ) (v v' : Space),
    |outerPhaseSecond b p (t, 0, J⁻¹ • v) (t', 0, J⁻¹ • v')| ≤ B * ((|t| + ‖v‖) * (|t'| + ‖v'‖))
  velocity : |V p| ≤ ε * τ
  velocity_radial : |fderiv ℝ V p (0, 1, 0)| ≤ τ
  velocity_first : ∀ (t : ℝ) (v : Space), |fderiv ℝ V p (t, 0, J⁻¹ • v)| ≤ τ * (|t| + ‖v‖)
  first : ∀ (t : ℝ) (v : Space), |fderiv ℝ u p (t, 0, J⁻¹ • v)| ≤ ε * τ * (|t| + ‖v‖)
  second : ∀ (t t' : ℝ) (v v' : Space),
    |outerPhaseSecond u p (t, 0, J⁻¹ • v) (t', 0, J⁻¹ • v')| ≤ τ * ((|t| + ‖v‖) * (|t'| + ‖v'‖))

/-- The first two derivatives at fixed `κ` from the traces on the graphs. The function `U` is twice
differentiable at the point of the graph, `u` is its trace and `V` the trace of `2 ∂_κ U` near `p`, `0 ≤ ε ≤ 1`
and `B ≥ 0`. The derivatives are at most `ε · 4 (1 + B)² τ` and `4 (1 + B)² τ`. -/
theorem OuterPhaseExpandTrace.jet {J ε B τ : ℝ} {b u V U : Profile → ℝ} {p : Profile}
    (h : OuterPhaseExpandTrace J ε B τ b u V p) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hB : 0 ≤ B)
    (hU : ContDiffAt ℝ 2 U (outerPhaseExpandGraph b p))
    (hu : u =ᶠ[𝓝 p] fun q ↦ U (outerPhaseExpandGraph b q))
    (hV : V =ᶠ[𝓝 p] fun q ↦ 2 * fderiv ℝ U (outerPhaseExpandGraph b q) (0, 1, 0)) :
    OuterPhaseExpandJet J (ε * (4 * (1 + B) ^ 2 * τ)) (4 * (1 + B) ^ 2 * τ) U
      (outerPhaseExpandGraph b p) := by
  have hτ : 0 ≤ τ := (abs_nonneg _).trans h.velocity_radial
  set P := outerPhaseExpandGraph b p with hP
  let k : Profile := (0, 1, 0)
  let S : Profile →L[ℝ] Profile := (ContinuousLinearMap.fst ℝ ℝ (ℝ × Space)).prod
    ((0 : Profile →L[ℝ] ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ Space).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))))
  set D := fderiv ℝ (fderiv ℝ U) P with hD
  set β := fderiv ℝ b p with hβ
  -- The derivative of the graph map near the point.
  have hgraph (q : Profile) (hq : DifferentiableAt ℝ b q) :
      HasFDerivAt (outerPhaseExpandGraph b) (S + (fderiv ℝ b q).smulRight k) q := by
    have h₁ : HasFDerivAt (outerPhaseExpandGraph b) ((ContinuousLinearMap.fst ℝ ℝ (ℝ × Space)).prod
        ((fderiv ℝ b q).prod ((ContinuousLinearMap.snd ℝ ℝ Space).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))))) q :=
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × Space)).hasFDerivAt.prodMk (hq.hasFDerivAt.prodMk
        ((ContinuousLinearMap.snd ℝ ℝ Space).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))).hasFDerivAt)
    refine h₁.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    change (v.1, fderiv ℝ b q v, v.2.2) = (v.1, (0 : ℝ), v.2.2) + fderiv ℝ b q v • ((0, 1, 0) : Profile)
    simp
  have hbd : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ b q :=
    (h.height.eventually (by simp)).mono fun q hq ↦ hq.differentiableAt (by simp)
  have hcont : ContinuousAt (outerPhaseExpandGraph b) p := (hgraph p hbd.self_of_nhds).continuousAt
  have hUd : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ U (outerPhaseExpandGraph b q) :=
    hcont.eventually ((hU.eventually (by simp)).mono fun q hq ↦ hq.differentiableAt (by simp))
  have hDU : HasFDerivAt (fderiv ℝ U) D P := (OuterPhaseExpandTwo.diff_fderiv hU).hasFDerivAt
  have hDb : HasFDerivAt (fderiv ℝ b) (fderiv ℝ (fderiv ℝ b) p) p :=
    (OuterPhaseExpandTwo.diff_fderiv h.height).hasFDerivAt
  have hcomp : HasFDerivAt (fun q ↦ fderiv ℝ U (outerPhaseExpandGraph b q))
      (D.comp (S + β.smulRight k)) p := hDU.comp p (hgraph p hbd.self_of_nhds)
  have happly (e : Profile) : HasFDerivAt (fun q ↦ fderiv ℝ U (outerPhaseExpandGraph b q) e)
      ((ContinuousLinearMap.apply ℝ ℝ e).comp (D.comp (S + β.smulRight k))) p :=
    (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp p hcomp
  -- The velocity on the graphs.
  have hV₀ : fderiv ℝ U P k = V p / 2 := by
    rw [hV.eq_of_nhds]
    change _ = 2 * fderiv ℝ U P k / 2
    ring
  have hVd (v : Profile) : fderiv ℝ V p v = 2 * (D (S v) k + β v * D k k) := by
    rw [hV.fderiv_eq, ((happly k).const_mul 2).fderiv]
    change 2 * D (S v + β v • k) k = _
    rw [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  have hVd' (v : Profile) : HasFDerivAt V (fderiv ℝ V p) p :=
    (((happly k).const_mul 2).congr_of_eventuallyEq hV).differentiableAt.hasFDerivAt
  -- The trace on the graphs.
  have hu₁ : ∀ᶠ q in 𝓝 p, ∀ e, fderiv ℝ u q e =
      fderiv ℝ U (outerPhaseExpandGraph b q) (S e) + fderiv ℝ b q e * (V q / 2) := by
    filter_upwards [hu.eventuallyEq_nhds, hV, hbd, hUd] with q h₁ h₂ h₃ h₄ e
    have h₅ : fderiv ℝ (fun q ↦ U (outerPhaseExpandGraph b q)) q =
        (fderiv ℝ U (outerPhaseExpandGraph b q)).comp (S + (fderiv ℝ b q).smulRight k) :=
      (h₄.hasFDerivAt.comp q (hgraph q h₃)).fderiv
    rw [h₁.fderiv_eq, h₅, h₂]
    change fderiv ℝ U (outerPhaseExpandGraph b q) (S e + fderiv ℝ b q e • k) = _
    rw [map_add, map_smul, smul_eq_mul]
    ring
  have hud : ContDiffAt ℝ 2 u p :=
    (hU.comp p (contDiffAt_fst.prodMk (h.height.prodMk contDiffAt_snd.snd))).congr_of_eventuallyEq hu
  have hu₂ (v e : Profile) : outerPhaseSecond u p v e =
      D (S v) (S e) + β v * D k (S e) + (outerPhaseSecond b p v e * (V p / 2) +
        β e * (fderiv ℝ V p v / 2)) := by
    have h₁ : HasFDerivAt (fun q ↦ fderiv ℝ u q e)
        ((ContinuousLinearMap.apply ℝ ℝ e).comp (fderiv ℝ (fderiv ℝ u) p)) p :=
      (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp p
        (OuterPhaseExpandTwo.diff_fderiv hud).hasFDerivAt
    have h₂ : HasFDerivAt (fun q ↦ fderiv ℝ b q e)
        ((ContinuousLinearMap.apply ℝ ℝ e).comp (fderiv ℝ (fderiv ℝ b) p)) p :=
      (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp p hDb
    have h₃ := (happly (S e)).add (h₂.mul ((hVd' e).mul_const (1 / 2)))
    have h₄ : (fun q ↦ fderiv ℝ u q e) =ᶠ[𝓝 p] fun q ↦
        fderiv ℝ U (outerPhaseExpandGraph b q) (S e) + fderiv ℝ b q e * (V q * (1 / 2)) := by
      filter_upwards [hu₁] with q hq
      rw [hq e]
      ring
    have h₅ := congrFun (congrArg DFunLike.coe (h₁.unique (h₃.congr_of_eventuallyEq h₄))) v
    change fderiv ℝ (fderiv ℝ u) p v e = D (S v + β v • k) (S e) +
      (fderiv ℝ b p e * ((1 / 2 : ℝ) * fderiv ℝ V p v) +
        V p * (1 / 2) * fderiv ℝ (fderiv ℝ b) p v e) at h₅
    rw [outerPhaseSecond, h₅, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, outerPhaseSecond]
    ring
  have hS (t s : ℝ) (v : Space) : S (t, s, v) = (t, 0, v) := rfl
  -- The second derivative in the height.
  have hkk : |D k k| ≤ τ := by
    have h₁ := hVd k
    have h₂ : S k = 0 := by
      change ((0 : ℝ), (0 : ℝ), (0 : Space)) = 0
      rfl
    rw [h₂, map_zero, zero_apply, zero_add] at h₁
    have h₃ := h.velocity_radial
    change |fderiv ℝ V p k| ≤ τ at h₃
    rw [h₁, abs_mul, abs_two, abs_mul] at h₃
    have h₄ : 1 / 2 * |D k k| ≤ |β k| * |D k k| := mul_le_mul_of_nonneg_right h.speed (abs_nonneg _)
    linarith only [h₃, h₄]
  have hBε : B * ε ≤ B := mul_le_of_le_one_right hB hε₁
  -- One derivative in the height and one at fixed height.
  have hmix (t : ℝ) (v : Space) : |D (t, 0, J⁻¹ • v) k| ≤ (1 / 2 + B) * τ * (|t| + ‖v‖) := by
    have hN : 0 ≤ |t| + ‖v‖ := by positivity
    have h₁ := hVd (t, 0, J⁻¹ • v)
    rw [hS] at h₁
    have h₂ : D (t, 0, J⁻¹ • v) k = fderiv ℝ V p (t, 0, J⁻¹ • v) / 2 - β (t, 0, J⁻¹ • v) * D k k := by
      rw [h₁]
      ring
    rw [h₂]
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_two, abs_mul]
    have h₃ := h.velocity_first t v
    have h₄ : |β (t, 0, J⁻¹ • v)| * |D k k| ≤ B * (|t| + ‖v‖) * τ :=
      mul_le_mul ((h.height_first t v).trans (mul_le_mul_of_nonneg_right hBε hN)) hkk (abs_nonneg _)
        (by positivity)
    linarith only [h₃, h₄]
  have hsymm (e e' : Profile) : D e e' = D e' e := hU.isSymmSndFDerivAt (by simp) e e'
  have hslow (t t' : ℝ) (v v' : Space) : |D (t, 0, J⁻¹ • v) (t', 0, J⁻¹ • v')| ≤
      (1 + 2 * B + B * B) * τ * ((|t| + ‖v‖) * (|t'| + ‖v'‖)) := by
    set N := |t| + ‖v‖ with hNdef
    set N' := |t'| + ‖v'‖ with hNdef'
    have hN : 0 ≤ N := by positivity
    have hN' : 0 ≤ N' := by positivity
    have h₁ := hu₂ (t, 0, J⁻¹ • v) (t', 0, J⁻¹ • v')
    rw [hS, hS] at h₁
    have h₂ : D (t, 0, J⁻¹ • v) (t', 0, J⁻¹ • v') =
        outerPhaseSecond u p (t, 0, J⁻¹ • v) (t', 0, J⁻¹ • v') +
          (-(β (t, 0, J⁻¹ • v) * D k (t', 0, J⁻¹ • v')) +
            (-(outerPhaseSecond b p (t, 0, J⁻¹ • v) (t', 0, J⁻¹ • v') * (V p / 2)) +
              -(β (t', 0, J⁻¹ • v') * (fderiv ℝ V p (t, 0, J⁻¹ • v) / 2)))) := by
      rw [h₁]
      ring
    have k₁ := h.second t t' v v'
    have k₂ : |β (t, 0, J⁻¹ • v) * D k (t', 0, J⁻¹ • v')| ≤ B * N * ((1 / 2 + B) * τ * N') := by
      rw [abs_mul, hsymm k]
      exact mul_le_mul ((h.height_first t v).trans (mul_le_mul_of_nonneg_right hBε hN)) (hmix t' v')
        (abs_nonneg _) (by positivity)
    have k₃ : |outerPhaseSecond b p (t, 0, J⁻¹ • v) (t', 0, J⁻¹ • v') * (V p / 2)| ≤
        B * (N * N') * (τ / 2) := by
      rw [abs_mul, abs_div, abs_two]
      refine mul_le_mul (h.height_second t t' v v') ?_ (by positivity) (by positivity)
      have := h.velocity.trans (mul_le_of_le_one_left hτ hε₁)
      linarith only [this]
    have k₄ : |β (t', 0, J⁻¹ • v') * (fderiv ℝ V p (t, 0, J⁻¹ • v) / 2)| ≤ B * N' * (τ * N / 2) := by
      rw [abs_mul, abs_div, abs_two]
      refine mul_le_mul ((h.height_first t' v').trans (mul_le_mul_of_nonneg_right hBε hN')) ?_
        (by positivity) (by positivity)
      have := h.velocity_first t v
      linarith only [this]
    rw [h₂]
    refine (abs_add_le _ _).trans ((add_le_add k₁ ((abs_add_le _ _).trans (add_le_add
      ((abs_neg _).trans_le k₂) ((abs_add_le _ _).trans (add_le_add ((abs_neg _).trans_le k₃)
        ((abs_neg _).trans_le k₄)))))).trans ?_)
    have h₃ : 0 ≤ B * (τ * (N * N')) := by positivity
    linarith only [h₃]
  -- The first derivatives at fixed height.
  have hfirst (t : ℝ) (v : Space) : |fderiv ℝ U P (t, 0, J⁻¹ • v)| ≤ ε * ((1 + B) * τ) * (|t| + ‖v‖) := by
    have hN : 0 ≤ |t| + ‖v‖ := by positivity
    have h₁ := hu₁.self_of_nhds (t, 0, J⁻¹ • v)
    rw [hS] at h₁
    have h₂ : fderiv ℝ U P (t, 0, J⁻¹ • v) = fderiv ℝ u p (t, 0, J⁻¹ • v) -
        β (t, 0, J⁻¹ • v) * (V p / 2) := by
      rw [h₁]
      ring
    rw [h₂]
    refine (abs_sub _ _).trans ?_
    have h₃ : |β (t, 0, J⁻¹ • v) * (V p / 2)| ≤ B * (|t| + ‖v‖) * (ε * τ) := by
      rw [abs_mul, abs_div, abs_two]
      refine mul_le_mul ((h.height_first t v).trans (mul_le_mul_of_nonneg_right hBε hN)) ?_ (by positivity)
        (by positivity)
      have := h.velocity
      have h₄ := abs_nonneg (V p)
      linarith only [this, h₄]
    have h₄ := h.first t v
    linarith only [h₃, h₄]
  have hsplit (t r : ℝ) (v : Space) : ((t, r, J⁻¹ • v) : Profile) = (t, 0, J⁻¹ • v) + r • k := by
    simp [k]
  have hBB : 0 ≤ B * τ := mul_nonneg hB hτ
  have hBBB : 0 ≤ B * B * τ := by positivity
  refine ⟨hU, fun t r v ↦ ?_, fun t r t' r' v v' ↦ ?_⟩
  · rw [hsplit, map_add, map_smul, smul_eq_mul, hV₀]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_div, abs_two]
    have h₁ := hfirst t v
    have h₂ : |r| * (|V p| / 2) ≤ |r| * (ε * τ) := by
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg r)
      linarith only [h.velocity, abs_nonneg (V p)]
    have h₃ : 0 ≤ ε * τ * |r| := by positivity
    have h₄ : 0 ≤ ε * τ * (|t| + ‖v‖) := by positivity
    have h₅ : 0 ≤ ε * (B * τ) * (|t| + ‖v‖) := by positivity
    have h₆ : 0 ≤ ε * (B * B * τ) * (|t| + |r| + ‖v‖) := by positivity
    have h₇ : 0 ≤ ε * (B * τ) * |r| := by positivity
    rw [outerPhaseExpandSize]
    linarith only [h₁, h₂, h₃, h₄, h₅, h₆, h₇]
  · rw [outerPhaseSecond, hsplit t r v, hsplit t' r' v']
    have hexp : D ((t, 0, J⁻¹ • v) + r • k) ((t', 0, J⁻¹ • v') + r' • k) =
        D (t, 0, J⁻¹ • v) (t', 0, J⁻¹ • v') + (r' * D (t, 0, J⁻¹ • v) k +
          (r * D (t', 0, J⁻¹ • v') k + r * r' * D k k)) := by
      rw [hsymm (t', 0, J⁻¹ • v') k]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      ring
    rw [hexp]
    set N := |t| + ‖v‖ with hNdef
    set N' := |t'| + ‖v'‖ with hNdef'
    have hN : 0 ≤ N := by positivity
    have hN' : 0 ≤ N' := by positivity
    have hsz : outerPhaseExpandSize t r v = N + |r| := by
      rw [outerPhaseExpandSize]
      ring
    have hsz' : outerPhaseExpandSize t' r' v' = N' + |r'| := by
      rw [outerPhaseExpandSize]
      ring
    have k₁ := hslow t t' v v'
    have k₂ : |r' * D (t, 0, J⁻¹ • v) k| ≤ |r'| * ((1 / 2 + B) * τ * N) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hmix t v) (abs_nonneg _)
    have k₃ : |r * D (t', 0, J⁻¹ • v') k| ≤ |r| * ((1 / 2 + B) * τ * N') := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hmix t' v') (abs_nonneg _)
    have k₄ : |r * r' * D k k| ≤ |r| * |r'| * τ := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left hkk (by positivity)
    rw [hsz, hsz']
    refine (abs_add_le _ _).trans ((add_le_add k₁ ((abs_add_le _ _).trans (add_le_add k₂
      ((abs_add_le _ _).trans (add_le_add k₃ k₄))))).trans ?_)
    have hc : 1 + 2 * B + B * B ≤ 4 * (1 + B) ^ 2 := by nlinarith only [hB]
    have hc' : 1 / 2 + B ≤ 4 * (1 + B) ^ 2 := by nlinarith only [hB]
    have hc₁ : 1 ≤ 4 * (1 + B) ^ 2 := by nlinarith only [hB]
    calc _ = (1 + 2 * B + B * B) * (τ * (N * N')) + (1 / 2 + B) * (τ * (|r'| * N)) +
          (1 / 2 + B) * (τ * (|r| * N')) + 1 * (τ * (|r| * |r'|)) := by ring
      _ ≤ 4 * (1 + B) ^ 2 * (τ * (N * N')) + 4 * (1 + B) ^ 2 * (τ * (|r'| * N)) +
          4 * (1 + B) ^ 2 * (τ * (|r| * N')) + 4 * (1 + B) ^ 2 * (τ * (|r| * |r'|)) := by gcongr
      _ = _ := by ring

end NLW
