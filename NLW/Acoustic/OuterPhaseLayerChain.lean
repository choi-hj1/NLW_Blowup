module

public import NLW.Acoustic.SeedTaperResidual
public import NLW.Acoustic.OuterPhaseExpandTwo
import NLW.Acoustic.OuterPhaseExpandTerm
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A function near a graph from its traces

Section 4.2, (4.10). A function `F` of the layer variable `ρ`, of the chart position and of the
angles is known on the graphs `ρ = B(r, y, Θ)` through its trace `P` and through the trace `V` of
`∂_ρ F`. Its first two derivatives at fixed `ρ` follow by implicit differentiation. The chart
position is scaled by `ε`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Tan" => (ℝ × ℝ) × (ℝ × ℝ)

/-- A direction which fixes the first variable, with the scaled chart position. -/
@[expose] def outerPhaseLayerDir (ε : ℝ) (v : Tan) : Lift := ((0, ε • v.1), v.2)

/-- The point with the layer variable `x.1`, the chart position `ε x.2.1` and the angles `x.2.2`. -/
@[expose] def outerPhaseLayerPoint (ε : ℝ) : ℝ × Tan →L[ℝ] Lift :=
  ((ContinuousLinearMap.fst ℝ ℝ Tan).prod (ε • (ContinuousLinearMap.fst ℝ Angles Angles).comp
    (ContinuousLinearMap.snd ℝ ℝ Tan))).prod ((ContinuousLinearMap.snd ℝ Angles Angles).comp
      (ContinuousLinearMap.snd ℝ ℝ Tan))

theorem outerPhaseLayerPoint_apply (ε : ℝ) (x : ℝ × Tan) :
    outerPhaseLayerPoint ε x = ((x.1, ε • x.2.1), x.2.2) := rfl

theorem outerPhaseLayerPoint_split (ε : ℝ) (x : ℝ × Tan) :
    outerPhaseLayerPoint ε x = x.1 • seedTaperNull + outerPhaseLayerDir ε x.2 := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · change x.1 = x.1 * 1 + 0
    ring
  · change ε • x.2.1 = x.1 • (0 : ℝ × ℝ) + ε • x.2.1
    rw [smul_zero, zero_add]
  · change x.2.2 = x.1 • (0 : ℝ × ℝ) + x.2.2
    rw [smul_zero, zero_add]

theorem norm_outerPhaseLayerDir_le {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (v : Tan) :
    ‖outerPhaseLayerDir ε v‖ ≤ ‖v‖ := by
  have h₀ : ‖(0 : ℝ)‖ ≤ ‖v‖ := by
    rw [norm_zero]
    exact norm_nonneg v
  refine max_le (max_le h₀ ?_) (norm_snd_le v)
  change ‖ε • v.1‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hε]
  exact (mul_le_of_le_one_left (norm_nonneg _) hε₁).trans (norm_fst_le v)

variable {B P F V : Lift → ℝ} {q : Lift}

/-- The derivatives of `F` at a point of the graph from its traces. Near `q` the function `P` is the trace
of `F` and `V` that of `∂_ρ F`, all functions are twice differentiable at the points considered, and the
radial derivative of `B` does not vanish. The directions `d`, `d'` fix the first variable. -/
theorem outerPhaseLayer_chain (hB : ContDiffAt ℝ 2 B q) (hP : ContDiffAt ℝ 2 P q)
    (hF : ContDiffAt ℝ 2 F (seedTaperGraphMap B q)) (hV : DifferentiableAt ℝ V q)
    (hPF : P =ᶠ[𝓝 q] F ∘ seedTaperGraphMap B)
    (hVF : V =ᶠ[𝓝 q] (fun p ↦ fderiv ℝ F p seedTaperNull) ∘ seedTaperGraphMap B)
    (hne : fderiv ℝ B q seedTaperNull ≠ 0) :
    let p := seedTaperGraphMap B q
    let b := fderiv ℝ V q seedTaperNull / fderiv ℝ B q seedTaperNull
    fderiv ℝ F p seedTaperNull = V q ∧ fderiv ℝ (fderiv ℝ F) p seedTaperNull seedTaperNull = b ∧
      (∀ d : Lift, d.1.1 = 0 → fderiv ℝ F p d = fderiv ℝ P q d - fderiv ℝ B q d * V q) ∧
      (∀ d : Lift, d.1.1 = 0 → fderiv ℝ (fderiv ℝ F) p d seedTaperNull = fderiv ℝ V q d - fderiv ℝ B q d * b ∧
        fderiv ℝ (fderiv ℝ F) p seedTaperNull d = fderiv ℝ V q d - fderiv ℝ B q d * b) ∧
      ∀ d d' : Lift, d.1.1 = 0 → d'.1.1 = 0 → fderiv ℝ (fderiv ℝ F) p d d' =
        fderiv ℝ (fderiv ℝ P) q d d' - fderiv ℝ (fderiv ℝ B) q d d' * V q - fderiv ℝ B q d' * fderiv ℝ V q d -
          fderiv ℝ B q d * (fderiv ℝ V q d' - fderiv ℝ B q d' * b) := by
  intro p b
  have hBd : ∀ᶠ z in 𝓝 q, DifferentiableAt ℝ B z :=
    (hB.eventually (by simp)).mono fun z hz ↦ hz.differentiableAt (by simp)
  have hcont : ContinuousAt (seedTaperGraphMap B) q :=
    (hasFDerivAt_seedTaperGraphMap hBd.self_of_nhds).continuousAt
  have hFd : ∀ᶠ z in 𝓝 q, DifferentiableAt ℝ F (seedTaperGraphMap B z) :=
    hcont.eventually ((hF.eventually (by simp)).mono fun z hz ↦ hz.differentiableAt (by simp))
  have hDF : DifferentiableAt ℝ (fderiv ℝ F) p := OuterPhaseExpandTwo.diff_fderiv hF
  have hDP : DifferentiableAt ℝ (fderiv ℝ P) q := OuterPhaseExpandTwo.diff_fderiv hP
  have hDB : DifferentiableAt ℝ (fderiv ℝ B) q := OuterPhaseExpandTwo.diff_fderiv hB
  have happly (e : Lift) : HasFDerivAt (fun z ↦ fderiv ℝ F z e)
      ((ContinuousLinearMap.apply ℝ ℝ e).comp (fderiv ℝ (fderiv ℝ F) p)) p :=
    (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp p hDF.hasFDerivAt
  have hval (e v : Lift) : fderiv ℝ (fun z ↦ fderiv ℝ F z e) p v = fderiv ℝ (fderiv ℝ F) p v e := by
    rw [(happly e).fderiv]
    rfl
  have htan {d : Lift} (hd : d.1.1 = 0) : seedTaperTangent d = d := Prod.ext (Prod.ext hd.symm rfl) rfl
  have hV₀ : fderiv ℝ F p seedTaperNull = V q := hVF.eq_of_nhds.symm
  -- One derivative of the trace of the derivative.
  have hb : fderiv ℝ (fderiv ℝ F) p seedTaperNull seedTaperNull = b := by
    have h₁ := seedTaper_fderiv_comp_graph_radial hBd.self_of_nhds (happly seedTaperNull).differentiableAt hVF
    rw [hval] at h₁
    exact (eq_div_iff hne).mpr ((mul_comm _ _).trans h₁.symm)
  have hmix {d : Lift} (hd : d.1.1 = 0) :
      fderiv ℝ (fderiv ℝ F) p d seedTaperNull = fderiv ℝ V q d - fderiv ℝ B q d * b := by
    have h₁ := seedTaper_fderiv_comp_graph hBd.self_of_nhds (happly seedTaperNull).differentiableAt hVF d
    rw [hval, hval, htan hd] at h₁
    change fderiv ℝ V q d = fderiv ℝ B q d * fderiv ℝ (fderiv ℝ F) p seedTaperNull seedTaperNull + _ at h₁
    rw [hb] at h₁
    linarith only [h₁]
  have hsymm (e e' : Lift) : fderiv ℝ (fderiv ℝ F) p e e' = fderiv ℝ (fderiv ℝ F) p e' e :=
    hF.isSymmSndFDerivAt (by simp) e e'
  -- One derivative at fixed layer variable, near the point.
  have htrace {d : Lift} (hd : d.1.1 = 0) : (fun z ↦ fderiv ℝ P z d - fderiv ℝ B z d * V z) =ᶠ[𝓝 q]
      (fun z ↦ fderiv ℝ F z d) ∘ seedTaperGraphMap B := by
    filter_upwards [hPF.eventuallyEq_nhds, hVF, hBd, hFd] with z h₁ h₂ h₃ h₄
    have h₅ := seedTaper_fderiv_comp_graph h₃ h₄ h₁ d
    rw [htan hd] at h₅
    change fderiv ℝ P z d - fderiv ℝ B z d * V z = fderiv ℝ F (seedTaperGraphMap B z) d
    rw [h₂]
    change fderiv ℝ P z d = fderiv ℝ B z d * fderiv ℝ F (seedTaperGraphMap B z) seedTaperNull + _ at h₅
    change fderiv ℝ P z d - fderiv ℝ B z d * fderiv ℝ F (seedTaperGraphMap B z) seedTaperNull = _
    linarith only [h₅]
  refine ⟨hV₀, hb, fun d hd ↦ (htrace hd).eq_of_nhds.symm, fun d hd ↦ ⟨hmix hd, ?_⟩, fun d d' hd hd' ↦ ?_⟩
  · rw [hsymm]
    exact hmix hd
  · have hP' : HasFDerivAt (fun z ↦ fderiv ℝ P z d')
        ((ContinuousLinearMap.apply ℝ ℝ d').comp (fderiv ℝ (fderiv ℝ P) q)) q :=
      (ContinuousLinearMap.apply ℝ ℝ d').hasFDerivAt.comp q hDP.hasFDerivAt
    have hB' : HasFDerivAt (fun z ↦ fderiv ℝ B z d')
        ((ContinuousLinearMap.apply ℝ ℝ d').comp (fderiv ℝ (fderiv ℝ B) q)) q :=
      (ContinuousLinearMap.apply ℝ ℝ d').hasFDerivAt.comp q hDB.hasFDerivAt
    have hT := hP'.sub (hB'.mul hV.hasFDerivAt)
    have h₁ := seedTaper_fderiv_comp_graph hBd.self_of_nhds (happly d').differentiableAt (htrace hd') d
    rw [hval, hval, htan hd] at h₁
    have h₂ : fderiv ℝ (fun z ↦ fderiv ℝ P z d' - fderiv ℝ B z d' * V z) q d =
        fderiv ℝ (fderiv ℝ P) q d d' - (fderiv ℝ B q d' * fderiv ℝ V q d +
          V q * fderiv ℝ (fderiv ℝ B) q d d') := by
      refine (DFunLike.congr_fun hT.fderiv d).trans ?_
      rfl
    rw [h₂] at h₁
    change _ = fderiv ℝ B q d * fderiv ℝ (fderiv ℝ F) p seedTaperNull d' + _ at h₁
    rw [hsymm seedTaperNull d', hmix hd'] at h₁
    linarith only [h₁]

/-- The bounds of the first two derivatives in the layer variable, in the scaled position and in the angles.
In the directions `v` of the last two, the derivatives of the trace `P` and the first derivatives of the
trace `V` are at most one, those of the graph at most `X₁` and `X₂`, and `|V| ≤ U`. The number `b`, the
quotient of the radial derivatives of `V` and `B`, is at most one, and it is the second derivative in the
layer variable. -/
theorem outerPhaseLayer_two {ε U X₁ X₂ : ℝ} (hB : ContDiffAt ℝ 2 B q) (hP : ContDiffAt ℝ 2 P q)
    (hF : ContDiffAt ℝ 2 F (seedTaperGraphMap B q)) (hV : DifferentiableAt ℝ V q)
    (hPF : P =ᶠ[𝓝 q] F ∘ seedTaperGraphMap B)
    (hVF : V =ᶠ[𝓝 q] (fun p ↦ fderiv ℝ F p seedTaperNull) ∘ seedTaperGraphMap B)
    (hne : fderiv ℝ B q seedTaperNull ≠ 0) (hX₁ : 0 ≤ X₁) (hX₂ : 0 ≤ X₂) (hU : |V q| ≤ U)
    (hb : |fderiv ℝ V q seedTaperNull / fderiv ℝ B q seedTaperNull| ≤ 1)
    (hP₁ : ∀ v, |fderiv ℝ P q (outerPhaseLayerDir ε v)| ≤ ‖v‖)
    (hP₂ : ∀ v v', |fderiv ℝ (fderiv ℝ P) q (outerPhaseLayerDir ε v) (outerPhaseLayerDir ε v')| ≤ ‖v‖ * ‖v'‖)
    (hV₁ : ∀ v, |fderiv ℝ V q (outerPhaseLayerDir ε v)| ≤ ‖v‖)
    (hB₁ : ∀ v, |fderiv ℝ B q (outerPhaseLayerDir ε v)| ≤ X₁ * ‖v‖)
    (hB₂ : ∀ v v', |fderiv ℝ (fderiv ℝ B) q (outerPhaseLayerDir ε v) (outerPhaseLayerDir ε v')| ≤
      X₂ * (‖v‖ * ‖v'‖)) {x : ℝ × Tan} (hx : outerPhaseLayerPoint ε x = seedTaperGraphMap B q) :
    let h := fun x ↦ F (outerPhaseLayerPoint ε x)
    OuterPhaseExpandTwo (4 + 4 * X₁ + X₁ ^ 2 + U * (1 + X₁ + X₂)) h x ∧
      fderiv ℝ (fderiv ℝ h) x (1, 0) (1, 0) =
        fderiv ℝ V q seedTaperNull / fderiv ℝ B q seedTaperNull := by
  intro h
  obtain ⟨c₁, c₂, c₃, c₄, c₅⟩ := outerPhaseLayer_chain hB hP hF hV hPF hVF hne
  set p := seedTaperGraphMap B q
  set b := fderiv ℝ V q seedTaperNull / fderiv ℝ B q seedTaperNull
  have hU₀ : 0 ≤ U := (abs_nonneg _).trans hU
  obtain ⟨r₁, r₂, r₃⟩ := outerPhaseExpand_fderiv_affine (F := F) (outerPhaseLayerPoint ε) 0 (x := x)
    (by rw [add_zero, hx]; exact hF)
  simp only [add_zero] at r₁ r₂ r₃
  rw [hx] at r₂ r₃
  have hzero (v : Tan) : (outerPhaseLayerDir ε v).1.1 = 0 := rfl
  have hone : outerPhaseLayerPoint ε (1, 0) = seedTaperNull := by
    rw [outerPhaseLayerPoint_split, one_smul]
    refine add_eq_left.mpr (Prod.ext (Prod.ext rfl ?_) rfl)
    exact smul_zero ε
  refine ⟨⟨by positivity, r₁, fun v ↦ ?_, fun v v' ↦ ?_⟩, ?_⟩
  · have n₁ : |v.1| ≤ ‖v‖ := norm_fst_le v
    have n₂ : ‖v.2‖ ≤ ‖v‖ := norm_snd_le v
    have h₁ : fderiv ℝ h x v = v.1 * V q + (fderiv ℝ P q (outerPhaseLayerDir ε v.2) -
        fderiv ℝ B q (outerPhaseLayerDir ε v.2) * V q) := by
      refine (r₂ v).trans ?_
      rw [outerPhaseLayerPoint_split, map_add, map_smul, smul_eq_mul, c₁, c₃ _ (hzero _)]
    rw [h₁, Real.norm_eq_abs]
    have k₁ : |v.1 * V q| ≤ ‖v‖ * U := by
      rw [abs_mul]
      exact mul_le_mul n₁ hU (abs_nonneg _) (norm_nonneg _)
    have k₂ := (hP₁ v.2).trans n₂
    have k₃ : |fderiv ℝ B q (outerPhaseLayerDir ε v.2) * V q| ≤ X₁ * ‖v‖ * U := by
      rw [abs_mul]
      exact mul_le_mul ((hB₁ v.2).trans (mul_le_mul_of_nonneg_left n₂ hX₁)) hU (abs_nonneg _) (by positivity)
    refine (abs_add_le _ _).trans ((add_le_add k₁ ((abs_sub _ _).trans (add_le_add k₂ k₃))).trans ?_)
    have k₄ : 0 ≤ (3 + 4 * X₁ + X₁ ^ 2 + U * X₂) * ‖v‖ := by positivity
    linarith only [k₄]
  · set d := outerPhaseLayerDir ε v.2
    set d' := outerPhaseLayerDir ε v'.2
    have n₁ : |v.1| ≤ ‖v‖ := norm_fst_le v
    have n₂ : ‖v.2‖ ≤ ‖v‖ := norm_snd_le v
    have n₁' : |v'.1| ≤ ‖v'‖ := norm_fst_le v'
    have n₂' : ‖v'.2‖ ≤ ‖v'‖ := norm_snd_le v'
    have h₁ : fderiv ℝ (fderiv ℝ h) x v v' = v.1 * v'.1 * b + v.1 * (fderiv ℝ V q d' - fderiv ℝ B q d' * b) +
        v'.1 * (fderiv ℝ V q d - fderiv ℝ B q d * b) + (fderiv ℝ (fderiv ℝ P) q d d' -
          fderiv ℝ (fderiv ℝ B) q d d' * V q - fderiv ℝ B q d' * fderiv ℝ V q d -
            fderiv ℝ B q d * (fderiv ℝ V q d' - fderiv ℝ B q d' * b)) := by
      refine (r₃ v v').trans ?_
      rw [outerPhaseLayerPoint_split, outerPhaseLayerPoint_split]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      rw [c₂, (c₄ _ (hzero _)).2, (c₄ _ (hzero _)).1, c₅ _ _ (hzero _) (hzero _)]
      ring
    have hN : 0 ≤ ‖v‖ * ‖v'‖ := by positivity
    -- The mixed derivatives.
    have hm (v : ℝ × Tan) : |fderiv ℝ V q (outerPhaseLayerDir ε v.2) -
        fderiv ℝ B q (outerPhaseLayerDir ε v.2) * b| ≤ (1 + X₁) * ‖v‖ := by
      have n₂ : ‖v.2‖ ≤ ‖v‖ := norm_snd_le v
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      have k₁ := (hV₁ v.2).trans n₂
      have k₂ : |fderiv ℝ B q (outerPhaseLayerDir ε v.2)| * |b| ≤ X₁ * ‖v‖ * 1 :=
        mul_le_mul ((hB₁ v.2).trans (mul_le_mul_of_nonneg_left n₂ hX₁)) hb (abs_nonneg _) (by positivity)
      linarith only [k₁, k₂]
    have hBv (v : ℝ × Tan) : |fderiv ℝ B q (outerPhaseLayerDir ε v.2)| ≤ X₁ * ‖v‖ :=
      (hB₁ v.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le v) hX₁)
    have t₁ : |v.1 * v'.1 * b| ≤ ‖v‖ * ‖v'‖ * 1 := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul n₁ n₁' (abs_nonneg _) (norm_nonneg _)) hb (abs_nonneg _) hN
    have t₂ : |v.1 * (fderiv ℝ V q d' - fderiv ℝ B q d' * b)| ≤ ‖v‖ * ((1 + X₁) * ‖v'‖) := by
      rw [abs_mul]
      exact mul_le_mul n₁ (hm v') (abs_nonneg _) (norm_nonneg _)
    have t₃ : |v'.1 * (fderiv ℝ V q d - fderiv ℝ B q d * b)| ≤ ‖v'‖ * ((1 + X₁) * ‖v‖) := by
      rw [abs_mul]
      exact mul_le_mul n₁' (hm v) (abs_nonneg _) (norm_nonneg _)
    have hvv : ‖v.2‖ * ‖v'.2‖ ≤ ‖v‖ * ‖v'‖ := mul_le_mul n₂ n₂' (norm_nonneg _) (norm_nonneg _)
    have t₄ : |fderiv ℝ (fderiv ℝ P) q d d'| ≤ ‖v‖ * ‖v'‖ := (hP₂ _ _).trans hvv
    have t₅ : |fderiv ℝ (fderiv ℝ B) q d d' * V q| ≤ X₂ * (‖v‖ * ‖v'‖) * U := by
      rw [abs_mul]
      exact mul_le_mul ((hB₂ _ _).trans (mul_le_mul_of_nonneg_left hvv hX₂)) hU (abs_nonneg _) (by positivity)
    have t₆ : |fderiv ℝ B q d' * fderiv ℝ V q d| ≤ X₁ * ‖v'‖ * ‖v‖ := by
      rw [abs_mul]
      exact mul_le_mul (hBv v') ((hV₁ _).trans n₂) (abs_nonneg _) (by positivity)
    have t₇ : |fderiv ℝ B q d * (fderiv ℝ V q d' - fderiv ℝ B q d' * b)| ≤ X₁ * ‖v‖ * ((1 + X₁) * ‖v'‖) := by
      rw [abs_mul]
      exact mul_le_mul (hBv v) (hm v') (abs_nonneg _) (by positivity)
    rw [h₁, Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_three _ _ _).trans (add_le_add (add_le_add t₁ t₂) t₃))
      ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
        (add_le_add t₄ t₅)) t₆)) t₇))).trans ?_)
    have k₄ : 0 ≤ (U * (1 + X₁)) * (‖v‖ * ‖v'‖) := by positivity
    linarith only [k₄]
  · refine (r₃ (1, 0) (1, 0)).trans ?_
    rw [hone]
    exact c₂

end NLW
