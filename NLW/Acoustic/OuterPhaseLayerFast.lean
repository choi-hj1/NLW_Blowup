module

public import NLW.Acoustic.OuterPhaseLayerSmall
public import NLW.Acoustic.SeedInnerBounds
public import NLW.Acoustic.SeedTaperMoveGraph
import NLW.Acoustic.OuterPhaseExpandTerm
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The moving graph in the angles

Section 4.1, (4.8). The function `(B - 1) / ε²` of the moving graphs is `-r + Q^out + c₀` up to
terms of order `ε`, with the outgoing primitive `Q^out` at `κ = 1`. Its first two derivatives in the
scaled chart position and in the angles are therefore bounded by the bounds of the trace of `Q^out`,
over the whole logarithmic interval and for small `ε`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Tan" => (ℝ × ℝ) × (ℝ × ℝ)
local notation "MixedLetter" => AcousticMixedLetter

variable {ι K : Type*} {S : SeedTaperAtlas ι K}

/-- The derivatives of a trace in the angles from the bounds of its words. -/
theorem SeedTaperAtlas.SeedInnerTraceBound.outerPhaseLayer_fast {F : K → Lift → ℝ} {BB : ℕ → ℝ}
    (h : S.SeedInnerTraceBound BB F) (hF : S.Good F) (hlo : ∀ k, S.lo k = -2) :
    ∃ ε₁ > (0 : ℝ), ∀ k, S.eps (S.base k) ≤ ε₁ → ∀ y ∈ S.disk k, ∀ α : Angles,
      (∀ v : Angles, |fderiv ℝ (F k) ((0, y), α) (0, v)| ≤ |BB 1| * ‖v‖) ∧
        ∀ v v' : Angles, |fderiv ℝ (fderiv ℝ (F k)) ((0, y), α) (0, v) (0, v')| ≤ |BB 2| * (‖v‖ * ‖v'‖) := by
  obtain ⟨e₁, he₁, h₁⟩ := h 1
  obtain ⟨e₂, he₂, h₂⟩ := h 2
  refine ⟨min e₁ e₂, lt_min he₁ he₂, fun k hk y hy α ↦ ?_⟩
  set z : Lift := ((0, y), α) with hz
  have hzm : z ∈ S.dom k := by
    refine ⟨⟨?_, hy⟩, mem_univ _⟩
    rw [hlo]
    exact ⟨by norm_num, S.hi_pos⟩
  let e : Fin 2 → Angles := fun i ↦ if i = 0 then (1, 0) else (0, 1)
  have hπ := Real.pi_gt_three
  have hπ₂ : 0 < 2 * Real.pi := by positivity
  have habs (t : ℝ) : |2 * Real.pi * t| = 2 * Real.pi * |t| := by rw [abs_mul, abs_of_pos hπ₂]
  have hsplit (v : Angles) : ((0, v) : Lift) = v.1 • ((0, e 0) : Lift) + v.2 • ((0, e 1) : Lift) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (0 : ℝ × (ℝ × ℝ)) = v.1 • (0 : ℝ × (ℝ × ℝ)) + v.2 • (0 : ℝ × (ℝ × ℝ))
      rw [smul_zero, smul_zero, add_zero]
    · change v.1 = v.1 * 1 + v.2 * 0
      ring
    · change v.2 = v.1 * 0 + v.2 * 1
      ring
  -- The first derivatives.
  have a₁ (i : Fin 2) : |fderiv ℝ (F k) z (0, e i)| ≤ |BB 1| / 2 := by
    have k₁ := (h₁ k (hk.trans (min_le_left _ _)) y hy α [some (.inl i)] (by simp)).trans (le_abs_self _)
    change |2 * Real.pi * fderiv ℝ (F k) z (0, e i)| ≤ _ at k₁
    rw [habs] at k₁
    have k₂ := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ 2 * Real.pi by linarith only [hπ])
      (abs_nonneg (fderiv ℝ (F k) z (0, e i)))
    linarith only [k₁, k₂]
  -- The second derivatives.
  have hD : DifferentiableAt ℝ (fderiv ℝ (F k)) z :=
    OuterPhaseExpandTwo.diff_fderiv ((hF.reg.contDiffAt hzm).of_le (by simp))
  have a₂ (i j : Fin 2) : |fderiv ℝ (fderiv ℝ (F k)) z (0, e i) (0, e j)| ≤ |BB 2| / 4 := by
    have k₁ := (h₂ k (hk.trans (min_le_right _ _)) y hy α [some (.inl i), some (.inl j)] (by simp)).trans
      (le_abs_self _)
    have k₃ : HasFDerivAt (fun x ↦ 2 * Real.pi * fderiv ℝ (F k) x (0, e j)) ((2 * Real.pi) •
        ((ContinuousLinearMap.apply ℝ ℝ ((0, e j) : Lift)).comp (fderiv ℝ (fderiv ℝ (F k)) z))) z :=
      ((ContinuousLinearMap.apply ℝ ℝ ((0, e j) : Lift)).hasFDerivAt.comp z hD.hasFDerivAt).const_mul _
    change |2 * Real.pi * fderiv ℝ (fun x ↦ 2 * Real.pi * fderiv ℝ (F k) x (0, e j)) z (0, e i)| ≤ _ at k₁
    rw [k₃.fderiv] at k₁
    change |2 * Real.pi * (2 * Real.pi * fderiv ℝ (fderiv ℝ (F k)) z (0, e i) (0, e j))| ≤ _ at k₁
    rw [habs, habs] at k₁
    set X := |fderiv ℝ (fderiv ℝ (F k)) z (0, e i) (0, e j)|
    have hX : 0 ≤ X := abs_nonneg _
    have k₄ : 2 * 2 * X ≤ 2 * Real.pi * (2 * Real.pi * X) := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hX
      exact mul_le_mul (by linarith only [hπ]) (by linarith only [hπ]) (by norm_num) hπ₂.le
    linarith only [k₁, k₄]
  have n₁ (v : Angles) : |v.1| ≤ ‖v‖ := norm_fst_le v
  have n₂ (v : Angles) : |v.2| ≤ ‖v‖ := norm_snd_le v
  constructor
  · intro v
    rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have t₁ := mul_le_mul (n₁ v) (a₁ 0) (abs_nonneg _) (norm_nonneg v)
    have t₂ := mul_le_mul (n₂ v) (a₁ 1) (abs_nonneg _) (norm_nonneg v)
    linarith only [t₁, t₂]
  · intro v v'
    have hterm (i j : Fin 2) {s t : ℝ} (hs : |s| ≤ ‖v‖) (ht : |t| ≤ ‖v'‖) :
        |s * (t * fderiv ℝ (fderiv ℝ (F k)) z (0, e i) (0, e j))| ≤ ‖v‖ * ‖v'‖ * (|BB 2| / 4) := by
      rw [abs_mul, abs_mul, ← mul_assoc]
      exact mul_le_mul (mul_le_mul hs ht (abs_nonneg _) (norm_nonneg _)) (a₂ i j) (abs_nonneg _) (by positivity)
    have hsum : fderiv ℝ (fderiv ℝ (F k)) z (0, v) (0, v') =
        v.1 * (v'.1 * fderiv ℝ (fderiv ℝ (F k)) z (0, e 0) (0, e 0)) +
          v.1 * (v'.2 * fderiv ℝ (fderiv ℝ (F k)) z (0, e 0) (0, e 1)) +
            (v.2 * (v'.1 * fderiv ℝ (fderiv ℝ (F k)) z (0, e 1) (0, e 0)) +
              v.2 * (v'.2 * fderiv ℝ (fderiv ℝ (F k)) z (0, e 1) (0, e 1))) := by
      rw [hsplit v, hsplit v']
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      ring
    rw [hsum]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add
      (hterm 0 0 (n₁ v) (n₁ v')) (hterm 0 1 (n₁ v) (n₂ v')))) ((abs_add_le _ _).trans (add_le_add
        (hterm 1 0 (n₂ v) (n₁ v')) (hterm 1 1 (n₂ v) (n₂ v'))))).trans (le_of_eq ?_))
    ring

namespace SeedTaperTraces

variable {T : SeedTaperTraces S} {M hi ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1}

local notation "𝔸" => SeedTaperAtlas.layer S M hi ε₀ hM hhi hε₀
local notation "𝕂" => {k // S.eps (S.base k) ≤ ε₀}

/-- The part of order one of the moving graph. -/
private def lead (T : SeedTaperTraces S) (ε₀ : ℝ) (k : {k // S.eps (S.base k) ≤ ε₀}) (q : Lift) : ℝ :=
  (-q.1.1 + T.shift) + S.traceAt ε₀ T.outgoing k q

/-- The part of order `ε` of the moving graph. -/
private def rest (T : SeedTaperTraces S) (ε₀ : ℝ) (k : {k // S.eps (S.base k) ≤ ε₀}) (q : Lift) : ℝ :=
  -(q.1.1 * S.evalAt (seedTaperAvg 0 (seedTaperDir ((1, 0), 0) T.outgoing)) (outArg S) k q) +
    S.traceAt ε₀ T.correction k q

/-- (4.8): for small `ε` and over the whole logarithmic interval, the first two derivatives of `(B -
1) / ε²` in the scaled chart position and in the angles are at most `|BB 1| + 1` and `|BB 2| + 1`,
where `BB` bounds the traces, and `(B - 1) / ε²` is within `2 |BB 0| + 1` of `-r`. -/
theorem Small.exists_outerPhaseLayer_rise (hs : T.Small M hi ε₀ hM hhi hε₀) {BB : ℕ → ℝ} {c : ℝ}
    (hT : T.SeedInnerBounds BB c) : ∃ ε₁ > (0 : ℝ), ∀ k : 𝕂, S.eps (S.base k.1) ≤ ε₁ → ∀ q ∈ (𝔸).dom k,
      (∀ v, |fderiv ℝ (T.rise ε₀ k) q (outerPhaseLayerDir (S.eps (S.base k.1)) v)| ≤ (|BB 1| + 1) * ‖v‖) ∧
        (∀ v v', |fderiv ℝ (fderiv ℝ (T.rise ε₀ k)) q (outerPhaseLayerDir (S.eps (S.base k.1)) v)
          (outerPhaseLayerDir (S.eps (S.base k.1)) v')| ≤ (|BB 2| + 1) * (‖v‖ * ‖v'‖)) ∧
        |T.rise ε₀ k q + q.1.1| ≤ 2 * |BB 0| + 1 := by
  have htr : (𝔸).Good (S.traceAt ε₀ T.outgoing) := T.outgoing_good.traceAt T.lo_eq
  have hlead : (𝔸).Good (lead T ε₀) :=
    ((𝔸).good_radius.neg.add (SeedTaperAtlas.Good.const _ T.shift)).add htr
  have hrest : (𝔸).Good (rest T ε₀) :=
    ((𝔸).good_radius.mul (hs.out_good (T.outgoing_good.dirR.avg 0))).neg.add
      (T.correction_good.traceAt T.lo_eq)
  obtain ⟨e₁, he₁, h₁⟩ := exists_outerPhaseLayer_small hlead (by norm_num : (0 : ℝ) < 1 / 6)
  obtain ⟨e₂, he₂, h₂⟩ := exists_outerPhaseLayer_small hrest (by norm_num : (0 : ℝ) < 1 / 6)
  obtain ⟨e₃, he₃, h₃⟩ := hT.outgoing.outerPhaseLayer_fast T.outgoing_good T.lo_eq
  obtain ⟨e₄, he₄, h₄⟩ := hT.outgoing 0
  refine ⟨min (min e₁ e₄) (min e₂ e₃), by positivity, fun k hk' q hq ↦ ?_⟩
  have hk₄ : S.eps (S.base k.1) ≤ e₄ := hk'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hk : S.eps (S.base k.1) ≤ min e₁ (min e₂ e₃) :=
    hk'.trans (min_le_min_right _ (min_le_left _ _))
  have he := S.eps_pos (S.base k.1)
  -- The decomposition.
  have heq : T.rise ε₀ k =ᶠ[𝓝 q] fun p ↦ lead T ε₀ k p + S.eps (S.base k.1) * rest T ε₀ k p := by
    filter_upwards [((𝔸).isOpen_dom k).mem_nhds hq] with p hp
    have h := SeedTaperAtlas.evalAt_eq_add T.outgoing_good hs.outArg_mem hp
    change -p.1.1 + S.evalAt T.outgoing (outArg S) k p + T.shift +
      S.eps (S.base k.1) * S.traceAt ε₀ T.correction k p = _
    rw [h, lead, rest, outArg]
    ring
  -- The derivatives of the leading part in the angles.
  let L₀ : Lift →L[ℝ] Lift := ((0 : Lift →L[ℝ] ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
    (ContinuousLinearMap.fst ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ)))).prod (ContinuousLinearMap.snd ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ))
  let ℓ : Lift →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
    (ContinuousLinearMap.fst ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ))
  have hq₀ := trace_mem_dom T hq
  have hreg : ContDiffAt ℝ 2 (T.outgoing k.1) (L₀ q + 0) := by
    rw [add_zero]
    exact (T.outgoing_good.reg.contDiffAt hq₀).of_le (by simp)
  obtain ⟨-, t₁, t₂⟩ := outerPhaseExpand_fderiv_affine (F := T.outgoing k.1) L₀ 0 (x := q) hreg
  have htrace : (fun p ↦ T.outgoing k.1 (L₀ p + 0)) = S.traceAt ε₀ T.outgoing k := by
    funext p
    rw [add_zero]
    rfl
  rw [htrace] at t₁ t₂
  simp only [add_zero] at t₁ t₂
  have hld : ∀ᶠ p in 𝓝 q, fderiv ℝ (lead T ε₀ k) p = -ℓ + fderiv ℝ (S.traceAt ε₀ T.outgoing k) p := by
    filter_upwards [((𝔸).isOpen_dom k).mem_nhds hq] with p hp
    exact ((ℓ.hasFDerivAt.neg.add_const T.shift).add (htr.reg.differentiableAt hp).hasFDerivAt).fderiv
  have hDtr : DifferentiableAt ℝ (fderiv ℝ (S.traceAt ε₀ T.outgoing k)) q :=
    OuterPhaseExpandTwo.diff_fderiv ((htr.reg.contDiffAt hq).of_le (by simp))
  obtain ⟨f₁, f₂⟩ := h₃ k.1 (hk.trans ((min_le_right _ _).trans (min_le_right _ _))) q.1.2 hq.1.2 q.2
  have g₁ (v : Angles) : |fderiv ℝ (lead T ε₀ k) q (0, v)| ≤ |BB 1| * ‖v‖ := by
    rw [hld.self_of_nhds, add_apply, t₁]
    change |-(0 : ℝ) + fderiv ℝ (T.outgoing k.1) ((0, q.1.2), q.2) (0, v)| ≤ _
    rw [neg_zero, zero_add]
    exact f₁ v
  have g₂ (v v' : Angles) : |fderiv ℝ (fderiv ℝ (lead T ε₀ k)) q (0, v) (0, v')| ≤ |BB 2| * (‖v‖ * ‖v'‖) := by
    have k₁ : fderiv ℝ (fderiv ℝ (lead T ε₀ k)) q = fderiv ℝ (fderiv ℝ (S.traceAt ε₀ T.outgoing k)) q :=
      ((hDtr.hasFDerivAt.const_add (-ℓ)).congr_of_eventuallyEq hld).fderiv
    rw [k₁, t₂]
    exact f₂ v v'
  obtain ⟨r₁, r₂⟩ := outerPhaseLayer_tangent he (S.eps_le_one _) ((hlead.reg.contDiffAt hq).of_le (by simp))
    (h₁ k (hk.trans (min_le_left _ _)) q hq).2
      (h₂ k (hk.trans ((min_le_right _ _).trans (min_le_left _ _))) q hq).2 g₁ g₂ (abs_nonneg _) (abs_nonneg _)
  refine ⟨fun v ↦ ?_, fun v v' ↦ ?_, ?_⟩
  · rw [heq.fderiv_eq]
    refine (r₁ v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
    linarith only
  · rw [heq.fderiv.fderiv_eq]
    refine (r₂ v v').trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    linarith only
  · have k₁ := (h₂ k (hk.trans ((min_le_right _ _).trans (min_le_left _ _))) q hq).1
    have k₂ : |S.traceAt ε₀ T.outgoing k q| ≤ |BB 0| :=
      (h₄ k.1 hk₄ q.1.2 hq.1.2 q.2 [] le_rfl).trans (le_abs_self _)
    have k₃ : |T.shift| ≤ |BB 0| := hT.shift.trans (le_abs_self _)
    have k₄ : T.rise ε₀ k q + q.1.1 =
        T.shift + S.traceAt ε₀ T.outgoing k q + S.eps (S.base k.1) * rest T ε₀ k q := by
      rw [heq.eq_of_nhds, lead]
      ring
    rw [k₄]
    refine (abs_add_three _ _ _).trans ?_
    linarith only [k₁, k₂, k₃]

end SeedTaperTraces

end NLW
