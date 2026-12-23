module

public import NLW.Acoustic.OuterSlowStartWord
public import NLW.Acoustic.SeedTaperClass
import all NLW.Acoustic.OuterSlowStartWord
import NLW.Acoustic.SeedTaperParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Rotation words of the slices of a family of the layer class

Section 3.3, (3.24), and Section 4.2. For a family of the class of a window, the restriction to one
value of the radial variable and to the angle zero is a function of the chart position with bounded
derivatives. Read on the sphere of radius `Q ≥ 1` it has bounded words in the rotations divided by
`Q`, uniformly in the chart.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Word" => List (Fin 3 × Fin 3)
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

variable {K : Type*} {W : SeedTaperWindow K} {F : K → Lift → ℝ}

/-- The slice at the radial variable `r` and the angle zero as a function of the chart position. -/
theorem SeedTaperClass.exists_outerSlowStart_slice (h : SeedTaperClass W F) (n : ℕ) (r : ℝ) : ∃ C ≥ (0 : ℝ),
    ∀ k, r ∈ Ioo (W.lo k) W.hi → ∀ y ∈ W.disk k,
      (∀ᶠ y' in 𝓝 y, ContDiffAt ℝ ∞ (fun y : ℝ × ℝ ↦ F k ((r, y), 0)) y') ∧
        ∀ j ≤ n, ‖iteratedFDeriv ℝ j (fun y : ℝ × ℝ ↦ F k ((r, y), 0)) y‖ ≤ C := by
  obtain ⟨hr, C, hC, b, hb⟩ := h n
  refine ⟨C * |1 + W.hi - r| ^ b, by positivity, fun k hk y hy ↦ ?_⟩
  let L : ℝ × ℝ →L[ℝ] Lift := (ContinuousLinearMap.inl ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ)).comp
    (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))
  let c : Lift := ((r, 0), 0)
  have hL (y : ℝ × ℝ) : c + L y = ((r, y), 0) := by
    change (((r + 0, 0 + y), (0 : ℝ × ℝ) + 0) : Lift) = _
    rw [add_zero, zero_add, add_zero]
  have hmem {y' : ℝ × ℝ} (hy' : y' ∈ W.disk k) : (((r, y'), 0) : Lift) ∈ W.dom k := ⟨⟨hk, hy'⟩, mem_univ _⟩
  have hsm {y' : ℝ × ℝ} (hy' : y' ∈ W.disk k) : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ ↦ F k ((r, y), 0)) y' :=
    ContDiffAt.comp (g := F k) (f := fun y : ℝ × ℝ ↦ (((r, y), 0) : Lift)) y' (hr.contDiffAt (hmem hy'))
      ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const).contDiffAt
  refine ⟨((W.disk_open k).eventually_mem hy).mono fun y' hy' ↦ hsm hy', fun j hj ↦ ?_⟩
  have h₁ := hb k _ (hmem hy) j hj
  have hwt : W.wt (((r, y), 0) : Lift) ≤ |1 + W.hi - r| := le_abs_self _
  have hwt₀ : 0 ≤ W.wt (((r, y), 0) : Lift) := zero_le_one.trans (W.one_le_wt (hmem hy))
  refine le_trans ?_ (h₁.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hwt₀ hwt b) hC))
  have hLn : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
    rw [one_mul]
    change max (max ‖(0 : ℝ)‖ ‖y‖) ‖(0 : ℝ × ℝ)‖ ≤ ‖y‖
    simp
  have he (y : ℝ × ℝ) : L y + c = ((r, y), 0) := (add_comm _ _).trans (hL y)
  have h₂ := seedTaper_norm_iteratedFDeriv_comp_affine_le L hLn c (f := F k) (x := y)
    (by rw [he]; exact hr.contDiffAt (hmem hy)) j
  simp only [he] at h₂
  exact h₂

/-- The slice at the radial variable `r` read on the sphere of radius `Q` in the projection chart about `p`: near every
direction over the disk it is the restriction of a smooth function whose rotation words through order `n` are bounded. The
constant depends on the family, on `n` and on `r`. -/
theorem SeedTaperClass.exists_outerSlowStart_word (h : SeedTaperClass W F) (n : ℕ) (r : ℝ) : ∃ C ≥ (0 : ℝ),
    ∀ k, r ∈ Ioo (W.lo k) W.hi → ∀ {p : UnitSphere} {Q : ℝ}, 1 ≤ Q → ∀ y : UnitSphere,
      frameProjection p (Q • (y : Space)) ∈ W.disk k → ∃ ψ : Space → ℝ, ContDiff ℝ ∞ ψ ∧
        (∀ᶠ z : UnitSphere in 𝓝 y, ψ z = F k ((r, frameProjection p (Q • (z : Space))), 0)) ∧
          ∀ w : Word, w.length ≤ n → |scaledAngularWord Q w ψ y| ≤ C := by
  obtain ⟨C, hC, hslice⟩ := h.exists_outerSlowStart_slice n r
  obtain ⟨C₁, hC₁, hword⟩ := exists_outerSlowStart_chart_word_le n
  refine ⟨C₁ * C, mul_nonneg hC₁ hC, fun k hk p Q hQ y hy ↦ ?_⟩
  obtain ⟨hsm, hjet⟩ := hslice k hk _ hy
  obtain ⟨φ, hφ, hφe⟩ := exists_germ hsm
  have hP : ContDiff ℝ ∞ fun x : Space ↦ frameProjection p (Q • x) :=
    (contDiff_outerExactQuietPoint p Q 1 0).fst.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id) :
      ContDiff ℝ ∞ fun x : Space ↦ ((0, ((0, 0), x)) : AcousticPhysicalSectionPoint))
  have hcoe : Continuous fun z : UnitSphere ↦ frameProjection p (Q • (z : Space)) :=
    hP.continuous.comp continuous_subtypeVal
  have hread : ∀ᶠ z : UnitSphere in 𝓝 y, φ (frameProjection p (Q • (z : Space))) =
      F k ((r, frameProjection p (Q • (z : Space))), 0) := hcoe.continuousAt.eventually hφe
  have hψ : ContDiff ℝ ∞ fun x : Space ↦ φ (frameProjection p (Q • x)) := hφ.comp hP
  exact ⟨fun x ↦ φ (frameProjection p (Q • x)), hψ, hread,
    fun w hw ↦ hword (φ := fun y : ℝ × ℝ ↦ F k ((r, y), 0)) hQ hC hψ hread hsm hjet w hw⟩

end NLW
