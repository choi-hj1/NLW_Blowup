module

public import NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.OuterDampingAmbient
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Words at fixed height from the derivatives along the graphs

Section 6.2. A function `W` of the height, the angles and the direction is known on the moving
graphs `κ = F (t, θ, y)` through `W ∘ F` and through `∂_κ W ∘ F`. If the tangential derivatives of
the first through order two, all first derivatives of the second, and the tangential derivatives of
`F` are bounded and `∂_t F` is bounded away from zero, then the words of `W` of length one and two
at fixed height are bounded.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "Phys" => ℝ × ((ℝ × ℝ) × Space)
local notation "MixedLetter" => AcousticMixedLetter

variable {W F : Phys → ℝ} {J : ℝ}

/-- The point over `x` on the graph of `F`. -/
private def foot (F : Phys → ℝ) (x : Phys) : Phys := (F x, x.2)

private theorem contDiff_foot (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (foot F) := hF.prodMk contDiff_snd

private theorem fderiv_foot (hF : ContDiff ℝ ∞ F) (x v : Phys) :
    fderiv ℝ (foot F) x v = (fderiv ℝ F x v, v.2) := by
  have h : HasFDerivAt (foot F) ((fderiv ℝ F x).prod (ContinuousLinearMap.snd ℝ ℝ E)) x :=
    (hF.differentiable (by simp) x).hasFDerivAt.prodMk hasFDerivAt_snd
  rw [h.fderiv]
  rfl

private theorem chain {g : Phys → ℝ} (hF : ContDiff ℝ ∞ F) {x : Phys} (hg : DifferentiableAt ℝ g (foot F x)) (v : Phys) :
    fderiv ℝ (fun z ↦ g (foot F z)) x v = fderiv ℝ F x v * fderiv ℝ g (foot F x) (1, 0) + fderiv ℝ g (foot F x) (0, v.2) := by
  have h : fderiv ℝ (fun z ↦ g (foot F z)) x = (fderiv ℝ g (foot F x)).comp (fderiv ℝ (foot F) x) :=
    fderiv_comp x hg ((contDiff_foot hF).differentiable (by simp) x)
  have h₁ : ((fderiv ℝ F x v, v.2) : Phys) = fderiv ℝ F x v • ((1 : ℝ), (0 : E)) + ((0 : ℝ), v.2) := by
    refine Prod.ext ?_ ?_ <;> simp
  rw [h, ContinuousLinearMap.comp_apply, fderiv_foot hF, h₁, map_add, map_smul, smul_eq_mul]

private theorem velocity_foot (l : ShiftedAcousticTangentialLetter) (x : Phys) :
    dampingVelocity J (some l) (foot F x) = dampingVelocity J (some l) x := rfl

/-- The derivatives in the height and along a tangential field commute. -/
private theorem word_swap {p : Phys} (hW : ContDiffAt ℝ 2 W p) (l : ShiftedAcousticTangentialLetter) :
    dampingAmbientWord J W [none, some l] p = dampingAmbientWord J W [some l, none] p := by
  have hd : DifferentiableAt ℝ (fderiv ℝ W) p := (hW.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hv : DifferentiableAt ℝ (dampingVelocity J (some l)) p :=
    (contDiff_dampingVelocity J (some l) (n := 1)).differentiable (by simp) p
  have hv₀ : fderiv ℝ (dampingVelocity J (some l)) p (1, 0) = 0 := by
    have h₁ : dampingVelocity J (some l) = (fun e : E ↦ dampingVelocity J (some l) ((0 : ℝ), e)) ∘ Prod.snd := rfl
    have h₂ : DifferentiableAt ℝ (fun e : E ↦ dampingVelocity J (some l) ((0 : ℝ), e)) p.2 :=
      ((contDiff_dampingVelocity J (some l) (n := 1)).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _
    rw [h₁, fderiv_comp p h₂ differentiableAt_snd, ContinuousLinearMap.comp_apply, fderiv_snd]
    exact map_zero _
  have hsym := (hW.isSymmSndFDerivAt (by simp)).eq (dampingVelocity J (some l) p) ((1 : ℝ), (0 : E))
  change fderiv ℝ (fun q ↦ fderiv ℝ W q (dampingVelocity J (some l) q)) p (1, 0) =
    fderiv ℝ (fun q ↦ fderiv ℝ W q (1, 0)) p (dampingVelocity J (some l) p)
  rw [fderiv_clm_apply hd hv, fderiv_clm_apply hd (differentiableAt_const _)]
  have hc₀ : fderiv ℝ (fun _ : Phys ↦ ((1 : ℝ), (0 : E))) p (dampingVelocity J (some l) p) = 0 := by
    rw [fderiv_const_apply]
    rfl
  change fderiv ℝ W p (fderiv ℝ (dampingVelocity J (some l)) p (1, 0)) +
      fderiv ℝ (fderiv ℝ W) p (1, 0) (dampingVelocity J (some l) p) =
    fderiv ℝ W p (fderiv ℝ (fun _ : Phys ↦ ((1 : ℝ), (0 : E))) p (dampingVelocity J (some l) p)) +
      fderiv ℝ (fderiv ℝ W) p (dampingVelocity J (some l) p) (1, 0)
  rw [hv₀, hc₀, map_zero, zero_add, zero_add]
  exact hsym.symm

/-- **Words at fixed height from the graphs.** Let `W` be twice differentiable at the point `(F x, x.2)` over `x`, for a smooth function
`F` with `|∂_t F| ≥ ρ` at `x`, `0 < ρ ≤ 1`, whose tangential words of length one and two are at most `H ≥ 1`. If the tangential words of `W` on the graphs
of length one and two, and the value and the words of length one of `∂_κ W` on the graphs, are at most `γ` at `x`, then the
words of `W` of length one and two at fixed height are at most `5 H² γ / ρ` at `(F x, x.2)`. -/
theorem outerFinal_words_of_graph (hF : ContDiff ℝ ∞ F) {x : Phys} (hW : ContDiffAt ℝ 2 W (F x, x.2)) {ρ H γ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hH : 1 ≤ H) (hγ : 0 ≤ γ) (hrate : ρ ≤ |dampingAmbientWord J F [none] x|)
    (hF₁ : ∀ l, |dampingAmbientWord J F [some l] x| ≤ H) (hF₂ : ∀ l m, |dampingAmbientWord J F [some l, some m] x| ≤ H)
    (hf₁ : ∀ l, |dampingAmbientWord J (fun z : Phys ↦ W (F z, z.2)) [some l] x| ≤ γ)
    (hf₂ : ∀ l m, |dampingAmbientWord J (fun z : Phys ↦ W (F z, z.2)) [some l, some m] x| ≤ γ)
    (hg₀ : |fderiv ℝ W (F x, x.2) (1, 0)| ≤ γ)
    (hg₁ : ∀ j, |dampingAmbientWord J (fun z : Phys ↦ fderiv ℝ W (F z, z.2) (1, 0)) [j] x| ≤ γ)
    (q : List MixedLetter) (hq₀ : 0 < q.length) (hq : q.length ≤ 2) :
    |dampingAmbientWord J W q (F x, x.2)| ≤ 5 * H ^ 2 * γ / ρ := by
  let p : Phys := foot F x
  change ContDiffAt ℝ 2 W p at hW
  let g : Phys → ℝ := fun z ↦ fderiv ℝ W (foot F z) (1, 0)
  have hWd : DifferentiableAt ℝ W p := hW.differentiableAt (by simp)
  have hWκ : DifferentiableAt ℝ (fun z ↦ fderiv ℝ W z (1, 0)) p :=
    ((hW.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by simp)
  have hev : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ W (foot F z) := by
    have h₁ : ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ W z := (hW.eventually (by simp)).mono fun z hz ↦ hz.differentiableAt (by simp)
    exact (contDiff_foot hF).continuous.continuousAt.eventually h₁
  have hgd : DifferentiableAt ℝ g x :=
    DifferentiableAt.comp (g := fun z ↦ fderiv ℝ W z (1, 0)) x hWκ ((contDiff_foot hF).differentiable (by simp) x)
  have hFd : DifferentiableAt ℝ F x := hF.differentiable (by simp) x
  have hFw (m) : DifferentiableAt ℝ (dampingAmbientWord J F [some m]) x :=
    (contDiff_dampingAmbientWord J (k := 2) (hF.of_le (by simp)) [some m] (n := 1) le_rfl).differentiable (by simp) x
  -- Constants.
  have hr : 0 < ρ⁻¹ := inv_pos.mpr hρ
  have hr₁ : 1 ≤ ρ⁻¹ := (one_le_inv₀ hρ).mpr hρ₁
  have hγr : γ ≤ γ * ρ⁻¹ := le_mul_of_one_le_right hγ hr₁
  have hH₂ : H ≤ H ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (by linarith only [hH]) hH
  have hγr₀ : 0 ≤ γ * ρ⁻¹ := mul_nonneg hγ hr.le
  have hHγ : H * (γ * ρ⁻¹) ≤ H ^ 2 * (γ * ρ⁻¹) := mul_le_mul_of_nonneg_right hH₂ hγr₀
  have h1γ : γ * ρ⁻¹ ≤ H * (γ * ρ⁻¹) := le_mul_of_one_le_left hγr₀ hH
  have hgoal : 5 * H ^ 2 * γ / ρ = 5 * (H ^ 2 * (γ * ρ⁻¹)) := by rw [div_eq_mul_inv]; ring
  rw [hgoal]
  -- The tangential words of length one near the point.
  have hone (m : ShiftedAcousticTangentialLetter) : ∀ᶠ z in 𝓝 x, dampingAmbientWord J W [some m] (foot F z) =
      dampingAmbientWord J (fun z : Phys ↦ W (F z, z.2)) [some m] z - dampingAmbientWord J F [some m] z * g z := by
    filter_upwards [hev] with z hz
    have h₁ := chain hF hz (dampingVelocity J (some m) z)
    change fderiv ℝ W (foot F z) (dampingVelocity J (some m) z) = fderiv ℝ (fun z ↦ W (foot F z)) z _ - fderiv ℝ F z _ * g z
    rw [h₁]
    change _ = _ * g z + _ - _ * g z
    rw [add_sub_cancel_left]
    rfl
  -- The second derivative in the height.
  have hnn : |dampingAmbientWord J W [none, none] p| ≤ γ * ρ⁻¹ := by
    have h₁ := chain hF hWκ (1, 0)
    have h₂ : dampingAmbientWord J (fun z : Phys ↦ fderiv ℝ W (F z, z.2) (1, 0)) [none] x =
        dampingAmbientWord J F [none] x * dampingAmbientWord J W [none, none] p := by
      refine h₁.trans ?_
      have h₃ : ((0 : ℝ), ((1 : ℝ), (0 : E)).2) = (0 : Phys) := rfl
      rw [h₃, map_zero, add_zero]
      rfl
    have h₄ := hg₁ none
    rw [h₂, abs_mul] at h₄
    rw [← div_eq_mul_inv, le_div_iff₀ hρ, mul_comm]
    exact (mul_le_mul_of_nonneg_right hrate (abs_nonneg _)).trans h₄
  -- One derivative in the height and one along the sphere or the angles.
  have hln (l : ShiftedAcousticTangentialLetter) : |dampingAmbientWord J W [some l, none] p| ≤ 2 * (H * (γ * ρ⁻¹)) := by
    have h₁ := chain hF hWκ (dampingVelocity J (some l) x)
    have h₂ : dampingAmbientWord J (fun z : Phys ↦ fderiv ℝ W (F z, z.2) (1, 0)) [some l] x =
        dampingAmbientWord J F [some l] x * dampingAmbientWord J W [none, none] p +
          dampingAmbientWord J W [some l, none] p := h₁
    have h₃ : dampingAmbientWord J W [some l, none] p =
        dampingAmbientWord J (fun z : Phys ↦ fderiv ℝ W (F z, z.2) (1, 0)) [some l] x -
          dampingAmbientWord J F [some l] x * dampingAmbientWord J W [none, none] p := by rw [h₂]; ring
    rw [h₃]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have h₄ := mul_le_mul (hF₁ l) hnn (abs_nonneg _) (by linarith only [hH])
    linarith only [hg₁ (some l), h₄, hγr, h1γ]
  match q, hq₀, hq with
  | [none], _, _ =>
    change |fderiv ℝ W p (1, 0)| ≤ _
    have h₁ : |fderiv ℝ W p (1, 0)| ≤ γ := hg₀
    linarith only [h₁, hγr, h1γ, hHγ, hγr₀]
  | [some m], _, _ =>
    have h₁ := (hone m).self_of_nhds
    change |dampingAmbientWord J W [some m] (foot F x)| ≤ _
    rw [h₁]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have h₂ : |dampingAmbientWord J F [some m] x| * |g x| ≤ H * γ :=
      mul_le_mul (hF₁ m) hg₀ (abs_nonneg _) (by linarith only [hH])
    have h₃ : H * γ ≤ H * (γ * ρ⁻¹) := mul_le_mul_of_nonneg_left hγr (by linarith only [hH])
    linarith only [hf₁ m, h₂, h₃, hγr, h1γ, hHγ, hγr₀]
  | [none, none], _, _ =>
    change |dampingAmbientWord J W [none, none] p| ≤ _
    linarith only [hnn, h1γ, hHγ, hγr₀]
  | [some l, none], _, _ =>
    change |dampingAmbientWord J W [some l, none] p| ≤ _
    linarith only [hln l, h1γ, hHγ, hγr₀]
  | [none, some l], _, _ =>
    change |dampingAmbientWord J W [none, some l] p| ≤ _
    rw [word_swap hW]
    linarith only [hln l, h1γ, hHγ, hγr₀]
  | [some l, some m], _, _ =>
    have hWm : DifferentiableAt ℝ (dampingAmbientWord J W [some m]) p := by
      have h : ContDiffAt ℝ 1 (fun z ↦ fderiv ℝ W z (dampingVelocity J (some m) z)) p :=
        (hW.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiff_dampingVelocity J (some m)).contDiffAt
      exact h.differentiableAt (by simp)
    have h₁ := chain hF hWm (dampingVelocity J (some l) x)
    have hfm : DifferentiableAt ℝ (dampingAmbientWord J (fun z : Phys ↦ W (F z, z.2)) [some m]) x := by
      have h : ContDiffAt ℝ 2 (fun z : Phys ↦ W (F z, z.2)) x :=
        hW.comp x ((contDiff_foot hF).of_le (by simp)).contDiffAt
      have h' : ContDiffAt ℝ 1 (fun z ↦ fderiv ℝ (fun z : Phys ↦ W (F z, z.2)) z (dampingVelocity J (some m) z)) x :=
        (h.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiff_dampingVelocity J (some m)).contDiffAt
      exact h'.differentiableAt (by simp)
    have h₂ : fderiv ℝ (fun z ↦ dampingAmbientWord J W [some m] (foot F z)) x (dampingVelocity J (some l) x) =
        dampingAmbientWord J (fun z : Phys ↦ W (F z, z.2)) [some l, some m] x -
          (dampingAmbientWord J F [some m] x * dampingAmbientWord J g [some l] x +
            g x * dampingAmbientWord J F [some l, some m] x) := by
      rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) (hone m), fderiv_fun_sub hfm ((hFw m).fun_mul hgd), fderiv_fun_mul (hFw m) hgd]
      rfl
    have h₃ : dampingAmbientWord J W [some l, some m] p =
        dampingAmbientWord J (fun z : Phys ↦ W (F z, z.2)) [some l, some m] x -
          (dampingAmbientWord J F [some m] x * dampingAmbientWord J g [some l] x +
            g x * dampingAmbientWord J F [some l, some m] x) -
          dampingAmbientWord J F [some l] x * dampingAmbientWord J W [none, some m] p := by
      have h₄ : dampingAmbientWord J (fun z : Phys ↦ W (F z, z.2)) [some l, some m] x -
          (dampingAmbientWord J F [some m] x * dampingAmbientWord J g [some l] x +
            g x * dampingAmbientWord J F [some l, some m] x) =
          dampingAmbientWord J F [some l] x * dampingAmbientWord J W [none, some m] p +
            dampingAmbientWord J W [some l, some m] p := h₂.symm.trans h₁
      rw [h₄]
      ring
    change |dampingAmbientWord J W [some l, some m] p| ≤ _
    rw [h₃, word_swap hW]
    have hH₀ : 0 ≤ H := by linarith only [hH]
    have k₁ : |dampingAmbientWord J F [some m] x * dampingAmbientWord J g [some l] x| ≤ H * γ := by
      rw [abs_mul]
      exact mul_le_mul (hF₁ m) (hg₁ (some l)) (abs_nonneg _) hH₀
    have k₂ : |g x * dampingAmbientWord J F [some l, some m] x| ≤ H * γ := by
      rw [abs_mul, mul_comm]
      exact mul_le_mul (hF₂ l m) hg₀ (abs_nonneg _) hH₀
    have k₃ : |dampingAmbientWord J F [some l] x * dampingAmbientWord J W [some m, none] p| ≤ H * (2 * (H * (γ * ρ⁻¹))) := by
      rw [abs_mul]
      exact mul_le_mul (hF₁ l) (hln m) (abs_nonneg _) hH₀
    have k₄ : H * γ ≤ H ^ 2 * (γ * ρ⁻¹) := (mul_le_mul_of_nonneg_left hγr hH₀).trans hHγ
    have k₅ : H * (2 * (H * (γ * ρ⁻¹))) = 2 * (H ^ 2 * (γ * ρ⁻¹)) := by ring
    -- One of the five units is used twice, so the first word is combined with the products.
    have k₆ := hf₂ l m
    have k₇ := abs_sub (dampingAmbientWord J (fun z : Phys ↦ W (F z, z.2)) [some l, some m] x -
          (dampingAmbientWord J F [some m] x * dampingAmbientWord J g [some l] x +
            g x * dampingAmbientWord J F [some l, some m] x))
          (dampingAmbientWord J F [some l] x * dampingAmbientWord J W [some m, none] p)
    have k₈ := abs_sub (dampingAmbientWord J (fun z : Phys ↦ W (F z, z.2)) [some l, some m] x)
          (dampingAmbientWord J F [some m] x * dampingAmbientWord J g [some l] x +
            g x * dampingAmbientWord J F [some l, some m] x)
    have k₉ := abs_add_le (dampingAmbientWord J F [some m] x * dampingAmbientWord J g [some l] x)
      (g x * dampingAmbientWord J F [some l, some m] x)
    linarith only [k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈, k₉, hγr, h1γ, hHγ]

end NLW
