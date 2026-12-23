module

public import NLW.Acoustic.SeedTaperLeft
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The error of the tapered layer

Proposition 4.3. The left-tapered potential of the expansion changes the residual of the model
equation by `ε R̂₀ G₁ + ε^(n+2) R̂₀ G₂`, with `R̂₀` the leading velocity and `G₁`, `G₂` in the
class. `G₁` is supported in `start ≤ r ≤ start + 2` and both vanish to the left of `start`. This
holds for small `ε`, assuming `1 + ε speed` and `1 + ε velocity` at least `1/2`; the corrected
velocity is then at least `1/4`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

open SlowProfile

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

section Jets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ} {q : E} {n : ℕ}
  {X Y : ℝ}

theorem seedTaper_jetLE_nonneg (h : LayerMovingJetLE n q f X) : 0 ≤ X :=
  (norm_nonneg _).trans (h 0 (Nat.zero_le _))

theorem LayerMovingJetLE.seedTaper_mono_right (h : LayerMovingJetLE n q f X) (hXY : X ≤ Y) :
    LayerMovingJetLE n q f Y := fun j hj ↦ (h j hj).trans hXY

theorem LayerMovingJetLE.seedTaper_congr_near (h : LayerMovingJetLE n q f X) (he : g =ᶠ[𝓝 q] f) :
    LayerMovingJetLE n q g X := fun j hj ↦ by
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ he j).eq_of_nhds]
  exact h j hj

theorem seedTaper_jetLE_zero : LayerMovingJetLE n q (fun _ ↦ 0) 0 := fun j _ ↦ by
  cases j with
  | zero => rw [norm_iteratedFDeriv_zero, norm_zero]
  | succ j => rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]

theorem LayerMovingJetLE.seedTaper_add_near (hf : ContDiffAt ℝ ∞ f q) (hg : ContDiffAt ℝ ∞ g q)
    (h : LayerMovingJetLE n q f X) (h' : LayerMovingJetLE n q g Y) :
    LayerMovingJetLE n q (fun p ↦ f p + g p) (X + Y) := fun j hj ↦ by
  change ‖iteratedFDeriv ℝ j (f + g) q‖ ≤ _
  rw [iteratedFDeriv_add_apply (hf.of_le (by simp)) (hg.of_le (by simp))]
  exact (norm_add_le _ _).trans (add_le_add (h j hj) (h' j hj))

theorem LayerMovingJetLE.seedTaper_mul_near {s : Set E} (hs : IsOpen s) (hq : q ∈ s)
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s)
    (h : LayerMovingJetLE n q f X) (h' : LayerMovingJetLE n q g Y) :
    LayerMovingJetLE n q (fun p ↦ f p * g p) (2 ^ n * (X * Y)) := by
  intro j hj
  have hX := seedTaper_jetLE_nonneg h
  have hY := seedTaper_jetLE_nonneg h'
  have hchoose : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) = 2 ^ j := by
    exact_mod_cast Nat.sum_range_choose j
  have h1 := norm_iteratedFDerivWithin_mul_le hf hg hs.uniqueDiffOn hq (n := j) (by simp)
  simp only [iteratedFDerivWithin_of_isOpen _ hs hq] at h1
  refine h1.trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (X * Y) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (h i ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hj))
          (h' _ ((Nat.sub_le j i).trans hj)) (norm_nonneg _) hX) (Nat.cast_nonneg _)
    _ = 2 ^ j * (X * Y) := by rw [← Finset.sum_mul, hchoose]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (mul_nonneg hX hY)

theorem LayerMovingJetLE.seedTaper_const_mul_near (hf : ContDiffAt ℝ ∞ f q)
    (h : LayerMovingJetLE n q f X)
    (c : ℝ) : LayerMovingJetLE n q (fun p ↦ c * f p) (|c| * X) := fun j hj ↦ by
  change ‖iteratedFDeriv ℝ j (c • f) q‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply (hf.of_le (by simp)), norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h j hj) (abs_nonneg _)

end Jets

namespace SeedTaperCoeff

variable {ι K : Type*} {A : SeedTaperAtlas ι K} (C : SeedTaperCoeff A)

/-- The change of the model residual by the left-tapered layer. -/
@[expose] def err (w : K → Lift → ℝ) (k : K) (q : Lift) : ℝ :=
  A.eps (A.base k) ^ 2 * C.root k q * C.raw (C.vel (C.leftPot w)) (C.leftPot w) k q /
    ((1 + A.eps (A.base k) * C.speed k q) * C.dens (C.vel (C.leftPot w)) k q)

variable {C}

/-- Section 4.2, for given coefficients `C` with `1 + ε speed` and `1 + ε velocity` at least one
half: for every order `n` there is an expansion such that, for small `ε`, the change of the model
residual is `ε R̂₀ G₁ + ε^(n+2) R̂₀ G₂` with functions of the class. The first part is supported in
`start ≤ r ≤ start + 2`, and both vanish to the left of `start`. -/
theorem exists_err_split
    (hd : ∀ k, ∀ q ∈ A.dom k, 1 / 2 ≤ 1 + A.eps (A.base k) * C.speed k q)
    (hV : ∀ k, ∀ q ∈ A.dom k, 1 / 2 ≤ 1 + A.eps (A.base k) * C.velocity k q) (n : ℕ) :
    ∃ w, A.Good w ∧ ∃ ε₀ > 0,
      (∀ k, A.eps (A.base k) ≤ ε₀ → ∀ q ∈ A.dom k, 1 / 4 ≤ 1 + A.eps (A.base k) * C.velocity k q -
        A.eps (A.base k) ^ 2 * (C.root k q * C.vel (C.leftPot w) k q)) ∧
      ∃ G₁ G₂, A.Good G₁ ∧ A.Good G₂ ∧
        (∀ k, ∀ q ∈ A.dom k, A.start k + 2 ≤ q.1.1 → G₁ k q = 0) ∧
        (∀ k, ∀ q ∈ A.dom k, q.1.1 < A.start k → G₁ k q = 0 ∧ G₂ k q = 0) ∧
        ∀ k, A.eps (A.base k) ≤ ε₀ → ∀ q ∈ A.dom k, C.err w k q =
          A.eps (A.base k) * (C.root k q * G₁ k q) +
            A.eps (A.base k) ^ (n + 2) * (C.root k q * G₂ k q) := by
  classical
  obtain ⟨w, N, E, hw, hN, hE, -, hres⟩ := exists_res_eq C n
  have hH := leftPot_good (C := C) hw
  have hf := vel_good hd hH
  obtain ⟨C₀, hC₀, hbound⟩ := hf.1.exists_root_mul_le C.gap_prop
  let ε₀ := 1 / (4 * C₀ + 4)
  have hε₀ : 0 < ε₀ := by positivity
  have hdens : ∀ k, A.eps (A.base k) ≤ ε₀ → ∀ q ∈ A.dom k,
      1 / 4 ≤ 1 + A.eps (A.base k) * C.velocity k q -
        A.eps (A.base k) ^ 2 * (C.root k q * C.vel (C.leftPot w) k q) := by
    intro k hk q hq
    have he := A.eps_pos (A.base k)
    have h1 : A.eps (A.base k) ^ 2 * (C.root k q * C.vel (C.leftPot w) k q) ≤ 1 / 4 := by
      have h2 : A.eps (A.base k) ^ 2 ≤ ε₀ := by
        rw [sq]
        exact (mul_le_of_le_one_right he.le (A.eps_le_one _)).trans hk
      calc
        _ ≤ A.eps (A.base k) ^ 2 * |C.root k q * C.vel (C.leftPot w) k q| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
        _ ≤ ε₀ * C₀ := mul_le_mul h2 (hbound k q hq) (abs_nonneg _) hε₀.le
        _ ≤ 1 / 4 := by
          change 1 / (4 * C₀ + 4) * C₀ ≤ 1 / 4
          rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith only [hC₀]
    linarith only [h1, hV k q hq]
  -- The denominators, extended by one to large parameters.
  let P : K → Lift → ℝ := fun k q ↦ if A.eps (A.base k) ≤ ε₀ then
    (1 + A.eps (A.base k) * C.speed k q) * C.dens (C.vel (C.leftPot w)) k q else 1
  have hP : A.Good P := (C.speed_one_good.mul (dens_good (C := C) hf)).ite
    (SeedTaperAtlas.Good.const A 1) fun i ↦ A.eps i ≤ ε₀
  have hPlow : ∀ k, ∀ q ∈ A.dom k, 1 / 16 ≤ P k q := by
    intro k q hq
    by_cases hk : A.eps (A.base k) ≤ ε₀
    · simp only [P, ite_eq_left hk, dens]
      have h1 := hd k q hq
      have h2 := mul_le_mul (hV k q hq) (hdens k hk q hq) (by norm_num)
        ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hV k q hq))
      have h3 := mul_le_mul h1 h2 (by norm_num) ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans h1)
      norm_num at h3 ⊢
      exact h3
    · simp only [P, ite_eq_right hk]
      norm_num
  have hPinv := hP.inv (by norm_num) hPlow
  let θ : K → Lift → ℝ := fun k q ↦ layerLeftCutoff (A.start k + 1) q.1.1
  have hθ : A.Good θ := (A.leftCutoff_good fun i ↦ A.left i + 1 + 1).congr
    fun k q _ ↦ by simp only [θ, A.start_eq]
  refine ⟨w, hw, ε₀, hε₀, hdens, _, _, (hθ.mul (eps_mul_raw_good (C := C) hf hH)).mul hPinv,
    (((SeedTaperAtlas.Good.const A 1).sub hθ).mul
      (hN.add ((SeedTaperAtlas.Good.eps A).mul hE))).mul hPinv, fun k q _ hr ↦ ?_,
      fun k q hq hr ↦ ⟨?_, ?_⟩, fun k hk p hp ↦ ?_⟩
  · have h5 : θ k q = 0 := layerLeftCutoff_eq_zero (by linarith only [hr])
    rw [h5, zero_mul, zero_mul]
  · have hzero {F : K → Lift → ℝ} (h : F k =ᶠ[𝓝 q] fun _ ↦ 0) (d : Lift) :
        seedTaperDir d F k =ᶠ[𝓝 q] fun _ ↦ 0 := by
      filter_upwards [h.eventuallyEq_nhds] with p hp
      rw [seedTaperDir, hp.fderiv_eq, fderiv_fun_const]
      rfl
    have h1 : C.leftPot w k =ᶠ[𝓝 q] fun _ ↦ 0 := by
      filter_upwards [(continuous_fst.fst).continuousAt.eventually (gt_mem_nhds hr)] with p hp
      rw [leftPot, layerLeftCutoff_eq_one (le_of_lt hp), sub_self, zero_mul]
    have h2 : C.vel (C.leftPot w) k =ᶠ[𝓝 q] fun _ ↦ 0 := by
      filter_upwards [h1, hzero h1 seedTaperNull] with p h3 h4
      rw [vel, h3, h4, mul_zero, zero_add, mul_zero]
    have h3 : C.raw (C.vel (C.leftPot w)) (C.leftPot w) k q =
        C.raw (fun _ _ ↦ 0) (fun _ _ ↦ 0) k q := raw_congr h2 h1
    have h4 (d : Lift) (p : Lift) : seedTaperDir d (fun (_ : K) (_ : Lift) ↦ (0 : ℝ)) k p = 0 :=
      seedTaperDir_const (fun _ ↦ 0) d k p
    have h5 (a : Fin 3 × Fin 3) : C.twist a (fun _ _ ↦ (0 : ℝ)) = fun _ _ ↦ 0 := by
      funext k p
      have h6 : A.rot a (fun (_ : K) (_ : Lift) ↦ (0 : ℝ)) k p = 0 :=
        seedTaperDir_const (fun _ ↦ 0) _ k p
      rw [twist, h6, mul_zero, mul_zero, add_zero]
    have h6 : C.raw (fun _ _ ↦ 0) (fun _ _ ↦ 0) k q = 0 := by
      simp only [raw, h4, pair, lap, h5, mul_zero, Finset.sum_const_zero, add_zero, sub_zero]
    rw [h3, h6, mul_zero, mul_zero, zero_mul]
  · have h5 : θ k q = 1 := layerLeftCutoff_eq_one (by linarith only [hr])
    rw [h5, sub_self, zero_mul, zero_mul]
  · have hPp : P k p = (1 + A.eps (A.base k) * C.speed k p) *
        C.dens (C.vel (C.leftPot w)) k p := ite_eq_left hk
    rw [err, ← hPp, div_eq_mul_inv]
    rcases le_or_gt p.1.1 (A.start k + 1) with hr | hr
    · have h5 : θ k p = 1 := layerLeftCutoff_eq_one hr
      rw [h5]
      ring
    · rw [raw_leftPot_eq hd hw hp hr, hres k p hp]
      ring

end SeedTaperCoeff

end NLW
