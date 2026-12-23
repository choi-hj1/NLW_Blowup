module

public import NLW.Scalar.LevelGapDisplacementEstimate

import all NLW.Scalar.LevelGapDisplacementEstimate
import all NLW.Scalar.LevelGapPhysicalFactors
import all NLW.Scalar.LevelGapFreeInsertion
import all NLW.Scalar.LevelGapReverseAction
import NLW.Scalar.LevelLowerTimeJetEnvelopes
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform displacement moments for the neighboring physical kernel -/

public section

noncomputable section

open Function Filter MeasureTheory Set
open scoped ContDiff FourierTransform SchwartzMap ENNReal

namespace NLW

local notation "ST" => ℝ × Space
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Sc" => 𝓢(Space, ℂ)
local notation "Σ" => (volume + Measure.dirac (0 : Space))
local notation "κ" => (2 * Real.pi)

private theorem displacement_atom_moment_le
    (v : Sc) (c : ℂ) (m : ℕ)
    (hi : Integrable (fun z ↦ japaneseBracket z ^ m * ‖(𝓕 v : Sc) z‖) volume) :
    (∫ z, ‖if z = 0 then c else (𝓕 v : Sc) z‖ * (1 + ‖z‖) ^ m ∂Σ) ≤
      (2 : ℝ) ^ m * (∫ z, japaneseBracket z ^ m * ‖(𝓕 v : Sc) z‖) + ‖c‖ := by
  let f (z : Space) := ‖if z = 0 then c else (𝓕 v : Sc) z‖ * (1 + ‖z‖) ^ m
  let F (z : Space) := (2 : ℝ) ^ m * (japaneseBracket z ^ m * ‖(𝓕 v : Sc) z‖)
  have hfi : Integrable f Σ := integrable_displacement_coefficient_moment v c m
  have hfvol : Integrable f volume := Integrable.left_of_add_measure hfi
  have hfdir : Integrable f (Measure.dirac 0) := integrable_dirac eNorm_lt_top
  have hz : ∀ᵐ z ∂(volume : Measure Space), z ≠ 0 := by
    apply ae_iff.mpr
    have he : {z : Space | ¬ z ≠ 0} = {0} := by ext z; simp
    rw [he]
    exact measure_singleton _
  have hfB : f ≤ᵐ[volume] F := by
    filter_upwards [hz] with z hz
    have hbr : 1 + ‖z‖ ≤ 2 * japaneseBracket z := by
      linarith only [one_le_japaneseBracket z, norm_le_japaneseBracket z]
    dsimp only [f, F]
    rw [ite_eq_right hz]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbr m) (norm_nonneg _)).trans_eq
      (by rw [mul_pow]; ring)
  rw [integral_add_measure hfvol hfdir]
  have hdir : (∫ z, f z ∂Measure.dirac 0) = ‖c‖ := by
    rw [integral_dirac]
    simp only [f, ite_true, norm_zero, add_zero, one_pow, mul_one]
  rw [hdir]
  exact add_le_add ((integral_mono_ae hfvol (hi.const_mul ((2 : ℝ) ^ m)) hfB).trans_eq
    (integral_const_mul _ _)) le_rfl

private theorem displacement_moment_unscale
    {H : ℝ} (hH : H ∈ Ioc (0 : ℝ) 1) {l : ℕ} (hl : l ≤ 2) (n : ℕ)
    {f : Space → ℂ} {C : ℝ} (hC : 0 ≤ C) :
    let m := 2 * (2 * n + 25) + 5
    let d := H ^ (-(1 / 2) : ℝ)
    let v := 𝓕 (fun x ↦ ((d ^ l)⁻¹ : ℝ) • f x)
    Integrable (fun z ↦ japaneseBracket z ^ m * ‖v z‖) volume →
    (∫ z, japaneseBracket z ^ m * ‖v z‖) ≤ C * H ^ (-(((m + 2 : ℕ) : ℝ) / 2)) →
    Integrable (fun z ↦ japaneseBracket z ^ m * ‖𝓕 f z‖) volume ∧
    (∫ z, japaneseBracket z ^ m * ‖𝓕 f z‖) ≤ C * H⁻¹ ^ (2 * n + 25 + 5) := by
  intro m d v hi hb
  have hd : 0 < d := Real.rpow_pos_of_pos hH.1 _
  have hdl : 0 < d ^ l := pow_pos hd _
  have he (z : Space) : 𝓕 f z = (d ^ l : ℝ) • v z := by
    have hφ : (fun x ↦ (d ^ l : ℝ) • (((d ^ l)⁻¹ : ℝ) • f x)) = f := by
      funext x
      rw [smul_smul, mul_inv_cancel₀ hdl.ne', one_smul]
    calc
      _ = 𝓕 (fun x ↦ (((d ^ l : ℝ) : ℂ)) * ((d ^ l)⁻¹ • f x)) z := by
        apply congrArg (fun u : Space → ℂ ↦ 𝓕 u z)
        simpa only [Complex.real_smul] using hφ.symm
      _ = _ := by rw [fourier_level_gap_const_mul, Complex.real_smul]
  have hn (z : Space) : japaneseBracket z ^ m * ‖𝓕 f z‖ =
      d ^ l * (japaneseBracket z ^ m * ‖v z‖) := by
    rw [he, norm_smul, Real.norm_of_nonneg hdl.le]
    ring
  simp_rw [hn]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul]
  have hdp : 1 ≤ d := by
    rw [← Real.rpow_zero H]
    exact Real.rpow_le_rpow_of_exponent_ge hH.1 hH.2 (by norm_num)
  have hd₂ : d ^ 2 = H⁻¹ := by
    dsimp only [d]
    rw [← Real.rpow_mul_natCast hH.1.le]
    norm_num only [Nat.cast_ofNat, show (-(1 / 2) : ℝ) * 2 = -1 by norm_num, Real.rpow_neg_one]
  have hpow : d ^ l ≤ H⁻¹ := (pow_le_pow_right₀ hdp hl).trans_eq hd₂
  have hh := mul_le_mul hpow hb (integral_nonneg fun z ↦
    mul_nonneg (pow_nonneg (japaneseBracket_pos z).le _) (norm_nonneg _)) (inv_nonneg.mpr hH.1.le)
  refine hh.trans ?_
  have ha : -((m + 2 : ℕ) : ℝ) / 2 + (-1) ≥ -((2 * n + 25 + 5 : ℕ) : ℝ) := by
    dsimp only [m]
    push_cast
    linarith
  calc
    _ = C * (H ^ (-(((m + 2 : ℕ) : ℝ) / 2)) * H ^ (-1 : ℝ)) := by
      rw [Real.rpow_neg_one]
      ring
    _ ≤ _ := by
      rw [← Real.rpow_add hH.1, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hH.1.le]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hH.1 hH.2
        (by linarith only [ha])) hC

private theorem displacement_density_moment_le
    (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc)
    (g₀ : Fin 3 → Fin 3 → ℝ) (b : ℝ) (m : ℕ)
    {U₂ : Fin 3 → Fin 3 → ℝ} {U₁ : Fin 3 → ℝ} {U₀ : ℝ}
    (h₂ : ∀ i j, (∫ z, ‖if z = 0 then -(g₀ i j : ℂ) else (𝓕 (q₂ i j) : Sc) z‖ *
      (1 + ‖z‖) ^ m ∂Σ) ≤ U₂ i j)
    (h₁ : ∀ i, (∫ z, ‖if z = 0 then (0 : ℂ) else (𝓕 (q₁ i) : Sc) z‖ * (1 + ‖z‖) ^ m ∂Σ) ≤ U₁ i)
    (h₀ : (∫ z, ‖if z = 0 then ((b ^ 2 : ℝ) : ℂ) else (𝓕 q₀ : Sc) z‖ * (1 + ‖z‖) ^ m ∂Σ) ≤ U₀) :
    (∫ z, levelGapDisplacementShiftDensity q₂ q₁ q₀ g₀ b z * (1 + ‖z‖) ^ m ∂Σ) ≤
      (∑ i, ∑ j, 8 * κ ^ 2 * U₂ i j) + (∑ i, κ * U₁ i) + U₀ := by
  let f₂ (i j : Fin 3) (z : Space) := ‖if z = 0 then -(g₀ i j : ℂ) else (𝓕 (q₂ i j) : Sc) z‖ *
    (1 + ‖z‖) ^ m
  let f₁ (i : Fin 3) (z : Space) := ‖if z = 0 then (0 : ℂ) else (𝓕 (q₁ i) : Sc) z‖ * (1 + ‖z‖) ^ m
  let f₀ (z : Space) := ‖if z = 0 then ((b ^ 2 : ℝ) : ℂ) else (𝓕 q₀ : Sc) z‖ * (1 + ‖z‖) ^ m
  have hi₂ (i j : Fin 3) : Integrable (fun z ↦ 8 * κ ^ 2 * f₂ i j z) Σ :=
    (integrable_displacement_coefficient_moment (q₂ i j) _ m).const_mul _
  have hi₁ (i : Fin 3) : Integrable (fun z ↦ κ * f₁ i z) Σ :=
    (integrable_displacement_coefficient_moment (q₁ i) _ m).const_mul _
  have hi₀ : Integrable f₀ Σ := integrable_displacement_coefficient_moment q₀ _ m
  have hj₂ (i : Fin 3) : Integrable (fun z ↦ ∑ j, 8 * κ ^ 2 * f₂ i j z) Σ :=
    integrable_finsetSum _ fun j _ ↦ hi₂ i j
  have hk₂ : Integrable (fun z ↦ ∑ i, ∑ j, 8 * κ ^ 2 * f₂ i j z) Σ :=
    integrable_finsetSum _ fun i _ ↦ hj₂ i
  have hk₁ : Integrable (fun z ↦ ∑ i, κ * f₁ i z) Σ := integrable_finsetSum _ fun i _ ↦ hi₁ i
  have he : (fun z ↦ levelGapDisplacementShiftDensity q₂ q₁ q₀ g₀ b z * (1 + ‖z‖) ^ m) =
      (fun z ↦ ∑ i, ∑ j, 8 * κ ^ 2 * f₂ i j z) + (fun z ↦ ∑ i, κ * f₁ i z) + f₀ := by
    funext z
    simp only [levelGapDisplacementShiftDensity, f₂, f₁, f₀, add_mul, Finset.sum_mul, mul_assoc, Pi.add_apply]
  rw [he, integral_add' (hk₂.add hk₁) hi₀, integral_add' hk₂ hk₁, integral_finsetSum _ (fun i _ ↦ hj₂ i),
    integral_finsetSum _ (fun i _ ↦ hi₁ i)]
  refine add_le_add (add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) (Finset.sum_le_sum fun i _ ↦ ?_)) h₀
  · rw [integral_finsetSum _ (fun j _ ↦ hi₂ i j)]
    exact Finset.sum_le_sum fun j _ ↦ (integral_const_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left (h₂ i j) (by positivity))
  · exact (integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left (h₁ i) (by positivity))

/-- The low and active-count moments of the actual quadratic Fourier
density follow from the graph jets of the physical coefficients. The
linear and zeroth coefficients lose at most one inverse power when
their rescaled moments are put back into the physical kernel. -/
theorem exists_realized_gap_uniform_displacement_moment_budget
    {s₀ b : ℝ} {H : ℝ → ℝ} {S : Set Space}
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {W : ST → ℝ}
    (hS : IsCompact S) (g₀ : Fin 3 → Fin 3 → ℝ)
    (hBo : ∀ a x, x ∉ S → ∀ i, B i (a, x) = 0)
    (hgo : ∀ a x, x ∉ S → ∀ i j, g i j (a, x) = g₀ i j)
    (hWo : ∀ a x, x ∉ S → W (a, x) = 0)
    (hH : ∀ a > s₀, H a ∈ Ioc (0 : ℝ) 1)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hB₀ : ∀ i, GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 9 (B i))
    (hBt₀ : ∀ i, GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 9 (graphAdjointTimeJet 1 (B i)))
    (hg₀ : ∀ i j, GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 9 (g i j))
    (hW₀ : GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 7 W)
    (hBj : ∀ i, GraphAdjointGlobalJets s₀ (fun a ↦ H a ^ (-(1 / 2) : ℝ)) ⊤ (B i))
    (hBt : ∀ i, GraphAdjointGlobalJets s₀ (fun a ↦ H a ^ (-(1 / 2) : ℝ)) ⊤
      (graphAdjointTimeJet 1 (B i)))
    (hgj : ∀ i j, GraphAdjointGlobalJets s₀ (fun a ↦ H a ^ (-(1 / 2) : ℝ)) ⊤ (g i j))
    (hW : GraphAdjointGlobalJets s₀ (fun a ↦ H a ^ (-(1 / 2) : ℝ)) ⊤ W) :
    ∃ L ≥ (0 : ℝ), ∃ D : ℕ → ℝ, (∀ n, 0 ≤ D n) ∧
      ∀ a > s₀, ∀ (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc),
        (∀ i j x, q₂ i j x - (g₀ i j : ℂ) =
          ((B i (a, x) * B j (a, x) - g i j (a, x) : ℝ) : ℂ)) →
        (∀ i x, q₁ i x = (levelDisplacementLinear B g b i (a, x) : ℂ)) →
        (∀ x, q₀ x = (levelDisplacementPotentialRemainder B W b (a, x) : ℂ)) →
        let A := levelGapDisplacementShiftDensity q₂ q₁ q₀ g₀ b
        (∫ z, A z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ L ∧
        ∀ n : ℕ, (∫ z, A z * (1 + ‖z‖) ^ (2 * (2 * n + 25) + 5) ∂Σ) ≤
          D n * (H a)⁻¹ ^ (2 * n + 25 + 5) := by
  let f₂ (i j : Fin 3) (z : ST) := B i z * B j z - g i j z
  have hExt₂ (i j : Fin 3) (a : ℝ) (x : Space) (hx : x ∉ S) : f₂ i j (a, x) = -g₀ i j := by
    simp only [f₂, hBo a x hx, hgo a x hx, zero_mul, zero_sub]
  have h₂ (i j : Fin 3) := GraphAdjointGlobalJets.exists_level_shift_moments_sub_const hS (hExt₂ i j)
    (level_global_jets_sub (level_global_jets_mul (hB₀ i) (hB₀ j)) (hg₀ i j))
    (level_global_jets_sub (level_global_jets_mul (hBj i) (hBj j)) (hgj i j)) hH
  choose L₂ U₂ hL₂ hU₂ hlo₂ hhi₂ htail₂ using h₂
  have hlow (j : Fin 3 ⊕ Unit) :=
    exists_level_displacement_lower_shift_moments (b := b) (N := 7) hS g₀ hBo hgo hWo hH hB hg
      hB₀ hBt₀ hg₀ hW₀ hBj hBt hgj hW j
  choose Lr hLr hlor using fun j ↦ (hlow j).2.1
  choose Ur hUr hhir htailr using fun j ↦ (hlow j).2.2
  let W₂ (i j : Fin 3) (m : ℕ) (x : ℝ) := (2 : ℝ) ^ m * x + ‖-(g₀ i j : ℂ)‖
  let W₁ (m : ℕ) (x : ℝ) := (2 : ℝ) ^ m * x
  let W₀ (m : ℕ) (x : ℝ) := (2 : ℝ) ^ m * x + ‖((b ^ 2 : ℝ) : ℂ)‖
  let L := (∑ i, ∑ j, 8 * κ ^ 2 * W₂ i j 5 (L₂ i j 5)) +
    (∑ i, κ * W₁ 5 (Lr (Sum.inl i) 5)) + W₀ 5 (Lr (Sum.inr ()) 5)
  let D (n : ℕ) :=
    let m := 2 * (2 * n + 25) + 5
    (∑ i, ∑ j, 8 * κ ^ 2 * W₂ i j m (U₂ i j m)) +
      (∑ i, κ * W₁ m (Ur (Sum.inl i) m)) + W₀ m (Ur (Sum.inr ()) m)
  have hMul (C N u v : ℝ) (hN : 1 ≤ N) (hv : 0 ≤ v)
      (hh : C ≤ u * N) : C + v ≤ (u + v) * N := by
    exact (add_le_add hh (le_mul_of_one_le_right hv hN)).trans_eq (add_mul _ _ _).symm
  have hκ : 0 ≤ κ := by positivity
  have hLtotal (m : ℕ) (Q : Fin 3 → Fin 3 → ℝ) (R : Fin 3 ⊕ Unit → ℝ)
      (hQ : ∀ i j, 0 ≤ Q i j) (hR : ∀ j, 0 ≤ R j) :
      0 ≤ (∑ i, ∑ j, 8 * κ ^ 2 * W₂ i j m (Q i j)) +
        (∑ i, κ * W₁ m (R (Sum.inl i))) + W₀ m (R (Sum.inr ())) := by
    have h₂ (i j : Fin 3) : 0 ≤ W₂ i j m (Q i j) := by
      dsimp only [W₂]
      exact add_nonneg (mul_nonneg (by positivity) (hQ i j)) (norm_nonneg _)
    have h₁ (i : Fin 3) : 0 ≤ W₁ m (R (Sum.inl i)) := by
      dsimp only [W₁]
      exact mul_nonneg (by positivity) (hR _)
    have h₀ : 0 ≤ W₀ m (R (Sum.inr ())) := by
      dsimp only [W₀]
      exact add_nonneg (mul_nonneg (by positivity) (hR _)) (norm_nonneg _)
    exact add_nonneg (add_nonneg
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (h₂ i j))
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg hκ (h₁ i))) h₀
  refine ⟨L, hLtotal 5 (fun i j ↦ L₂ i j 5) (fun j ↦ Lr j 5)
    (fun i j ↦ hL₂ i j 5) (fun j ↦ hLr j 5), D, ?_, ?_⟩
  · intro n
    let m := 2 * (2 * n + 25) + 5
    exact hLtotal m (fun i j ↦ U₂ i j m) (fun j ↦ Ur j m)
      (fun i j ↦ hU₂ i j m) (fun j ↦ hUr j m)
  intro a ha q₂ q₁ q₀ hq₂ hq₁ hq₀ A
  have hF₂ (i j : Fin 3) : (q₂ i j : Space → ℂ) =
      fun x ↦ ((f₂ i j (a, x) - (-g₀ i j) : ℝ) : ℂ) := by
    funext x
    have h := hq₂ i j x
    change q₂ i j x - (g₀ i j : ℂ) = (f₂ i j (a, x) : ℂ) at h
    rw [Complex.ofReal_sub, Complex.ofReal_neg, sub_neg_eq_add, ← h]
    exact (sub_add_cancel (q₂ i j x) (g₀ i j : ℂ)).symm
  have hF₁ (i : Fin 3) : (q₁ i : Space → ℂ) =
      fun x ↦ (levelDisplacementLinear B g b i (a, x) : ℂ) := funext (hq₁ i)
  have hF₀ : (q₀ : Space → ℂ) =
      fun x ↦ (levelDisplacementPotentialRemainder B W b (a, x) : ℂ) := funext hq₀
  have hlow₂ (i j : Fin 3) : (∫ z, japaneseBracket z ^ 5 * ‖(𝓕 (q₂ i j) : Sc) z‖) ≤ L₂ i j 5 := by
    simp only [SchwartzMap.fourier_coe, hF₂]
    exact hlo₂ i j 5 (by decide) a ha
  have hlow₁ (i : Fin 3) : (∫ z, japaneseBracket z ^ 5 * ‖(𝓕 (q₁ i) : Sc) z‖) ≤ Lr (Sum.inl i) 5 := by
    simp only [SchwartzMap.fourier_coe, hF₁]
    exact (hlor (Sum.inl i) 5 (by decide) a ha).2
  have hlow₀ : (∫ z, japaneseBracket z ^ 5 * ‖(𝓕 q₀ : Sc) z‖) ≤ Lr (Sum.inr ()) 5 := by
    simp only [SchwartzMap.fourier_coe, hF₀]
    exact (hlor (Sum.inr ()) 5 (by decide) a ha).2
  have hi (v : Sc) (m : ℕ) : Integrable (fun z ↦ japaneseBracket z ^ m * ‖(𝓕 v : Sc) z‖) volume := by
    rw [show (fun z ↦ japaneseBracket z ^ m * ‖(𝓕 v : Sc) z‖) =
        (fun z ↦ ‖(𝓕 v : Sc) z‖ * japaneseBracket z ^ m) from funext fun x ↦ mul_comm _ _]
    apply integrable_norm_mul_japaneseBracket_pow (𝓕 v : Sc).integrable
    simpa only [mul_comm] using SchwartzMap.integrable_pow_mul volume (𝓕 v : Sc) m
  constructor
  · exact displacement_density_moment_le q₂ q₁ q₀ g₀ b 5
      (fun i j ↦ (displacement_atom_moment_le (q₂ i j) _ 5 (hi _ _)).trans
        (add_le_add (mul_le_mul_of_nonneg_left (hlow₂ i j) (by positivity)) le_rfl))
      (fun i ↦ (displacement_atom_moment_le (q₁ i) 0 5 (hi _ _)).trans
        (by simpa only [norm_zero, add_zero] using (mul_le_mul_of_nonneg_left (hlow₁ i)
          (by positivity : 0 ≤ (2 : ℝ) ^ 5))))
      ((displacement_atom_moment_le q₀ _ 5 (hi _ _)).trans
        (add_le_add (mul_le_mul_of_nonneg_left hlow₀ (by positivity)) le_rfl))
  intro n
  let m := 2 * (2 * n + 25) + 5
  let N := (H a)⁻¹ ^ (2 * n + 25 + 5)
  have hN : 1 ≤ N := one_le_pow₀ ((one_le_inv₀ (hH a ha).1).2 (hH a ha).2)
  have hN' : 0 ≤ N := zero_le_one.trans hN
  have hscale (i j : Fin 3) : (∫ z, japaneseBracket z ^ m * ‖(𝓕 (q₂ i j) : Sc) z‖) ≤ U₂ i j m * N := by
    obtain ⟨hI, hU⟩ := hhi₂ i j a ha m
    have hh := (displacement_moment_unscale (hH a ha) (l := 0) (by decide) n
      (f := fun x ↦ ((f₂ i j (a, x) - (-g₀ i j) : ℝ) : ℂ)) (hU₂ i j m)
      (by simpa only [pow_zero, inv_one, one_smul] using hI)
      (by simpa only [pow_zero, inv_one, one_smul] using hU)).2
    simpa only [SchwartzMap.fourier_coe, hF₂, m, N] using hh
  have hscale₁ (i : Fin 3) : (∫ z, japaneseBracket z ^ m * ‖(𝓕 (q₁ i) : Sc) z‖) ≤ Ur (Sum.inl i) m * N := by
    obtain ⟨hI, hU⟩ := hhir (Sum.inl i) a ha m
    have hh := (displacement_moment_unscale (hH a ha) (l := 1) (by decide) n
      (f := fun x ↦ (levelDisplacementLinear B g b i (a, x) : ℂ)) (hUr (Sum.inl i) m)
      (by simpa only [Sum.elim_inl, Complex.ofReal_mul, Complex.real_smul] using hI)
      (by simpa only [Sum.elim_inl, Complex.ofReal_mul, Complex.real_smul] using hU)).2
    simpa only [SchwartzMap.fourier_coe, hF₁, m, N] using hh
  have hscale₀ : (∫ z, japaneseBracket z ^ m * ‖(𝓕 q₀ : Sc) z‖) ≤ Ur (Sum.inr ()) m * N := by
    obtain ⟨hI, hU⟩ := hhir (Sum.inr ()) a ha m
    have hh := (displacement_moment_unscale (hH a ha) (l := 2) (by decide) n
      (f := fun x ↦ (levelDisplacementPotentialRemainder B W b (a, x) : ℂ)) (hUr (Sum.inr ()) m)
      (by simpa only [Sum.elim_inr, Complex.ofReal_mul, Complex.real_smul] using hI)
      (by simpa only [Sum.elim_inr, Complex.ofReal_mul, Complex.real_smul] using hU)).2
    simpa only [SchwartzMap.fourier_coe, hF₀, m, N] using hh
  have h₂' (i j : Fin 3) : (∫ z, ‖if z = 0 then -(g₀ i j : ℂ) else (𝓕 (q₂ i j) : Sc) z‖ *
      (1 + ‖z‖) ^ m ∂Σ) ≤ W₂ i j m (U₂ i j m) * N :=
    (displacement_atom_moment_le (q₂ i j) _ m (hi _ _)).trans
      (hMul _ N _ _ hN (norm_nonneg _)
        ((mul_le_mul_of_nonneg_left (hscale i j) (by positivity)).trans_eq (by ring)))
  have h₁' (i : Fin 3) : (∫ z, ‖if z = 0 then (0 : ℂ) else (𝓕 (q₁ i) : Sc) z‖ *
      (1 + ‖z‖) ^ m ∂Σ) ≤ W₁ m (Ur (Sum.inl i) m) * N :=
    (displacement_atom_moment_le (q₁ i) 0 m (hi _ _)).trans (by
      rw [norm_zero, add_zero]
      exact (mul_le_mul_of_nonneg_left (hscale₁ i) (by positivity)).trans_eq
        (by dsimp only [W₁]; ring))
  have h₀' : (∫ z, ‖if z = 0 then ((b ^ 2 : ℝ) : ℂ) else (𝓕 q₀ : Sc) z‖ *
      (1 + ‖z‖) ^ m ∂Σ) ≤ W₀ m (Ur (Sum.inr ()) m) * N :=
    (displacement_atom_moment_le q₀ _ m (hi _ _)).trans
      (hMul _ N _ _ hN (norm_nonneg _)
        ((mul_le_mul_of_nonneg_left hscale₀ (by positivity)).trans_eq (by ring)))
  exact (displacement_density_moment_le q₂ q₁ q₀ g₀ b m h₂' h₁' h₀').trans_eq
    (by dsimp only [D, m, N]; simp only [add_mul, Finset.sum_mul, mul_assoc])

/-- The actual free physical commutator has the ordered Fourier row of
the lower budget, with the same synthesized quadratic symbol in both
displacement orderings. -/
theorem fourier_realized_gap_free_ordered_commutator
    {S : Set Space} (hS : IsCompact S) {y₀ : Space} (hy₀ : y₀ ∉ S)
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {W w : ST → ℝ}
    {g₀ : Fin 3 → Fin 3 → ℝ} {lo hi a c b h δ : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hlo : 0 ≤ lo) (hhi : lo < hi)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hW : ContDiff ℝ ∞ W) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hBout : ∀ t x, x ∉ S → ∀ i, B i (t, x) = 0)
    (hgout : ∀ t x, x ∉ S → ∀ i j, g i j (t, x) = g₀ i j)
    (hWout : ∀ t x, x ∉ S → W (t, x) = 0)
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j)
    (bs : Fin 3 → Sc) (hb : ∀ i y, bs i y = (B i (a, y) : ℂ))
    {A : Space → ℝ} (hAi : Integrable A Σ) :
    let H := sourceScheduleScale h δ
    let p := physicalLevelMetricComplement H g lo hi
    let k := physicalLevelWeylKernel (fun _ ↦ 1) p
    let R := fun f ↦ f - physicalLevelKernelTest k f
    let P := physicalLevelOperator B g W b
    let f := fun x ↦ ((P (R w) (a, x) - R (P w) (a, x) : ℝ) : ℂ)
    let U₁ := fun ξ ↦ weightedLevelTestFourier (fun z ↦ (H a)⁻¹ * w z) (a, ξ)
    let U₂ := fun ξ ↦ weightedLevelTestFourier
      (physicalLevelTimeDerivative w + physicalLevelSpatialTransport B w) (a, ξ)
    let Q := fun j : Fin 3 ↦ weylFourierOp Σ (levelMetricComplementTimeJetAmplitude H g lo hi a y₀ j)
    let D := weylFourierOp volume (levelScaledGraphDriftAmplitude B a (H a))
    let Vrow := fun u ξ ↦ 2 * (Q 1 u ξ -
      (H a : ℂ)⁻¹ * (Q 0 (D u) ξ - D (Q 0 u) ξ))
    (∀ z ξ, ‖levelMetricComplementWeylAmplitude H g lo hi a y₀ z ξ‖ ≤ A z) →
    ∃ (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc),
      let G := weylFourierOp Σ (levelGapDisplacementSynthesisAmplitude q₂ q₁ q₀ g₀ b (H a))
      (∀ i j x, q₂ i j x - (g₀ i j : ℂ) =
        ((B i (a, x) * B j (a, x) - g i j (a, x) : ℝ) : ℂ)) ∧
      (∀ i x, q₁ i x = (levelDisplacementLinear B g b i (a, x) : ℂ)) ∧
      (∀ x, q₀ x = (levelDisplacementPotentialRemainder B W b (a, x) : ℂ)) ∧
      Integrable f ∧ MemLp (𝓕 f) 2 volume ∧
      ∀ ξ, 𝓕 f ξ = Vrow (D U₁) ξ - (H a : ℂ) * Q 2 U₁ ξ -
        2 * D (Q 1 U₁) ξ - ((H a : ℂ) * (2 * (b : ℂ))) * Q 1 U₁ ξ +
        (H a : ℂ)⁻¹ * (Q 0 (G U₁) ξ - G (Q 0 U₁) ξ) - Vrow U₂ ξ := by
  intro H p k R P f U₁ U₂ Q D Vrow hqB
  let z₁ := fun z : ST ↦ (H a)⁻¹ * w z
  let z₂ := physicalLevelTimeDerivative w + physicalLevelSpatialTransport B w
  let d₁ := fun z : ST ↦ H a * physicalLevelSpatialTransport B z₁ z
  have h₁ : ContDiff ℝ ∞ z₁ := contDiff_const.mul hw
  have h₁c : HasCompactSupport z₁ := hwc.mul_left (f := fun _ ↦ (H a)⁻¹)
  obtain ⟨hsp₁, hsp₁c⟩ := physical_level_transport_test hB h₁ h₁c
  have hd₁ : ContDiff ℝ ∞ d₁ := contDiff_const.mul hsp₁
  have hd₁c : HasCompactSupport d₁ := hsp₁c.mul_left (f := fun _ ↦ H a)
  obtain ⟨hsp, hspc⟩ := physical_level_transport_test hB hw hwc
  obtain ⟨hdt, hdts⟩ := physicalLevelTimeDerivative_test hw
  have h₂ : ContDiff ℝ ∞ z₂ := hdt.add hsp
  have hdtc : HasCompactSupport (physicalLevelTimeDerivative w) :=
    hwc.of_isClosed_subset (isClosed_tsupport _) hdts
  have h₂c : HasCompactSupport z₂ := hdtc.add hspc
  let u₁ := weightedPhysicalTestSlice (fun z : ST ↦ (z₁ z : ℂ))
    (Complex.ofRealCLM.contDiff.comp h₁) (h₁c.comp_left Complex.ofReal_zero) a
  have hu₁ (x : Space) : u₁ x = (z₁ (a, x) : ℂ) := weightedPhysicalTestSlice_apply _ _ a x
  have hU₁ : ⇑(𝓕 u₁ : Sc) = U₁ := by
    rw [SchwartzMap.fourier_coe, funext hu₁]
    rfl
  have hdFourier : (fun ξ ↦ weightedLevelTestFourier d₁ (a, ξ)) = D U₁ := by
    funext ξ
    have ht (x : Space) :
        adjointSpatialDriftSlice bs u₁ x = (physicalLevelSpatialTransport B z₁ (a, x) : ℂ) :=
      adjointSpatialDriftSlice_eq_scheduled_spatialTransport a hB h₁ bs u₁ hb hu₁ x
    have hDF := fourier_levelScaledGraphDriftAmplitude B a (H a) bs hb u₁ ξ
    rw [hU₁] at hDF
    change 𝓕 (fun x ↦ (d₁ (a, x) : ℂ)) ξ = _
    simp only [d₁, Complex.ofReal_mul, fourier_level_gap_const_mul, ← funext ht,
      ← SchwartzMap.fourier_coe, hDF]
    rfl
  have hHs : ContDiff ℝ ∞ H :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hHp (t : ℝ) : 0 < H t := mul_pos hh (Real.exp_pos _)
  have hk : ContDiff ℝ ∞ k := contDiff_physicalLevelMetricWeylKernel
    contDiff_const hHs hHp hg hc hell hlo hhi
  let F := physicalLevelVelocityCoefficient B b
  let G₀ := physicalLevelDisplacementCoefficient B g W b
  let K₁ := physicalLevelKernelTest (levelMidpointTimeDerivative k)
  let K₂ := physicalLevelKernelTest (levelMidpointTimeDerivative (levelMidpointTimeDerivative k))
  let K₀ := physicalLevelKernelTest k
  let vel (z : ST → ℝ) (x : Space) : ℂ :=
    ((2 * K₁ z (a, x) + (F (K₀ z) (a, x) - K₀ (F z) (a, x)) : ℝ) : ℂ)
  let j₂ (x : Space) : ℂ := (K₂ z₁ (a, x) : ℂ)
  let j₁ (x : Space) : ℂ := (F (K₁ z₁) (a, x) : ℂ)
  let dc (x : Space) : ℂ := ((G₀ (K₀ z₁) (a, x) - K₀ (G₀ z₁) (a, x) : ℝ) : ℂ)
  have hqm : Measurable (Function.uncurry (levelMetricComplementTimeJetAmplitude H g lo hi a y₀ 0)) := by
    convert measurable_scheduled_metric_amplitude hHs hg lo hi a y₀ using 1
    funext p
    exact levelMetricComplementTimeJetAmplitude_zero H g lo hi a y₀ p.1 p.2
  have hqB' (z ξ : Space) : ‖levelMetricComplementTimeJetAmplitude H g lo hi a y₀ 0 z ξ‖ ≤ A z :=
    hqB z ξ
  obtain ⟨hvdI, hvdL, hvd⟩ := fourier_scheduled_free_velocity_divided_commutator
    hS hy₀ hgout (a := a) (δ := δ) (b := b) hh hg hc hell hlo hhi hd₁ hd₁c hB bs hb hAi hqm hqB'
  obtain ⟨hv₂I, hv₂L, hv₂⟩ := fourier_scheduled_free_velocity_divided_commutator
    hS hy₀ hgout (a := a) (δ := δ) (b := b) hh hg hc hell hlo hhi h₂ h₂c hB bs hb hAi hqm hqB'
  obtain ⟨⟨s₂, hs₂, hFs₂⟩, _⟩ := exists_schwartz_scheduled_free_kernel hS hy₀ hgout
    (a := a) (δ := δ) hh hg hc hell hlo hhi h₁ h₁c 2
  obtain ⟨hj₁I, hj₁L, hj₁⟩ := fourier_level_gap_velocity_comp_scheduled_time_jet
    hS hy₀ hgout (a := a) (δ := δ) (b := b) hh hg hc hell hlo hhi h₁ h₁c hB bs hb 1
  obtain ⟨q₂, q₁, q₀, hq₂, hq₁, hq₀, hdcI, hdcL, hdc⟩ :=
    fourier_realized_gap_scaled_displacement_commutator hS hy₀ (a := a) (b := b) (δ := δ)
      hh hc hlo hhi hB hg hW h₁ h₁c hBout hgout hWout hell hAi hqB
  refine ⟨q₂, q₁, q₀, hq₂, hq₁, hq₀, ?_⟩
  let G := weylFourierOp Σ (levelGapDisplacementSynthesisAmplitude q₂ q₁ q₀ g₀ b (H a))
  have he : f = vel d₁ - (fun x ↦ (H a : ℂ) * ((j₂ + j₁) + dc) x) - vel z₂ := by
    funext x
    have hx := physical_level_high_kernel_commutator_rows hB hg hW hw hwc hk (hHp a).ne' b a x
    have heq := congrArg Complex.ofReal hx
    dsimp only at heq
    simpa only [f, P, R, vel, K₀, K₁, K₂, F, G₀, z₁, z₂, d₁,
      j₂, j₁, dc, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Pi.sub_apply, Pi.add_apply] using heq
  have h₂s : (s₂ : Space → ℂ) = j₂ := funext hs₂
  have hj₂I : Integrable j₂ := h₂s ▸ s₂.integrable
  have hj₂L : MemLp (𝓕 j₂) 2 volume := by
    rw [← h₂s, ← SchwartzMap.fourier_coe]
    exact (𝓕 s₂ : Sc).memLp 2 (by norm_num) volume
  have hj₂ : 𝓕 j₂ = Q 2 U₁ := by
    rw [← h₂s, ← SchwartzMap.fourier_coe]
    exact hFs₂
  change Integrable j₁ at hj₁I
  change MemLp (𝓕 j₁) 2 volume at hj₁L
  let d := weylFourierOp volume (levelScaledGraphDriftAmplitude B a 1)
  change ∀ ξ, 𝓕 j₁ ξ = 2 * d (Q 1 U₁) ξ + (2 * (b : ℂ)) * Q 1 U₁ ξ at hj₁
  have hD (u : Space → ℂ) (ξ : Space) : D u ξ = (H a : ℂ) * d u ξ := by
    simp only [D, d, weylFourierOp, levelScaledGraphDriftAmplitude, Complex.ofReal_one, one_mul,
      mul_assoc, integral_const_mul]
  change Integrable dc at hdcI
  change MemLp (𝓕 dc) 2 volume at hdcL
  change Integrable (vel d₁) at hvdI
  change MemLp (𝓕 (vel d₁)) 2 volume at hvdL
  change Integrable (vel z₂) at hv₂I
  change MemLp (𝓕 (vel z₂)) 2 volume at hv₂L
  let η := (j₂ + j₁) + dc
  have hηI : Integrable η := (hj₂I.add hj₁I).add hdcI
  have hη : 𝓕 η = ((𝓕 j₂ + 𝓕 j₁) + 𝓕 dc) := by
    funext x
    dsimp only [η]
    rw [fourier_level_gap_add (hj₂I.add hj₁I) hdcI, fourier_level_gap_add hj₂I hj₁I]
    rfl
  have hFourier : 𝓕 f = (𝓕 (vel d₁) - ((H a : ℂ) • 𝓕 η)) - 𝓕 (vel z₂) := by
    funext ξ
    rw [he, fourier_level_gap_sub (hvdI.sub (hηI.const_mul _)) hv₂I,
      fourier_level_gap_sub hvdI (hηI.const_mul _), fourier_level_gap_const_mul]
    rfl
  have hηL : MemLp (𝓕 η) 2 volume := hη ▸ (hj₂L.add hj₁L).add hdcL
  refine ⟨he ▸ (hvdI.sub (hηI.const_mul _)).sub hv₂I,
    hFourier ▸ (hvdL.sub (hηL.const_smul _)).sub hv₂L, ?_⟩
  intro ξ
  rw [hFourier, hη, hj₂]
  change 𝓕 (vel d₁) ξ - (H a : ℂ) * (Q 2 U₁ ξ + 𝓕 j₁ ξ + 𝓕 dc ξ) - 𝓕 (vel z₂) ξ = _
  change ∀ ξ, 𝓕 (vel d₁) ξ = Vrow (fun ξ ↦ weightedLevelTestFourier d₁ (a, ξ)) ξ at hvd
  change ∀ ξ, 𝓕 (vel z₂) ξ = Vrow U₂ ξ at hv₂
  change ∀ ξ, (H a : ℂ) ^ 2 * 𝓕 dc ξ = G (Q 0 U₁) ξ - Q 0 (G U₁) ξ at hdc
  have hHc : (H a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hHp a).ne'
  have hdc' : (H a : ℂ)⁻¹ * (Q 0 (G U₁) ξ - G (Q 0 U₁) ξ) = -(H a : ℂ) * 𝓕 dc ξ := by
    rw [show Q 0 (G U₁) ξ - G (Q 0 U₁) ξ = -((H a : ℂ) ^ 2 * 𝓕 dc ξ) by rw [hdc ξ]; ring]
    field_simp
  rw [hvd ξ, hdFourier, hv₂ ξ, hj₁ ξ, hdc', hD]
  ring

/-- The actual free cutoff has its two synthesized midpoint terms and
all five signed, ordered lower terms on the physical displacement and
covariant velocity. -/
theorem fourier_realized_gap_free_principal_and_lower
    {S : Set Space} (hS : IsCompact S) {y₀ : Space} (hy₀ : y₀ ∉ S)
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {W w : ST → ℝ}
    {g₀ : Fin 3 → Fin 3 → ℝ} {lo hi a c b h δ : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hlo : 0 ≤ lo) (hhi : lo < hi)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hW : ContDiff ℝ ∞ W) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hBout : ∀ t x, x ∉ S → ∀ i, B i (t, x) = 0)
    (hgout : ∀ t x, x ∉ S → ∀ i j, g i j (t, x) = g₀ i j)
    (hWout : ∀ t x, x ∉ S → W (t, x) = 0)
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j)
    (bs : Fin 3 → Sc) (hb : ∀ i y, bs i y = (B i (a, y) : ℂ))
    {A : Space → ℝ} (hAi : Integrable A Σ) :
    let H := sourceScheduleScale h δ
    let p := physicalLevelMetricComplement H g lo hi
    let k := physicalLevelWeylKernel (fun _ ↦ 1) p
    let R := fun f ↦ f - physicalLevelKernelTest k f
    let P := physicalLevelOperator B g W b
    let f := fun x ↦ ((P (R w) (a, x) - R (P w) (a, x) : ℝ) : ℂ)
    let U₁ := fun ξ ↦ weightedLevelTestFourier (fun z ↦ (H a)⁻¹ * w z) (a, ξ)
    let U₂ := fun ξ ↦ weightedLevelTestFourier
      (physicalLevelTimeDerivative w + physicalLevelSpatialTransport B w) (a, ξ)
    (∀ z ξ, ‖levelMetricComplementWeylAmplitude H g lo hi a y₀ z ξ‖ ≤ A z) →
    ∃ (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc),
      let amp := levelGapDisplacementSynthesisAmplitude q₂ q₁ q₀ g₀ b (H a)
      let d := levelScaledGraphDriftAmplitude B a (H a)
      let q (j : ℕ) := levelMetricComplementTimeJetAmplitude H g lo hi a y₀ j
      let Q (j : ℕ) := weylFourierOp Σ (q j)
      let D := weylFourierOp volume d
      let F := weylFourierOp Σ amp
      let pD := levelScaledWeylPoissonAmplitude (H a) (q 0) d
      let pF := levelScaledWeylPoissonAmplitude (H a) (q 0) amp
      let cD (v : Space → ℂ) := fun ξ ↦ (H a : ℂ)⁻¹ *
        (Q 0 (D v) ξ - D (Q 0 v) ξ)
      let cF (v : Space → ℂ) := fun ξ ↦ (H a : ℂ)⁻¹ *
        (Q 0 (F v) ξ - F (Q 0 v) ξ)
      let W₀ (v : Space → ℂ) := fun ξ ↦ 2 * (Q 1 v ξ - weylPairIntegral Σ volume pD v ξ)
      let jetDrift := weylPairIntegral Σ volume (fun p ξ ↦ q 1 p.1 ξ * d p.2 ξ) U₁
      let driftJet := weylPairIntegral volume Σ (fun p ξ ↦ d p.1 ξ * q 1 p.2 ξ) U₁
      let poissonDrift := levelMidpointShiftIntegral ((Σ.prod volume).prod volume)
        (fun p : (Space × Space) × Space ↦ p.1.1 + p.1.2 + p.2)
        (fun p ξ ↦ pD p.1 ξ * d p.2 ξ) U₁
      let P₁ := fun ξ ↦ 2 * (jetDrift ξ - poissonDrift ξ) -
        (H a : ℂ) * Q 2 U₁ ξ - 2 * driftJet ξ -
        ((H a : ℂ) * (2 * (b : ℂ))) * Q 1 U₁ ξ + weylPairIntegral Σ Σ pF U₁ ξ
      let P₂ := W₀ U₂
      let e₀ := fun ξ ↦ W₀ (D U₁) ξ - 2 * (jetDrift ξ - poissonDrift ξ)
      let e₁ := fun ξ ↦ cD (D U₁) ξ - weylPairIntegral Σ volume pD (D U₁) ξ
      let e₂ := fun ξ ↦ D (Q 1 U₁) ξ - driftJet ξ
      let e₃ := fun ξ ↦ cF U₁ ξ - weylPairIntegral Σ Σ pF U₁ ξ
      let e₄ := fun ξ ↦ cD U₂ ξ - weylPairIntegral Σ volume pD U₂ ξ
      (∀ i j x, q₂ i j x - (g₀ i j : ℂ) =
        ((B i (a, x) * B j (a, x) - g i j (a, x) : ℝ) : ℂ)) ∧
      (∀ i x, q₁ i x = (levelDisplacementLinear B g b i (a, x) : ℂ)) ∧
      (∀ x, q₀ x = (levelDisplacementPotentialRemainder B W b (a, x) : ℂ)) ∧
      Integrable f ∧ MemLp (𝓕 f) 2 volume ∧
      ∀ ξ, 𝓕 f ξ = P₁ ξ - P₂ ξ + (e₀ ξ - 2 * e₁ ξ - 2 * e₂ ξ + e₃ ξ + 2 * e₄ ξ) := by
  intro H p k R P f U₁ U₂ hq
  obtain ⟨q₂, q₁, q₀, hq₂, hq₁, hq₀, hfi, hm, he⟩ :=
    fourier_realized_gap_free_ordered_commutator hS hy₀ (a := a) (b := b) (δ := δ)
      hh hc hlo hhi hB hg hW hw hwc hBout hgout hWout hell bs hb hAi hq
  refine ⟨q₂, q₁, q₀, hq₂, hq₁, hq₀, hfi, hm, ?_⟩
  intro ξ
  exact (he ξ).trans (physical_free_gap_eq_principal_and_ordered_remainders (H := H) (g := g)
    lo hi a y₀ b (ν := Σ) (levelGapDisplacementSynthesisAmplitude q₂ q₁ q₀ g₀ b (H a))
    (levelScaledGraphDriftAmplitude B a (H a)) U₁ U₂ ξ)

/-- The ramped proper physical gap has the exact free principal and
lower rows plus its proper truncation term. The fast time-only
potential is retained in the physical operator and cancels in the
free kernel commutator. -/
theorem fourier_realized_proper_gap_principal_lower_truncation
    {S : Set Space} (hS : IsCompact S) {y₀ : Space} (hy₀ : y₀ ∉ S)
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {W w : ST → ℝ}
    {g₀ : Fin 3 → Fin 3 → ℝ} {lo hi a c b h δ : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hlo : 0 ≤ lo) (hhi : lo < hi)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hW : ContDiff ℝ ∞ W) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hBout : ∀ t x, x ∉ S → ∀ i, B i (t, x) = 0)
    (hgout : ∀ t x, x ∉ S → ∀ i j, g i j (t, x) = g₀ i j)
    (hWout : ∀ t x, x ∉ S → W (t, x) = 0)
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j)
    (bs : Fin 3 → Sc) (hb : ∀ i y, bs i y = (B i (a, y) : ℂ))
    {A : Space → ℝ} (hAi : Integrable A Σ)
    {r R₀ : ℝ} {x₀ : Space} {I : Set ℝ} (hr : 0 < r) (hI : IsCompact I)
    (hws : tsupport w ⊆ I ×ˢ Metric.closedBall x₀ R₀)
    {V₀ : ℝ → ℝ} (hV₀ : ContDiff ℝ ∞ V₀) (hδ : 0 < δ)
    (F₀ θ : ℝ → ℝ) :
    let H := sourceScheduleScale h δ
    let p := physicalLevelMetricComplement H g lo hi
    let k := physicalLevelWeylKernel (fun _ ↦ 1) p
    let R := fun f ↦ f - physicalLevelKernelTest k f
    let P := physicalLevelOperator B g W b
    let f := fun x ↦ ((P (R w) (a, x) - R (P w) (a, x) : ℝ) : ℂ)
    let V := fun z : ST ↦ (H z.1)⁻¹ ^ 2 * V₀ (levelGapFastPhase h δ z.1) + W z
    let Pfull := physicalLevelOperator B g V b
    let Dp := fun u ↦ u - physicalLevelKernelTest (physicalLevelWeylKernel (levelMidpointDiagonal r) p) u
    let proper := fun z : ST ↦ θ z.1 * (Pfull (Dp w) z - Dp (Pfull w) z)
    let trunc := fun z : ST ↦ θ z.1 *
      (Pfull (Dp w) z - Dp (Pfull w) z - (Pfull (R w) z - R (Pfull w) z))
    let U₁ := fun ξ ↦ weightedLevelTestFourier (fun z ↦ (H a)⁻¹ * w z) (a, ξ)
    let U₂ := fun ξ ↦ weightedLevelTestFourier
      (physicalLevelTimeDerivative w + physicalLevelSpatialTransport B w) (a, ξ)
    (∀ z ξ, ‖levelMetricComplementWeylAmplitude H g lo hi a y₀ z ξ‖ ≤ A z) →
    ∃ (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc),
      let amp := levelGapDisplacementSynthesisAmplitude q₂ q₁ q₀ g₀ b (H a)
      let d := levelScaledGraphDriftAmplitude B a (H a)
      let q (j : ℕ) := levelMetricComplementTimeJetAmplitude H g lo hi a y₀ j
      let Q (j : ℕ) := weylFourierOp Σ (q j)
      let D := weylFourierOp volume d
      let F := weylFourierOp Σ amp
      let pD := levelScaledWeylPoissonAmplitude (H a) (q 0) d
      let pF := levelScaledWeylPoissonAmplitude (H a) (q 0) amp
      let cD (v : Space → ℂ) := fun ξ ↦ (H a : ℂ)⁻¹ *
        (Q 0 (D v) ξ - D (Q 0 v) ξ)
      let cF (v : Space → ℂ) := fun ξ ↦ (H a : ℂ)⁻¹ *
        (Q 0 (F v) ξ - F (Q 0 v) ξ)
      let W₀ (v : Space → ℂ) := fun ξ ↦ 2 * (Q 1 v ξ - weylPairIntegral Σ volume pD v ξ)
      let jetDrift := weylPairIntegral Σ volume (fun p ξ ↦ q 1 p.1 ξ * d p.2 ξ) U₁
      let driftJet := weylPairIntegral volume Σ (fun p ξ ↦ d p.1 ξ * q 1 p.2 ξ) U₁
      let poissonDrift := levelMidpointShiftIntegral ((Σ.prod volume).prod volume)
        (fun p : (Space × Space) × Space ↦ p.1.1 + p.1.2 + p.2)
        (fun p ξ ↦ pD p.1 ξ * d p.2 ξ) U₁
      let P₁ := fun ξ ↦ 2 * (jetDrift ξ - poissonDrift ξ) -
        (H a : ℂ) * Q 2 U₁ ξ - 2 * driftJet ξ -
        ((H a : ℂ) * (2 * (b : ℂ))) * Q 1 U₁ ξ + weylPairIntegral Σ Σ pF U₁ ξ
      let P₂ := W₀ U₂
      let e₀ := fun ξ ↦ W₀ (D U₁) ξ - 2 * (jetDrift ξ - poissonDrift ξ)
      let e₁ := fun ξ ↦ cD (D U₁) ξ - weylPairIntegral Σ volume pD (D U₁) ξ
      let e₂ := fun ξ ↦ D (Q 1 U₁) ξ - driftJet ξ
      let e₃ := fun ξ ↦ cF U₁ ξ - weylPairIntegral Σ Σ pF U₁ ξ
      let e₄ := fun ξ ↦ cD U₂ ξ - weylPairIntegral Σ volume pD U₂ ξ
      (∀ i j x, q₂ i j x - (g₀ i j : ℂ) =
        ((B i (a, x) * B j (a, x) - g i j (a, x) : ℝ) : ℂ)) ∧
      (∀ i x, q₁ i x = (levelDisplacementLinear B g b i (a, x) : ℂ)) ∧
      (∀ x, q₀ x = (levelDisplacementPotentialRemainder B W b (a, x) : ℂ)) ∧
      Integrable f ∧ MemLp (𝓕 f) 2 volume ∧
      ∀ ξ, weightedLevelTestFourier (physicalLevelWeightedTest F₀ proper) (a, ξ) =
        ((θ a * Real.exp (-F₀ a) : ℝ) : ℂ) *
          (P₁ ξ - P₂ ξ + (e₀ ξ - 2 * e₁ ξ - 2 * e₂ ξ + e₃ ξ + 2 * e₄ ξ)) +
          weightedLevelTestFourier (physicalLevelWeightedTest F₀ trunc) (a, ξ) := by
  intro H p k R P f V Pfull Dp proper trunc U₁ U₂ hq
  obtain ⟨q₂, q₁, q₀, hq₂, hq₁, hq₀, hfi, hfm, hf⟩ :=
    fourier_realized_gap_free_principal_and_lower hS hy₀ (a := a) (b := b) (δ := δ)
      hh hc hlo hhi hB hg hW hw hwc hBout hgout hWout hell bs hb hAi hq
  have hH : ContDiff ℝ ∞ H := contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hHp (t : ℝ) : 0 < H t := mul_pos hh (Real.exp_pos _)
  let Vfast := fun t ↦ (H t)⁻¹ ^ 2 * V₀ (levelGapFastPhase h δ t)
  have hVfast : ContDiff ℝ ∞ Vfast :=
    ((hH.inv fun t ↦ (hHp t).ne').pow 2).mul (hV₀.comp (contDiff_levelGapFastPhase hh hδ))
  have hV : ContDiff ℝ ∞ V := (hVfast.comp contDiff_fst).add hW
  have hk : ContDiff ℝ ∞ k := contDiff_physicalLevelMetricWeylKernel
    contDiff_const hH hHp hg hc hell hlo hhi
  have hfree : Pfull (R w) - R (Pfull w) = P (R w) - R (P w) := by
    have he := physical_level_gap_sub_time_potential B g V w Vfast b k hVfast hB hg hw hwc hk hV
    have hv : (fun z : ST ↦ V z - Vfast z.1) = W := funext fun _ ↦ add_sub_cancel_left _ _
    simpa only [hv] using he
  let kp := physicalLevelWeylKernel (levelMidpointDiagonal r) p
  have hkp : ContDiff ℝ ∞ kp := contDiff_physicalLevelMetricWeylKernel
    (contDiff_levelMidpointDiagonal r) hH hHp hg hc hell hlo hhi
  have hks (z : ST) (x : Space) (hx : r < dist z.2 x) : kp (z, x) = 0 :=
    levelMidpointLowKernel_eq_zero_of_lt_dist hr H g lo hi z x hx
  obtain ⟨hpcs, hpcc, _⟩ := physical_level_gap_commutator_test (b := b) hr.le hI hkp hks
    hB hg hV hw hwc hws (fun _ ↦ 1) contDiff_const
  let vp := fun x : Space ↦ (Pfull (Dp w) (a, x) - Dp (Pfull w) (a, x) : ℂ)
  have hvp : Integrable vp := by
    let w₀ := Pfull (Dp w) - Dp (Pfull w)
    change ContDiff ℝ ∞ (fun z : ST ↦ (1 : ℝ) * w₀ z) at hpcs
    change HasCompactSupport (fun z : ST ↦ (1 : ℝ) * w₀ z) at hpcc
    have hw₀ : ContDiff ℝ ∞ w₀ := by simpa only [one_mul] using hpcs
    have hw₀c : HasCompactSupport w₀ := by simpa only [one_mul] using hpcc
    let v := weightedPhysicalTestSlice (fun z : ST ↦ (w₀ z : ℂ))
      (Complex.ofRealCLM.contDiff.comp hw₀) (hw₀c.comp_left Complex.ofReal_zero) a
    have he : (v : Space → ℂ) = vp := by
      funext x
      calc
        _ = (w₀ (a, x) : ℂ) := weightedPhysicalTestSlice_apply _ _ a x
        _ = _ := Complex.ofReal_sub _ _
    exact he ▸ v.integrable
  have hp₀ : (fun x : Space ↦ (physicalLevelWeightedTest F₀ proper (a, x) : ℂ)) =
      fun x ↦ ((θ a * Real.exp (-F₀ a) : ℝ) : ℂ) * vp x := by
    funext x
    simp only [physicalLevelWeightedTest, proper, vp, Complex.ofReal_mul, Complex.ofReal_sub]
    ring
  have ht₀ : (fun x : Space ↦ (physicalLevelWeightedTest F₀ trunc (a, x) : ℂ)) =
      fun x ↦ ((θ a * Real.exp (-F₀ a) : ℝ) : ℂ) * (vp - f) x := by
    funext x
    have hf' := congrFun hfree (a, x)
    simp only [Pi.sub_apply] at hf'
    simp only [physicalLevelWeightedTest, trunc, vp, f, Complex.ofReal_mul,
      Complex.ofReal_sub, Pi.sub_apply, hf']
    ring
  refine ⟨q₂, q₁, q₀, hq₂, hq₁, hq₀, hfi, hfm, ?_⟩
  intro ξ
  unfold weightedLevelTestFourier
  rw [hp₀, ht₀, fourier_level_gap_const_mul, fourier_level_gap_const_mul, fourier_level_gap_sub hvp hfi,
    ← hf ξ]
  ring

end NLW
