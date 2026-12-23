module

public import NLW.Acoustic.SeedTaperLift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Derivatives of the layer in the scaled null coordinate

Section 4.2. In the coordinate `x = (κ - 1)/ε`, the chart position and the angles, each derivative
of a function whose restriction to the graphs is `R̂₀ H`, with `R̂₀` of (4.11), costs at most a
factor `1/ε`. All derivatives are again `R̂₀` times functions of the class on the graphs. This
assumes `1/2 ≤ 1 + ε speed` and `H` in the class.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

variable {ι K : Type*} {A : SeedTaperAtlas ι K} {C : SeedTaperCoeff A} (g : SeedTaperGraph C)

/-- The null derivative of a trace, relative to `R̂₀/ε`. -/
@[expose] def SeedTaperCoeff.nullPart (C : SeedTaperCoeff A) (H : K → Lift → ℝ) (k : K)
    (q : Lift) : ℝ :=
  -((1 + A.eps (A.base k) * C.speed k q)⁻¹ *
    (C.rate k q * H k q + seedTaperDir seedTaperNull H k q))

namespace SeedTaperGraph

/-- The graphs in the scaled null coordinate `x = (κ - 1)/ε = ε rise`. -/
@[expose] def scaledHeight (k : K) (q : Lift) : ℝ := A.eps (A.base k) * g.rise k q

/-- The graph point in the scaled null coordinate. -/
@[expose] def scaledMap (k : K) : Lift → Lift := seedTaperGraphMap (g.scaledHeight k)

theorem scaledHeight_good : A.Good g.scaledHeight :=
  (SeedTaperAtlas.Good.eps A).mul g.rise_good

/-- A smooth function near the graphs whose restriction to the graphs is a multiple of `R̂₀ H`. -/
structure ScaledTrace (c : K → ℝ) (H F : K → Lift → ℝ) : Prop where
  smooth : ∀ k, ∀ q ∈ A.dom k, ContDiffAt ℝ ∞ (F k) (g.scaledMap k q)
  trace : ∀ k, ∀ q ∈ A.dom k, F k (g.scaledMap k q) = c k * (C.root k q * H k q)

variable {g}

variable (g) in
/-- A tangential derivative of a trace, relative to `R̂₀`. -/
@[expose] def tangentPart (d : Lift) (H : K → Lift → ℝ) (k : K) (q : Lift) : ℝ :=
  seedTaperDir (seedTaperTangent d) (seedTaperLog C.gap) k q * H k q +
    seedTaperDir (seedTaperTangent d) H k q -
      seedTaperDir (seedTaperTangent d) g.rise k q * C.nullPart H k q

variable (g) in
/-- A derivative of a trace, relative to `R̂₀/ε`. -/
@[expose] def tracePart (d : Lift) (H : K → Lift → ℝ) (k : K) (q : Lift) : ℝ :=
  d.1.1 * C.nullPart H k q + A.eps (A.base k) * g.tangentPart d H k q

theorem tracePart_class
    (hd : ∀ k, ∀ q ∈ A.dom k, 1 / 2 ≤ 1 + A.eps (A.base k) * C.speed k q) {H : K → Lift → ℝ}
    (hH : SeedTaperClass A.toSeedTaperWindow H) (d : Lift) :
    SeedTaperClass A.toSeedTaperWindow (g.tracePart d H) := by
  have hP : SeedTaperClass A.toSeedTaperWindow (C.nullPart H) :=
    ((C.speed_one_good.inv (by norm_num) hd).1.mul ((C.rate_good.1.mul hH).add (hH.dir _))).neg
  have hD : SeedTaperClass A.toSeedTaperWindow (g.tangentPart d H) :=
    (((C.log_good.1.dir _).mul hH).add (hH.dir _)).sub ((g.rise_good.1.dir _).mul hP)
  exact (hP.const_mul (c := fun _ ↦ d.1.1) (C := |d.1.1|) fun _ ↦ le_rfl).add
    (hD.const_mul A.abs_eps_le)

/-- A derivative of a trace is a trace with the factor `1/ε`. -/
theorem ScaledTrace.deriv
    (hd : ∀ k, ∀ q ∈ A.dom k, 1 / 2 ≤ 1 + A.eps (A.base k) * C.speed k q) {c : K → ℝ}
    {H F : K → Lift → ℝ} (hH : SeedTaperClass A.toSeedTaperWindow H) (hF : g.ScaledTrace c H F)
    (d : Lift) : g.ScaledTrace (fun k ↦ c k * (A.eps (A.base k))⁻¹) (g.tracePart d H)
      fun k p ↦ fderiv ℝ (F k) p d := by
  refine ⟨fun k q hq ↦
    ((hF.smooth k q hq).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const,
    fun k q hq ↦ ?_⟩
  have he := A.eps_pos (A.base k)
  have hd0 : 1 + A.eps (A.base k) * C.speed k q ≠ 0 :=
    ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hd k q hq)).ne'
  have hB := g.scaledHeight_good.reg.differentiableAt hq
  have hBd (e : Lift) : fderiv ℝ (g.scaledHeight k) q e =
      A.eps (A.base k) * seedTaperDir e g.rise k q :=
    seedTaperDir_const_mul g.rise_good.reg (fun k ↦ A.eps (A.base k)) e hq
  have hFd := (hF.smooth k q hq).differentiableAt (by simp)
  have hnear : (fun q ↦ c k * (C.root k q * H k q)) =ᶠ[𝓝 q]
      F k ∘ seedTaperGraphMap (g.scaledHeight k) := by
    filter_upwards [(A.isOpen_dom k).mem_nhds hq] with p hp
    exact (hF.trace k p hp).symm
  have hSd (e : Lift) : fderiv ℝ (fun q ↦ c k * (C.root k q * H k q)) q e = c k * (C.root k q *
      (seedTaperDir e (seedTaperLog C.gap) k q * H k q + seedTaperDir e H k q)) := by
    have h1 := seedTaperDir_const_mul (C.root_good.reg.mul hH.reg) c e hq
    refine h1.trans (congrArg (c k * ·) ?_)
    have h2 : seedTaperDir e C.root k q = C.root k q * seedTaperDir e (seedTaperLog C.gap) k q := by
      rw [C.gap_prop.dir_log e hq]
      exact C.gap_prop.dir_root e hq
    rw [seedTaperDir_mul C.root_good.reg hH.reg e hq, h2]
    ring
  have hlog : seedTaperDir seedTaperNull (seedTaperLog C.gap) k q = C.rate k q := by
    rw [C.gap_prop.dir_log _ hq]
    have h1 : seedTaperDir seedTaperNull C.gap k q = 0 := C.gap_prop.dir_radial hq
    rw [h1]
    change ((1 : ℝ) - _ * 0) * _ = _
    unfold SeedTaperCoeff.rate
    ring
  -- The derivative in the null coordinate.
  have hnull : fderiv ℝ (F k) (g.scaledMap k q) seedTaperNull =
      c k * (A.eps (A.base k))⁻¹ * (C.root k q * C.nullPart H k q) := by
    have h1 := (hSd seedTaperNull).symm.trans (seedTaper_fderiv_comp_graph_radial hB hFd hnear)
    have h2 := hBd seedTaperNull
    rw [g.speed_eq k q hq] at h2
    rw [hlog] at h1
    change c k * _ = fderiv ℝ (g.scaledHeight k) q seedTaperNull *
      fderiv ℝ (F k) (g.scaledMap k q) seedTaperNull at h1
    rw [h2] at h1
    unfold SeedTaperCoeff.nullPart
    generalize fderiv ℝ (F k) (g.scaledMap k q) seedTaperNull = X at h1 ⊢
    generalize 1 + A.eps (A.base k) * C.speed k q = S at h1 hd0 ⊢
    have h3 : A.eps (A.base k) * S ≠ 0 := mul_ne_zero he.ne' hd0
    apply mul_left_cancel₀ h3
    have h4 : A.eps (A.base k) * S * (c k * (A.eps (A.base k))⁻¹ * (C.root k q *
        -(S⁻¹ * (C.rate k q * H k q + seedTaperDir seedTaperNull H k q)))) =
          -(c k * (C.root k q * (C.rate k q * H k q + seedTaperDir seedTaperNull H k q))) *
            (A.eps (A.base k) * (A.eps (A.base k))⁻¹) * (S * S⁻¹) := by ring
    rw [h4, mul_inv_cancel₀ he.ne', mul_inv_cancel₀ hd0, h1]
    ring
  have htan : fderiv ℝ (F k) (g.scaledMap k q) (seedTaperTangent d) =
      c k * (C.root k q * g.tangentPart d H k q) := by
    have h1 := (hSd (seedTaperTangent d)).symm.trans
      (seedTaper_fderiv_comp_graph hB hFd hnear (seedTaperTangent d))
    rw [hBd] at h1
    have h2 : seedTaperTangent (seedTaperTangent d) = seedTaperTangent d := rfl
    rw [h2] at h1
    change _ = _ * fderiv ℝ (F k) (g.scaledMap k q) seedTaperNull +
      fderiv ℝ (F k) (g.scaledMap k q) (seedTaperTangent d) at h1
    rw [hnull] at h1
    have h3 : A.eps (A.base k) * (A.eps (A.base k))⁻¹ = 1 := mul_inv_cancel₀ he.ne'
    unfold tangentPart
    linear_combination -h1 - c k * seedTaperDir (seedTaperTangent d) g.rise k q *
      (C.root k q * C.nullPart H k q) * h3
  have hsplit : d = d.1.1 • seedTaperNull + seedTaperTangent d := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · change d.1.1 = d.1.1 * 1 + 0
      ring
    · change d.1.2 = d.1.1 • (0 : ℝ × ℝ) + d.1.2
      rw [smul_zero, zero_add]
    · change d.2 = d.1.1 • (0 : ℝ × ℝ) + d.2
      rw [smul_zero, zero_add]
  have h1 : fderiv ℝ (F k) (g.scaledMap k q) d =
      d.1.1 * fderiv ℝ (F k) (g.scaledMap k q) seedTaperNull +
        fderiv ℝ (F k) (g.scaledMap k q) (seedTaperTangent d) := by
    conv_lhs => rw [hsplit]
    rw [map_add, map_smul, smul_eq_mul]
  rw [h1, hnull, htan]
  have h3 : A.eps (A.base k) * (A.eps (A.base k))⁻¹ = 1 := mul_inv_cancel₀ he.ne'
  unfold tracePart
  linear_combination -(c k * C.root k q * g.tangentPart d H k q) * h3

/-- Section 4.2: all derivatives through order `m` in the scaled null coordinate, the chart position
and the angles cost at most `ε^(-m)`, and keep the weight of the leading velocity. -/
theorem exists_scaledTrace_jet
    (hd : ∀ k, ∀ q ∈ A.dom k, 1 / 2 ≤ 1 + A.eps (A.base k) * C.speed k q) {H : K → Lift → ℝ}
    (hH : SeedTaperClass A.toSeedTaperWindow H) (m : ℕ) :
    ∃ M ≥ (0 : ℝ), ∃ b : ℕ, ∀ (c : K → ℝ) (F : K → Lift → ℝ), g.ScaledTrace c H F →
      ∀ k, ∀ q ∈ A.dom k, LayerMovingJetLE m (g.scaledMap k q) (F k)
        (M * (|c k| * (A.eps (A.base k))⁻¹ ^ m * (C.root k q * A.wt q ^ b))) := by
  obtain ⟨X, hX, D, hstep⟩ := exists_seedTaper_jet_succ
  have hzero {H : K → Lift → ℝ} (hH : SeedTaperClass A.toSeedTaperWindow H) :
      ∃ M ≥ (0 : ℝ), ∃ b : ℕ, ∀ (c : K → ℝ) (F : K → Lift → ℝ), g.ScaledTrace c H F →
        ∀ k, ∀ q ∈ A.dom k, |F k (g.scaledMap k q)| ≤
          M * (|c k| * (C.root k q * A.wt q ^ b)) := by
    obtain ⟨M, hM, b, hb⟩ := (hH 0).exists_abs_le
    refine ⟨M, hM, b, fun c F hF k q hq ↦ ?_⟩
    have hr : 0 < C.root k q := C.gap_prop.root_pos hq
    rw [hF.trace k q hq, abs_mul, abs_mul, abs_of_pos hr]
    calc
      _ ≤ |c k| * (C.root k q * (M * A.wt q ^ b)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hb k q hq) hr.le) (abs_nonneg _)
      _ = _ := by ring
  induction m generalizing H with
  | zero =>
    obtain ⟨M, hM, b, hb⟩ := hzero hH
    refine ⟨M, hM, b, fun c F hF k q hq j hj ↦ ?_⟩
    obtain rfl := Nat.le_zero.mp hj
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_zero, mul_one]
    exact hb c F hF k q hq
  | succ m ih =>
    obtain ⟨M, hM, b, hb⟩ := hzero hH
    choose E hE e he using fun i ↦ ih (tracePart_class (g := g) hd hH (D i))
    have hS : 0 ≤ ∑ i, E i := Finset.sum_nonneg fun i _ ↦ hE i
    refine ⟨X * (M + ∑ i, E i), mul_nonneg (zero_le_one.trans hX) (add_nonneg hM hS),
      b + ∑ i, e i, fun c F hF k q hq ↦ ?_⟩
    have hw := A.one_le_wt hq
    have hr : 0 < C.root k q := C.gap_prop.root_pos hq
    have hε := A.eps_pos (A.base k)
    have hei : 1 ≤ (A.eps (A.base k))⁻¹ := (one_le_inv₀ hε).2 (A.eps_le_one _)
    have hle {a : ℝ} {j n : ℕ} (ha : 0 ≤ a) (haM : a ≤ M + ∑ i, E i) (hj : j ≤ b + ∑ i, e i)
        (hn : n ≤ m + 1) : a * (|c k| * (A.eps (A.base k))⁻¹ ^ n * (C.root k q * A.wt q ^ j)) ≤
          (M + ∑ i, E i) * (|c k| * (A.eps (A.base k))⁻¹ ^ (m + 1) *
            (C.root k q * A.wt q ^ (b + ∑ i, e i))) := by
      have hw0 := zero_le_one.trans hw
      refine mul_le_mul haM (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hei hn)
        (abs_nonneg _)) (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw hj) hr.le)
          (by positivity) (by positivity)) (by positivity) (add_nonneg hM hS)
    have hw0 := zero_le_one.trans hw
    rw [mul_assoc]
    refine hstep (by positivity) (hF.smooth k q hq) ?_ fun i ↦ ?_
    · refine (hb c F hF k q hq).trans ?_
      have h1 := hle (n := 0) hM (le_add_of_nonneg_right hS) (Nat.le_add_right b (∑ i, e i))
        (Nat.zero_le _)
      rwa [pow_zero, mul_one] at h1
    · refine (he i _ _ (hF.deriv hd hH (D i)) k q hq).seedTaper_mono_right ?_
      have h1 := hle (n := m + 1) (hE i)
        ((Finset.single_le_sum (fun i _ ↦ hE i) (Finset.mem_univ i)).trans
          (le_add_of_nonneg_left hM))
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
          (Nat.le_add_left _ b)) le_rfl
      refine le_of_eq_of_le ?_ h1
      rw [abs_mul, abs_of_pos (inv_pos.mpr hε), pow_succ]
      ring

end SeedTaperGraph

end NLW
