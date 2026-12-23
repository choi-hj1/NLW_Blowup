module

public import NLW.Acoustic.SeedTaperError
public import NLW.Acoustic.SeedTaperSecond
import NLW.Acoustic.SeedTaperWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The error of a given layer expansion

Proposition 4.3. The relative velocity `w` of the layer is given, with a residual `ε^J G` in the
layer equation, `G` in the class. The change of the residual of the model equation by the
left-tapered potential of `w` is then smaller than a prescribed power of `ε`, if `J` and the length
of the logarithmic interval are large enough. The potential with the left taper and the potential
without it agree to the right of the taper, also as functions of the null height.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

variable {ι K : Type*} {A : SeedTaperAtlas ι K} {C : SeedTaperCoeff A}

namespace SeedTaperCoeff

/-- The product of the velocities for a given expansion is bounded below for small `ε`. -/
private theorem exists_dens_ge (hd : ∀ k, ∀ q ∈ A.dom k, 1 / 2 ≤ 1 + A.eps (A.base k) * C.speed k q)
    (hV : ∀ k, ∀ q ∈ A.dom k, 1 / 2 ≤ 1 + A.eps (A.base k) * C.velocity k q) {w : K → Lift → ℝ}
    (hw : A.Good w) : ∃ ε₁ > (0 : ℝ), ∀ k, A.eps (A.base k) ≤ ε₁ → ∀ q ∈ A.dom k,
      1 / 4 ≤ 1 + A.eps (A.base k) * C.velocity k q -
        A.eps (A.base k) ^ 2 * (C.root k q * C.vel (C.leftPot w) k q) ∧
      1 / 16 ≤ (1 + A.eps (A.base k) * C.speed k q) * C.dens (C.vel (C.leftPot w)) k q := by
  obtain ⟨C₀, hC₀, hbound⟩ :=
    (vel_good hd (leftPot_good (C := C) hw)).1.exists_root_mul_le C.gap_prop
  refine ⟨1 / (4 * C₀ + 4), by positivity, fun k hk q hq ↦ ?_⟩
  have he := A.eps_pos (A.base k)
  have h1 : A.eps (A.base k) ^ 2 * (C.root k q * C.vel (C.leftPot w) k q) ≤ 1 / 4 := by
    have h2 : A.eps (A.base k) ^ 2 ≤ 1 / (4 * C₀ + 4) := by
      rw [sq]
      exact (mul_le_of_le_one_right he.le (A.eps_le_one _)).trans hk
    calc
      _ ≤ A.eps (A.base k) ^ 2 * |C.root k q * C.vel (C.leftPot w) k q| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
      _ ≤ 1 / (4 * C₀ + 4) * C₀ := mul_le_mul h2 (hbound k q hq) (abs_nonneg _) (by positivity)
      _ ≤ 1 / 4 := by
        rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith only [hC₀]
  have h2 : 1 / 4 ≤ 1 + A.eps (A.base k) * C.velocity k q -
      A.eps (A.base k) ^ 2 * (C.root k q * C.vel (C.leftPot w) k q) := by
    linarith only [h1, hV k q hq]
  refine ⟨h2, ?_⟩
  have h3 := mul_le_mul (hV k q hq) h2 (by norm_num) ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hV k q hq))
  have h4 := mul_le_mul (hd k q hq) h3 (by norm_num) ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hd k q hq))
  norm_num at h4 ⊢
  exact h4

/-- Proposition 4.3, for a given relative velocity `w` with residual `ε^J G` in the layer equation,
`w` and `G` in the class. Let `1 + ε speed` and `1 + ε velocity` be at least `1/2`, let the interval
begin at `-M log (1/ε) - 1`, let the gap be at most `D`, and let `0 ≤ a ≤ J`, `a < M / D`. Then for
small `ε` the corrected velocity is at least `1/4`, and the change of the residual of the model
equation by the left-tapered layer is at most `c ε ^ a` on the whole interval. The threshold and the
constant depend on `w` and `G`. -/
theorem exists_seedSource_err_le {M D a : ℝ} (hD : 0 < D) (hM : 0 < M)
    (hd : ∀ k, ∀ q ∈ A.dom k, 1 / 2 ≤ 1 + A.eps (A.base k) * C.speed k q)
    (hV : ∀ k, ∀ q ∈ A.dom k, 1 / 2 ≤ 1 + A.eps (A.base k) * C.velocity k q)
    (hleft : ∀ i, A.left i = -M * Real.log (A.eps i)⁻¹ - 1)
    (hΓ : ∀ k, ∀ q ∈ A.dom k, C.gap k q ≤ D) (ha : 0 ≤ a) (haM : a < M / D) {w : K → Lift → ℝ}
    (hw : A.Good w) {J : ℕ} (hJ : a ≤ J) {G : K → Lift → ℝ} (hG : A.Good G)
    (hres : ∀ k, ∀ q ∈ A.dom k, C.res w k q = A.eps (A.base k) ^ J * G k q) :
    ∃ c ≥ (0 : ℝ), ∃ ε₁ > (0 : ℝ), ∀ k, A.eps (A.base k) ≤ ε₁ → ∀ q ∈ A.dom k,
      1 / 4 ≤ 1 + A.eps (A.base k) * C.velocity k q -
        A.eps (A.base k) ^ 2 * (C.root k q * C.vel (C.leftPot w) k q) ∧
      |C.err w k q| ≤ c * A.eps (A.base k) ^ a := by
  obtain ⟨ε₁, hε₁, hdens⟩ := exists_dens_ge hd hV hw
  have hH := leftPot_good (C := C) hw
  obtain ⟨C₁, hC₁, b, hb⟩ := ((eps_mul_raw_good (C := C) (vel_good hd hH) hH).1 0).exists_abs_le
  obtain ⟨c₁, hc₁, h₁⟩ := C.gap_prop.exists_root_mul_wt_le_rpow hD hΓ hM ha haM zero_le_two b
  obtain ⟨c₂, hc₂, h₂⟩ := hG.1.exists_root_mul_le C.gap_prop
  refine ⟨16 * (C₁ * c₁ + c₂), by positivity, ε₁, hε₁, fun k hk q hq ↦ ⟨(hdens k hk q hq).1, ?_⟩⟩
  have he := A.eps_pos (A.base k)
  have he₁ := A.eps_le_one (A.base k)
  have hea : 0 ≤ A.eps (A.base k) ^ a := Real.rpow_nonneg he.le _
  have hr₀ : 0 < C.root k q := C.gap_prop.root_pos hq
  have hP := (hdens k hk q hq).2
  -- the numerator
  have hnum : |A.eps (A.base k) ^ 2 * C.root k q * C.raw (C.vel (C.leftPot w)) (C.leftPot w) k q| ≤
      (C₁ * c₁ + c₂) * A.eps (A.base k) ^ a := by
    rcases le_or_gt q.1.1 (A.start k + 1) with hr | hr
    · have h3 : q.1.1 ≤ -M * Real.log (A.eps (A.base k))⁻¹ + 2 := by
        rw [A.start_eq, hleft] at hr
        linarith only [hr]
      have h4 := h₁ he he₁ k q hq h3
      have h5 := hb k q hq
      have h6 : |A.eps (A.base k) ^ 2 * C.root k q * C.raw (C.vel (C.leftPot w)) (C.leftPot w) k q| =
          A.eps (A.base k) * (C.root k q *
            |A.eps (A.base k) * C.raw (C.vel (C.leftPot w)) (C.leftPot w) k q|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hr₀, abs_of_pos he, abs_of_pos (pow_pos he 2)]
        ring
      rw [h6, add_mul]
      have h7 : C.root k q * |A.eps (A.base k) * C.raw (C.vel (C.leftPot w)) (C.leftPot w) k q| ≤
          C₁ * c₁ * A.eps (A.base k) ^ a := by
        calc _ ≤ C.root k q * (C₁ * A.wt q ^ b) := mul_le_mul_of_nonneg_left h5 hr₀.le
          _ = C₁ * (C.root k q * A.wt q ^ b) := by ring
          _ ≤ C₁ * (c₁ * A.eps (A.base k) ^ a) := mul_le_mul_of_nonneg_left h4 hC₁
          _ = _ := by ring
      have h8 : 0 ≤ C.root k q * |A.eps (A.base k) * C.raw (C.vel (C.leftPot w)) (C.leftPot w) k q| :=
        mul_nonneg hr₀.le (abs_nonneg _)
      exact ((mul_le_of_le_one_left h8 he₁).trans h7).trans
        (le_add_of_nonneg_right (mul_nonneg hc₂.le hea))
    · rw [raw_leftPot_eq hd hw hq hr, hres k q hq]
      have h3 : A.eps (A.base k) ^ 2 * C.root k q * (A.eps (A.base k) ^ J * G k q) =
          A.eps (A.base k) ^ 2 * A.eps (A.base k) ^ J * (C.root k q * G k q) := by ring
      have h4 : A.eps (A.base k) ^ J ≤ A.eps (A.base k) ^ a := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge he he₁ hJ
      rw [h3, abs_mul, abs_of_pos (mul_pos (pow_pos he 2) (pow_pos he J)), add_mul]
      calc _ ≤ A.eps (A.base k) ^ J * c₂ := mul_le_mul
            (mul_le_of_le_one_left (pow_pos he J).le (pow_le_one₀ he.le he₁)) (h₂ k q hq)
              (abs_nonneg _) (pow_pos he J).le
        _ ≤ A.eps (A.base k) ^ a * c₂ := mul_le_mul_of_nonneg_right h4 hc₂.le
        _ = c₂ * A.eps (A.base k) ^ a := mul_comm _ _
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
  have hP₀ : 0 < (1 + A.eps (A.base k) * C.speed k q) * C.dens (C.vel (C.leftPot w)) k q :=
    (by norm_num : (0 : ℝ) < 1 / 16).trans_le hP
  rw [err, abs_div, abs_of_pos hP₀, div_le_iff₀ hP₀]
  refine hnum.trans ?_
  have h3 : 0 ≤ (C₁ * c₁ + c₂) * A.eps (A.base k) ^ a := by positivity
  have h4 := mul_le_mul_of_nonneg_left hP h3
  linarith only [h4]

/-- Between the left taper and the interior taper the tapered potential is the potential of the
expansion. -/
theorem seedPot_seedSource_eventuallyEq {w : K → Lift → ℝ} {r₁ : ι → ℝ} {k : K} {q : Lift}
    (h₁ : A.start k + 1 < q.1.1) (h₂ : q.1.1 < r₁ (A.base k) + 1) :
    C.seedPot w r₁ k =ᶠ[𝓝 q] C.pot w k := by
  have hc : ContinuousAt (fun p : Lift ↦ p.1.1) q := by fun_prop
  filter_upwards [hc.eventually (lt_mem_nhds h₁), hc.eventually (gt_mem_nhds h₂)] with p h₃ h₄
  rw [seedPot, leftPot, layerTaper_eq_one (le_of_lt h₄), SlowProfile.layerLeftCutoff_eq_zero (le_of_lt h₃),
    one_mul, sub_zero, one_mul]

end SeedTaperCoeff

/-- Two functions of the null height which are lifted from functions on strictly decreasing graphs agree
near a point of the graphs, if the functions on the graphs agree near the point. -/
theorem SeedTaperAtlas.chartLift_seedSource_congr {B S S' : K → Lift → ℝ}
    (hB : SeedTaperReg A.toSeedTaperWindow B)
    (hneg : ∀ k, ∀ q ∈ A.dom k, seedTaperDir seedTaperNull B k q < 0) {k : K} {q : Lift}
    (hq : q ∈ A.dom k) (h : S k =ᶠ[𝓝 q] S' k) :
    A.chartLift B S k =ᶠ[𝓝 (seedTaperGraphMap (B k) q)] A.chartLift B S' k := by
  obtain ⟨H, hH, hHq, hinv⟩ := exists_seedTaperGraphMap_inverse (hB.contDiffAt hq) (hneg k _ hq).ne
  have hc := hH.continuousAt
  rw [ContinuousAt, hHq] at hc
  filter_upwards [hc.eventually ((A.isOpen_dom k).mem_nhds hq), hc.eventually h, hinv] with p h₁ h₂ h₃
  have h₄ := chartLift_graph (S := S) hB hneg h₁
  have h₅ := chartLift_graph (S := S') hB hneg h₁
  rw [h₃] at h₄ h₅
  rw [h₄, h₅]
  exact h₂

/-- Corollary 4.4: near the graphs with radii between the left taper and the interior taper the
tapered layer potential is the potential `ε⁴ R̂₀ H` of the expansion, as a function of the null
height. -/
theorem SeedTaperGraph.seedSource_lift_eventuallyEq {g : SeedTaperGraph C}
    (hd : ∀ k, ∀ q ∈ A.dom k, 1 / 2 ≤ 1 + A.eps (A.base k) * C.speed k q) {w : K → Lift → ℝ}
    {r₁ : ι → ℝ} {k : K} {q : Lift} (hq : q ∈ A.dom k) (h₁ : A.start k + 1 < q.1.1)
    (h₂ : q.1.1 < r₁ (A.base k) + 1) :
    A.chartLift g.height (trace (C := C) 4 (C.seedPot w r₁)) k =ᶠ[𝓝 (g.map k q)]
      A.chartLift g.height (trace (C := C) 4 (C.pot w)) k := by
  refine SeedTaperAtlas.chartLift_seedSource_congr g.height_good.reg (height_neg hd) hq ?_
  filter_upwards [SeedTaperCoeff.seedPot_seedSource_eventuallyEq (C := C) h₁ h₂] with p hp
  rw [trace, trace, hp]

end NLW
