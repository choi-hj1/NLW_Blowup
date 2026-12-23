module

public import NLW.Acoustic.SeedInnerSlow
public import NLW.Acoustic.SeedTaperChain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Words at fixed height on the graphs

Section 4.2. Let a function of the null height, the chart position and the angles be given near the
graphs `κ = 1 + ε² b`. Its derivatives at fixed height are read on the graphs from its restriction:
the derivative in the height is the radial derivative divided by the speed `-ε² (1 + ε s)` of the
graphs, and a tangential derivative at fixed height is the tangential derivative of the restriction
minus the derivative of the graphs times the derivative in the height. Hence each letter costs at
most a factor `ε⁻²`. -/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "MixedLetter" => AcousticMixedLetter

namespace SeedTaperAtlas

variable {ι K : Type*} (A : SeedTaperAtlas ι K)

/-- The height `1 + ε² b` of the graphs. -/
@[expose] def seedInnerHeight (b : K → Lift → ℝ) (k : K) (q : Lift) : ℝ := 1 + A.eps (A.base k) ^ 2 * b k q

/-- The restriction to the graphs of the derivative in one letter at fixed height, times `ε²`, from
the restriction `Φ` of the function. -/
@[expose] def seedInnerGraphLetter (b s : K → Lift → ℝ) (l : MixedLetter) (Φ : K → Lift → ℝ) (k : K) (q : Lift) : ℝ :=
  match l with
  | none => -((1 + A.eps (A.base k) * s k q)⁻¹ * seedTaperDir ((1, 0), 0) Φ k q)
  | some l => A.eps (A.base k) ^ 2 * (A.seedInnerLetter (some l) Φ k q +
      A.seedInnerLetter (some l) b k q * ((1 + A.eps (A.base k) * s k q)⁻¹ * seedTaperDir ((1, 0), 0) Φ k q))

/-- The restriction to the graphs of a word of derivatives at fixed height, times `ε²` for each
letter. -/
@[expose] def seedInnerGraphWord (b s Φ : K → Lift → ℝ) : List MixedLetter → K → Lift → ℝ
  | [] => Φ
  | l :: w => A.seedInnerGraphLetter b s l (seedInnerGraphWord b s Φ w)

variable {A} {b s Φ F : K → Lift → ℝ}

theorem seedInnerGraphWord_good (hb : A.Good b) (hs : A.Good s)
    (hs₂ : ∀ k, ∀ q ∈ A.dom k, 1 / 2 ≤ 1 + A.eps (A.base k) * s k q) (hΦ : A.Good Φ) (w : List MixedLetter) :
    A.Good (A.seedInnerGraphWord b s Φ w) := by
  have hi : A.Good fun k q ↦ (1 + A.eps (A.base k) * s k q)⁻¹ :=
    ((Good.const A 1).add ((Good.eps A).mul hs)).inv (by norm_num) hs₂
  induction w with
  | nil => exact hΦ
  | cons l w ih =>
    rcases l with _ | l
    · exact (hi.mul ih.dirR).neg
    · exact (Good.eps_pow A 2).mul ((ih.seedInner_letter (some l)).add
        ((hb.seedInner_letter (some l)).mul (hi.mul ih.dirR)))

/-- The derivatives in the letters at fixed height on the graphs. The function `F` is smooth at the
graph points over an open set `V` of the chart, and its restriction is `Φ`. -/
private theorem letter_on_graph (hb : A.Good b) (hsp : ∀ k, ∀ q ∈ A.dom k,
      seedTaperDir ((1, 0), 0) b k q = -(1 + A.eps (A.base k) * s k q))
    (hs₂ : ∀ k, ∀ q ∈ A.dom k, 1 / 2 ≤ 1 + A.eps (A.base k) * s k q) {k : K} {V : Set Lift} (hV : IsOpen V)
    (hVd : V ⊆ A.dom k) (hF : ∀ q ∈ V, ContDiffAt ℝ ∞ (F k) (seedTaperGraphMap (A.seedInnerHeight b k) q))
    (hΦ : EqOn (F k ∘ seedTaperGraphMap (A.seedInnerHeight b k)) (Φ k) V) (l : MixedLetter) :
    ∀ q ∈ V, A.eps (A.base k) ^ 2 * A.seedInnerLetter l F k (seedTaperGraphMap (A.seedInnerHeight b k) q) =
      A.seedInnerGraphLetter b s l Φ k q := by
  intro q hq
  have hqd := hVd hq
  have hε : A.eps (A.base k) ≠ 0 := (A.eps_pos _).ne'
  have hs₀ : 1 + A.eps (A.base k) * s k q ≠ 0 := ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hs₂ k q hqd)).ne'
  have hbd := (hb.reg.differentiableAt hqd).hasFDerivAt
  have hB : HasFDerivAt (A.seedInnerHeight b k) (A.eps (A.base k) ^ 2 • fderiv ℝ (b k) q) q :=
    (hbd.const_mul (A.eps (A.base k) ^ 2)).const_add 1
  have hBd (d : Lift) : fderiv ℝ (A.seedInnerHeight b k) q d = A.eps (A.base k) ^ 2 * fderiv ℝ (b k) q d := by
    rw [hB.fderiv]
    rfl
  have hFd := (hF q hq).differentiableAt (by simp)
  have hΦe : Φ k =ᶠ[𝓝 q] F k ∘ seedTaperGraphMap (A.seedInnerHeight b k) :=
    (hΦ.eventuallyEq_of_mem (hV.mem_nhds hq)).symm
  have hchain (d : Lift) := seedTaper_fderiv_comp_graph hB.differentiableAt hFd hΦe d
  -- The derivative in the height.
  have h₀ : A.eps (A.base k) ^ 2 * fderiv ℝ (F k) (seedTaperGraphMap (A.seedInnerHeight b k) q) ((1, 0), 0) =
      -((1 + A.eps (A.base k) * s k q)⁻¹ * seedTaperDir ((1, 0), 0) Φ k q) := by
    have h₁ := seedTaper_fderiv_comp_graph_radial hB.differentiableAt hFd hΦe
    have h₂ : fderiv ℝ (b k) q ((1, 0), 0) = -(1 + A.eps (A.base k) * s k q) := hsp k q hqd
    rw [hBd, h₂] at h₁
    change _ = -(_ * fderiv ℝ (Φ k) q ((1, 0), 0))
    rw [h₁]
    field_simp
  -- A tangential direction.
  have ht (d : Lift) (hd : seedTaperTangent d = d) :
      A.eps (A.base k) ^ 2 * fderiv ℝ (F k) (seedTaperGraphMap (A.seedInnerHeight b k) q) d =
        A.eps (A.base k) ^ 2 * (fderiv ℝ (Φ k) q d + fderiv ℝ (b k) q d *
          ((1 + A.eps (A.base k) * s k q)⁻¹ * seedTaperDir ((1, 0), 0) Φ k q)) := by
    have h₁ := hchain d
    rw [hd, hBd] at h₁
    have h₂ : fderiv ℝ (F k) (seedTaperGraphMap (A.seedInnerHeight b k) q) d = fderiv ℝ (Φ k) q d -
        fderiv ℝ (b k) q d * (A.eps (A.base k) ^ 2 *
          fderiv ℝ (F k) (seedTaperGraphMap (A.seedInnerHeight b k) q) ((1, 0), 0)) := by
      rw [h₁]
      ring
    rw [h₂, h₀]
    ring
  rcases l with _ | j | j
  · exact h₀
  · have h₁ := ht (0, if j = 0 then (1, 0) else (0, 1)) rfl
    change A.eps (A.base k) ^ 2 * (2 * Real.pi * fderiv ℝ (F k) (seedTaperGraphMap (A.seedInnerHeight b k) q)
      (0, if j = 0 then (1, 0) else (0, 1))) = A.eps (A.base k) ^ 2 * (2 * Real.pi *
        fderiv ℝ (Φ k) q (0, if j = 0 then (1, 0) else (0, 1)) + 2 * Real.pi *
          fderiv ℝ (b k) q (0, if j = 0 then (1, 0) else (0, 1)) * _)
    calc _ = 2 * Real.pi * (A.eps (A.base k) ^ 2 * fderiv ℝ (F k) (seedTaperGraphMap (A.seedInnerHeight b k) q)
          (0, if j = 0 then (1, 0) else (0, 1))) := by ring
      _ = _ := by rw [h₁]; ring
  · exact ht (A.rotDir (j, j + 1) k q) rfl

/-- The words at fixed height of a smooth function near the graphs, from its restriction `Φ` to the
graphs: each letter costs a factor `ε⁻²`. -/
theorem seedInner_word_on_graph (hb : A.Good b) (hs : A.Good s) (hsp : ∀ k, ∀ q ∈ A.dom k,
      seedTaperDir ((1, 0), 0) b k q = -(1 + A.eps (A.base k) * s k q))
    (hs₂ : ∀ k, ∀ q ∈ A.dom k, 1 / 2 ≤ 1 + A.eps (A.base k) * s k q) {k : K} {V : Set Lift} (hV : IsOpen V)
    (hVd : V ⊆ A.dom k) (hF : ∀ q ∈ V, ContDiffAt ℝ ∞ (F k) (seedTaperGraphMap (A.seedInnerHeight b k) q))
    (hΦ : EqOn (F k ∘ seedTaperGraphMap (A.seedInnerHeight b k)) (Φ k) V) (w : List MixedLetter) :
    ∀ q ∈ V, (A.eps (A.base k) ^ 2) ^ w.length *
      A.seedInnerWord F w k (seedTaperGraphMap (A.seedInnerHeight b k) q) = A.seedInnerGraphWord b s Φ w k q := by
  have hε : A.eps (A.base k) ^ 2 ≠ 0 := pow_ne_zero 2 (A.eps_pos _).ne'
  induction w with
  | nil =>
    intro q hq
    rw [List.length_nil, pow_zero, one_mul]
    exact hΦ hq
  | cons l w ih =>
    -- The word is `ε^(-2 n)` times a function whose restriction is known.
    let n := w.length
    let F' : K → Lift → ℝ := fun k p ↦ (A.eps (A.base k) ^ 2) ^ n * A.seedInnerWord F w k p
    have hword (q : Lift) (hq : q ∈ V) :
        ContDiffAt ℝ ∞ (A.seedInnerWord F w k) (seedTaperGraphMap (A.seedInnerHeight b k) q) :=
      contDiffAt_seedInnerWord (p := seedTaperGraphMap (A.seedInnerHeight b k) q) (hVd hq).1.2 (hF q hq) w
    have hF' : ∀ q ∈ V, ContDiffAt ℝ ∞ (F' k) (seedTaperGraphMap (A.seedInnerHeight b k) q) := fun q hq ↦
      contDiffAt_const.mul (hword q hq)
    intro q hq
    have h₁ := letter_on_graph (F := F') (Φ := A.seedInnerGraphWord b s Φ w) hb hsp hs₂ hV hVd hF' ih l q hq
    have h₂ : A.seedInnerLetter l F' k (seedTaperGraphMap (A.seedInnerHeight b k) q) =
        (A.eps (A.base k) ^ 2) ^ n * A.seedInnerLetter l (A.seedInnerWord F w) k
          (seedTaperGraphMap (A.seedInnerHeight b k) q) := by
      have h₃ (d : Lift) : fderiv ℝ (F' k) (seedTaperGraphMap (A.seedInnerHeight b k) q) d =
          (A.eps (A.base k) ^ 2) ^ n * fderiv ℝ (A.seedInnerWord F w k) (seedTaperGraphMap (A.seedInnerHeight b k) q) d :=
        DFunLike.congr_fun ((((hword q hq).differentiableAt (by simp)).hasFDerivAt.const_mul _).fderiv) d
      rcases l with _ | j | j
      · exact h₃ _
      · change 2 * Real.pi * fderiv ℝ (F' k) _ _ = _ * (2 * Real.pi * _)
        rw [h₃, mul_left_comm]
        rfl
      · exact h₃ _
    rw [h₂] at h₁
    refine Eq.trans ?_ h₁
    rw [List.length_cons, pow_succ', mul_assoc]
    rfl

end SeedTaperAtlas

end NLW
