module

public import NLW.Acoustic.SeedTaperCover
public import NLW.Acoustic.BaseFamilySeedEstRadial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The interior approximation: the second taper

Corollary 4.4 and Section 6.1. The potential of the layer is tapered to zero between `r₁ + 1` and
`r₁ + 3`, where `r₁ = -M₁ log(1/ε)`. In every chart the result is a smooth function of the null
height, the chart position and the angles. The layer potential `ε⁴ R̂₀ H`, with `R̂₀` of (4.11), is
`O(ε^(4+l))` with its derivatives through order `m` in the scaled null coordinate if `M₁/sup Γ > m +
l`, under the hypotheses of `exists_seedPot_jet_le`. The bounds of the seed correction are in
`SeedTaperCorrection`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology RealInnerProductSpace

namespace NLW

open SlowProfile

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Cover" => Angles × ℝ × Space

variable {ι K : Type*} {A : SeedTaperAtlas ι K} {C : SeedTaperCoeff A}

/-- The potential of the second copy, divided by `R̂₀`: the left-tapered potential times the
interior taper at the radius `r₁`. -/
@[expose] def SeedTaperCoeff.seedPot (C : SeedTaperCoeff A) (w : K → Lift → ℝ) (r₁ : ι → ℝ) (k : K)
    (q : Lift) : ℝ := layerTaper (r₁ (A.base k)) q.1.1 * C.leftPot w k q

theorem SeedTaperCoeff.seedPot_good {w : K → Lift → ℝ} (hw : A.Good w) (r₁ : ι → ℝ) :
    A.Good (C.seedPot w r₁) := (A.taper_good r₁).mul (leftPot_good hw)

theorem SeedTaperCoeff.seedPot_eq_zero {w : K → Lift → ℝ} {r₁ : ι → ℝ} {k : K} {q : Lift}
    (hq : q.1.1 ∉ Icc (A.start k) (r₁ (A.base k) + 3)) : C.seedPot w r₁ k q = 0 := by
  rcases lt_or_ge q.1.1 (A.start k) with h | h
  · rw [seedPot, leftPot, layerLeftCutoff_eq_one h.le, sub_self, zero_mul, mul_zero]
  · have h1 : r₁ (A.base k) + 3 ≤ q.1.1 := by
      by_contra! h2
      exact hq ⟨h, h2.le⟩
    rw [seedPot, layerTaper_eq_zero h1, zero_mul]

namespace SeedTaperGraph

variable (g : SeedTaperGraph C)

/-- The function `ε^j R̂₀ H` on the graphs. For `j = 4` it is a layer potential. -/
@[expose] def trace (j : ℕ) (H : K → Lift → ℝ) (k : K) (q : Lift) : ℝ :=
  A.eps (A.base k) ^ j * (C.root k q * H k q)

variable {g}

theorem trace_good (j : ℕ) {H : K → Lift → ℝ} (hH : A.Good H) : A.Good (trace (C := C) j H) :=
  (SeedTaperAtlas.Good.eps_pow A j).mul (C.root_good.mul hH)

theorem height_neg (hd : ∀ k, ∀ q ∈ A.dom k, 1 / 2 ≤ 1 + A.eps (A.base k) * C.speed k q) (k : K)
    (q : Lift) (hq : q ∈ A.dom k) : seedTaperDir seedTaperNull g.height k q < 0 := by
  have h1 := g.dir_height seedTaperNull hq
  rw [g.speed_eq k q hq] at h1
  refine h1.trans_lt ?_
  have h2 := pow_pos (A.eps_pos (A.base k)) 2
  have h3 := hd k q hq
  exact mul_neg_of_pos_of_neg h2 (by linarith only [h3])

variable {H : K → Lift → ℝ} {r₂ : ι → ℝ}

/-- The layer potential as a function of the null height extends the potential
on the graphs, in both null coordinates. -/
theorem extends_chartLift
    (hd : ∀ k, ∀ q ∈ A.dom k, 1 / 2 ≤ 1 + A.eps (A.base k) * C.speed k q) (hH : A.Good H)
    (h₂ : ∀ i, r₂ i < A.hi) (hzero : ∀ k, ∀ q ∈ A.dom k,
      q.1.1 ∉ Icc (A.start k) (r₂ (A.base k)) → H k q = 0) (j : ℕ) :
    (∀ k, ∀ q ∈ A.dom k, ContDiffAt ℝ ∞ (A.chartLift g.height (trace (C := C) j H) k) (g.map k q) ∧
      A.chartLift g.height (trace (C := C) j H) k (g.map k q) = trace (C := C) j H k q) ∧
      g.ScaledTrace (fun k ↦ A.eps (A.base k) ^ j) H
        (A.scaledLift g.height (trace (C := C) j H)) := by
  have hB := g.height_good.reg
  have hneg := height_neg (g := g) hd
  have hsm {k : K} {p : Lift} (hp : p.1.2 ∈ A.disk k) :
      ContDiffAt ℝ ∞ (A.chartLift g.height (trace (C := C) j H) k) p :=
    (SeedTaperAtlas.contDiffAt_chartLift hB hneg (trace_good j hH).reg (A.start_mem k).1
      (h₂ (A.base k)) (fun q hq hq' ↦ by rw [trace, hzero k q hq hq', mul_zero, mul_zero]) hp).1
  have htr {k : K} {q : Lift} (hq : q ∈ A.dom k) :
      A.chartLift g.height (trace (C := C) j H) k (g.map k q) =
        A.eps (A.base k) ^ j * (C.root k q * H k q) :=
    SeedTaperAtlas.chartLift_graph hB hneg hq
  have hmap (k : K) (q : Lift) : (((1 + A.eps (A.base k) * (g.scaledMap k q).1.1,
      (g.scaledMap k q).1.2), (g.scaledMap k q).2) : Lift) = g.map k q := by
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    change 1 + A.eps (A.base k) * (A.eps (A.base k) * g.rise k q) =
      1 + A.eps (A.base k) ^ 2 * g.rise k q
    ring
  refine ⟨fun k q hq ↦ ⟨hsm hq.1.2, htr hq⟩, fun k q hq ↦ ?_, fun k q hq ↦ ?_⟩
  · have h1 : ContDiffAt ℝ ∞ (fun p : Lift ↦
        (((1 + A.eps (A.base k) * p.1.1, p.1.2), p.2) : Lift)) (g.scaledMap k q) := by fun_prop
    have h2 : ContDiffAt ℝ ∞ (A.chartLift g.height (trace (C := C) j H) k)
        ((1 + A.eps (A.base k) * (g.scaledMap k q).1.1, (g.scaledMap k q).1.2),
          (g.scaledMap k q).2) := hsm hq.1.2
    exact h2.comp (g.scaledMap k q) h1
  · rw [SeedTaperAtlas.scaledLift, hmap]
    exact htr hq

/-- Every point of a chart either lies on a graph at a radius in the support of
the potential, or the layer potential vanishes near it. -/
theorem scaledLift_dichotomy
    (hd : ∀ k, ∀ q ∈ A.dom k, 1 / 2 ≤ 1 + A.eps (A.base k) * C.speed k q) (hH : A.Good H)
    (h₂ : ∀ i, r₂ i < A.hi) (hzero : ∀ k, ∀ q ∈ A.dom k,
      q.1.1 ∉ Icc (A.start k) (r₂ (A.base k)) → H k q = 0) (j : ℕ) {k : K} {p : Lift}
    (hp : p.1.2 ∈ A.disk k) :
    ContDiffAt ℝ ∞ (A.scaledLift g.height (trace (C := C) j H) k) p ∧
    ((∃ q ∈ A.dom k, g.scaledMap k q = p ∧ q.1.1 ≤ r₂ (A.base k)) ∨
      A.scaledLift g.height (trace (C := C) j H) k =ᶠ[𝓝 p] fun _ ↦ 0) := by
  have he := (A.eps_pos (A.base k)).ne'
  have h1 : ContDiffAt ℝ ∞ (fun p : Lift ↦
      (((1 + A.eps (A.base k) * p.1.1, p.1.2), p.2) : Lift)) p := by fun_prop
  have h2 := SeedTaperAtlas.contDiffAt_chartLift (A := A) g.height_good.reg (height_neg (g := g) hd)
    (trace_good (C := C) j hH).reg (k := k) (r₂ := r₂ (A.base k)) (A.start_mem k).1 (h₂ (A.base k))
    (fun q hq hq' ↦ by rw [trace, hzero k q hq hq', mul_zero, mul_zero])
    (p := ((1 + A.eps (A.base k) * p.1.1, p.1.2), p.2)) hp
  refine ⟨h2.1.comp p h1, ?_⟩
  by_cases hx : ∃ r ∈ Icc (A.start k) (r₂ (A.base k)),
      g.height k ((r, p.1.2), p.2) = 1 + A.eps (A.base k) * p.1.1
  · left
    obtain ⟨r, hr, hx⟩ := hx
    refine ⟨((r, p.1.2), p.2), ⟨⟨⟨(A.start_mem k).1.trans_le hr.1, hr.2.trans_lt (h₂ _)⟩, hp⟩,
      mem_univ _⟩, Prod.ext (Prod.ext ?_ rfl) rfl, hr.2⟩
    change A.eps (A.base k) * g.rise k ((r, p.1.2), p.2) = p.1.1
    change 1 + A.eps (A.base k) ^ 2 * g.rise k ((r, p.1.2), p.2) =
      1 + A.eps (A.base k) * p.1.1 at hx
    apply mul_left_cancel₀ he
    linear_combination hx
  · right
    have h3 := h2.2 fun r hr he' ↦ hx ⟨r, hr, he'⟩
    exact h1.continuousAt.eventually h3

/-- The derivatives of a function with the weight of the leading velocity,
which is supported at radii where the leading velocity is at most `ε^p`. -/
theorem exists_trace_jet_le
    (hd : ∀ k, ∀ q ∈ A.dom k, 1 / 2 ≤ 1 + A.eps (A.base k) * C.speed k q) (hH : A.Good H)
    (h₂ : ∀ i, r₂ i < A.hi) (hzero : ∀ k, ∀ q ∈ A.dom k,
      q.1.1 ∉ Icc (A.start k) (r₂ (A.base k)) → H k q = 0) {p : ℝ}
    (hsmall : ∀ b : ℕ, ∃ c > (0 : ℝ), ∀ k, ∀ q ∈ A.dom k, q.1.1 ≤ r₂ (A.base k) →
      C.root k q * A.wt q ^ b ≤ c * A.eps (A.base k) ^ p) (m : ℕ) :
    ∃ c ≥ (0 : ℝ), ∀ (j : ℕ) (k : K) (z : Lift), z.1.2 ∈ A.disk k →
      ContDiffAt ℝ ∞ (A.scaledLift g.height (trace (C := C) j H) k) z ∧
        LayerMovingJetLE m z (A.scaledLift g.height (trace (C := C) j H) k)
          (c * (A.eps (A.base k) ^ j * (A.eps (A.base k))⁻¹ ^ m * A.eps (A.base k) ^ p)) := by
  obtain ⟨M, hM, b, hjet⟩ := exists_scaledTrace_jet (g := g) hd hH.1 m
  obtain ⟨c, hc, hsm⟩ := hsmall b
  refine ⟨M * c, by positivity, fun j k z hz ↦ ?_⟩
  have he := A.eps_pos (A.base k)
  have hp : 0 ≤ A.eps (A.base k) ^ p := Real.rpow_nonneg he.le _
  obtain ⟨hs, h | h⟩ := scaledLift_dichotomy (g := g) hd hH h₂ hzero j hz
  · refine ⟨hs, ?_⟩
    obtain ⟨q, hq, rfl, hqr⟩ := h
    refine (hjet _ _ (extends_chartLift (g := g) hd hH h₂ hzero j).2 k q hq).seedTaper_mono_right ?_
    rw [abs_of_pos (pow_pos he j), mul_assoc M]
    refine mul_le_mul_of_nonneg_left ?_ hM
    refine (mul_le_mul_of_nonneg_left (hsm k q hq hqr) (by positivity)).trans_eq ?_
    ring
  · exact ⟨hs, (seedTaper_jetLE_zero.seedTaper_congr_near h).seedTaper_mono_right (by positivity)⟩

/-- Corollary 4.4: the layer potential tapered at `r₁ = -M₁ log(1/ε)` is `O(ε^(4+l))` with all
derivatives through order `m` in the scaled null coordinate, the chart position and the angles, at
every point of every chart, if `m + l < M₁/sup Γ`. -/
theorem exists_seedPot_jet_le
    (hd : ∀ k, ∀ q ∈ A.dom k, 1 / 2 ≤ 1 + A.eps (A.base k) * C.speed k q) {w : K → Lift → ℝ}
    (hw : A.Good w) {r₁ : ι → ℝ} {D M₁ l : ℝ} (hD : 0 < D) (hM₁ : 0 < M₁) (hl : 0 ≤ l)
    (hΓ : ∀ k, ∀ q ∈ A.dom k, C.gap k q ≤ D) (hr₁ : ∀ i, r₁ i = -M₁ * Real.log (A.eps i)⁻¹)
    (hhi : 3 < A.hi) (m : ℕ) (hm : m + l < M₁ / D) :
    ∃ c ≥ (0 : ℝ), ∀ k, ∀ p : Lift, p.1.2 ∈ A.disk k →
      ContDiffAt ℝ ∞ (A.scaledLift g.height (trace (C := C) 4 (C.seedPot w r₁)) k) p ∧
        LayerMovingJetLE m p (A.scaledLift g.height (trace (C := C) 4 (C.seedPot w r₁)) k)
          (c * A.eps (A.base k) ^ (4 + l)) := by
  have hr₁' (i : ι) : r₁ i ≤ 0 := by
    rw [hr₁, neg_mul, neg_nonpos]
    exact mul_nonneg hM₁.le (Real.log_nonneg ((one_le_inv₀ (A.eps_pos i)).2 (A.eps_le_one i)))
  obtain ⟨c, hc, h⟩ := exists_trace_jet_le (g := g) hd (SeedTaperCoeff.seedPot_good (C := C) hw r₁)
    (r₂ := fun i ↦ r₁ i + 3) (fun i ↦ by linarith only [hr₁' i, hhi])
    (fun k q _ hq' ↦ SeedTaperCoeff.seedPot_eq_zero hq') (p := m + l) (fun b ↦ by
      obtain ⟨c, hc, hsmall⟩ := C.gap_prop.exists_root_mul_wt_le_rpow hD hΓ hM₁
        (p := m + l) (add_nonneg (Nat.cast_nonneg m) hl) hm (c := 3) zero_le_three b
      refine ⟨c, hc, fun k q hq hqr ↦ hsmall (A.eps_pos _) (A.eps_le_one _) k q hq ?_⟩
      rw [← hr₁]
      exact hqr) m
  refine ⟨c, hc, fun k p hp ↦ ⟨(h 4 k p hp).1, (h 4 k p hp).2.seedTaper_mono_right (le_of_eq ?_)⟩⟩
  have he := A.eps_pos (A.base k)
  have h2 : A.eps (A.base k) ^ ((m : ℝ) + l) = A.eps (A.base k) ^ m * A.eps (A.base k) ^ l := by
    rw [Real.rpow_add he, Real.rpow_natCast]
  have h3 : A.eps (A.base k) ^ ((4 : ℝ) + l) = A.eps (A.base k) ^ 4 * A.eps (A.base k) ^ l := by
    rw [Real.rpow_add he]
    norm_cast
  rw [h2, h3, inv_pow]
  have h4 : A.eps (A.base k) ^ m ≠ 0 := (pow_pos he m).ne'
  field_simp

end SeedTaperGraph

end NLW
