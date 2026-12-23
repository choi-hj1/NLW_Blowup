module

public import NLW.Acoustic.SeedTaperWeight
import all NLW.Angular.LayerTaper
import all NLW.Angular.LayerLogEndpoint
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The taper at the left end of the layer

Proposition 4.3: the potential of the finite expansion is tapered to zero over unit length at the
left end of the logarithmic interval, and the velocity is recovered by differentiation. On the right
of the taper the residual of the layer equation is that of the expansion. In the taper it is at most
`R̂₀/ε` times a function of the class, with `R̂₀` of (4.11).
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

open SlowProfile

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Plane" => Fin 3 × Fin 3

/-- A smooth function which is constant on both sides of a bounded interval has
bounded derivatives. -/
theorem exists_seedTaper_iteratedDeriv_le_of_eventually_const {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {a b c d : ℝ} (hl : ∀ r < a, φ r = c) (hr : ∀ r > b, φ r = d) (n : ℕ) :
    ∃ C : ℝ, ∀ r, |iteratedDeriv n φ r| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b)
    ((hφ.continuous_iteratedDeriv n (by simp)).continuousOn)
  have hconst (x r : ℝ) : |iteratedDeriv n (fun _ : ℝ ↦ x) r| ≤ |x| := by
    rw [iteratedDeriv_const]
    split_ifs
    · exact le_rfl
    · rw [abs_zero]
      exact abs_nonneg x
  refine ⟨max C (max |c| |d|), fun r ↦ ?_⟩
  rcases lt_or_ge r a with h1 | h1
  · have he : EqOn φ (fun _ ↦ c) (Iio a) := hl
    rw [he.iteratedDeriv_of_isOpen isOpen_Iio n h1]
    exact (hconst c r).trans ((le_max_left _ _).trans (le_max_right _ _))
  · rcases le_or_gt r b with h2 | h2
    · exact (hC r ⟨h1, h2⟩).trans (le_max_left _ _)
    · have he : EqOn φ (fun _ ↦ d) (Ioi b) := hr
      rw [he.iteratedDeriv_of_isOpen isOpen_Ioi n h2]
      exact (hconst d r).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem seedTaper_leftCutoff_translate (r₀ r : ℝ) :
    layerLeftCutoff r₀ r = layerLeftCutoff 0 (r - r₀) := by
  unfold layerLeftCutoff
  exact congrArg Real.smoothTransition (by ring)

theorem seedTaper_taper_translate (r₁ r : ℝ) : layerTaper r₁ r = layerTaper 0 (r - r₁) := by
  unfold layerTaper
  exact congrArg Real.smoothTransition (by ring)

namespace SeedTaperAtlas

variable {ι K : Type*} (A : SeedTaperAtlas ι K)

/-- The left cutoffs at radii depending on the parameters. -/
theorem leftCutoff_good (s : ι → ℝ) :
    A.Good fun k q ↦ layerLeftCutoff (s (A.base k)) q.1.1 := by
  refine (Good.translate A (contDiff_layerLeftCutoff 0)
    (exists_seedTaper_iteratedDeriv_le_of_eventually_const (contDiff_layerLeftCutoff 0)
      (a := 0) (b := 1)
      (fun r hr ↦ layerLeftCutoff_eq_one hr.le) fun r hr ↦ layerLeftCutoff_eq_zero
        (by linarith only [hr])) s).congr fun k q _ ↦ seedTaper_leftCutoff_translate _ _

/-- The interior tapers at radii depending on the parameters. -/
theorem taper_good (s : ι → ℝ) : A.Good fun k q ↦ layerTaper (s (A.base k)) q.1.1 := by
  refine (Good.translate A (contDiff_layerTaper 0)
    (exists_seedTaper_iteratedDeriv_le_of_eventually_const (contDiff_layerTaper 0) (a := 1) (b := 3)
      (fun r hr ↦ layerTaper_eq_one (by linarith only [hr])) fun r hr ↦ layerTaper_eq_zero
        (by linarith only [hr])) s).congr fun k q _ ↦ seedTaper_taper_translate _ _

theorem start_eq (k : K) : A.start k = A.left (A.base k) + 1 := by
  rw [SeedTaperWindow.start, A.lo_eq]

/-- Families defined separately for two sets of parameters. -/
theorem Good.ite {A : SeedTaperAtlas ι K} {F G : K → Lift → ℝ} (hF : A.Good F) (hG : A.Good G)
    (s : ι → Prop) [DecidablePred s] :
    A.Good fun k q ↦ if s (A.base k) then F k q else G k q := by
  have h1 (p : ι → Prop) [DecidablePred p] : A.Good fun k _ ↦ if p (A.base k) then (1 : ℝ) else 0 :=
    ⟨seedTaperClass_const (C := 1) fun k ↦ by split_ifs <;> simp,
      A.global_const fun i ↦ if p i then (1 : ℝ) else 0⟩
  refine (((h1 s).mul hF).add ((h1 fun i ↦ ¬ s i).mul hG)).congr fun k q _ ↦ ?_
  by_cases hs : s (A.base k) <;> simp [hs]

/-- Equality near one point of a chart is preserved by the scaled rotations. -/
theorem rot_eventuallyEq {F G : K → Lift → ℝ} {k : K} {q : Lift} (h : F k =ᶠ[𝓝 q] G k)
    (a : Plane) : A.rot a F k =ᶠ[𝓝 q] A.rot a G k := by
  filter_upwards [h.eventuallyEq_nhds] with p hp
  exact DFunLike.congr_fun hp.fderiv_eq _

end SeedTaperAtlas

namespace SeedTaperCoeff

variable {ι K : Type*} {A : SeedTaperAtlas ι K} (C : SeedTaperCoeff A)

/-- The potential of the expansion, tapered at the left end, divided by `R̂₀`. -/
@[expose] def leftPot (w : K → Lift → ℝ) (k : K) (q : Lift) : ℝ :=
  (1 - layerLeftCutoff (A.start k) q.1.1) * C.pot w k q

variable {C} {w f f' H H' : K → Lift → ℝ}

theorem leftPot_good (hw : A.Good w) : A.Good (C.leftPot w) :=
  ((SeedTaperAtlas.Good.const A 1).sub ((A.leftCutoff_good fun i ↦ A.left i + 1).congr
    fun k q _ ↦ by rw [A.start_eq])).mul (pot_good hw)

/-- The velocity of the potential of the expansion. -/
theorem vel_pot (hd : ∀ k, ∀ q ∈ A.dom k, 1 / 2 ≤ 1 + A.eps (A.base k) * C.speed k q)
    (hw : A.Good w) (k : K) : EqOn (C.vel (C.pot w) k) (A.one w k) (A.dom k) := by
  intro q hq
  have hP := ((SeedTaperAtlas.Good.const A (1 / 2)).mul C.speed_one_good).mul hw.one
  have h1 := hP.reg.dir_radial_root_mul_tail C.gap_prop hq
  have h2 := dir_null_root_mul (C := C) (pot_good (C := C) hw) hq
  have h3 : C.rate k q * C.pot w k q + seedTaperDir seedTaperNull (C.pot w) k q =
      1 / 2 * (1 + A.eps (A.base k) * C.speed k q) * A.one w k q :=
    mul_left_cancel₀ (C.gap_prop.root_pos hq).ne' (h2.symm.trans h1)
  have h4 : 1 + A.eps (A.base k) * C.speed k q ≠ 0 :=
    ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hd k q hq)).ne'
  rw [vel, h3]
  field_simp

/-- The residual of the layer equation depends on germs. -/
theorem raw_congr {k : K} {q : Lift} (hf : f k =ᶠ[𝓝 q] f' k) (hH : H k =ᶠ[𝓝 q] H' k) :
    C.raw f H k q = C.raw f' H' k q := by
  have h1 (d : Lift) : seedTaperDir d f k q = seedTaperDir d f' k q :=
    DFunLike.congr_fun hf.fderiv_eq d
  have ht {F G : K → Lift → ℝ} {p : Lift} (h : F k =ᶠ[𝓝 p] G k) (a : Plane) :
      C.twist a F k =ᶠ[𝓝 p] C.twist a G k := by
    filter_upwards [A.rot_eventuallyEq h a, h] with p' h2 h3
    simp only [twist, h2, h3]
  have h2 : C.pair f k q = C.pair f' k q := congrArg (1 / 2 * ·)
    (Finset.sum_congr rfl fun a _ ↦ congrArg (_ * ·) (ht hf a).self_of_nhds)
  have h3 : C.lap H k q = C.lap H' k q := congrArg (1 / 2 * ·)
    (Finset.sum_congr rfl fun a _ ↦ (ht (ht hH a) a).self_of_nhds)
  simp only [raw, dens, h1, h2, h3, hf.self_of_nhds]

/-- For the expansion the two forms of the residual agree. -/
theorem raw_one_pot (hw : A.Good w) {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    C.raw (A.one w) (C.pot w) k q = C.res w k q := by
  have h1 (d : Lift) : seedTaperDir d (A.one w) k q =
      A.eps (A.base k) * seedTaperDir d w k q := by
    have h2 := seedTaperDir_add (SeedTaperAtlas.Good.const A 1).reg
      ((SeedTaperAtlas.Good.eps A).mul hw).reg d hq
    rw [seedTaperDir_const (fun _ ↦ 1), zero_add,
      seedTaperDir_const_mul hw.reg (fun k ↦ A.eps (A.base k)) d hq] at h2
    exact h2
  have he := (A.eps_pos (A.base k)).ne'
  simp only [raw, res, dens, den, h1, inv_mul_cancel_left₀ he]
  rfl

/-- To the right of the left taper the residual is that of the expansion. -/
theorem raw_leftPot_eq (hd : ∀ k, ∀ q ∈ A.dom k, 1 / 2 ≤ 1 + A.eps (A.base k) * C.speed k q)
    (hw : A.Good w) {k : K} {q : Lift} (hq : q ∈ A.dom k) (hr : A.start k + 1 < q.1.1) :
    C.raw (C.vel (C.leftPot w)) (C.leftPot w) k q = C.res w k q := by
  have h0 : ∀ᶠ p : Lift in 𝓝 q, p ∈ A.dom k := (A.isOpen_dom k).mem_nhds hq
  have h1 : ∀ᶠ p : Lift in 𝓝 q, p ∈ A.dom k ∧ A.start k + 1 < p.1.1 :=
    h0.and ((continuous_fst.fst).continuousAt.eventually (lt_mem_nhds hr))
  have h2 : C.leftPot w k =ᶠ[𝓝 q] C.pot w k := by
    filter_upwards [h1] with p hp
    rw [leftPot, layerLeftCutoff_eq_zero hp.2.le, sub_zero, one_mul]
  have h3 : C.vel (C.leftPot w) k =ᶠ[𝓝 q] A.one w k := by
    filter_upwards [h1, h2.eventuallyEq_nhds] with p hp hp'
    refine Eq.trans ?_ (vel_pot hd hw k hp.1)
    have h4 : seedTaperDir seedTaperNull (C.leftPot w) k p =
        seedTaperDir seedTaperNull (C.pot w) k p := DFunLike.congr_fun hp'.fderiv_eq _
    simp only [vel, h4, hp'.self_of_nhds]
  rw [raw_congr h3 h2, raw_one_pot hw hq]

theorem dens_good (hf : A.Good f) : A.Good (C.dens f) := by
  have hV := (SeedTaperAtlas.Good.const A 1).add
    ((SeedTaperAtlas.Good.eps A).mul C.velocity_good)
  exact hV.mul (hV.sub ((SeedTaperAtlas.Good.eps_pow A 2).mul (C.root_good.mul hf)))

/-- The residual of any layer potential is `1/ε` times a function of the class. -/
theorem eps_mul_raw_good (hf : A.Good f) (hH : A.Good H) :
    A.Good fun k q ↦ A.eps (A.base k) * C.raw f H k q := by
  have hc := SeedTaperAtlas.Good.const A
  have he := SeedTaperAtlas.Good.eps A
  have hD := dens_good (C := C) hf
  have hS := C.speed_one_good
  refine ((((he.mul (((hD.mul (C.gap_good.add (he.mul C.tilt_good))).add
    (C.root_good.mul hf)).mul ((C.rate_good.mul hf).add hf.dirR))).add
    ((hS.mul hD).mul (hf.dirT.sub (he.mul ((hc (1 / 2)).mul (pair_good (C := C) hf)))))).sub
    (he.mul (((hc (1 / 2)).mul (hS.mul hD)).mul (lap_good (C := C) hH)))).add
    (he.mul ((hS.mul ((hD.mul (C.charge_good.add (he.mul C.curvature_good))).add
      (((hc (-1)).add C.charge_good).add (he.mul C.slope_good)))).mul hf))).congr fun k q _ ↦ ?_
  have h1 : A.eps (A.base k) * (A.eps (A.base k))⁻¹ = 1 :=
    mul_inv_cancel₀ (A.eps_pos (A.base k)).ne'
  simp only [raw]
  change _ = A.eps (A.base k) * ((C.dens f k q * (C.gap k q + A.eps (A.base k) * C.tilt k q) +
    C.root k q * f k q) * (C.rate k q * f k q + seedTaperDir seedTaperNull f k q)) + _ - _ + _
  linear_combination (1 + A.eps (A.base k) * C.speed k q) * C.dens f k q *
    seedTaperDir (seedTaperTimeDir A.time) f k q * h1

end SeedTaperCoeff

end NLW
