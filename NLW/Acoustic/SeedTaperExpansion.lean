module

public import NLW.Acoustic.SeedTaperStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The layer to every order in `ε`

Proposition 4.3. Starting from the logarithmic profile, each step removes the part of the residual
with nonzero angular frequency by the inverse of the time derivative, and the mean at the next order
by the ordinary differential equation in the radius. After `n` steps the residual is `ε^n` times a
function of the class, on the logarithmic interval and the whole sphere. The bounds of the class may
grow like a power of `1 + |r|`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Plane" => Fin 3 × Fin 3

section Mean

variable {K : Type*} {W : SeedTaperWindow K} {F G : K → Lift → ℝ}

theorem SeedTaperReg.continuous_angles (h : SeedTaperReg W F) {k : K} {q : Lift}
    (hq : q ∈ W.dom k) : Continuous fun α : Angles ↦ F k (q.1, α) := by
  rw [continuous_iff_continuousAt]
  intro α
  exact (h.contDiffAt (q := (q.1, α)) ⟨hq.1, mem_univ _⟩).continuousAt.comp
    (f := fun α : Angles ↦ (q.1, α)) (by fun_prop)

theorem seedTaperMean_sub (hF : SeedTaperReg W F) (hG : SeedTaperReg W G) {k : K} {q : Lift}
    (hq : q ∈ W.dom k) : seedTaperMean (fun k q ↦ F k q - G k q) k q =
      seedTaperMean F k q - seedTaperMean G k q :=
  angularMean_sub (hF.continuous_angles hq) (hG.continuous_angles hq)

theorem seedTaperMean_add (hF : SeedTaperReg W F) (hG : SeedTaperReg W G) {k : K} {q : Lift}
    (hq : q ∈ W.dom k) : seedTaperMean (fun k q ↦ F k q + G k q) k q =
      seedTaperMean F k q + seedTaperMean G k q :=
  angularMean_add (hF.continuous_angles hq) (hG.continuous_angles hq)

theorem seedTaperMean_slow_mul (hF : SeedTaperSlow W F) (G : K → Lift → ℝ) {k : K} {q : Lift}
    (hq : q ∈ W.dom k) : seedTaperMean (fun k q ↦ F k q * G k q) k q =
      F k q * seedTaperMean G k q := by
  have h1 : (fun α ↦ F k (q.1, α) * G k (q.1, α)) = fun α ↦ F k q * G k (q.1, α) :=
    funext fun α ↦ congrArg (· * _) (hF k q.1 hq.1 α q.2)
  exact (congrArg angularMean h1).trans (angularMean_const_mul _ _)

theorem seedTaperMean_mean (F : K → Lift → ℝ) (k : K) (q : Lift) :
    seedTaperMean (seedTaperMean F) k q = seedTaperMean F k q :=
  angularMean_const (angularMean fun α ↦ F k (q.1, α))

end Mean

namespace SeedTaperCoeff

variable {ι K : Type*} {A : SeedTaperAtlas ι K} {C : SeedTaperCoeff A} {F G w s : K → Lift → ℝ}

/-- The slow part of a twisted rotation. -/
private def slowTwist (C : SeedTaperCoeff A) (a : Plane) (F : K → Lift → ℝ) (k : K) (q : Lift) :
    ℝ := A.slowRot a F k q + C.drift a k q * F k q

private theorem slowTwist_good (hF : A.Good F) (hs : SeedTaperSlow A.toSeedTaperWindow F)
    (a : Plane) : A.Good (slowTwist C a F) := (hF.slowRot hs a).add ((C.drift_good a).mul hF)

private theorem twist_slow (hF : A.Good F) (hs : SeedTaperSlow A.toSeedTaperWindow F) (a : Plane)
    (k : K) : EqOn (C.twist a F k) (fun q ↦ A.eps (A.base k) * slowTwist C a F k q)
      (A.dom k) := by
  intro q hq
  simp only [twist, slowTwist, SeedTaperAtlas.rot_eq_of_slow hs hF.reg a hq]
  ring

/-- On functions without angular dependence the scaled Laplacian gains `ε`. -/
theorem exists_lap_slow (hF : A.Good F) (hs : SeedTaperSlow A.toSeedTaperWindow F) :
    ∃ E, A.Good E ∧ ∀ k, ∀ q ∈ A.dom k, C.lap F k q = A.eps (A.base k) * E k q := by
  refine ⟨fun k q ↦ 1 / 2 * ∑ a, C.twist a (slowTwist C a F) k q,
    (SeedTaperAtlas.Good.const A (1 / 2)).mul (SeedTaperAtlas.Good.sum _ fun a _ ↦
      twist_good (slowTwist_good hF hs a) a), fun k q hq ↦ ?_⟩
  have h1 (a : Plane) : C.twist a (C.twist a F) k q =
      A.eps (A.base k) * C.twist a (slowTwist C a F) k q := by
    rw [twist_congr (twist_slow hF hs a) a k hq]
    simp only [twist, SeedTaperAtlas.rot_const_mul (slowTwist_good hF hs a).reg
      (fun k ↦ A.eps (A.base k)) a hq]
    ring
  simp only [lap, h1, ← Finset.mul_sum]
  ring

/-- On functions without angular dependence the pairing gains `ε`. -/
theorem exists_pair_slow (hF : A.Good F) (hs : SeedTaperSlow A.toSeedTaperWindow F) :
    ∃ E, A.Good E ∧ ∀ k, ∀ q ∈ A.dom k, C.pair F k q = A.eps (A.base k) * E k q := by
  refine ⟨fun k q ↦ 1 / 2 * ∑ a, C.transport a k q * slowTwist C a F k q,
    (SeedTaperAtlas.Good.const A (1 / 2)).mul (SeedTaperAtlas.Good.sum _ fun a _ ↦
      (C.transport_good a).mul (slowTwist_good hF hs a)), fun k q hq ↦ ?_⟩
  have h1 (a : Plane) : C.transport a k q * C.twist a F k q =
      A.eps (A.base k) * (C.transport a k q * slowTwist C a F k q) := by
    rw [twist_slow hF hs a k hq]
    ring
  simp only [pair, h1, ← Finset.mul_sum]
  ring

/-- The potential of a function without angular dependence is slow up to `ε`. -/
theorem exists_lap_halfPot_slow (hF : A.Good F) (hs : SeedTaperSlow A.toSeedTaperWindow F) :
    ∃ E, A.Good E ∧ ∀ k, ∀ q ∈ A.dom k, C.lap (C.halfPot F) k q = A.eps (A.base k) * E k q := by
  have hh := SeedTaperAtlas.Good.const A (1 / 2)
  have hF' := hh.mul hF
  have hG' := hh.mul (C.speed_good.mul hF)
  have hslow : SeedTaperSlow A.toSeedTaperWindow fun k q ↦ 1 / 2 * F k q :=
    hs.comp₂ hs fun a _ ↦ 1 / 2 * a
  obtain ⟨E, hE, he⟩ := exists_lap_slow (C := C) (C.tail_good hF') (hslow.tail C.gap_prop)
  refine ⟨_, hE.add (lap_good (C := C) (C.tail_good hG')), fun k q hq ↦ ?_⟩
  have h1 (k : K) : EqOn (C.halfPot F k) (fun q ↦
      seedTaperTail A.toSeedTaperWindow C.gap (fun k q ↦ 1 / 2 * F k q) k q +
        A.eps (A.base k) ^ 1 * seedTaperTail A.toSeedTaperWindow C.gap
          (fun k q ↦ 1 / 2 * (C.speed k q * F k q)) k q) (A.dom k) := by
    intro q hq
    refine Eq.trans ?_ (tail_add_mul (C := C) hF' hG' 1 k hq)
    refine tail_congr (C := C) (fun k q _ ↦ ?_) k hq
    rw [pow_one]
    ring
  rw [lap_congr h1 k hq, lap_add_mul (C.tail_good hF') (C.tail_good hG') 1 k hq]
  beta_reduce
  rw [he k q hq, pow_one]
  ring

/-- The linear expression of the next order is additive. -/
theorem first_add (hF : A.Good F) (hG : A.Good G) {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    C.first (fun k q ↦ F k q + G k q) k q = C.first F k q + C.first G k q := by
  have h0 (H : K → Lift → ℝ) (k : K) (q : Lift) : A.eps (A.base k) ^ 0 * H k q = H k q := by
    rw [pow_zero, one_mul]
  have h1 := pair_add_mul (C := C) hF hG 0 k hq
  have hP := (SeedTaperAtlas.Good.const A (1 / 2)).mul C.speed_one_good
  have h2 (k : K) : EqOn (C.halfPot (fun k q ↦ F k q + G k q) k)
      (fun q ↦ C.halfPot F k q + A.eps (A.base k) ^ 0 * C.halfPot G k q) (A.dom k) := by
    intro q hq
    refine Eq.trans ?_ (tail_add_mul (C := C) (hP.mul hF) (hP.mul hG) 0 k hq)
    refine tail_congr (C := C) (fun k q _ ↦ ?_) k hq
    rw [pow_zero, one_mul, mul_add]
  have h3 := (lap_congr (C := C) h2 k hq).trans
    (lap_add_mul (halfPot_good hF) (halfPot_good hG) 0 k hq)
  simp only [h0] at h1 h3
  simp only [first, h1, h3, seedTaperDir_add hF.reg hG.reg _ hq]
  ring

/-- For the solution of the mean equation the linear expression is the right side, up to the charge
term and to `ε` (Section 4.2). -/
theorem exists_first_mean {g : K → Lift → ℝ} (hg : A.Good g)
    (hs : SeedTaperSlow A.toSeedTaperWindow g) :
    let b := fun k q ↦ C.rate k q * seedTaperPrim g k q
    A.Good b ∧ SeedTaperSlow A.toSeedTaperWindow b ∧
    ∃ E, A.Good E ∧ ∀ k, ∀ q ∈ A.dom k,
      C.first b k q = g k q + 2 * (b k q * C.charge k q) + A.eps (A.base k) * E k q := by
  intro b
  have hb : A.Good b := C.rate_good.mul hg.prim
  have hbs : SeedTaperSlow A.toSeedTaperWindow b := C.gap_prop.slow_rate.comp₂ hs.prim (· * ·)
  obtain ⟨E₁, hE₁, h1⟩ := exists_pair_slow (C := C) hb hbs
  obtain ⟨E₂, hE₂, h2⟩ := exists_lap_halfPot_slow (C := C) hb hbs
  have hh := SeedTaperAtlas.Good.const A (-(1 / 2))
  refine ⟨hb, hbs, _, hh.mul (hE₁.add hE₂), fun k q hq ↦ ?_⟩
  have h3 : seedTaperDir (seedTaperTimeDir A.time) b k q = 0 := hbs.dir_fast hb.reg _ hq
  have h4 : seedTaperDir ((1, 0), 0) b k q =
      -(C.root k q * C.rate k q * (C.rate k q * C.rate k q)) * seedTaperPrim g k q +
        C.rate k q * g k q := by
    have h5 := seedTaperDir_mul C.rate_good.reg hg.prim.reg ((1, 0), 0) hq
    have h6 := C.gap_prop.dir_radial_rate hq
    rw [hg.reg.dir_radial_prim hq] at h5
    refine h5.trans ?_
    exact congrArg (fun a ↦ a * seedTaperPrim g k q + C.rate k q * g k q) h6
  have h7 : (C.gap k q + C.root k q) * C.rate k q = 1 := C.gap_prop.rate_mul hq
  simp only [first, h1 k q hq, h2 k q hq, h3, h4]
  change (C.gap k q + C.root k q) * (C.rate k q * (C.rate k q * seedTaperPrim g k q) +
    (-(C.root k q * C.rate k q * (C.rate k q * C.rate k q)) * seedTaperPrim g k q +
      C.rate k q * g k q)) + C.root k q * C.rate k q * (C.rate k q * seedTaperPrim g k q) + _ - _ -
        _ + (-1 + 2 * C.charge k q) * (C.rate k q * seedTaperPrim g k q) =
    g k q + 2 * (C.rate k q * seedTaperPrim g k q * C.charge k q) + _
  linear_combination (C.rate k q * seedTaperPrim g k q + g k q -
    C.root k q * (C.rate k q * C.rate k q) * seedTaperPrim g k q) * h7

/-- The residual of the logarithmic profile (Section 4.2). -/
theorem exists_res_zero : ∃ E, A.Good E ∧ ∀ k, ∀ q ∈ A.dom k,
    C.res (fun _ _ ↦ 0) k q = 2 * C.charge k q + A.eps (A.base k) * E k q := by
  have hc := SeedTaperAtlas.Good.const A
  have he := SeedTaperAtlas.Good.eps A
  have h0 := hc 0
  have hone : A.Good fun _ _ ↦ (1 : ℝ) := hc 1
  have hslow : SeedTaperSlow A.toSeedTaperWindow fun (_ : K) (_ : Lift) ↦ (1 : ℝ) :=
    fun _ _ _ _ _ ↦ rfl
  obtain ⟨E₁, hE₁, h1⟩ := exists_pair_slow (C := C) hone hslow
  obtain ⟨E₂, hE₂, h2⟩ := exists_lap_halfPot_slow (C := C) hone hslow
  have hv := C.velocity_good
  have hV := (hc 1).add (he.mul hv)
  have hm := ((hc 2).mul hv).add (he.mul ((hv.mul hv).sub (hV.mul C.root_good)))
  have hS := C.speed_one_good
  have hden := (hc 1).add (he.mul hm)
  have hQ := C.charge_good.add (he.mul C.curvature_good)
  refine ⟨_, ((((hm.mul (C.gap_good.add (he.mul C.tilt_good))).add C.tilt_good).mul
    C.rate_good).add ((hS.mul hden).mul ((hc (-(1 / 2))).mul (hE₁.add hE₂)))).add
      (((C.curvature_good.add C.slope_good).add (hm.mul hQ)).add
        (C.speed_good.mul ((hden.mul hQ).add
          (((hc (-1)).add C.charge_good).add (he.mul C.slope_good))))), fun k q hq ↦ ?_⟩
  have hw : A.one (fun _ _ ↦ (0 : ℝ)) = fun _ _ ↦ (1 : ℝ) := by
    funext k q
    simp only [SeedTaperAtlas.one, mul_zero, add_zero]
  have hp : C.pot (fun _ _ ↦ (0 : ℝ)) = C.halfPot fun _ _ ↦ 1 := by
    simp only [pot, halfPot, hw]
  have hd (d : Lift) : seedTaperDir d (fun (_ : K) (_ : Lift) ↦ (0 : ℝ)) k q = 0 :=
    seedTaperDir_const (fun _ ↦ 0) d k q
  have h7 : (C.gap k q + C.root k q) * C.rate k q = 1 := C.gap_prop.rate_mul hq
  simp only [res, den, hw, hp, hd, h1 k q hq, h2 k q hq]
  linear_combination h7

/-- The recursion in the proof of Proposition 4.3, for a layer equation whose coefficients are given
as a `SeedTaperCoeff`: for every order `n` there is a relative velocity in the algebra of the layer
such that the residual of the layer equation is `ε^n (N + ε E)` with `N` of angular mean zero. The
bounds of the coefficients are part of the hypothesis on `C`. -/
theorem exists_res_eq (C : SeedTaperCoeff A) (n : ℕ) :
    ∃ w N E, A.Good w ∧ A.Good N ∧ A.Good E ∧ (∀ k, ∀ q ∈ A.dom k, seedTaperMean N k q = 0) ∧
      ∀ k, ∀ q ∈ A.dom k,
        C.res w k q = A.eps (A.base k) ^ n * (N k q + A.eps (A.base k) * E k q) := by
  have hc := SeedTaperAtlas.Good.const A
  induction n with
  | zero =>
    obtain ⟨E, hE, he⟩ := exists_res_zero (C := C)
    refine ⟨_, _, E, hc 0, (hc 2).mul C.charge_good, hE, fun k q hq ↦ ?_, fun k q hq ↦ ?_⟩
    · have h1 := angularMean_const_mul 2 fun α ↦ C.charge k (q.1, α)
      refine h1.trans ?_
      have h2 := C.charge_mean k q hq
      change 2 * seedTaperMean C.charge k q = 0
      rw [h2, mul_zero]
    · rw [he k q hq, pow_zero, one_mul]
  | succ n ih =>
    obtain ⟨w, N, E, hw, hN, hE, hmean, hres⟩ := ih
    -- The part with nonzero angular frequency.
    let τ := fun k q ↦ -seedTaperTimeInv A.time N k q
    have hτ : A.Good τ := hN.timeInv.neg
    have hτd (k : K) (q : Lift) (hq : q ∈ A.dom k) :
        seedTaperDir (seedTaperTimeDir A.time) τ k q = -N k q := by
      have h1 := ((hN.reg.timeInv A.time_pos).2 k q hq).1
      rw [hmean k q hq, sub_zero] at h1
      have h2 : seedTaperDir (seedTaperTimeDir A.time) τ k q =
          -seedTaperDir (seedTaperTimeDir A.time) (seedTaperTimeInv A.time N) k q :=
        DFunLike.congr_fun (fderiv_fun_neg (f := seedTaperTimeInv A.time N k) (x := q)) _
      rw [h2, h1]
    -- The mean at the next order.
    let κ := fun k q ↦ E k q + C.first τ k q
    have hκ : A.Good κ := hE.add (first_good hτ)
    let g := fun k q ↦ -seedTaperMean κ k q
    have hg : A.Good g := hκ.mean.neg
    have hgs : SeedTaperSlow A.toSeedTaperWindow g := fun _ _ _ _ _ ↦ rfl
    obtain ⟨hb, hbs, E₁, hE₁, h1⟩ := exists_first_mean (C := C) hg hgs
    let b := fun k q ↦ C.rate k q * seedTaperPrim g k q
    have hs : A.Good fun k q ↦ τ k q + b k q := hτ.add hb
    obtain ⟨E₂, hE₂, h2⟩ := exists_res_step (C := C) hw hs n
    refine ⟨_, fun k q ↦ (κ k q - seedTaperMean κ k q) + b k q * (2 * C.charge k q), _,
      hw.add ((SeedTaperAtlas.Good.eps_pow A n).mul hs),
      (hκ.sub hκ.mean).add (hb.mul ((hc 2).mul C.charge_good)), hE₁.add hE₂, fun k q hq ↦ ?_,
      fun k q hq ↦ ?_⟩
    · rw [seedTaperMean_add (hκ.sub hκ.mean).reg (hb.mul ((hc 2).mul C.charge_good)).reg hq,
        seedTaperMean_sub hκ.reg hκ.mean.reg hq, seedTaperMean_mean, sub_self, zero_add,
        seedTaperMean_slow_mul hbs _ hq]
      have h3 := angularMean_const_mul 2 fun α ↦ C.charge k (q.1, α)
      have h4 : seedTaperMean (fun k q ↦ 2 * C.charge k q) k q = 0 := by
        refine h3.trans ?_
        change 2 * seedTaperMean C.charge k q = 0
        rw [C.charge_mean k q hq, mul_zero]
      rw [h4, mul_zero]
    · have h3 : seedTaperDir (seedTaperTimeDir A.time) (fun k q ↦ τ k q + b k q) k q = -N k q := by
        have h4 : seedTaperDir (seedTaperTimeDir A.time) b k q = 0 := hbs.dir_fast hb.reg _ hq
        rw [seedTaperDir_add hτ.reg hb.reg _ hq, hτd k q hq]
        change -N k q + seedTaperDir (seedTaperTimeDir A.time) b k q = _
        rw [h4, add_zero]
      rw [h2 k q hq, hres k q hq, h3, first_add hτ hb hq, h1 k q hq]
      simp only [κ, g, pow_succ]
      ring

end SeedTaperCoeff

end NLW
