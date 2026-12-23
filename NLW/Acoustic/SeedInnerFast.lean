module

public import NLW.Acoustic.SeedInnerCorrection
public import NLW.Acoustic.SeedInnerLead
public import NLW.Acoustic.SeedTaperExpansion
import NLW.Acoustic.SeedTaperMeanRot
import NLW.Acoustic.SeedTaperGraphMean
import NLW.Acoustic.SeedTaperTorus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The oscillating part of the time coefficient

Proposition 4.3. The part of the relative velocity `w` of the layer with nonzero angular frequency
is `-2 ∂_Ω⁻¹ q_z` up to `ε`, by the layer equation. Hence the oscillating part of the coefficient of
order `ε` of the time coefficient is `P + R̂₀ P'` up to `ε`, where `P` and `P'` have bounds over
bounded sets of radii which depend on the bounds of the traces at `κ = 1` only. The bounds depend
neither on the logarithmic interval nor on the accuracy of the expansion. -/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

universe u v

variable {ι : Type u} {K : Type v}

namespace SeedTaperCoeff

open SeedTaperAtlas

variable {A : SeedTaperAtlas ι K} {C : SeedTaperCoeff A} {w : K → Lift → ℝ}

/-- A family whose time derivative vanishes equals its mean. -/
private theorem eq_mean {v : K → Lift → ℝ} (hv : A.Good v)
    (h : ∀ k, ∀ q ∈ A.dom k, seedTaperDir (seedTaperTimeDir A.time) v k q = 0) {k : K} {q : Lift}
    (hq : q ∈ A.dom k) : v k q = seedTaperMean v k q := by
  have hm (α : Angles) : ((q.1, α) : Lift) ∈ A.dom k := ⟨hq.1, mem_univ _⟩
  have hs : ContDiff ℝ ∞ fun α ↦ v k (q.1, α) := by
    rw [contDiff_iff_contDiffAt]
    intro α
    exact (hv.reg.contDiffAt (hm α)).comp α (contDiffAt_const.prodMk contDiffAt_id)
  have hd (θ : Angles) : HasDerivAt (fun t : ℝ ↦ v k (q.1, θ + t • (1 / (A.time : ℝ), Real.sqrt 2 / (A.time : ℝ)))) 0 0 := by
    have h₁ : HasDerivAt (fun t : ℝ ↦ ((q.1, θ + t • (1 / (A.time : ℝ), Real.sqrt 2 / (A.time : ℝ))) : Lift))
        (seedTaperTimeDir A.time) 0 := by
      have h₂ := ((hasDerivAt_id (0 : ℝ)).smul_const ((1 / (A.time : ℝ), Real.sqrt 2 / (A.time : ℝ)) : Angles)).const_add θ
      rw [one_smul] at h₂
      exact (hasDerivAt_const (0 : ℝ) q.1).prodMk h₂
    have h₀ : ((q.1, θ + (0 : ℝ) • (1 / (A.time : ℝ), Real.sqrt 2 / (A.time : ℝ))) : Lift) = (q.1, θ) := by
      rw [zero_smul, add_zero]
    have h₃ := (hv.reg.differentiableAt (hm θ)).hasFDerivAt
    rw [← h₀] at h₃
    have h₄ := h₃.comp_hasDerivAt (0 : ℝ) h₁
    have h₅ : fderiv ℝ (v k) (q.1, θ + (0 : ℝ) • (1 / (A.time : ℝ), Real.sqrt 2 / (A.time : ℝ)))
        (seedTaperTimeDir A.time) = 0 := by
      rw [h₀]
      exact h k _ (hm θ)
    rw [h₅] at h₄
    exact h₄
  have hc := seedTaper_eq_of_flow_deriv_eq_zero hs (hv.reg.per₁ k q.1 hq.1) (hv.reg.per₂ k q.1 hq.1)
    A.time_pos hd
  have h₁ : seedTaperMean v k q = v k (q.1, 0) := by
    change angularMean (fun α ↦ v k (q.1, α)) = _
    rw [funext hc, angularMean_const]
  rw [h₁]
  exact hc q.2

/-- Proposition 4.3: if the residual of the layer equation is `O(ε^n)` with `n ≥ 1`, the part of the
relative velocity with nonzero angular frequency is `-2 ∂_Ω⁻¹ q_z` up to `ε`. -/
theorem exists_seedInner_sub_mean (hw : A.Good w) {n : ℕ} (hn : 1 ≤ n) (hres : ∃ G, A.Good G ∧ ∀ k, ∀ q ∈ A.dom k,
    C.res w k q = A.eps (A.base k) ^ n * G k q) :
    A.EqMod 1 (fun k q ↦ w k q - seedTaperMean w k q) fun k q ↦ -2 * seedTaperTimeInv A.time C.charge k q := by
  obtain ⟨G, hG, hres⟩ := hres
  obtain ⟨E₀, hE₀, h₀⟩ := exists_res_zero (C := C)
  obtain ⟨E₁, hE₁, h₁⟩ := exists_res_step (C := C) (Good.const A 0) hw 0
  have hε := Good.eps A
  let D := seedTaperTimeDir A.time
  have hfirst := first_good (C := C) hw
  -- The time derivative of the relative velocity.
  let E : K → Lift → ℝ := fun k q ↦ A.eps (A.base k) ^ (n - 1) * G k q - E₀ k q - C.first w k q -
    A.eps (A.base k) * E₁ k q
  have hE : A.Good E := ((((Good.eps_pow A (n - 1)).mul hG).sub hE₀).sub hfirst).sub (hε.mul hE₁)
  have hD : ∀ k, ∀ q ∈ A.dom k, seedTaperDir D w k q = -2 * C.charge k q + A.eps (A.base k) * E k q := by
    intro k q hq
    have h₂ := h₁ k q hq
    have h₃ : (fun k q ↦ (0 : ℝ) + A.eps (A.base k) ^ 0 * w k q) = w := by
      funext k q
      rw [pow_zero, one_mul, zero_add]
    beta_reduce at h₂
    rw [h₃, hres k q hq, h₀ k q hq, pow_zero, one_mul, one_mul, one_mul] at h₂
    have h₄ : A.eps (A.base k) ^ n = A.eps (A.base k) * A.eps (A.base k) ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    rw [h₄] at h₂
    change seedTaperDir D w k q = -2 * C.charge k q + A.eps (A.base k) * (A.eps (A.base k) ^ (n - 1) * G k q -
      E₀ k q - C.first w k q - A.eps (A.base k) * E₁ k q)
    linear_combination -h₂
  have hεk (k) : A.eps (A.base k) ≠ 0 := (A.eps_pos _).ne'
  -- The remainder has mean zero.
  have hEm : ∀ k, ∀ q ∈ A.dom k, seedTaperMean E k q = 0 := by
    intro k q hq
    have h₂ : seedTaperMean (seedTaperDir D w) k q = 0 := seedTaperMean_dir_fast (W := A.toSeedTaperWindow) hw.reg _ hq
    rw [seedTaperMean_congr (W := A.toSeedTaperWindow) hD hq, seedTaperMean_add
      (((Good.const A (-2)).mul C.charge_good).reg) ((hε.mul hE).reg) hq, seedTaperMean_const_mul (fun _ ↦ -2),
        seedTaperMean_const_mul (fun k ↦ A.eps (A.base k)), C.charge_mean k q hq, mul_zero, zero_add] at h₂
    exact (mul_eq_zero.mp h₂).resolve_left (hεk k)
  have hZ := C.charge_good.timeInv
  have hEi := hE.timeInv
  let v : K → Lift → ℝ := fun k q ↦ w k q + 2 * seedTaperTimeInv A.time C.charge k q -
    A.eps (A.base k) * seedTaperTimeInv A.time E k q
  have hZ₂ := (Good.const A 2).mul hZ
  have hEi₂ := hε.mul hEi
  have hv : A.Good v := (hw.add hZ₂).sub hEi₂
  have hvd : ∀ k, ∀ q ∈ A.dom k, seedTaperDir D v k q = 0 := by
    intro k q hq
    have h₂ := (C.charge_good.reg.timeInv A.time_pos).2 k q hq
    have h₃ := (hE.reg.timeInv A.time_pos).2 k q hq
    have h₄ : seedTaperDir D v k q = seedTaperDir D w k q + 2 * seedTaperDir D (seedTaperTimeInv A.time C.charge) k q -
        A.eps (A.base k) * seedTaperDir D (seedTaperTimeInv A.time E) k q :=
      DFunLike.congr_fun (((hw.reg.differentiableAt hq).hasFDerivAt.add
        ((hZ.reg.differentiableAt hq).hasFDerivAt.const_mul 2)).sub
          ((hEi.reg.differentiableAt hq).hasFDerivAt.const_mul (A.eps (A.base k)))).fderiv D
    rw [h₄, hD k q hq, h₂.1, h₃.1, C.charge_mean k q hq, hEm k q hq]
    ring
  refine ⟨seedTaperTimeInv A.time E, hEi, fun k q hq ↦ ?_⟩
  have h₅ := eq_mean hv hvd hq
  have h₆ : seedTaperMean v k q = seedTaperMean w k q := by
    have m₁ : seedTaperMean v k q = seedTaperMean (fun k q ↦ w k q + 2 * seedTaperTimeInv A.time C.charge k q) k q -
        seedTaperMean (fun k q ↦ A.eps (A.base k) * seedTaperTimeInv A.time E k q) k q :=
      seedTaperMean_sub (hw.add hZ₂).reg hEi₂.reg hq
    rw [m₁, seedTaperMean_add hw.reg hZ₂.reg hq, seedTaperMean_const_mul (fun _ ↦ (2 : ℝ)),
      seedTaperMean_const_mul (fun k ↦ A.eps (A.base k)), ((C.charge_good.reg.timeInv A.time_pos).2 k q hq).2,
        ((hE.reg.timeInv A.time_pos).2 k q hq).2, mul_zero, mul_zero, add_zero, sub_zero]
  rw [h₆] at h₅
  have h₇ : w k q + 2 * seedTaperTimeInv A.time C.charge k q -
    A.eps (A.base k) * seedTaperTimeInv A.time E k q = seedTaperMean w k q := h₅
  rw [pow_one]
  linear_combination h₇

end SeedTaperCoeff

namespace SeedTaperTraces

open SeedTaperAtlas

/-- Proposition 4.3. The oscillating part of the coefficient `a₁` of order `ε` of the time
coefficient, for `ε ≤ t`: it is `P + R̂₀ P'` up to `ε`, where `P` and `P'` have bounds `C` over the
radii `|r| ≤ ρ` which depend on `ρ` and on the bounds `B` of the traces only. This holds on every
logarithmic interval, for every relative velocity `w` with residual `O(ε^n)`, `n ≥ 1`. The
hypothesis on `a₁` is the conclusion of `exists_seedInner_density`. -/
theorem exists_seedInner_oscillation (B : ℕ → ℝ) (ρ : ℝ) : ∃ C : ℕ → ℝ, ∀ {ι : Type u} {K : Type v} {S : SeedTaperAtlas ι K}
    {T : SeedTaperTraces S} {c M hi ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1},
    T.SeedInnerBounds B c → ∀ hs : T.Small M hi ε₀ hM hhi hε₀, ∀ 𝓡 : Set ℝ, (∀ r ∈ 𝓡, |r| ≤ ρ) →
      ∀ (w a₁ : {k // S.eps (S.base k) ≤ ε₀} → Lift → ℝ) (n : ℕ) (t : ℝ),
      let A := S.layer M hi ε₀ hM hhi hε₀
      A.Good w → 1 ≤ n → (∃ G, A.Good G ∧ ∀ k, ∀ q ∈ A.dom k, hs.coeff.res w k q = A.eps (A.base k) ^ n * G k q) →
      A.Good a₁ → (∃ E, A.Good E ∧ ∀ k, A.eps (A.base k) ≤ t → ∀ q ∈ A.dom k,
        a₁ k q = hs.coeff.tilt k q + hs.coeff.root k q * (w k q - 2 * hs.coeff.velocity k q) +
          A.eps (A.base k) * E k q) →
      ∃ P P' E, A.SeedInnerControlled 𝓡 C P ∧ A.SeedInnerControlled 𝓡 C P' ∧ A.Good E ∧
        ∀ k, A.eps (A.base k) ≤ t → ∀ q ∈ A.dom k, a₁ k q - seedTaperMean a₁ k q =
          P k q + hs.coeff.root k q * P' k q + A.eps (A.base k) * E k q := by
  obtain ⟨C₁, h₁⟩ := exists_seedInner_tilt.{u, v} B ρ
  let C₂ : ℕ → ℝ := fun n ↦ |(-2 : ℝ)| * B n + 1 + |(2 : ℝ)| * (B n + 1 + (B n + 1))
  refine ⟨fun n ↦ |C₁ n + C₁ n| + |C₂ n|, ?_⟩
  intro ι K S T c M hi ε₀ hM hhi hε₀ hT hs 𝓡 hρ w a₁ n t A hw hn hres ha₁ hE
  obtain ⟨E, hE, he⟩ := hE
  obtain ⟨G, hG, hGe⟩ := h₁ hT hs 𝓡 hρ
  let C := hs.coeff
  have hroot : A.Good C.root := C.root_good
  have hrs : SeedTaperSlow A.toSeedTaperWindow C.root := C.gap_prop.slow_root
  have hv : A.SeedInnerControlled 𝓡 (fun n ↦ B n + 1) C.velocity := hs.seedInner_velocity hT
  have hZ : A.SeedInnerControlled 𝓡 B (seedTaperTimeInv A.time C.charge) :=
    (hT.chargeInv.controlled T.lo_eq T.charge_good.timeInv).congr fun _ _ _ ↦ rfl
  have hw₁ : A.SeedInnerControlled 𝓡 (fun n ↦ |(-2 : ℝ)| * B n + 1) fun k q ↦ w k q - seedTaperMean w k q :=
    (hZ.const_mul (-2)).of_eqMod (hw.sub hw.mean) (SeedTaperCoeff.exists_seedInner_sub_mean hw hn hres)
  let P : {k // S.eps (S.base k) ≤ ε₀} → Lift → ℝ := fun k q ↦ G k q - seedTaperMean G k q
  let P' : {k // S.eps (S.base k) ≤ ε₀} → Lift → ℝ := fun k q ↦ (w k q - seedTaperMean w k q) -
    2 * (C.velocity k q - seedTaperMean C.velocity k q)
  refine ⟨P, P', fun k q ↦ E k q - seedTaperMean E k q, ?_, ?_, hE.sub hE.mean, fun k hk q hq ↦ ?_⟩
  · refine (hG.sub hG.mean).mono fun n ↦ ?_
    have h₂ := le_abs_self (C₁ n + C₁ n)
    have h₃ := abs_nonneg (C₂ n)
    linarith only [h₂, h₃]
  · refine (hw₁.sub ((hv.sub hv.mean).const_mul 2)).mono fun n ↦ ?_
    have h₂ := le_abs_self (C₂ n)
    have h₃ := abs_nonneg (C₁ n + C₁ n)
    change C₂ n ≤ _
    linarith only [h₂, h₃]
  -- The mean on the fibre over `q`.
  have hg₁ : A.Good fun k q ↦ w k q - 2 * C.velocity k q := hw.sub ((Good.const A 2).mul C.velocity_good)
  have hg₂ : A.Good fun k q ↦ C.root k q * (w k q - 2 * C.velocity k q) := hroot.mul hg₁
  have hg₃ : A.Good fun k q ↦ A.eps (A.base k) * E k q := (Good.eps A).mul hE
  have hm : seedTaperMean a₁ k q = seedTaperMean C.tilt k q + C.root k q * (seedTaperMean w k q -
      2 * seedTaperMean C.velocity k q) + A.eps (A.base k) * seedTaperMean E k q := by
    have m₁ : seedTaperMean a₁ k q = seedTaperMean (fun k q ↦ C.tilt k q + C.root k q * (w k q - 2 * C.velocity k q) +
        A.eps (A.base k) * E k q) k q :=
      congrArg angularMean (funext fun α ↦ he k hk (q.1, α) ⟨hq.1, mem_univ _⟩)
    have m₂ := seedTaperMean_add (W := A.toSeedTaperWindow) (C.tilt_good.add hg₂).reg hg₃.reg hq
    have m₃ := seedTaperMean_add (W := A.toSeedTaperWindow) C.tilt_good.reg hg₂.reg hq
    have m₄ := seedTaperMean_slow_mul (W := A.toSeedTaperWindow) hrs (fun k q ↦ w k q - 2 * C.velocity k q) hq
    have m₅ := seedTaperMean_sub (W := A.toSeedTaperWindow) hw.reg ((Good.const A 2).mul C.velocity_good).reg hq
    rw [m₁, m₂, m₃, m₄, m₅, seedTaperMean_const_mul (fun _ ↦ (2 : ℝ)),
      seedTaperMean_const_mul (fun k ↦ A.eps (A.base k))]
  -- The trace of `T.mean` has no angular dependence.
  have hmean : ∀ k, ∀ q ∈ A.dom k, S.traceAt ε₀ T.mean k q = seedTaperMean (S.traceAt ε₀ T.mean) k q := by
    intro k q hq
    have hz : ∀ α : Angles, (((0, q.1.2), α) : Lift) ∈ S.dom k.1 := fun α ↦ by
      refine ⟨⟨?_, hq.1.2⟩, mem_univ _⟩
      rw [T.lo_eq]
      exact ⟨by norm_num, S.hi_pos⟩
    have m₁ (α : Angles) : T.mean k.1 ((0, q.1.2), α) = T.mean k.1 ((0, q.1.2), q.2) := by
      have e₁ := T.mean_eq k.1 _ (hz α)
      have e₂ := T.mean_eq k.1 _ (hz q.2)
      have e₃ := T.gap_prop.slow k.1 (0, q.1.2) (hz q.2).1 α q.2
      have e₄ : T.gap k.1 ((0, q.1.2), α) + S.eps (S.base k.1) * T.mean k.1 ((0, q.1.2), α) =
          T.gap k.1 ((0, q.1.2), q.2) + S.eps (S.base k.1) * T.mean k.1 ((0, q.1.2), q.2) := e₁.symm.trans e₂
      rw [e₃] at e₄
      exact mul_left_cancel₀ (S.eps_pos (S.base k.1)).ne' (add_left_cancel e₄)
    change T.mean k.1 ((0, q.1.2), q.2) = angularMean fun α ↦ T.mean k.1 ((0, q.1.2), α)
    rw [funext m₁, angularMean_const]
  have hmt : C.tilt k q - seedTaperMean C.tilt k q = P k q := by
    have m₁ : C.tilt = fun k q ↦ S.traceAt ε₀ T.mean k q + G k q := funext fun k ↦ funext fun q ↦ hGe k q
    have m₂ := seedTaperMean_add (W := A.toSeedTaperWindow) (T.mean_good.traceAt T.lo_eq).reg hG.1.reg hq
    rw [m₁, m₂, ← hmean k q hq]
    change _ = G k q - seedTaperMean G k q
    ring
  rw [he k hk q hq, hm]
  change C.tilt k q + C.root k q * (w k q - 2 * C.velocity k q) + _ - _ = P k q + C.root k q *
    ((w k q - seedTaperMean w k q) - 2 * (C.velocity k q - seedTaperMean C.velocity k q)) + A.eps (A.base k) *
      (E k q - seedTaperMean E k q)
  linear_combination hmt

end SeedTaperTraces

end NLW
