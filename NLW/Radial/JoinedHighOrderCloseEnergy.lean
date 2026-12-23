module

public import NLW.Radial.JoinedHighOrderCloseReturn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The estimate of order `m` from the basic estimate

Section 5.5. The basic estimate (5.40) for the regularized joined equation with the additional term
`j₀` of (5.39) is applied to every commuted field of (5.42) with `j₀ = l`. The bound (5.45) of the
source and the absorption at each total order give `𝓑_m ≤ C ε^{-C'} 𝓗_m + C ε^{B_m - C'} 𝓝_m`. With
the recovery of all directions (5.44) this gives (5.12) at order `m`. No constant depends on the
regularization parameter.
-/

public section

open Finset

namespace NLW

/-- The joined problem: the calculus on the outer interval, the operator `L_b`
on fields in the ball, which commutes with the tangential letters, and the two
components of the regularized small perturbation. A joined field is a pair of
representations. -/
structure JoinedCommutedProblem (J A V : Type*) [Fintype J] [CommRing A] [Algebra ℝ A]
    [AddCommGroup V] [Module ℝ V] extends JoinedOuterCalculus J A where
  /-- the tangential letters in the ball -/
  Yb : J → V →ₗ[ℝ] V
  /-- the operator `L_b` -/
  Lb : V →ₗ[ℝ] V
  /-- the outer component of the small perturbation -/
  Ex : V × A →ₗ[ℝ] A
  /-- the ball component of the small perturbation -/
  Eb : V × A →ₗ[ℝ] V
  Yb_Lb : ∀ j f, Yb j (Lb f) = Lb (Yb j f)

namespace JoinedCommutedProblem

variable {J A V : Type*} [Fintype J] [CommRing A] [Algebra ℝ A] [AddCommGroup V] [Module ℝ V]
  (p : JoinedCommutedProblem J A V)

/-- The word `Y^b` in the ball. -/
@[expose] def ballWord : List J → V →ₗ[ℝ] V
  | [] => LinearMap.id
  | j :: b => p.Yb j ∘ₗ ballWord b

/-- The ball representation of the commuted operation: the word `Y^b` for
`l = 0` and zero for `l > 0`. -/
@[expose] def ballPart : ℕ → List J → V →ₗ[ℝ] V
  | 0, b => p.ballWord b
  | _ + 1, _ => 0

/-- The commuted joined field of (5.42), extended by zero in the ball for `l > 0`. -/
@[expose] noncomputable def pair (z : V × A) (l : ℕ) (b : List J) : V × A :=
  (p.ballPart l b z.1, p.field z.2 l b)

theorem ballWord_Lb (b : List J) (f : V) : p.ballWord b (p.Lb f) = p.Lb (p.ballWord b f) := by
  induction b with
  | nil => rfl
  | cons j b ih =>
    change p.Yb j (p.ballWord b (p.Lb f)) = p.Lb (p.Yb j (p.ballWord b f))
    rw [ih, p.Yb_Lb]

theorem ballPart_Lb (l : ℕ) (b : List J) (f : V) :
    p.ballPart l b (p.Lb f) = p.Lb (p.ballPart l b f) := by
  cases l with
  | zero => exact p.ballWord_Lb b f
  | succ l => exact (map_zero p.Lb).symm

/-- The energy `𝓑` on admissible joined fields, that is, smooth fields across the interface which
vanish at `x_-`. The bounds are those contained in (5.19), together with integration from `x_-`. The
last condition says that the commuted fields are admissible. -/
structure EnergyControl (N : Seminorm ℝ A) (𝓑 : V × A → ℝ) (adm : Set (V × A)) (ν M : ℝ) :
    Prop where
  nonneg : ∀ z, 0 ≤ 𝓑 z
  radial : ∀ z ∈ adm, N (p.dx z.2) ≤ 𝓑 z
  angular : ∀ z ∈ adm, ∀ j, p.rot j ≠ 0 → N (p.Y j z.2) ≤ ν * 𝓑 z
  value : ∀ z ∈ adm, N z.2 ≤ M * 𝓑 z
  commuted : ∀ z ∈ adm, ∀ l b, p.pair z l b ∈ adm

theorem EnergyControl.energyBounds {p : JoinedCommutedProblem J A V} {N : Seminorm ℝ A}
    {𝓑 : V × A → ℝ} {adm : Set (V × A)} {ν M : ℝ} (h : p.EnergyControl N 𝓑 adm ν M)
    {z : V × A} (hz : z ∈ adm) :
    p.toJoinedOuterCalculus.EnergyBounds N z.2 (fun l b => 𝓑 (p.pair z l b)) ν M where
  nonneg _ _ := h.nonneg _
  dx_field l b := h.radial _ (h.commuted z hz l b)
  angular j b hj := by
    have h₁ := h.angular _ (h.commuted z hz 0 b) j hj
    simpa only [pair, JoinedOuterCalculus.field, pow_zero, one_mul, derivationPower_zero] using h₁
  value b := by
    have h₁ := h.value _ (h.commuted z hz 0 b)
    simpa only [pair, JoinedOuterCalculus.field, pow_zero, one_mul, derivationPower_zero] using h₁

/-- The basic estimate (5.40) at order zero for the regularized joined equation with the additional
term `j₀ ≤ m`. The constant `C₀` in front of the outer source is numerical and `Cb` is polynomial in
`ε⁻¹`. -/
@[expose] def BasicEstimate (N : Seminorm ℝ A) (Nb : Seminorm ℝ V) (𝓑 : V × A → ℝ)
    (adm : Set (V × A)) (m : ℕ) (ε C₀ Cb : ℝ) : Prop :=
  ∀ j ≤ m, ∀ z ∈ adm, ε * 𝓑 z ≤ C₀ * N (p.L z.2 + p.T j z.2 + p.Ex z) +
    Cb * Nb (p.Lb z.1 + p.Eb z)

/-- The norm `𝓗_m` of the source is at most `H`. -/
structure SourceBound (N : Seminorm ℝ A) (Nb : Seminorm ℝ V) (m : ℕ) (h : V × A) (H : ℝ) :
    Prop where
  outer : ∀ i b, i + b.length ≤ m → N (p.θ ^ i * p.D i (p.W b h.2)) ≤ H
  ball : ∀ l b, l + b.length ≤ m → Nb (p.ballPart l b h.1) ≤ H

/-- The commutators of the regularized small perturbation, and its derivatives
through order `m - 1`, are at most `R`. The product estimate in uniformly local
`H^m` gives `R = C ε^{B_m - C'} 𝓝_m`. -/
structure SmallBound (N : Seminorm ℝ A) (Nb : Seminorm ℝ V) (m : ℕ) (z : V × A) (R : ℝ) :
    Prop where
  outer : ∀ i b, i + 1 + b.length ≤ m → N (p.θ ^ i * p.D i (p.W b (p.Ex z))) ≤ R
  outer_comm : ∀ l b, l + b.length ≤ m →
    N (p.θ ^ l * p.D l (p.W b (p.Ex z)) - p.Ex (p.pair z l b)) ≤ R
  ball_comm : ∀ l b, l + b.length ≤ m →
    Nb (p.ballPart l b (p.Eb z) - p.Eb (p.pair z l b)) ≤ R

/-- The sum `𝓑_m` of the energies of all the commuted fields of total order at
most `m`. -/
@[expose] noncomputable def energySum (𝓑 : V × A → ℝ) (m : ℕ) (z : V × A) : ℝ :=
  joinedLowSum (joinedWordSum fun l b => 𝓑 (p.pair z l b)) (m + 1)

/-- The number of words of length at most `m`, up to a constant. -/
@[expose] def wordCount (J : Type*) [Fintype J] (m : ℕ) : ℝ := ((Fintype.card J : ℝ) + 1) ^ m

/-- The constant in front of the term with one fewer tangential derivative. It
does not depend on `ε`. -/
@[expose] def couplingConstant (J : Type*) [Fintype J] (m : ℕ) (C₀ C₁ : ℝ) : ℝ :=
  wordCount J m * (C₀ * ((m + 2) * 2 ^ (m + 3)) * C₁)

/-- The constant in front of the other terms of the same order, relative to
`σ₀`. It does not depend on `ε`. -/
@[expose] noncomputable def returnConstant (J : Type*) [Fintype J] (m : ℕ) (C₀ M₀ : ℝ) : ℝ :=
  wordCount J m * (18 * C₀ * (m + 2) * JoinedOuterCalculus.commutatorConstant m M₀)

/-- The constant in front of the lower orders. It is polynomial in `ε⁻¹`. -/
@[expose] noncomputable def lowerConstant (J : Type*) [Fintype J] (m : ℕ)
    (C₀ C₁ M₀ M σ₀ ε : ℝ) : ℝ :=
  couplingConstant J m C₀ C₁ + returnConstant J m C₀ M₀ * σ₀ + returnConstant J m C₀ M / ε

private theorem wordCount_pos (m : ℕ) : 0 < wordCount J m := by
  unfold wordCount
  positivity

private theorem returnConstant_nonneg (m : ℕ) {C₀ M : ℝ} (hC₀ : 0 ≤ C₀) (hM : 1 ≤ M) :
    0 ≤ returnConstant J m C₀ M := by
  have h₁ := (wordCount_pos (J := J) m).le
  have h₂ := JoinedOuterCalculus.commutatorConstant_nonneg m hM
  unfold returnConstant
  positivity

variable {p} {N : Seminorm ℝ A} {Nb : Seminorm ℝ V} {𝓑 : V × A → ℝ} {adm : Set (V × A)} {m : ℕ}
  {ε C₀ C₁ Cb σ₀ σθ β ν M₀ M : ℝ}

/-- Section 5.5, step 4 of the proof of Proposition 5.8: the bound of the sum `𝓑_m` of the energies
of the commuted fields by the source `𝓗_m ≤ H` and the small perturbation. The smallness condition
concerns `σ₀`, where `σ₀ ε = o(ε)` is the size of the returned terms, and involves only constants
independent of `ε`. -/
theorem energySum_le (hε : 0 < ε) (hC₀ : 0 ≤ C₀) (hCb : 0 ≤ Cb) (hC₁ : 0 ≤ C₁) (hσ₀ : 0 ≤ σ₀)
    (hd : p.toJoinedOuterCalculus.Bounds N m (σ₀ * ε) σθ β ν M₀ M (C₁ * ε))
    (hE : p.EnergyControl N 𝓑 adm ν M) (hbasic : p.BasicEstimate N Nb 𝓑 adm m ε C₀ Cb)
    (hsmall : 4 * (m + 1) * (4 * (couplingConstant J m C₀ C₁ + 1)) ^ m *
      (returnConstant J m C₀ M₀ * σ₀) ≤ 1)
    {z h : V × A} (hz : z ∈ adm) (hx : p.L z.2 + p.T 0 z.2 + p.Ex z = h.2)
    (hb : p.Lb z.1 + p.Eb z = h.1) {H R : ℝ} (hH : p.SourceBound N Nb m h H)
    (hR : p.SmallBound N Nb m z R) :
    p.energySum 𝓑 m z ≤
      (1 + 2 * (m + 1) * (4 * (couplingConstant J m C₀ C₁ + 1)) ^ m *
        (lowerConstant J m C₀ C₁ M₀ M σ₀ ε + 1)) ^ (m + 1) *
          (wordCount J m * ((3 * C₀ * (m + 2) + Cb) / ε) * (H + R)) := by
  have hB := hE.energyBounds hz
  set B : ℕ → List J → ℝ := fun l b => 𝓑 (p.pair z l b)
  set S := joinedWordSum B
  have hS : ∀ l k, 0 ≤ S l k := joinedWordSum_nonneg hB.nonneg
  have hH₀ : 0 ≤ H := (apply_nonneg N _).trans (hH.outer 0 [] (Nat.zero_le _))
  have hR₀ : 0 ≤ R := (apply_nonneg N _).trans (hR.outer_comm 0 [] (Nat.zero_le _))
  have hw := (wordCount_pos (J := J) m).le
  have hr₀ := returnConstant_nonneg (J := J) m hC₀ hd.one_le_M₀
  have hr := returnConstant_nonneg (J := J) m hC₀ hd.one_le_M
  have hc : 0 ≤ couplingConstant J m C₀ C₁ := by
    unfold couplingConstant
    positivity
  have hD : 0 ≤ lowerConstant J m C₀ C₁ M₀ M σ₀ ε := by
    unfold lowerConstant
    positivity
  have hRr : 0 ≤ wordCount J m * ((3 * C₀ * (m + 2) + Cb) / ε) * (H + R) := by positivity
  have hshift (l k : ℕ) : 0 ≤ joinedShiftTerm S l k := by
    cases k with
    | zero => exact le_rfl
    | succ k => exact hS _ _
  have hone (l : ℕ) (b : List J) (hm : l + b.length ≤ m) :
      B l b ≤ C₀ * ((m + 2) * 2 ^ (m + 3)) * C₁ * joinedShiftTerm S l b.length +
        18 * C₀ * (m + 2) * JoinedOuterCalculus.commutatorConstant m M₀ * σ₀ *
          joinedOrderSum S (l + b.length) +
        (C₀ * ((m + 2) * 2 ^ (m + 3)) * C₁ +
          18 * C₀ * (m + 2) * JoinedOuterCalculus.commutatorConstant m M₀ * σ₀ +
          18 * C₀ * (m + 2) * JoinedOuterCalculus.commutatorConstant m M / ε) *
            joinedLowSum S (l + b.length) +
        (3 * C₀ * (m + 2) + Cb) / ε * (H + R) := by
    have h₁ := hbasic l (by omega) _ (hE.commuted z hz l b)
    have h₂ := hd.commuted_source_le hB l b hm hx (fun i hi => hH.outer i b hi)
      (fun i hi => hR.outer i b hi) (hR.outer_comm l b hm)
    have h₃ : Nb (p.Lb (p.pair z l b).1 + p.Eb (p.pair z l b)) ≤ H + R := by
      have h₄ : p.Lb (p.pair z l b).1 + p.Eb (p.pair z l b) = p.ballPart l b h.1 -
          (p.ballPart l b (p.Eb z) - p.Eb (p.pair z l b)) := by
        rw [← hb, map_add, p.ballPart_Lb]
        change p.Lb (p.ballPart l b z.1) + _ = _
        abel
      rw [h₄]
      exact (map_sub_le_add Nb _ _).trans (add_le_add (hH.ball l b hm) (hR.ball_comm l b hm))
    have h₅ := h₁.trans (add_le_add (mul_le_mul_of_nonneg_left h₂ hC₀)
      (mul_le_mul_of_nonneg_left h₃ hCb))
    rw [JoinedOuterCalculus.commutatorBudget, joinedLowSum_succ] at h₅
    have h₆ : 0 ≤ C₀ * Cb := mul_nonneg hC₀ hCb
    refine le_of_mul_le_mul_left (h₅.trans (le_of_eq ?_)) hε
    field_simp
    ring
  have hsum (l k : ℕ) (hm : l + k ≤ m) :
      S l k ≤ couplingConstant J m C₀ C₁ * joinedShiftTerm S l k +
        returnConstant J m C₀ M₀ * σ₀ * joinedOrderSum S (l + k) +
        lowerConstant J m C₀ C₁ M₀ M σ₀ ε * joinedLowSum S (l + k) +
        wordCount J m * ((3 * C₀ * (m + 2) + Cb) / ε) * (H + R) := by
    have h₁ : S l k ≤ ∑ _b : Fin k → J,
        (C₀ * ((m + 2) * 2 ^ (m + 3)) * C₁ * joinedShiftTerm S l k +
        18 * C₀ * (m + 2) * JoinedOuterCalculus.commutatorConstant m M₀ * σ₀ *
          joinedOrderSum S (l + k) +
        (C₀ * ((m + 2) * 2 ^ (m + 3)) * C₁ +
          18 * C₀ * (m + 2) * JoinedOuterCalculus.commutatorConstant m M₀ * σ₀ +
          18 * C₀ * (m + 2) * JoinedOuterCalculus.commutatorConstant m M / ε) *
            joinedLowSum S (l + k) +
        (3 * C₀ * (m + 2) + Cb) / ε * (H + R)) :=
      sum_le_sum fun b _ => by
        have h₂ := hone l (List.ofFn b) (by rwa [List.length_ofFn])
        rwa [List.length_ofFn] at h₂
    refine h₁.trans ?_
    rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_fin]
    have h₃ : ((Fintype.card J ^ k : ℕ) : ℝ) ≤ wordCount J m := by
      have h₄ : (0 : ℝ) ≤ Fintype.card J := Nat.cast_nonneg _
      push_cast
      unfold wordCount
      exact (pow_le_pow_left₀ h₄ (by linarith) k).trans
        (pow_le_pow_right₀ (by linarith) (by omega))
    have hκ₀ := JoinedOuterCalculus.commutatorConstant_nonneg m hd.one_le_M₀
    have hκ := JoinedOuterCalculus.commutatorConstant_nonneg m hd.one_le_M
    have h₅ := hshift l k
    have h₆ := joinedOrderSum_nonneg hS (l + k)
    have h₇ := joinedLowSum_nonneg hS (l + k)
    refine (mul_le_mul_of_nonneg_right h₃ (by positivity)).trans (le_of_eq ?_)
    unfold lowerConstant returnConstant couplingConstant
    ring
  exact joinedLowSum_le_of_commuted hS hc (mul_nonneg hr₀ hσ₀) hD hRr hsmall hsum

/-- Section 5.5, (5.12) at order `m`. Let `P` be the polynomial factor of `energySum_le` and let `𝓝`
be the norm of order `m` of the solution. Suppose the recovery of all directions (5.44) holds with a
polynomial constant `G` and a small factor `e`, and the small perturbation costs `e 𝓝`. If `e` is
small compared with the polynomial factors, then `𝓝 ≤ C H` with a polynomial constant. -/
theorem order_le_of_allDirections (hε : 0 < ε) (hC₀ : 0 ≤ C₀) (hCb : 0 ≤ Cb) (hC₁ : 0 ≤ C₁)
    (hσ₀ : 0 ≤ σ₀) (hd : p.toJoinedOuterCalculus.Bounds N m (σ₀ * ε) σθ β ν M₀ M (C₁ * ε))
    (hE : p.EnergyControl N 𝓑 adm ν M) (hbasic : p.BasicEstimate N Nb 𝓑 adm m ε C₀ Cb)
    (hsmall : 4 * (m + 1) * (4 * (couplingConstant J m C₀ C₁ + 1)) ^ m *
      (returnConstant J m C₀ M₀ * σ₀) ≤ 1)
    {z h : V × A} (hz : z ∈ adm) (hx : p.L z.2 + p.T 0 z.2 + p.Ex z = h.2)
    (hb : p.Lb z.1 + p.Eb z = h.1) {H 𝓝 G e : ℝ} (hG : 0 ≤ G)
    (hH : p.SourceBound N Nb m h H) (hR : p.SmallBound N Nb m z (e * 𝓝))
    (hall : 𝓝 ≤ G * (p.energySum 𝓑 m z + H) + e * 𝓝) (h𝓝 : 0 ≤ 𝓝) :
    let P := (1 + 2 * (m + 1) * (4 * (couplingConstant J m C₀ C₁ + 1)) ^ m *
      (lowerConstant J m C₀ C₁ M₀ M σ₀ ε + 1)) ^ (m + 1) *
        (wordCount J m * ((3 * C₀ * (m + 2) + Cb) / ε))
    (G * P + 1) * e ≤ 1 / 2 → 𝓝 ≤ 2 * (G * (P + 1)) * H := by
  intro P he
  have h₁ := energySum_le hε hC₀ hCb hC₁ hσ₀ hd hE hbasic hsmall hz hx hb hH hR
  rw [← mul_assoc] at h₁
  change _ ≤ P * (H + e * 𝓝) at h₁
  have h₂ : G * p.energySum 𝓑 m z ≤ G * (P * (H + e * 𝓝)) := mul_le_mul_of_nonneg_left h₁ hG
  have h₃ : (G * P + 1) * e * 𝓝 ≤ 1 / 2 * 𝓝 := mul_le_mul_of_nonneg_right he h𝓝
  have h₄ : G * (P * (H + e * 𝓝)) + G * H + e * 𝓝 =
      G * (P + 1) * H + (G * P + 1) * e * 𝓝 := by ring
  linarith

end JoinedCommutedProblem

end NLW
