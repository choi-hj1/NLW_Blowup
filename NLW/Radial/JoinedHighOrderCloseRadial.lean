module

public import NLW.Radial.JoinedHighOrderCloseBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Recovery of all radial derivatives on the outer interval

Section 5.5, (5.44). On the region `θ = 1` the energies of the commuted fields control all
derivatives. On the rest of the outer interval the large perturbation is absent. There one solves
(5.3) for `F_{xx}` by dividing by `P_b`. Iteration replaces each pair of radial derivatives by terms
with fewer radial derivatives of at most the same total order. The argument applies on both sides of
the support of the large perturbation, since `P_b` is positive on the whole outer interval and its
derivatives are bounded.
-/

public section

open Finset

namespace NLW

variable {J A : Type*} [Fintype J] [CommRing A] [Algebra ℝ A]

namespace JoinedOuterCalculus

/-- The weighted norm `N` on the outer interval is split into the part `N₁` on
the region `θ = 1` and the part `N₂` off the support of the averaged large
perturbation. The number `Λ` is polynomial in `ε⁻¹`. -/
structure RegionBounds (d : JoinedOuterCalculus J A) (N N₁ N₂ : Seminorm ℝ A) (m : ℕ) (Λ : ℝ) :
    Prop where
  one_le : 1 ≤ Λ
  le_add : ∀ v, N v ≤ N₁ v + N₂ v
  cutoff : ∀ l v, N₁ v ≤ N (d.θ ^ l * v)
  le : ∀ v, N₂ v ≤ N v
  inv : ∀ v, N₂ v ≤ Λ * N₂ (d.P * v)
  DP : ∀ i ≤ m, ∀ v, N₂ (d.D i d.P * v) ≤ Λ * N₂ v
  Db : ∀ i ≤ m, ∀ v, N₂ (d.D i d.b * v) ≤ Λ * N₂ v
  Dq : ∀ i ≤ m, ∀ v, N₂ (d.D i d.q * v) ≤ Λ * N₂ v
  k_le : |d.k| ≤ Λ
  e_le : |d.e| ≤ Λ
  time_le : ∑ i, |d.time i| ≤ Λ
  rot_le : ∑ i, |d.rot i| ≤ Λ
  large : ∀ i b F, N₂ (d.D i (d.W b (d.T 0 F))) = 0

/-- The factor lost for each radial derivative. -/
@[expose] def recoveryFactor (m : ℕ) (Λ : ℝ) : ℝ := 6 * (m + 1) * 2 ^ (m + 1) * Λ ^ 4

theorem one_le_recoveryFactor (m : ℕ) {Λ : ℝ} (hΛ : 1 ≤ Λ) : 1 ≤ recoveryFactor m Λ := by
  have h₁ : (1 : ℝ) ≤ 6 * (m + 1) := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le h₁ (one_le_pow₀ one_le_two)) (one_le_pow₀ hΛ)

variable {d : JoinedOuterCalculus J A} {N N₁ N₂ : Seminorm ℝ A} {m : ℕ} {Λ ν M : ℝ}
  {F : A} {B : ℕ → List J → ℝ}

local notation "Low" => joinedLowSum (joinedWordSum B)

private theorem choose_le (n i : ℕ) (hn : n ≤ m) : n.choose i ≤ 2 ^ m :=
  (Nat.choose_le_two_pow n i).trans (Nat.pow_le_pow_right two_pos hn)

/-- Section 5.5, (5.44) for the outer interval off the support of the large perturbation: all radial
derivatives are bounded by the energies, the source and the small perturbation. The equation is
differentiated at most `m - 1` times. -/
theorem RegionBounds.radial_recovery (hN : d.RegionBounds N N₁ N₂ m Λ)
    (hB : d.EnergyBounds N F B ν M) (hν : ν ≤ Λ) (hM : M ≤ Λ) {X h : A}
    (heq : d.L F + d.T 0 F + X = h) {H R : ℝ} (hH₀ : 0 ≤ H) (hR₀ : 0 ≤ R)
    (hH : ∀ i b, i + b.length + 1 ≤ m → N₂ (d.D i (d.W b h)) ≤ H)
    (hX : ∀ i b, i + b.length + 1 ≤ m → N₂ (d.D i (d.W b X)) ≤ R) (i : ℕ) :
    ∀ b : List J, 1 ≤ i → i + b.length ≤ m + 1 →
      N₂ (d.D i (d.W b F)) ≤ recoveryFactor m Λ ^ i * (Low (m + 1) + H + R) := by
  have hΛ := hN.one_le
  have hΛ₀ : 0 ≤ Λ := zero_le_one.trans hΛ
  have hK := one_le_recoveryFactor m hΛ
  set K := recoveryFactor m Λ with hKdef
  have hE := hB.low_nonneg (m + 1)
  set Q := Low (m + 1) + H + R with hQdef
  have hEQ : Low (m + 1) ≤ Q := by linarith
  have hQ : 0 ≤ Q := hE.trans hEQ
  have hB0 (b : List J) (hb : b.length ≤ m) : B 0 b ≤ Q :=
    (hB.le_low 0 b).trans ((hB.low_mono (by omega)).trans hEQ)
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro b hi hib
  obtain rfl | ⟨r, rfl⟩ : i = 1 ∨ ∃ r, i = r + 2 := by
    rcases i with _ | _ | r
    · omega
    · exact Or.inl rfl
    · exact Or.inr ⟨r, rfl⟩
  · have h₁ := hB.dx_field 0 b
    rw [field, pow_zero, one_mul, derivationPower_zero] at h₁
    rw [derivationPower_one, pow_one]
    exact (hN.le _).trans (h₁.trans ((hB0 b (by omega)).trans (le_mul_of_one_le_left hQ hK)))
  set Z := K ^ (r + 1) * Q with hZdef
  have hZQ : Q ≤ Z := le_mul_of_one_le_left hQ (one_le_pow₀ hK)
  have hZ : 0 ≤ Z := hQ.trans hZQ
  have hΛZ : Z ≤ Λ * Z := le_mul_of_one_le_left hZ hΛ
  -- fields with fewer radial derivatives
  have hlow (s : ℕ) (c : List J) (hs : s ≤ r + 1) (hsc : s + c.length ≤ m + 1) (hs₁ : 1 ≤ s) :
      N₂ (d.D s (d.W c F)) ≤ Z :=
    (ih s (by omega) c hs₁ hsc).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK hs) hQ)
  have hval (s : ℕ) (hs : s ≤ r) : N₂ (d.D s (d.W b F)) ≤ Λ * Z := by
    rcases Nat.eq_zero_or_pos s with rfl | hs₁
    · rw [derivationPower_zero]
      refine (hN.le _).trans ((hB.value b).trans ?_)
      exact mul_le_mul hM ((hB0 b (by omega)).trans hZQ) (hB.nonneg _ _) hΛ₀
    · exact (hlow s b (by omega) (by omega) hs₁).trans hΛZ
  have hlap (s : ℕ) (hs : s ≤ r) : N₂ (d.lap (d.D s (d.W b F))) ≤ Λ * (Λ * Z) := by
    rw [lap_apply]
    calc
      _ ≤ ∑ j, N₂ (d.rot j • d.Y j (d.Y j (d.D s (d.W b F)))) := joinedSeminorm_sum_le N₂ _ _
      _ ≤ ∑ j, |d.rot j| * (Λ * Z) := by
        refine sum_le_sum fun j _ => ?_
        rw [map_smul_eq_mul, Real.norm_eq_abs]
        by_cases hj : d.rot j = 0
        · simp [hj]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rcases Nat.eq_zero_or_pos s with rfl | hs₁
        · rw [derivationPower_zero, ← derivationWord_cons d.Y j b]
          refine (hN.le _).trans ((hB.angular j (j :: b) hj).trans ?_)
          exact mul_le_mul hν ((hB0 (j :: b) (by rw [List.length_cons]; omega)).trans hZQ)
            (hB.nonneg _ _) hΛ₀
        · rw [← d.D_Y, ← d.D_Y, ← derivationWord_cons, ← derivationWord_cons]
          exact (hlow s (j :: j :: b) (by omega)
            (by simp only [List.length_cons]; omega) hs₁).trans hΛZ
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right hN.rot_le (mul_nonneg hΛ₀ hZ)
  -- the terms of the equation solved for the principal one
  have t₁ : N₂ (d.D r (d.L (d.W b F))) ≤ Z := by
    have h₁ : d.D r (d.L (d.W b F)) =
        d.D r (d.W b h) - d.D r (d.W b (d.T 0 F)) - d.D r (d.W b X) := by
      rw [← heq, ← d.W_L]
      simp only [map_add]
      abel
    have h₂ := map_sub_le_add N₂ (d.D r (d.W b h) - d.D r (d.W b (d.T 0 F))) (d.D r (d.W b X))
    have h₃ := map_sub_le_add N₂ (d.D r (d.W b h)) (d.D r (d.W b (d.T 0 F)))
    rw [hN.large] at h₃
    have h₄ := hH r b (by omega)
    have h₅ := hX r b (by omega)
    rw [h₁]
    linarith
  have t₂ : N₂ (∑ z ∈ antidiagonal r, (r + 1).choose (z.1 + 1) •
      (d.D (z.1 + 1) d.P * d.D (z.2 + 1) (d.W b F))) ≤ (r + 1) * 2 ^ m * (Λ * Z) :=
    joinedSeminorm_sum_choose_le N₂ r m (fun z => (r + 1).choose (z.1 + 1))
      (fun z => choose_le _ _ (by omega)) _ fun z hz => by
        have h₁ := mem_antidiagonal.1 hz
        exact (hN.DP _ (by omega) _).trans (mul_le_mul_of_nonneg_left
          (hlow _ b (by omega) (by omega) (by omega)) hΛ₀)
  have t₃ : N₂ (d.k • d.D₀ (d.D (r + 1) (d.W b F))) ≤ Λ * (Λ * Z) := by
    rw [map_smul_eq_mul, Real.norm_eq_abs, D₀_apply]
    refine mul_le_mul hN.k_le ?_ (apply_nonneg _ _) hΛ₀
    calc
      _ ≤ ∑ j, N₂ (d.time j • d.Y j (d.D (r + 1) (d.W b F))) := joinedSeminorm_sum_le N₂ _ _
      _ ≤ ∑ j, |d.time j| * Z := by
        refine sum_le_sum fun j _ => ?_
        rw [map_smul_eq_mul, Real.norm_eq_abs, ← d.D_Y, ← derivationWord_cons]
        exact mul_le_mul_of_nonneg_left (hlow (r + 1) (j :: b) le_rfl
          (by rw [List.length_cons]; omega) (by omega)) (abs_nonneg _)
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right hN.time_le hZ
  have t₄ : N₂ (d.e • d.D (r + 1) (d.W b F)) ≤ Λ * Z := by
    rw [map_smul_eq_mul, Real.norm_eq_abs]
    exact mul_le_mul hN.e_le (hlow (r + 1) b le_rfl (by omega) (by omega))
      (apply_nonneg _ _) hΛ₀
  have t₅ : N₂ ((1 / 4 : ℝ) • ∑ z ∈ antidiagonal r, r.choose z.1 •
      (d.D z.1 d.b * d.lap (d.D z.2 (d.W b F)))) ≤ (r + 1) * 2 ^ m * (Λ * (Λ * (Λ * Z))) := by
    rw [map_smul_eq_mul, Real.norm_of_nonneg (by norm_num)]
    refine (mul_le_of_le_one_left (apply_nonneg _ _) (by norm_num)).trans ?_
    exact joinedSeminorm_sum_choose_le N₂ r m (fun z => r.choose z.1)
      (fun z => choose_le _ _ (by omega)) _ fun z hz => by
        have h₁ := mem_antidiagonal.1 hz
        exact (hN.Db _ (by omega) _).trans (mul_le_mul_of_nonneg_left
          (hlap _ (by omega)) hΛ₀)
  have t₆ : N₂ (∑ z ∈ antidiagonal r, r.choose z.1 •
      (d.D z.1 d.q * d.D z.2 (d.W b F))) ≤ (r + 1) * 2 ^ m * (Λ * (Λ * Z)) :=
    joinedSeminorm_sum_choose_le N₂ r m (fun z => r.choose z.1)
      (fun z => choose_le _ _ (by omega)) _ fun z hz => by
        have h₁ := mem_antidiagonal.1 hz
        exact (hN.Dq _ (by omega) _).trans (mul_le_mul_of_nonneg_left
          (hval _ (by omega)) hΛ₀)
  -- comparison with the largest product of constants
  set Y₃ := Λ * (Λ * (Λ * Z)) with hY₃
  have c₂ : Λ * Z ≤ Λ * (Λ * Z) := le_mul_of_one_le_left (mul_nonneg hΛ₀ hZ) hΛ
  have c₃ : Λ * (Λ * Z) ≤ Y₃ :=
    le_mul_of_one_le_left (mul_nonneg hΛ₀ (mul_nonneg hΛ₀ hZ)) hΛ
  have hY₀ : 0 ≤ Y₃ := by positivity
  have hrm : ((r : ℝ) + 1) * 2 ^ m ≤ (m + 1) * 2 ^ m := by
    have : (r : ℝ) ≤ m := by exact_mod_cast (by omega : r ≤ m)
    gcongr
  have hone : (1 : ℝ) ≤ (m + 1) * 2 ^ m := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ one_le_two)
  have hc₀ : (0 : ℝ) ≤ (r + 1) * 2 ^ m := by positivity
  set c : ℝ := (m + 1) * 2 ^ m with hc
  have b₂ := t₂.trans (mul_le_mul hrm (c₂.trans c₃) (mul_nonneg hΛ₀ hZ) (hc₀.trans hrm))
  have b₅ := t₅.trans (mul_le_mul_of_nonneg_right hrm hY₀)
  have b₆ := t₆.trans (mul_le_mul hrm c₃ (mul_nonneg hΛ₀ (mul_nonneg hΛ₀ hZ)) (hc₀.trans hrm))
  have hYc : Y₃ ≤ c * Y₃ := le_mul_of_one_le_left hY₀ hone
  have hmain : N₂ (d.P * d.D (r + 2) (d.W b F)) ≤ 6 * (c * Y₃) := by
    rw [d.P_mul_D r (d.W b F)]
    refine (map_add_le_add N₂ _ _).trans ?_
    refine (add_le_add ((map_sub_le_add N₂ _ _).trans (add_le_add
      ((map_add_le_add N₂ _ _).trans (add_le_add ((map_sub_le_add N₂ _ _).trans
        (add_le_add ((map_sub_le_add N₂ _ _).trans (add_le_add t₁ b₂)) t₃)) t₄)) b₅)) b₆).trans ?_
    linarith
  refine (hN.inv _).trans ((mul_le_mul_of_nonneg_left hmain hΛ₀).trans ?_)
  have hfin : K ^ (r + 2) * Q = 2 * (Λ * (6 * (c * Y₃))) := by
    rw [pow_succ, hY₃, hZdef, hc, hKdef, recoveryFactor]
    ring
  rw [hfin]
  have : 0 ≤ Λ * (6 * (c * Y₃)) := by positivity
  linarith

/-- The terms of order `i + |b|` in the norm `𝓝_m` on the outer interval: the derivatives `∂_x^i
Y^b` of `F, F_x, D₀ F, ∇_* F` (`D₀` is `∂_Ω` in the paper). The angular gradient is weighted by the
coefficients of `Δ_*`, which are one for the rotations. -/
@[expose] noncomputable def orderTerm (d : JoinedOuterCalculus J A) (N : Seminorm ℝ A) (F : A)
    (i : ℕ) (b : List J) : ℝ :=
  N (d.D i (d.W b F)) + N (d.D (i + 1) (d.W b F)) + N (d.D i (d.D₀ (d.W b F))) +
    ∑ j, |d.rot j| * N (d.D i (d.Y j (d.W b F)))

/-- The part of the norm `𝓝_m` on the outer interval. -/
@[expose] noncomputable def orderNorm (d : JoinedOuterCalculus J A) (N : Seminorm ℝ A) (m : ℕ)
    (F : A) : ℝ :=
  joinedLowSum (joinedWordSum (d.orderTerm N F)) (m + 1)

theorem orderTerm_nonneg (d : JoinedOuterCalculus J A) (N : Seminorm ℝ A) (F : A) (i : ℕ)
    (b : List J) : 0 ≤ d.orderTerm N F i b := by
  unfold orderTerm
  positivity

theorem orderNorm_nonneg (d : JoinedOuterCalculus J A) (N : Seminorm ℝ A) (m : ℕ) (F : A) :
    0 ≤ d.orderNorm N m F :=
  joinedLowSum_nonneg (joinedWordSum_nonneg (d.orderTerm_nonneg N F)) _

/-- The loss in (5.44) on the outer interval. -/
@[expose] def outerLoss (J : Type*) [Fintype J] (m : ℕ) (Λ : ℝ) : ℝ :=
  (m + 1) * ((m + 1) * (((Fintype.card J : ℝ) + 1) ^ m *
    (4 * Λ ^ 2 * (2 * recoveryFactor m Λ ^ (m + 1)))))

/-- Section 5.5, (5.44) on the outer interval. On the region `θ = 1` the energies of the commuted
fields are used, and off the support of the large perturbation the radial derivatives are recovered
from the equation. -/
theorem RegionBounds.orderNorm_le (hN : d.RegionBounds N N₁ N₂ m Λ) {σ σθ β M₀ ε₁ : ℝ}
    (hd : d.Bounds N m σ σθ β ν M₀ M ε₁)
    (hB : d.EnergyBounds N F B ν M) (htime : ∀ b, N (d.D₀ (d.W b F)) ≤ M * B 0 b)
    (hν : ν ≤ Λ) (hM : M ≤ Λ) {X h : A}
    (heq : d.L F + d.T 0 F + X = h) {H R : ℝ} (hH₀ : 0 ≤ H) (hR₀ : 0 ≤ R)
    (hH : ∀ i b, i + b.length + 1 ≤ m → N₂ (d.D i (d.W b h)) ≤ H)
    (hX : ∀ i b, i + b.length + 1 ≤ m → N₂ (d.D i (d.W b X)) ≤ R) :
    d.orderNorm N m F ≤ outerLoss J m Λ * (Low (m + 1) + H + R) := by
  have hΛ := hN.one_le
  have hΛ₀ : 0 ≤ Λ := zero_le_one.trans hΛ
  have hK := one_le_recoveryFactor m hΛ
  have hrec := hN.radial_recovery hB hν hM heq hH₀ hR₀ hH hX
  have hE := hB.low_nonneg (m + 1)
  unfold outerLoss
  set K := recoveryFactor m Λ
  set Q := Low (m + 1) + H + R with hQdef
  have hEQ : Low (m + 1) ≤ Q := by linarith
  have hQ : 0 ≤ Q := hE.trans hEQ
  set Z := 2 * K ^ (m + 1) * Q with hZdef
  have hKQ : Q ≤ K ^ (m + 1) * Q := le_mul_of_one_le_left hQ (one_le_pow₀ hK)
  have hZ : 0 ≤ Z := by positivity
  have hQZ : Q ≤ Z := by rw [hZdef, mul_assoc]; linarith
  have hΛZ : Z ≤ Λ * Z := le_mul_of_one_le_left hZ hΛ
  have hB0 (b : List J) (hb : b.length ≤ m) : B 0 b ≤ Z :=
    (hB.le_low 0 b).trans ((hB.low_mono (by omega)).trans (hEQ.trans hQZ))
  have hrad (i : ℕ) (b : List J) (hi : 1 ≤ i) (hib : i + b.length ≤ m + 1) :
      N (d.D i (d.W b F)) ≤ Z := by
    obtain ⟨r, rfl⟩ : ∃ r, i = r + 1 := ⟨i - 1, by omega⟩
    have h₁ := (hN.cutoff r _).trans
      (hd.radial_le_low hB b (i := r) (n := m + 1) (by omega) (by omega))
    have h₂ := (hrec (r + 1) b hi hib).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK (by omega : r + 1 ≤ m + 1)) hQ)
    refine (hN.le_add _).trans ((add_le_add h₁ h₂).trans ?_)
    rw [hZdef, mul_assoc]
    linarith
  have hterm (i : ℕ) (b : List J) (hib : i + b.length ≤ m) :
      d.orderTerm N F i b ≤ 4 * Λ ^ 2 * Z := by
    have h₁ : N (d.D i (d.W b F)) ≤ Λ * Z := by
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · exact (hB.value b).trans (mul_le_mul hM (hB0 b (by omega)) (hB.nonneg _ _) hΛ₀)
      · exact (hrad i b hi (by omega)).trans hΛZ
    have h₂ : N (d.D (i + 1) (d.W b F)) ≤ Z := hrad (i + 1) b (by omega) (by omega)
    have h₃ : N (d.D i (d.D₀ (d.W b F))) ≤ Λ * Z := by
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · exact (htime b).trans (mul_le_mul hM (hB0 b (by omega)) (hB.nonneg _ _) hΛ₀)
      · rw [d.D_D₀, D₀_apply]
        calc
          _ ≤ ∑ j, N (d.time j • d.Y j (d.D i (d.W b F))) := joinedSeminorm_sum_le N _ _
          _ ≤ ∑ j, |d.time j| * Z := by
            refine sum_le_sum fun j _ => ?_
            rw [map_smul_eq_mul, Real.norm_eq_abs, ← d.D_Y, ← derivationWord_cons]
            exact mul_le_mul_of_nonneg_left (hrad i (j :: b) hi
              (by rw [List.length_cons]; omega)) (abs_nonneg _)
          _ ≤ _ := by
            rw [← sum_mul]
            exact mul_le_mul_of_nonneg_right hN.time_le hZ
    have h₄ : ∑ j, |d.rot j| * N (d.D i (d.Y j (d.W b F))) ≤ Λ * (Λ * Z) := by
      calc
        _ ≤ ∑ j, |d.rot j| * (Λ * Z) := by
          refine sum_le_sum fun j _ => ?_
          by_cases hj : d.rot j = 0
          · simp [hj]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rcases Nat.eq_zero_or_pos i with rfl | hi
          · exact (hB.angular j b hj).trans
              (mul_le_mul hν (hB0 b (by omega)) (hB.nonneg _ _) hΛ₀)
          · rw [← derivationWord_cons]
            exact (hrad i (j :: b) hi (by rw [List.length_cons]; omega)).trans hΛZ
        _ ≤ _ := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right hN.rot_le (mul_nonneg hΛ₀ hZ)
    have h₅ : Λ * Z ≤ Λ * (Λ * Z) := le_mul_of_one_le_left (mul_nonneg hΛ₀ hZ) hΛ
    have h₆ : 4 * Λ ^ 2 * Z = 4 * (Λ * (Λ * Z)) := by ring
    rw [orderTerm, h₆]
    linarith
  have hword (i k : ℕ) (hik : i + k ≤ m) : joinedWordSum (d.orderTerm N F) i k ≤
      ((Fintype.card J : ℝ) + 1) ^ m * (4 * Λ ^ 2 * Z) := by
    calc
      _ ≤ ∑ _b : Fin k → J, 4 * Λ ^ 2 * Z :=
        sum_le_sum fun b _ => hterm i _ (by rwa [List.length_ofFn])
      _ = (Fintype.card J : ℝ) ^ k * (4 * Λ ^ 2 * Z) := by
        rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_fin]
        push_cast
        rfl
      _ ≤ _ := by
        have h₄ : (0 : ℝ) ≤ Fintype.card J := Nat.cast_nonneg _
        exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ h₄ (by linarith) k).trans
          (pow_le_pow_right₀ (by linarith) (by omega))) (by positivity)
  have hord (n : ℕ) (hn : n ≤ m) : joinedOrderSum (joinedWordSum (d.orderTerm N F)) n ≤
      (m + 1) * (((Fintype.card J : ℝ) + 1) ^ m * (4 * Λ ^ 2 * Z)) := by
    calc
      _ ≤ ∑ _z ∈ antidiagonal n, ((Fintype.card J : ℝ) + 1) ^ m * (4 * Λ ^ 2 * Z) :=
        sum_le_sum fun z hz => hword _ _ (by have := mem_antidiagonal.1 hz; omega)
      _ ≤ _ := by
        rw [sum_const, Nat.card_antidiagonal, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hn) (by positivity)
  calc
    _ ≤ ∑ _n ∈ range (m + 1),
        ((m : ℝ) + 1) * (((Fintype.card J : ℝ) + 1) ^ m * (4 * Λ ^ 2 * Z)) :=
      sum_le_sum fun n hn => hord n (by have := mem_range.1 hn; omega)
    _ = _ := by
      rw [sum_const, card_range, nsmul_eq_mul, hZdef]
      push_cast
      ring

end JoinedOuterCalculus

end NLW
