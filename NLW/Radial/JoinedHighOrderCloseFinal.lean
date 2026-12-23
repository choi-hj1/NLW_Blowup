module

public import NLW.Radial.JoinedHighOrderCloseEnergy
public import NLW.Radial.JoinedHighOrderCloseRadial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The linear estimate of order `m` for all small `ε`

Section 5.5, (5.12) at order `m`. The estimate of the commuted energies, the recovery of all
derivatives on the outer interval and the elliptic estimate in the ball are combined. The exponent
of the loss depends only on `m` and on the exponent `a` of the polynomial bounds of the
coefficients. The threshold for `ε` depends also on the numerical constants. Neither depends on the
regularization parameter.
-/

public section

open Finset Set

namespace NLW

/-- A nonnegative function of `t = ε⁻¹ ≥ 1` bounded by a multiple of `t ^ n`. -/
@[expose] def JoinedPolyBound (f : ℝ → ℝ) (n : ℕ) : Prop :=
  ∃ C, 0 ≤ C ∧ ∀ t, 1 ≤ t → 0 ≤ f t ∧ f t ≤ C * t ^ n

namespace JoinedPolyBound

variable {f g : ℝ → ℝ} {i j n : ℕ}

theorem const {c : ℝ} (hc : 0 ≤ c) (n : ℕ) : JoinedPolyBound (fun _ => c) n :=
  ⟨c, hc, fun _ ht => ⟨hc, le_mul_of_one_le_right hc (one_le_pow₀ ht)⟩⟩

theorem pow_self (n : ℕ) : JoinedPolyBound (fun t => t ^ n) n :=
  ⟨1, zero_le_one, fun _ ht => ⟨pow_nonneg (zero_le_one.trans ht) _, (one_mul _).ge⟩⟩

theorem add (hf : JoinedPolyBound f n) (hg : JoinedPolyBound g n) :
    JoinedPolyBound (fun t => f t + g t) n := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨D, hD, hg⟩ := hg
  refine ⟨C + D, add_nonneg hC hD, fun t ht => ⟨add_nonneg (hf t ht).1 (hg t ht).1, ?_⟩⟩
  rw [add_mul]
  exact add_le_add (hf t ht).2 (hg t ht).2

theorem mul (hf : JoinedPolyBound f i) (hg : JoinedPolyBound g j) :
    JoinedPolyBound (fun t => f t * g t) (i + j) := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨D, hD, hg⟩ := hg
  refine ⟨C * D, mul_nonneg hC hD, fun t ht => ⟨mul_nonneg (hf t ht).1 (hg t ht).1, ?_⟩⟩
  have ht₀ : 0 ≤ t := zero_le_one.trans ht
  calc
    _ ≤ (C * t ^ i) * (D * t ^ j) :=
      mul_le_mul (hf t ht).2 (hg t ht).2 (hg t ht).1 (by positivity)
    _ = _ := by ring

theorem pow (hf : JoinedPolyBound f i) (k : ℕ) : JoinedPolyBound (fun t => f t ^ k) (i * k) := by
  obtain ⟨C, hC, hf⟩ := hf
  refine ⟨C ^ k, pow_nonneg hC k, fun t ht => ⟨pow_nonneg (hf t ht).1 k, ?_⟩⟩
  calc
    _ ≤ (C * t ^ i) ^ k := pow_le_pow_left₀ (hf t ht).1 (hf t ht).2 k
    _ = _ := by ring

theorem mono (hf : JoinedPolyBound f i) (hij : i ≤ j) : JoinedPolyBound f j := by
  obtain ⟨C, hC, hf⟩ := hf
  exact ⟨C, hC, fun t ht => ⟨(hf t ht).1, (hf t ht).2.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht hij) hC)⟩⟩

theorem const_mul {c : ℝ} (hc : 0 ≤ c) (hf : JoinedPolyBound f n) :
    JoinedPolyBound (fun t => c * f t) n := by
  simpa only [zero_add] using (const hc 0).mul hf

end JoinedPolyBound

namespace JoinedCommutedProblem

/-- The polynomial factor in the bound of the commuted energies at `ε = t⁻¹`,
with coefficients of size `t ^ a`. -/
@[expose] noncomputable def energyLoss (J : Type*) [Fintype J] (m a : ℕ) (C₀ C₁ M₀ t : ℝ) : ℝ :=
  (1 + 2 * (m + 1) * (4 * (couplingConstant J m C₀ C₁ + 1)) ^ m *
    (couplingConstant J m C₀ C₁ + returnConstant J m C₀ M₀ +
      returnConstant J m C₀ (t ^ a) * t + 1)) ^ (m + 1) *
    (wordCount J m * ((3 * C₀ * (m + 2) + t ^ a) * t))

/-- The polynomial factor in (5.44) at `ε = t⁻¹`. -/
@[expose] noncomputable def directionLoss (J : Type*) [Fintype J] (m a : ℕ) (t : ℝ) : ℝ :=
  (1 + t ^ a) * JoinedOuterCalculus.outerLoss J m (t ^ a) + t ^ a

/-- The exponent of the loss of the commuted energies. -/
@[expose] def energyExponent (m a : ℕ) : ℕ := (3 * a + 1) * (m + 1) + (a + 1)

/-- The exponent of the loss in (5.44). -/
@[expose] def directionExponent (m a : ℕ) : ℕ := a + (2 * a + 4 * a * (m + 1))

/-- The exponent in (5.12) at order `m`. It depends only on `m` and on the exponent `a` of the
polynomial coefficient bounds. -/
@[expose] def orderExponent (m a : ℕ) : ℕ := 2 * directionExponent m a + energyExponent m a + 1

variable {J : Type*} [Fintype J]

private theorem wordCount_nonneg (m : ℕ) : 0 ≤ wordCount J m := by
  unfold wordCount
  positivity

theorem energyLoss_polyBound (m a : ℕ) {C₀ C₁ M₀ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hM₀ : 1 ≤ M₀) : JoinedPolyBound (energyLoss J m a C₀ C₁ M₀) (energyExponent m a) := by
  have hw := wordCount_nonneg (J := J) m
  have hM₀' : 0 ≤ M₀ := zero_le_one.trans hM₀
  have hc : 0 ≤ couplingConstant J m C₀ C₁ := by
    unfold couplingConstant
    positivity
  have hr : 0 ≤ returnConstant J m C₀ M₀ := by
    unfold returnConstant JoinedOuterCalculus.commutatorConstant
    positivity
  have h₁ : JoinedPolyBound (fun t : ℝ => returnConstant J m C₀ (t ^ a) * t) (3 * a + 1) := by
    have h₂ := (((JoinedPolyBound.pow_self a).pow 3).mul (JoinedPolyBound.pow_self 1)).const_mul
      (c := wordCount J m * (18 * C₀ * (m + 2) * ((m + 2) * 2 ^ (m + 2)))) (by positivity)
    convert h₂ using 1
    · funext t
      unfold returnConstant JoinedOuterCalculus.commutatorConstant
      ring
    · ring
  have h₃ := (((JoinedPolyBound.const hc _).add (JoinedPolyBound.const hr _)).add h₁).add
    (JoinedPolyBound.const zero_le_one _)
  have h₄ := (((JoinedPolyBound.const zero_le_one _).add (h₃.const_mul
    (c := 2 * (m + 1) * (4 * (couplingConstant J m C₀ C₁ + 1)) ^ m) (by positivity))).pow (m + 1))
  have h₅ := (((JoinedPolyBound.const (c := 3 * C₀ * (m + 2)) (by positivity) a).add
    (JoinedPolyBound.pow_self a)).mul (JoinedPolyBound.pow_self 1)).const_mul hw
  have h₆ := h₄.mul h₅
  simp only [pow_one] at h₆
  exact h₆

theorem directionLoss_polyBound (m a : ℕ) :
    JoinedPolyBound (directionLoss J m a) (directionExponent m a) := by
  have h₁ : JoinedPolyBound (fun t : ℝ => JoinedOuterCalculus.outerLoss J m (t ^ a))
      (2 * a + 4 * a * (m + 1)) := by
    have h₂ := (((JoinedPolyBound.pow_self a).pow 2).mul
      (((JoinedPolyBound.pow_self a).pow 4).pow (m + 1))).const_mul
      (c := (m + 1) * ((m + 1) * (((Fintype.card J : ℝ) + 1) ^ m *
        (8 * (6 * (m + 1) * 2 ^ (m + 1)) ^ (m + 1))))) (by positivity)
    convert h₂ using 1
    · funext t
      unfold JoinedOuterCalculus.outerLoss JoinedOuterCalculus.recoveryFactor
      rw [mul_pow (6 * ((m : ℝ) + 1) * 2 ^ (m + 1)) ((t ^ a) ^ 4) (m + 1)]
      ring
    · ring
  exact (((JoinedPolyBound.const zero_le_one a).add (JoinedPolyBound.pow_self a)).mul h₁).add
    ((JoinedPolyBound.pow_self a).mono (Nat.le_add_right _ _))

/-- The arithmetic of the last step: the threshold for `ε` and the final loss. -/
theorem exists_threshold (m a : ℕ) {C₀ C₁ M₀ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hM₀ : 1 ≤ M₀) :
    ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioo 0 ε₀,
      let G := directionLoss J m a ε⁻¹
      let P := energyLoss J m a C₀ C₁ M₀ ε⁻¹
      0 ≤ G ∧ 0 ≤ P ∧ (G * P + 1) * ((G + 1) * ε ^ orderExponent m a) ≤ 1 / 2 ∧
        2 * (G * (P + 1)) ≤ ε⁻¹ ^ orderExponent m a := by
  obtain ⟨g, hg, hG⟩ := directionLoss_polyBound (J := J) m a
  obtain ⟨q, hq, hP⟩ := energyLoss_polyBound (J := J) m a hC₀ hC₁ hM₀
  set D := 2 * ((g * q + 1) * (g + 1)) + 2 * (g * (q + 1)) + 2 with hD
  have hD₂ : 1 < D := by
    have h₁ : 0 ≤ 2 * ((g * q + 1) * (g + 1)) + 2 * (g * (q + 1)) := by positivity
    linarith
  have hD₀ : 0 < D := zero_lt_one.trans hD₂
  refine ⟨D⁻¹, ⟨inv_pos.2 hD₀, inv_lt_one_of_one_lt₀ hD₂⟩, fun ε hε => ?_⟩
  have hε₀ : 0 < ε := hε.1
  have hDt : D ≤ ε⁻¹ := (le_inv_comm₀ hD₀ hε₀).2 hε.2.le
  set t := ε⁻¹ with ht
  have ht₁ : 1 ≤ t := hD₂.le.trans hDt
  have ht₀ : 0 < t := zero_lt_one.trans_le ht₁
  obtain ⟨hG₀, hG₁⟩ := hG t ht₁
  obtain ⟨hP₀, hP₁⟩ := hP t ht₁
  have hεt : ε = t⁻¹ := (inv_inv ε).symm
  intro G P
  change 0 ≤ G at hG₀
  change G ≤ _ at hG₁
  change 0 ≤ P at hP₀
  change P ≤ _ at hP₁
  set u := directionExponent m a with hu
  set v := energyExponent m a with hv
  have hc : orderExponent m a = 2 * u + v + 1 := rfl
  have p₁ : (1 : ℝ) ≤ t ^ u := one_le_pow₀ ht₁
  have p₂ : (1 : ℝ) ≤ t ^ v := one_le_pow₀ ht₁
  have hGP : G * P + 1 ≤ (g * q + 1) * (t ^ u * t ^ v) := by
    have h₁ := mul_le_mul hG₁ hP₁ hP₀ (by positivity)
    have h₂ : (1 : ℝ) ≤ t ^ u * t ^ v := one_le_mul_of_one_le_of_one_le p₁ p₂
    linarith
  have hG1 : G + 1 ≤ (g + 1) * t ^ u := by linarith
  have hP1 : P + 1 ≤ (q + 1) * t ^ v := by linarith
  refine ⟨hG₀, hP₀, ?_, ?_⟩
  · have h₁ : (G * P + 1) * (G + 1) ≤ (g * q + 1) * (g + 1) * t ^ (2 * u + v) := by
      refine (mul_le_mul hGP hG1 (by positivity) (by positivity)).trans (le_of_eq ?_)
      ring
    have h₂ : 2 * ((g * q + 1) * (g + 1)) ≤ t := by
      have : 0 ≤ 2 * (g * (q + 1)) := by positivity
      linarith
    have h₃ : 2 * ((G * P + 1) * (G + 1)) ≤ t ^ orderExponent m a := by
      rw [hc, pow_succ]
      calc
        _ ≤ (2 * ((g * q + 1) * (g + 1))) * t ^ (2 * u + v) := by linarith
        _ ≤ t * t ^ (2 * u + v) := mul_le_mul_of_nonneg_right h₂ (by positivity)
        _ = _ := mul_comm _ _
    have h₄ : 0 < t ^ orderExponent m a := by positivity
    rw [hεt, inv_pow, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ h₄]
    linarith
  · have h₁ : G * (P + 1) ≤ g * (q + 1) * (t ^ u * t ^ v) := by
      refine (mul_le_mul hG₁ hP1 (by positivity) (by positivity)).trans (le_of_eq ?_)
      ring
    have h₂ : 2 * (g * (q + 1)) ≤ t := by
      have : 0 ≤ 2 * ((g * q + 1) * (g + 1)) := by positivity
      linarith
    calc
      _ ≤ 2 * (g * (q + 1)) * (t ^ u * t ^ v) := by linarith
      _ ≤ t * (t ^ u * t ^ v) := mul_le_mul_of_nonneg_right h₂ (by positivity)
      _ = t ^ (u + v + 1) := by ring
      _ ≤ _ := pow_le_pow_right₀ ht₁ (by omega)

/-- Section 5.5, (5.12) at order `m`. Let the coefficients have polynomial bounds `ε^{-a}`, with
numerical constants `C₀, C₁, M₀` in the terms that are not of lower order. There are a smallness `s`
for the returned terms and a threshold `ε₀`, depending only on `J, m, a, C₀, C₁, M₀`, for which
every solution in the class satisfies `𝓝_m ≤ ε^{-c} 𝓗_m` with `c = orderExponent m a`.

The inputs are the basic estimate (5.40) at order zero with the `j₀` term of (5.39), the bounds of
the commutators with the small perturbation, and the interior elliptic estimate in the ball for the
part `Nball` of the norm there. The latter may use the energies, the outer norm on the overlap, the
source and the small perturbation. Everything on the outer interval is derived. -/
theorem exists_order_estimate (J : Type*) [Fintype J] (m a : ℕ) {C₀ C₁ M₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hC₁ : 0 ≤ C₁) (hM₀ : 1 ≤ M₀) :
    ∃ s ∈ Ioc (0 : ℝ) 1, ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioo 0 ε₀, ∀ σ₀ ∈ Icc 0 s,
      ∀ {A V : Type*} [CommRing A] [Algebra ℝ A] [AddCommGroup V] [Module ℝ V]
        (p : JoinedCommutedProblem J A V) {N N₁ N₂ : Seminorm ℝ A} {Nb : Seminorm ℝ V}
        {𝓑 : V × A → ℝ} {adm : Set (V × A)} {σθ β ν Cb : ℝ},
        ν ≤ ε⁻¹ ^ a → 0 ≤ Cb → Cb ≤ ε⁻¹ ^ a →
        p.toJoinedOuterCalculus.Bounds N m (σ₀ * ε) σθ β ν M₀ (ε⁻¹ ^ a) (C₁ * ε) →
        p.toJoinedOuterCalculus.RegionBounds N N₁ N₂ m (ε⁻¹ ^ a) →
        p.EnergyControl N 𝓑 adm ν (ε⁻¹ ^ a) →
        (∀ z ∈ adm, N (p.D₀ z.2) ≤ ε⁻¹ ^ a * 𝓑 z) →
        p.BasicEstimate N Nb 𝓑 adm m ε C₀ Cb →
        ∀ {z h : V × A} {H Nball e : ℝ}, z ∈ adm →
          p.L z.2 + p.T 0 z.2 + p.Ex z = h.2 → p.Lb z.1 + p.Eb z = h.1 →
          p.SourceBound N Nb m h H →
          (∀ i b, i + b.length + 1 ≤ m → N₂ (p.D i (p.W b h.2)) ≤ H) →
          0 ≤ Nball → 0 ≤ e → e ≤ ε ^ orderExponent m a →
          p.SmallBound N Nb m z (e * (p.orderNorm N m z.2 + Nball)) →
          (∀ i b, i + b.length + 1 ≤ m →
            N₂ (p.D i (p.W b (p.Ex z))) ≤ e * (p.orderNorm N m z.2 + Nball)) →
          Nball ≤ ε⁻¹ ^ a * (p.energySum 𝓑 m z + p.orderNorm N m z.2 + H) +
            e * (p.orderNorm N m z.2 + Nball) →
          p.orderNorm N m z.2 + Nball ≤ ε⁻¹ ^ orderExponent m a * H := by
  set c₁ := 4 * ((m : ℝ) + 1) * (4 * (couplingConstant J m C₀ C₁ + 1)) ^ m with hc₁
  have hM₀' : 0 ≤ M₀ := zero_le_one.trans hM₀
  have hw := wordCount_nonneg (J := J) m
  have hcp : 0 ≤ couplingConstant J m C₀ C₁ := by
    unfold couplingConstant
    positivity
  have hr₀ : 0 ≤ returnConstant J m C₀ M₀ := by
    unfold returnConstant JoinedOuterCalculus.commutatorConstant
    positivity
  have hc₁₀ : 0 ≤ c₁ := by positivity
  have hs₀ : 0 < c₁ * returnConstant J m C₀ M₀ + 1 := by positivity
  obtain ⟨ε₀, hε₀, hthr⟩ := exists_threshold (J := J) m a hC₀ hC₁ hM₀
  refine ⟨(c₁ * returnConstant J m C₀ M₀ + 1)⁻¹, ⟨inv_pos.2 hs₀,
    inv_le_one_of_one_le₀ (le_add_of_nonneg_left (by positivity))⟩, ε₀, hε₀, ?_⟩
  intro ε hε σ₀ hσ₀ A V _ _ _ _ p N N₁ N₂ Nb 𝓑 adm σθ β ν Cb hν hCb₀ hCb hd hN hE htime hbasic
    z h H Nball e hz hx hb hH hH₂ hNb he₀ he hR hR₂ hell
  obtain ⟨hG₀, hP₀, hsmallε, hfinal⟩ := hthr ε hε
  have hεp : 0 < ε := hε.1
  have hε₁ : ε < 1 := hε.2.trans hε₀.2
  have hσ₁ : σ₀ ≤ 1 :=
    hσ₀.2.trans (inv_le_one_of_one_le₀ (le_add_of_nonneg_left (by positivity)))
  have hsmall : c₁ * (returnConstant J m C₀ M₀ * σ₀) ≤ 1 := by
    have h₁ : c₁ * returnConstant J m C₀ M₀ * σ₀ ≤ c₁ * returnConstant J m C₀ M₀ *
        (c₁ * returnConstant J m C₀ M₀ + 1)⁻¹ :=
      mul_le_mul_of_nonneg_left hσ₀.2 (by positivity)
    have h₂ : c₁ * returnConstant J m C₀ M₀ * (c₁ * returnConstant J m C₀ M₀ + 1)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hs₀]
      linarith
    linarith
  set t := ε⁻¹ with ht
  have ht₁ : 1 ≤ t := (one_lt_inv₀ hεp).2 hε₁ |>.le
  have ht₀ : 0 ≤ t := zero_le_one.trans ht₁
  have hΛ : 1 ≤ t ^ a := one_le_pow₀ ht₁
  have hΛ₀ : 0 ≤ t ^ a := zero_le_one.trans hΛ
  set X := p.orderNorm N m z.2 with hXdef
  have hX₀ : 0 ≤ X := JoinedOuterCalculus.orderNorm_nonneg _ _ _ _
  set 𝓝 := X + Nball with h𝓝def
  have h𝓝 : 0 ≤ 𝓝 := add_nonneg hX₀ hNb
  have hH₀ : 0 ≤ H := (apply_nonneg N _).trans (hH.outer 0 [] (Nat.zero_le _))
  have hEb := hE.energyBounds hz
  set S := p.energySum 𝓑 m z with hS
  have hS₀ : 0 ≤ S := joinedLowSum_nonneg (joinedWordSum_nonneg hEb.nonneg) _
  set Go := JoinedOuterCalculus.outerLoss J m (t ^ a) with hGo
  have hGo₀ : 0 ≤ Go := by
    have hrf : 0 ≤ JoinedOuterCalculus.recoveryFactor m (t ^ a) :=
      zero_le_one.trans (JoinedOuterCalculus.one_le_recoveryFactor m hΛ)
    rw [hGo, JoinedOuterCalculus.outerLoss]
    positivity
  set G := directionLoss J m a t with hG
  have hGeq : G = (1 + t ^ a) * Go + t ^ a := rfl
  -- the recovery on the outer interval
  have hout : X ≤ Go * (S + H + e * 𝓝) := by
    refine hN.orderNorm_le hd hEb (fun b => ?_) hν le_rfl hx hH₀ (mul_nonneg he₀ h𝓝) hH₂ hR₂
    have h₁ := htime _ (hE.commuted z hz 0 b)
    simpa only [pair, JoinedOuterCalculus.field, pow_zero, one_mul, derivationPower_zero] using h₁
  have hall : 𝓝 ≤ G * (S + H) + (G + 1) * e * 𝓝 := by
    have h₁ : (1 + t ^ a) * X ≤ (1 + t ^ a) * (Go * (S + H + e * 𝓝)) :=
      mul_le_mul_of_nonneg_left hout (by positivity)
    have h₂ : 0 ≤ t ^ a * (e * 𝓝) := by positivity
    have h₃ : G * (S + H) + (G + 1) * e * 𝓝 = (1 + t ^ a) * (Go * (S + H + e * 𝓝)) +
        t ^ a * (S + H) + t ^ a * (e * 𝓝) + e * 𝓝 := by
      rw [hGeq]
      ring
    rw [h₃]
    change X + Nball ≤ _
    linarith
  -- the estimate of the commuted energies with constants in terms of `ε⁻¹`
  have hR' : p.SmallBound N Nb m z ((G + 1) * e * 𝓝) := by
    have h₁ : e * 𝓝 ≤ (G + 1) * e * 𝓝 := by
      rw [mul_assoc]
      exact le_mul_of_one_le_left (mul_nonneg he₀ h𝓝) (by linarith)
    exact ⟨fun i b hi => (hR.outer i b hi).trans h₁, fun l b hl => (hR.outer_comm l b hl).trans h₁,
      fun l b hl => (hR.ball_comm l b hl).trans h₁⟩
  have hclose := order_le_of_allDirections hεp hC₀ hCb₀ hC₁ hσ₀.1 hd hE hbasic hsmall hz hx hb
    hG₀ hH hR' hall h𝓝
  dsimp only at hclose
  set P' := (1 + 2 * ((m : ℝ) + 1) * (4 * (couplingConstant J m C₀ C₁ + 1)) ^ m *
      (lowerConstant J m C₀ C₁ M₀ (t ^ a) σ₀ ε + 1)) ^ (m + 1) *
        (wordCount J m * ((3 * C₀ * (m + 2) + Cb) / ε)) with hP'
  set P := energyLoss J m a C₀ C₁ M₀ t with hP
  have hrt : 0 ≤ returnConstant J m C₀ (t ^ a) := by
    unfold returnConstant JoinedOuterCalculus.commutatorConstant
    positivity
  have hlow₀ : 0 ≤ lowerConstant J m C₀ C₁ M₀ (t ^ a) σ₀ ε := by
    have := hσ₀.1
    unfold lowerConstant
    positivity
  have hlow : lowerConstant J m C₀ C₁ M₀ (t ^ a) σ₀ ε ≤ couplingConstant J m C₀ C₁ +
      returnConstant J m C₀ M₀ + returnConstant J m C₀ (t ^ a) * t := by
    have := mul_le_of_le_one_right hr₀ hσ₁
    rw [lowerConstant, div_eq_mul_inv]
    linarith
  have hPP : P' ≤ P := by
    rw [hP', hP, energyLoss, div_eq_mul_inv]
    gcongr
  have hP'₀ : 0 ≤ P' := by
    rw [hP']
    positivity
  have hGP : G * P' ≤ G * P := mul_le_mul_of_nonneg_left hPP hG₀
  have he' : (G + 1) * e ≤ (G + 1) * ε ^ orderExponent m a :=
    mul_le_mul_of_nonneg_left he (by linarith)
  have hcond : (G * P' + 1) * ((G + 1) * e) ≤ 1 / 2 :=
    (mul_le_mul (by linarith) he' (by positivity) (by positivity)).trans hsmallε
  refine (hclose hcond).trans (mul_le_mul_of_nonneg_right (le_trans ?_ hfinal) hH₀)
  have h₁ : G * (P' + 1) ≤ G * (P + 1) := mul_le_mul_of_nonneg_left (by linarith) hG₀
  linarith

end JoinedCommutedProblem

end NLW
