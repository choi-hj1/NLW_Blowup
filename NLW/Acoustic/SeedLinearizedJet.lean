module

public import NLW.Acoustic.SeedTrialOpArgument
public import NLW.Acoustic.SeedTrialOpDamping
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The true linearization in the ball on jets

Section 6.5. At a graph `g_b + (α ε / 2) u` the true linearization evaluates the principal tensor
and its derivative at the endpoint, and contracts the derivative with the second derivatives of the
whole graph. The additional contraction with the second derivatives of `u` carries the factor `α ε /
2`. The reciprocal of `W_b`, which can be exponentially large, enters it only in the ratio `α /
W_b`. This file proves polynomial bounds of the value of the linearization on test jets, and the
Lipschitz bound in the first and second jets of `u`, at one point of a chart.
-/

public section

open Filter Set
open scoped BigOperators Topology

namespace NLW

variable {n : ℕ} {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- The second jet of `u` with derivatives through order `m` at most `A`. -/
structure SeedLinearizedSecond (m : ℕ) (A : ℝ) (Q : D → SeedHessianJet n) (x : D) : Prop where
  hess : ∀ i j, SeedTrialOpJet m (fun y => (Q y).1 i j) x A
  mixed : ∀ i, SeedTrialOpJet m (fun y => (Q y).2.1 i) x A
  time : SeedTrialOpJet m (fun y => (Q y).2.2) x A

/-- The bounds of the base with its Hessian replaced by `α ε / 2` times a polynomially bounded
second jet. The contraction with the gradient, divided by `W_b`, contains `α / W_b`. -/
private theorem exists_base_second (m k : ℕ) : ∃ N ≥ k, ∀ {Λ α ε : ℝ} {p : D → SeedFirstJet n}
    {H Q : D → SeedHessianJet n} {x : D}, SeedTrialOpScale m n Λ 0 α ε →
    SeedTrialOpBase m k Λ α p H x → SeedLinearizedSecond m (Λ ^ k) Q x →
      SeedTrialOpBase m N Λ α p (fun y => (α * ε / 2) • Q y) x := by
  refine ⟨k + (k + (k + k + 1) + 1 + 1 + 1) + 1, by omega, ?_⟩
  intro Λ α ε p H Q x hs hb hQ
  have h0 := hs.nonneg
  have h1 := hs.one_le
  have h00 : (0 : ℝ) ≤ 0 := le_rfl
  have hc : |α * ε / 2| ≤ 1 := by
    have h : α * ε ≤ 1 :=
      (mul_le_mul hs.alpha_le hs.eps_le hs.eps zero_le_one).trans (one_mul 1).le
    rw [abs_of_nonneg (by have := mul_nonneg hs.alpha hs.eps; linarith)]
    linarith
  have hε : |ε / 2| ≤ 1 := by
    rw [abs_of_nonneg (by linarith [hs.eps])]
    linarith [hs.eps_le]
  have up {f : D → ℝ} {l : ℕ} (hf : SeedTrialOpJet m f x (Λ ^ l))
      (hl : l ≤ k + (k + (k + k + 1) + 1 + 1 + 1) + 1) :
      SeedTrialOpJet m f x (Λ ^ (k + (k + (k + k + 1) + 1 + 1 + 1) + 1)) :=
    hf.mono (pow_le_pow_right₀ h1 hl)
  have sc {f : D → ℝ} (hf : SeedTrialOpJet m f x (Λ ^ k)) :
      SeedTrialOpJet m (fun y => α * ε / 2 * f y) x (Λ ^ k) :=
    (hf.const_mul _).mono (mul_le_of_le_one_left (pow_nonneg h0 k) hc)
  have hP := fun i => SeedTrialOpPair.same (hb.space i) h0 h00
  have hsum := SeedTrialOpPair.sum (fun i => SeedTrialOpPair.sum (fun j =>
    (SeedTrialOpPair.same (hQ.hess i j) h0 h00).mul ((hP i).mul (hP j) hs.threshold h00)
      hs.threshold h00) (by simpa using hs.card) h0 h00) (by simpa using hs.card) h0 h00
  have hcon := (SeedTrialOpPair.same hb.gap h0 h00).mul (SeedTrialOpPair.same
    ((hsum.left.const_mul (ε / 2)).mono (mul_le_of_le_one_left (pow_nonneg h0 _) hε)) h0 h00)
      hs.threshold h00
  refine ⟨up hb.slope (by omega), fun i => up (hb.space i) (by omega),
    fun i j => up (sc (hQ.hess i j)) (by omega), fun i => up (sc (hQ.mixed i)) (by omega),
    up (sc hQ.time) (by omega), up hb.gap (by omega),
    up (hcon.left.congr (Eventually.of_forall fun y => ?_)) le_rfl, hb.ne⟩
  simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem SeedTrialOpScale.linearized_eta_zero {m : ℕ} {Λ η α ε : ℝ} (h : SeedTrialOpScale m n Λ η α ε) :
    SeedTrialOpScale m n Λ 0 α ε :=
  ⟨h.threshold, h.card, le_rfl, h.alpha, h.alpha_le, h.eps, h.eps_le⟩

/-- Section 6.5: the contraction of the derivative of the tensor at the endpoint with `α ε / 2`
times a second jet `Q`. -/
theorem exists_seedLinearized_correction_pair (m k : ℕ) : ∃ N : ℕ, ∀ {Λ η α ε : ℝ}
    {p v w : D → SeedFirstJet n} {H Q : D → SeedHessianJet n} {x : D},
    SeedTrialOpScale m n Λ η α ε → SeedTrialOpBase m k Λ α p H x →
    SeedTrialOpFirst m Λ η k v w x → SeedTrialOpGap α (α * ε / 2) (p x) (v x) 1 →
    SeedTrialOpGap α (α * ε / 2) (p x) (w x) 1 → SeedLinearizedSecond m (Λ ^ k) Q x →
    ∀ {q : D → SeedFirstJet n} {K : D → SeedHessianJet n}, SeedTrialOpTest m k Λ q K x →
    SeedTrialOpPair m Λ (ε * η) N
      (fun y => seedContract ((α * ε / 2) • Q y)
        (seedTensorVariation α (seedJetSegment (p y) (v y) (α * ε / 2) 1) (q y)))
      (fun y => seedContract ((α * ε / 2) • Q y)
        (seedTensorVariation α (seedJetSegment (p y) (w y) (α * ε / 2) 1) (q y))) x := by
  obtain ⟨M, hkM, hM⟩ := exists_base_second (n := n) (D := D) m k
  obtain ⟨N, hN⟩ := exists_seedTrialOp_variation_pair (n := n) (D := D) m M
  refine ⟨N, ?_⟩
  intro Λ η α ε p v w H Q x hs hb hv hgv hgw hQ q K hK
  have h1 := hs.one_le
  have hp : Λ ^ k ≤ Λ ^ M := pow_le_pow_right₀ h1 hkM
  have hτ : SeedTrialOpJet m (fun _ : D => (1 : ℝ)) x 1 := .const abs_one.le
  exact hN (τ := fun _ => 1) hs hτ (hM hs.linearized_eta_zero hb hQ)
    ⟨hv.time.mono h1 hs.eta hkM, fun i => (hv.space i).mono h1 hs.eta hkM⟩ hgv hgw
    ⟨hK.time.mono hp, fun i => (hK.space i).mono hp, fun i j => (hK.hess i j).mono hp,
      fun i => (hK.mixed i).mono hp, hK.second.mono hp⟩

/-- The second jets of two corrections and of their difference. -/
structure SeedLinearizedTwo (m : ℕ) (Λ η : ℝ) (k : ℕ) (V W : D → SeedHessianJet n) (x : D) :
    Prop where
  left : SeedLinearizedSecond m (Λ ^ k) V x
  right : SeedLinearizedSecond m (Λ ^ k) W x
  sub : SeedLinearizedSecond m (Λ ^ k * η) (fun y => V y - W y) x

theorem seedLinearized_contract_add (H K T : SeedHessianJet n) :
    seedContract (H + K) T = seedContract H T + seedContract K T := by
  simp only [seedContract_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, mul_add,
    Finset.sum_add_distrib]
  ring

theorem seedLinearized_contract_smul (s : ℝ) (K T : SeedHessianJet n) :
    seedContract (s • K) T = s * seedContract K T := by
  simp only [seedContract_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.mul_sum]
  refine congrArg₂ _ (congrArg₂ _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl
    fun j _ => ?_) (Finset.sum_congr rfl fun i _ => ?_)) ?_ <;> ring

/-- The value on the jet `q, K` of the true linearization at the endpoint: `p, H` are the jets of the
base and `v, V` those of the correction, with the factor `c`. -/
@[expose] noncomputable def seedLinearizedValue (α c : ℝ) (p v q : SeedFirstJet n)
    (H V K : SeedHessianJet n) : ℝ :=
  acousticInteriorVariation α 0 (seedJetSegment p v c 1) q (H + c • V) K

theorem seedLinearizedValue_eq (α c : ℝ) (p v q : SeedFirstJet n) (H V K : SeedHessianJet n) :
    seedLinearizedValue α c p v q H V K = seedContract K (seedTensor α (seedJetSegment p v c 1)) +
      seedContract H (seedTensorVariation α (seedJetSegment p v c 1) q) +
        seedContract (c • V) (seedTensorVariation α (seedJetSegment p v c 1) q) := by
  rw [seedLinearizedValue, acousticInteriorVariation, seedLinearized_contract_add, mul_zero, zero_mul,
    add_zero, add_assoc]

/-- Section 6.5, at one point of a chart: the value of the true linearization on test jets with
derivatives through order `m` at most `Λ ^ k` is at most `Λ ^ N` in these derivatives, and its
change is at most `Λ ^ N η`, where `η > 0` bounds the change of the first and second jets of the
correction. Assumed are the bounds of the base in `SeedTrialOpBase` and the lower bound one half of
the two normalized denominators at the endpoint. -/
theorem exists_seedLinearizedValue_pair (m k : ℕ) : ∃ N : ℕ, ∀ {Λ η α ε : ℝ}
    {p v w : D → SeedFirstJet n} {H V W : D → SeedHessianJet n} {x : D}, 0 < η →
    SeedTrialOpScale m n Λ η α ε → SeedTrialOpBase m k Λ α p H x →
    SeedTrialOpFirst m Λ η k v w x → SeedTrialOpGap α (α * ε / 2) (p x) (v x) 1 →
    SeedTrialOpGap α (α * ε / 2) (p x) (w x) 1 → SeedLinearizedTwo m Λ η k V W x →
    ∀ {q : D → SeedFirstJet n} {K : D → SeedHessianJet n}, SeedTrialOpTest m k Λ q K x →
    SeedTrialOpPair m Λ η N
      (fun y => seedLinearizedValue α (α * ε / 2) (p y) (v y) (q y) (H y) (V y) (K y))
      (fun y => seedLinearizedValue α (α * ε / 2) (p y) (w y) (q y) (H y) (W y) (K y)) x := by
  obtain ⟨N₁, h₁⟩ := exists_seedTrialOp_principal_pair (n := n) (D := D) m k
  obtain ⟨N₂, h₂⟩ := exists_seedTrialOp_variation_pair (n := n) (D := D) m k
  obtain ⟨N₃, h₃⟩ := exists_seedLinearized_correction_pair (n := n) (D := D) m k
  refine ⟨N₁ + N₂ + 1 + (N₃ + N₃ + 1) + 1, ?_⟩
  intro Λ η α ε p v w H V W x hη hs hb hv hgv hgw hV q K hK
  have h1 := hs.one_le
  have h0 := hs.nonneg
  have hτ : SeedTrialOpJet m (fun _ : D => (1 : ℝ)) x 1 := .const abs_one.le
  have hle : ε * η ≤ η := mul_le_of_le_one_left hη.le hs.eps_le
  have a₁ := (h₁ (τ := fun _ => 1) hs hτ hb hv hgv hgw hK).eta_mono h0 hle
  have a₂ := (h₂ (τ := fun _ => 1) hs hτ hb hv hgv hgw hK).eta_mono h0 hle
  have a₃ := (h₃ hs hb hv hgv hgw hV.right hK).eta_mono h0 hle
  -- the change of the second jet, normalized
  have hn : SeedLinearizedSecond m (Λ ^ k) (fun y => η⁻¹ • (V y - W y)) x := by
    have key {f : D → ℝ} (hf : SeedTrialOpJet m f x (Λ ^ k * η)) :
        SeedTrialOpJet m (fun y => η⁻¹ * f y) x (Λ ^ k) := by
      refine (hf.const_mul η⁻¹).mono (le_of_eq ?_)
      rw [abs_of_pos (inv_pos.2 hη), mul_comm (Λ ^ k), inv_mul_cancel_left₀ hη.ne']
    exact ⟨fun i j => key (hV.sub.hess i j), fun i => key (hV.sub.mixed i), key hV.sub.time⟩
  have a₄ := (h₃ hs hb hv hgv hgw hn hK).left
  have a₅ : SeedTrialOpPair m Λ η (N₃ + N₃ + 1)
      (fun y => seedContract ((α * ε / 2) • V y)
        (seedTensorVariation α (seedJetSegment (p y) (v y) (α * ε / 2) 1) (q y)))
      (fun y => seedContract ((α * ε / 2) • W y)
        (seedTensorVariation α (seedJetSegment (p y) (w y) (α * ε / 2) 1) (q y))) x := by
    have hN : Λ ^ N₃ ≤ Λ ^ (N₃ + N₃ + 1) := pow_le_pow_right₀ h1 (by omega)
    have h₄ := (h₃ hs hb hv hgv hgw hV.left hK).left
    refine ⟨h₄.mono hN, a₃.right.mono hN, ?_⟩
    refine (((a₄.const_mul η).add a₃.diff).congr (Eventually.of_forall fun y => ?_)).mono ?_
    · beta_reduce
      rw [seedLinearized_contract_smul, seedLinearized_contract_smul, seedLinearized_contract_smul, seedLinearized_contract_smul,
        seedLinearized_contract_smul]
      have h₅ := seedLinearized_contract_add (V y - W y) (W y)
        (seedTensorVariation α (seedJetSegment (p y) (v y) (α * ε / 2) 1) (q y))
      rw [sub_add_cancel] at h₅
      rw [h₅]
      field_simp
      ring
    · rw [abs_of_pos hη]
      have h₆ : Λ ^ N₃ + Λ ^ N₃ ≤ Λ ^ (N₃ + N₃ + 1) := by
        have h₇ : Λ ^ N₃ ≤ Λ ^ (N₃ + N₃) := pow_le_pow_right₀ h1 (by omega)
        have h₈ : Λ ^ (N₃ + N₃) * 2 ≤ Λ ^ (N₃ + N₃) * Λ :=
          mul_le_mul_of_nonneg_left hs.two_le (pow_nonneg h0 _)
        rw [pow_succ]
        linarith
      calc _ = (Λ ^ N₃ + Λ ^ N₃) * η := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h₆ hη.le
  refine ((a₁.add a₂ hs.two_le hη.le).add a₅ hs.two_le hη.le).congr
    (Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_)
  · exact seedLinearizedValue_eq _ _ _ _ _ _ _ _
  · exact seedLinearizedValue_eq _ _ _ _ _ _ _ _

end NLW
