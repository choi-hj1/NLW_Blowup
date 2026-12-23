module

public import NLW.Acoustic.SeedTrialOpFamily
public import NLW.Acoustic.JoinedLinearSeedSolver
import NLW.Acoustic.JoinedLinearSeedSpaces
import NLW.Acoustic.JoinedLinearSeedSup
import NLW.Radial.JoinedLinearBaseInverse
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The operator of a trial field as a limit

For the contraction in the proof of Proposition 6.1. A family of small operators given on the smooth
joined fields extends, at fixed parameters, to the trial fields in the ball of radius `r` in the
closure of the smooth fields for the norm of order `m`: the operators of all sequences of smooth
fields with norms at most `2 r` which converge to the trial field have the same limit in the norm of
the bounded operators from the fields of order `32` to the sources of order zero. On the fields of
the ball the limit has values in the sources of the intermediate order.
-/

public section

open Filter Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

/-- A sequence of smooth joined fields with norms at most `2 r` which converges to `v` in the norm of order
`m`. -/
structure SeedTrialOpApprox (q : JoinedParams) (m : ℕ) (y₀ : UnitSphere) (r : ℝ)
    (v : q.FieldSlots m (some y₀)) (z : ℕ → q.fieldSpace) : Prop where
  ball : ∀ n, SeedTrialOpInBall q m y₀ (2 * r) (z n)
  tendsto : Tendsto (fun n => q.fieldJet m (some y₀) (z n)) atTop (𝓝 v)

/-- The map `Ev` from the trial ball to the bounded operators is the limit of the operators of the smooth
fields. -/
@[expose] def SeedTrialOpIsLimit (q : JoinedParams) (m : ℕ) (y₀ : UnitSphere) (r : ℝ)
    (S : q.fieldSpace → JoinedSmallOperator)
    (Ev : q.FieldSlots m (some y₀) → q.Field 32 (some y₀) →L[ℝ] q.SourceSlots 0 (some y₀)) : Prop :=
  ∀ (v : q.FieldSlots m (some y₀)) (z : ℕ → q.fieldSpace), SeedTrialOpApprox q m y₀ r v z →
    Tendsto (fun n => q.smallField (S (z n)) (some y₀)) atTop (𝓝 (Ev v))

section Sequences

variable {q : JoinedParams} {m : ℕ} {y₀ : UnitSphere} {r : ℝ}

/-- Every element of the trial ball is the limit of smooth fields with norms at most `2 r`. -/
theorem exists_seedTrialOpApprox (hr : 0 < r) {v : q.FieldSlots m (some y₀)} (hv : v ∈ q.seedBall m y₀ r) :
    ∃ z : ℕ → q.fieldSpace, SeedTrialOpApprox q m y₀ r v z := by
  obtain ⟨hv₁, hv₂⟩ := JoinedParams.mem_seedBall.1 hv
  obtain ⟨C, hC, hsup⟩ := q.exists_slotNorm_le_uniform (JoinedLinearBallIndex m) (JoinedLinearOuterIndex m)
    (some y₀)
  have hv₃ : v ∈ closure (LinearMap.range (q.fieldJet m (some y₀)) : Set (q.FieldSlots m (some y₀))) := hv₁
  obtain ⟨x, hx, hxv⟩ := mem_closure_iff_seq_limit.1 hv₃
  choose z hz using hx
  have hlim : Tendsto (fun n => q.fieldJet m (some y₀) (z n)) atTop (𝓝 v) := by
    simpa only [hz] using hxv
  have hdist : Tendsto (fun n => C * ‖q.fieldJet m (some y₀) (z n) - v‖) atTop (𝓝 0) := by
    have h := ((hlim.sub_const v).norm.const_mul C)
    rwa [sub_self, norm_zero, mul_zero] at h
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hdist.eventually (gt_mem_nhds hr))
  refine ⟨fun n => z (n + N), fun n y => ?_, hlim.comp (tendsto_add_atTop_nat N)⟩
  have h₁ : q.fieldJet m (some y₀) (z (n + N)) = v + (q.fieldJet m (some y₀) (z (n + N)) - v) := by abel
  rw [h₁]
  refine (q.slotNorm_add_le (some y) _ _).trans ?_
  have h₂ : q.slotNorm (some y) v ≤ r := hv₂ y
  have h₃ := (hsup (some y) (q.fieldJet m (some y₀) (z (n + N)) - v)).trans
    (hN (n + N) (Nat.le_add_left _ _)).le
  linarith

variable {v w : q.FieldSlots m (some y₀)} {z z' : ℕ → q.fieldSpace}

theorem SeedTrialOpApprox.tendsto_sub (h : SeedTrialOpApprox q m y₀ r v z) (h' : SeedTrialOpApprox q m y₀ r w z') :
    Tendsto (fun n => q.fieldJet m (some y₀) (z n - z' n)) atTop (𝓝 (v - w)) := by
  simp only [map_sub]
  exact h.tendsto.sub h'.tendsto

/-- The localized norms of a lower order of the differences converge. -/
theorem SeedTrialOpApprox.tendsto_fieldNorm (h : SeedTrialOpApprox q m y₀ r v z)
    (h' : SeedTrialOpApprox q m y₀ r w z') {k : ℕ} (hk : k ≤ m) (i : Option UnitSphere) :
    Tendsto (fun n => q.fieldNorm i (q.fieldJet k (some y₀) (z n - z' n))) atTop
      (𝓝 (q.fieldNorm i (q.lowerFieldSlots hk (some y₀) (v - w)))) := by
  simp only [← q.lowerFieldSlots_jet hk (some y₀)]
  exact ((q.continuous_slotNorm i).comp (q.lowerFieldSlots hk (some y₀)).continuous).continuousAt.tendsto.comp
    (h.tendsto_sub h')

/-- The smooth fields converge in the space of the fields of order `32`. -/
theorem SeedTrialOpApprox.tendsto_low (hm : 32 ≤ m) {u : q.Field m (some y₀)} {x : ℕ → q.fieldSpace}
    (h : SeedTrialOpApprox q m y₀ r (u : q.FieldSlots m (some y₀)) x) :
    Tendsto (fun n => q.baseField 32 (some y₀) (x n)) atTop (𝓝 (q.lowerField hm (some y₀) u)) := by
  have h₁ : Tendsto (fun n => q.baseField m (some y₀) (x n)) atTop (𝓝 u) :=
    tendsto_subtype_rng.2 h.tendsto
  have h₂ := ((q.lowerField hm (some y₀)).continuous.tendsto u).comp h₁
  refine h₂.congr fun n => Subtype.ext ?_
  exact q.lowerFieldSlots_jet hm (some y₀) (x n)

/-- A sequence whose differences are bounded by those of two convergent sequences is a Cauchy
sequence. -/
private theorem cauchySeq_of_le {X A B : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup A]
    [SeminormedAddCommGroup B] {f : ℕ → X} {a : ℕ → A} {b : ℕ → B} {C : ℝ} (ha : CauchySeq a) (hb : CauchySeq b)
    (h : ∀ n k, ‖f n - f k‖ ≤ C * (‖a n - a k‖ + ‖b n - b k‖)) : CauchySeq f := by
  rw [cauchySeq_iff_tendsto_dist_atTop_0] at ha hb ⊢
  have h₁ := (ha.add hb).const_mul C
  rw [add_zero, mul_zero] at h₁
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) h₁
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
  exact h p.1 p.2

private theorem tendsto_of_norm_sub_le {X : Type*} [SeminormedAddCommGroup X] {f g : ℕ → X} {A : X} {b : ℕ → ℝ}
    (h : Tendsto f atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 0)) (h' : ∀ n, ‖f n - g n‖ ≤ b n) :
    Tendsto g atTop (𝓝 A) :=
  h.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_eq_norm (f n) (g n)).trans_le (h' n)) hb)

end Sequences

namespace SeedTrialOpFamily

variable {q : JoinedParams} {m mid : ℕ} {y₀ : UnitSphere} {r η Λ Ω₀ : ℝ}
  {S : q.fieldSpace → JoinedSmallOperator}

/-- For the contraction in the proof of Proposition 6.1: the operators of the smooth fields extend
to the trial ball. -/
theorem exists_isLimit (H : SeedTrialOpFamily q m mid y₀ (2 * r) η Λ S)
    (hq : JoinedLinearOrderSmall (m + 1) Ω₀ q) (hm : 7 ≤ m) :
    ∃ Ev : q.FieldSlots m (some y₀) → q.Field 32 (some y₀) →L[ℝ] q.SourceSlots 0 (some y₀),
      SeedTrialOpIsLimit q m y₀ r S Ev := by
  obtain ⟨L, hL, hle⟩ := H.exists_norm_smallField_sub_le hq hm
  have key (v : q.FieldSlots m (some y₀)) : ∃ A : q.Field 32 (some y₀) →L[ℝ] q.SourceSlots 0 (some y₀),
      ∀ z : ℕ → q.fieldSpace, SeedTrialOpApprox q m y₀ r v z →
        Tendsto (fun n => q.smallField (S (z n)) (some y₀)) atTop (𝓝 A) := by
    by_cases h : ∃ z : ℕ → q.fieldSpace, SeedTrialOpApprox q m y₀ r v z
    · obtain ⟨z, hz⟩ := h
      have hcauchy : CauchySeq fun n => q.smallField (S (z n)) (some y₀) :=
        cauchySeq_of_le (X := q.Field 32 (some y₀) →L[ℝ] q.SourceSlots 0 (some y₀))
          (f := fun n => q.smallField (S (z n)) (some y₀)) (C := L) hz.tendsto.cauchySeq hz.tendsto.cauchySeq fun n k => by
          refine (hle (z k) (z n) (hz.ball k) (hz.ball n)).trans (mul_le_mul_of_nonneg_left ?_ hL)
          rw [map_sub]
          exact le_add_of_nonneg_right (norm_nonneg _)
      obtain ⟨A, hA⟩ := cauchySeq_tendsto_of_complete hcauchy
      refine ⟨A, fun z' hz' => ?_⟩
      have h₁ := (hz.tendsto_sub hz').norm.const_mul L
      rw [sub_self, norm_zero, mul_zero] at h₁
      exact tendsto_of_norm_sub_le (X := q.Field 32 (some y₀) →L[ℝ] q.SourceSlots 0 (some y₀))
        (f := fun n => q.smallField (S (z n)) (some y₀)) (g := fun n => q.smallField (S (z' n)) (some y₀)) hA h₁
          fun n => hle (z' n) (z n) (hz'.ball n) (hz.ball n)
    · exact ⟨0, fun z hz => absurd ⟨z, hz⟩ h⟩
  choose Ev hEv using key
  exact ⟨Ev, hEv⟩

variable {Ev : q.FieldSlots m (some y₀) → q.Field 32 (some y₀) →L[ℝ] q.SourceSlots 0 (some y₀)}

/-- The values of the operators of smooth fields on smooth fields converge to the value of the limit. -/
theorem tendsto_value (hEv : SeedTrialOpIsLimit q m y₀ r S Ev) (hm : 32 ≤ m) {v : q.FieldSlots m (some y₀)}
    {u : q.Field m (some y₀)} {z x : ℕ → q.fieldSpace} (hz : SeedTrialOpApprox q m y₀ r v z)
    (hx : SeedTrialOpApprox q m y₀ r (u : q.FieldSlots m (some y₀)) x) :
    Tendsto (fun n => q.sourceJet 0 (some y₀) (seedTrialOpValue q (S (z n)) (x n))) atTop
      (𝓝 (Ev v (q.lowerField hm (some y₀) u))) := by
  have hc : Continuous fun p : (q.Field 32 (some y₀) →L[ℝ] q.SourceSlots 0 (some y₀)) × q.Field 32 (some y₀) =>
      p.1 p.2 := isBoundedBilinearMap_apply.continuous
  have h := (hc.tendsto (Ev v, q.lowerField hm (some y₀) u)).comp
    ((hEv v z hz).prodMk_nhds (hx.tendsto_low hm))
  exact h.congr fun n => smallField_eq_value q (S (z n)) (some y₀) (x n)

/-- For the contraction in the proof of Proposition 6.1: the Lipschitz bound of the operators of the
trial fields in the norms of order zero. The exponent depends only on `m` and `mid`. -/
theorem exists_lipschitz_low (m mid : ℕ) (hm : 32 ≤ m) : ∃ c : ℕ, ∀ {q : JoinedParams} {Ω₀ : ℝ}
    {y₀ : UnitSphere} {r η Λ : ℝ} {S : q.fieldSpace → JoinedSmallOperator}
    {Ev : q.FieldSlots m (some y₀) → q.Field 32 (some y₀) →L[ℝ] q.SourceSlots 0 (some y₀)},
      JoinedLinearOrderSmall (m + 1) Ω₀ q → SeedTrialOpFamily q m mid y₀ (2 * r) η Λ S → 0 < r →
        SeedTrialOpIsLimit q m y₀ r S Ev → ∀ v ∈ q.seedBall m y₀ r, ∀ w ∈ q.seedBall m y₀ r,
          ∀ u : q.Field m (some y₀), (u : q.FieldSlots m (some y₀)) ∈ q.seedBall m y₀ r →
            ∀ y : UnitSphere, q.sourceNorm (some y) ((Ev w - Ev v) (q.lowerField hm (some y₀) u)) ≤
              q.ε⁻¹ ^ c * (Λ * (2 * r)) * q.supNorm (q.lowerFieldSlots (Nat.zero_le m) (some y₀) (v - w)) := by
  obtain ⟨c, hc⟩ := exists_sourceNorm_low_le (m := m) mid (by omega)
  refine ⟨c, fun {q Ω₀ y₀ r η Λ S Ev} hq H hr hEv v hv w hw u hu y => ?_⟩
  obtain ⟨z, hz⟩ := exists_seedTrialOpApprox hr hv
  obtain ⟨z', hz'⟩ := exists_seedTrialOpApprox hr hw
  obtain ⟨x, hx⟩ := exists_seedTrialOpApprox hr hu
  have h₁ := ((q.continuous_slotNorm (some y)).tendsto _).comp
    ((tendsto_value hEv hm hz' hx).sub (tendsto_value hEv hm hz hx))
  have h₂ := (hz'.tendsto_fieldNorm hz (Nat.zero_le m) (some y)).const_mul (q.ε⁻¹ ^ c * (Λ * (2 * r)))
  have h₃ := le_of_tendsto_of_tendsto' h₁ h₂ fun n =>
    hc hq H (by positivity) (hz.ball n) (hz'.ball n) (hx.ball n) (some y)
  have h0 : 0 ≤ q.ε⁻¹ := inv_nonneg.2 q.eps_pos.le
  have hΛ := H.bound_nonneg
  refine h₃.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h₄ : q.lowerFieldSlots (Nat.zero_le m) (some y₀) (w - v) =
      (-1 : ℝ) • q.lowerFieldSlots (Nat.zero_le m) (some y₀) (v - w) := by
    rw [← map_smul, neg_one_smul, neg_sub]
  rw [h₄]
  refine (q.slotNorm_smul (some y) (-1) _).trans_le ?_
  rw [abs_neg, abs_one, one_mul]
  exact JoinedParams.slotNorm_le_supNorm y _

/-- At fixed parameters the values on smooth fields converge in the norm of order `mid`. -/
theorem exists_tendsto_mid (H : SeedTrialOpFamily q m mid y₀ (2 * r) η Λ S)
    (hq : JoinedLinearOrderSmall (m + 1) Ω₀ q) (hm : mid + 7 ≤ m) (hr : 0 ≤ r)
    {v u : q.FieldSlots m (some y₀)} {z x : ℕ → q.fieldSpace} (hz : SeedTrialOpApprox q m y₀ r v z)
    (hx : SeedTrialOpApprox q m y₀ r u x) : ∃ g : q.Source mid (some y₀),
      Tendsto (fun n => q.sourceJet mid (some y₀) (seedTrialOpValue q (S (z n)) (x n))) atTop
        (𝓝 (g : q.SourceSlots mid (some y₀))) := by
  obtain ⟨c₁, h₁⟩ := exists_sourceNorm_step_le hm
  obtain ⟨c₂, h₂⟩ := exists_sourceNorm_value_le m mid
  obtain ⟨C₁, hC₁, hf₁⟩ := exists_fieldNorm_lower_le q (show mid ≤ m by omega) (some y₀)
  obtain ⟨C₂, hC₂, hf₂⟩ := exists_fieldNorm_lower_le q (show mid + 2 ≤ m by omega) (some y₀)
  have h0 : 0 ≤ q.ε⁻¹ := inv_nonneg.2 q.eps_pos.le
  have hΛ := H.bound_nonneg
  let f : ℕ → q.SourceSlots mid (some y₀) := fun n =>
    q.sourceJet mid (some y₀) (seedTrialOpValue q (S (z n)) (x n))
  let K₁ : ℝ := q.ε⁻¹ ^ c₁ * (Λ * (2 * r)) * C₁
  let K₂ : ℝ := q.ε⁻¹ ^ c₂ * Λ * C₂
  have hK₁ : 0 ≤ K₁ := by positivity
  have hK₂ : 0 ≤ K₂ := by positivity
  have hcauchy : CauchySeq f := by
    refine cauchySeq_of_le (C := K₁ + K₂) hz.tendsto.cauchySeq hx.tendsto.cauchySeq fun n k => ?_
    have e₁ : f n - f k = (q.sourceJet mid (some y₀) (seedTrialOpValue q (S (z n)) (x n)) -
        q.sourceJet mid (some y₀) (seedTrialOpValue q (S (z k)) (x n))) +
          q.sourceJet mid (some y₀) (seedTrialOpValue q (S (z k)) (x n - x k)) := by
      rw [seedTrialOpValue_sub, map_sub]
      abel
    have a₁ := (q.norm_le_slotNorm _).trans ((h₁ hq H (by positivity) (hz.ball k) (hz.ball n) (hx.ball n)
      (some y₀)).trans (mul_le_mul_of_nonneg_left (hf₁ (some y₀) _) (by positivity)))
    have a₂ := (q.norm_le_slotNorm _).trans ((h₂ hq H (hz.ball k) (x n - x k) (some y₀)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hf₂ (some y₀) _) hΛ) (pow_nonneg h0 _)))
    rw [e₁]
    refine (norm_add_le _ _).trans ((add_le_add a₁ a₂).trans ?_)
    rw [map_sub, map_sub]
    have b₁ := norm_nonneg (q.fieldJet m (some y₀) (z n) - q.fieldJet m (some y₀) (z k))
    have b₂ := norm_nonneg (q.fieldJet m (some y₀) (x n) - q.fieldJet m (some y₀) (x k))
    have b₃ := mul_nonneg hK₁ b₂
    have b₄ := mul_nonneg hK₂ b₁
    have e₂ (X Y : ℝ) : q.ε⁻¹ ^ c₁ * (Λ * (2 * r)) * (C₁ * X) + q.ε⁻¹ ^ c₂ * (Λ * (C₂ * Y)) = K₁ * X + K₂ * Y := by
      change _ = q.ε⁻¹ ^ c₁ * (Λ * (2 * r)) * C₁ * X + q.ε⁻¹ ^ c₂ * Λ * C₂ * Y
      ring
    refine (e₂ _ _).trans_le ?_
    rw [add_mul, mul_add, mul_add]
    linarith only [b₃, b₄]
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hmem : g ∈ q.Source mid (some y₀) := by
    refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hg (Eventually.of_forall fun n => ?_)
    exact (joinedHigherSourceOf (V := q.sourceSpace) (q.smoothSourceJet mid (some y₀))
      ⟨_, (H.small (z n) (hz.ball n)).value_mem (x n)⟩).2
  exact ⟨⟨g, hmem⟩, hg⟩

/-- The limit in the norm of order `mid` represents the value of the limit operator. -/
theorem lower_eq (hEv : SeedTrialOpIsLimit q m y₀ r S Ev) (hm : 32 ≤ m) {v : q.FieldSlots m (some y₀)}
    {u : q.Field m (some y₀)} {z x : ℕ → q.fieldSpace} (hz : SeedTrialOpApprox q m y₀ r v z)
    (hx : SeedTrialOpApprox q m y₀ r (u : q.FieldSlots m (some y₀)) x) {g : q.Source mid (some y₀)}
    (hg : Tendsto (fun n => q.sourceJet mid (some y₀) (seedTrialOpValue q (S (z n)) (x n))) atTop
      (𝓝 (g : q.SourceSlots mid (some y₀)))) :
    Ev v (q.lowerField hm (some y₀) u) = q.lowerSourceSlots (Nat.zero_le mid) (some y₀) g := by
  refine tendsto_nhds_unique (tendsto_value hEv hm hz hx) ?_
  refine (((q.lowerSourceSlots (Nat.zero_le mid) (some y₀)).continuous.tendsto _).comp hg).congr fun n => ?_
  exact q.lowerSourceSlots_jet (Nat.zero_le mid) (some y₀) _

/-- For the contraction in the proof of Proposition 6.1: the Lipschitz bound of the operators of the
trial fields in the norm of the intermediate order. The exponent depends only on `m` and `mid`. -/
theorem exists_lipschitz_mid {m mid : ℕ} (hm : 32 ≤ m) (hmid : mid + 7 ≤ m) (hle : mid ≤ m) : ∃ c : ℕ,
    ∀ {q : JoinedParams} {Ω₀ : ℝ} {y₀ : UnitSphere} {r η Λ : ℝ} {S : q.fieldSpace → JoinedSmallOperator}
    {Ev : q.FieldSlots m (some y₀) → q.Field 32 (some y₀) →L[ℝ] q.SourceSlots 0 (some y₀)},
      JoinedLinearOrderSmall (m + 1) Ω₀ q → SeedTrialOpFamily q m mid y₀ (2 * r) η Λ S → 0 < r →
        SeedTrialOpIsLimit q m y₀ r S Ev → ∀ v ∈ q.seedBall m y₀ r, ∀ w ∈ q.seedBall m y₀ r,
          ∀ u : q.Field m (some y₀), (u : q.FieldSlots m (some y₀)) ∈ q.seedBall m y₀ r →
            ∃ g : q.Source mid (some y₀),
              (Ev w - Ev v) (q.lowerField hm (some y₀) u) =
                  q.lowerSourceSlots (Nat.zero_le mid) (some y₀) g ∧
                ‖g‖ ≤ q.ε⁻¹ ^ c * (Λ * (2 * r)) * ‖q.lowerFieldSlots hle (some y₀) (v - w)‖ := by
  obtain ⟨c, hc⟩ := exists_sourceNorm_step_le hmid
  let N : ℕ := Fintype.card (JoinedLinearBallIndex mid ⊕ JoinedLinearOuterIndex mid)
  refine ⟨N + c, fun {q Ω₀ y₀ r η Λ S Ev} hq H hr hEv v hv w hw u hu => ?_⟩
  obtain ⟨z, hz⟩ := exists_seedTrialOpApprox hr hv
  obtain ⟨z', hz'⟩ := exists_seedTrialOpApprox hr hw
  obtain ⟨x, hx⟩ := exists_seedTrialOpApprox hr hu
  obtain ⟨g, hg⟩ := H.exists_tendsto_mid hq hmid hr.le hz hx
  obtain ⟨g', hg'⟩ := H.exists_tendsto_mid hq hmid hr.le hz' hx
  have h0 : 0 ≤ q.ε⁻¹ := inv_nonneg.2 q.eps_pos.le
  have hΛ := H.bound_nonneg
  refine ⟨g' - g, ?_, ?_⟩
  · change Ev w (q.lowerField hm (some y₀) u) - Ev v (q.lowerField hm (some y₀) u) =
      q.lowerSourceSlots (Nat.zero_le mid) (some y₀) ((g' : q.SourceSlots mid (some y₀)) - g)
    rw [lower_eq hEv hm hz hx hg, lower_eq hEv hm hz' hx hg', map_sub]
  have h₁ := (hg'.sub hg).norm
  have h₂ := (hz'.tendsto_fieldNorm hz hle (some y₀)).const_mul (q.ε⁻¹ ^ c * (Λ * (2 * r)))
  have h₃ := le_of_tendsto_of_tendsto' h₁ h₂ fun n => (q.norm_le_slotNorm _).trans
    (hc hq H (by positivity) (hz.ball n) (hz'.ball n) (hx.ball n) (some y₀))
  have h₄ : q.fieldNorm (some y₀) (q.lowerFieldSlots hle (some y₀) (w - v)) ≤
      N * ‖q.lowerFieldSlots hle (some y₀) (v - w)‖ := by
    refine (q.slotNorm_self_le _).trans_eq ?_
    rw [← neg_sub v w, map_neg, norm_neg]
  refine h₃.trans ((mul_le_mul_of_nonneg_left h₄ (by positivity)).trans ?_)
  have h₅ := hq.trialOp_absorb (C := N) (n := N) (a := c) (b := N + c) le_rfl le_rfl
    (X := Λ * (2 * r) * ‖q.lowerFieldSlots hle (some y₀) (v - w)‖) (by positivity)
  refine (le_of_eq ?_).trans (h₅.trans_eq ?_) <;> ring

/-- For the contraction in the proof of Proposition 6.1: the value of the limit operator on the
fields of the ball is a source of the intermediate order, with one bound at fixed parameters. -/
theorem exists_value_mid (H : SeedTrialOpFamily q m mid y₀ (2 * r) η Λ S)
    (hq : JoinedLinearOrderSmall (m + 1) Ω₀ q) (hm : 32 ≤ m) (hmid : mid + 7 ≤ m) (hr : 0 < r)
    (hEv : SeedTrialOpIsLimit q m y₀ r S Ev) : ∃ b : ℝ, 0 ≤ b ∧ ∀ v ∈ q.seedBall m y₀ r,
      ∀ u : q.Field m (some y₀), (u : q.FieldSlots m (some y₀)) ∈ q.seedBall m y₀ r →
        ∃ g : q.Source mid (some y₀), Ev v (q.lowerField hm (some y₀) u) =
          q.lowerSourceSlots (Nat.zero_le mid) (some y₀) g ∧ ‖g‖ ≤ b := by
  obtain ⟨c, hc⟩ := exists_sourceNorm_value_le m mid
  obtain ⟨C, hC, hf⟩ := exists_fieldNorm_lower_le q (show mid + 2 ≤ m by omega) (some y₀)
  have h0 : 0 ≤ q.ε⁻¹ := inv_nonneg.2 q.eps_pos.le
  have hΛ := H.bound_nonneg
  refine ⟨q.ε⁻¹ ^ c * (Λ * (C * (2 * r))), by positivity, fun v hv u hu => ?_⟩
  obtain ⟨z, hz⟩ := exists_seedTrialOpApprox hr hv
  obtain ⟨x, hx⟩ := exists_seedTrialOpApprox hr hu
  obtain ⟨g, hg⟩ := H.exists_tendsto_mid hq hmid hr.le hz hx
  refine ⟨g, lower_eq hEv hm hz hx hg, le_of_tendsto' hg.norm fun n => ?_⟩
  refine (q.norm_le_slotNorm _).trans ((hc hq H (hz.ball n) (x n) (some y₀)).trans ?_)
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((hf (some y₀) (x n)).trans
    (mul_le_mul_of_nonneg_left ?_ hC)) hΛ) (pow_nonneg h0 _)
  exact (q.norm_le_slotNorm _).trans (hx.ball n y₀)

end SeedTrialOpFamily

end NLW
