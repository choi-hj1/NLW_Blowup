module

public import NLW.Acoustic.SeedTrialOpFarSmall
public import NLW.Acoustic.SeedTrialOpLocalPoint
public import NLW.Radial.JoinedLinearDefsScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The outer operator of a trial field at a point

Proof of Lemma 6.2 on the outer interval. At a point of the unit sphere with `0.85 ≤ κ ≤ K` the
derivatives of order at most `m` of the coefficients of the small operator on the outer interval are
at most `ε ^ (-c)` times `α` plus the derivatives of order at most `m` of the components of the
trial field `V`, `∂_x V`, `∂_Ω V = Ω · ∂_Θ V` and the rotations of `V`. Only the derivatives of
order at most `h`, `m ≤ 2 h`, have to be small. The coefficients for two trial fields differ by the
derivatives of the difference.
-/

public section

open Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Frame" => Option (Option (Fin 3))

theorem seedTrialOpThreshold_mono {m m' : ℕ} (h : m ≤ m') :
    seedTrialOpThreshold m ≤ seedTrialOpThreshold m' := by
  have h₁ : (m.factorial : ℝ) ≤ m'.factorial := Nat.cast_le.2 (Nat.factorial_le h)
  have h₂ : (2 : ℝ) ^ (m + 1) ≤ 2 ^ (m' + 1) := pow_le_pow_right₀ one_le_two (by omega)
  unfold seedTrialOpThreshold
  gcongr

theorem SeedTrialOpFarPlace.of_le {m m' a : ℕ} {q : JoinedParams} {A : Smooth} {z : Outer}
    (H : SeedTrialOpFarPlace m' a q A z) (h : m ≤ m') : SeedTrialOpFarPlace m a q A z :=
  ⟨H.spot, H.far.of_le (by omega), H.edge, (seedTrialOpThreshold_mono h).trans H.threshold,
    (smallJet_mono _ _ (by omega) _).trans H.corr, H.low⟩

theorem SeedTrialOpFarGood.order_le {m m' h a M : ℕ} {q : JoinedParams} {A V : Smooth}
    (H : SeedTrialOpFarGood m' h a M q A V) (hm : m ≤ m') : SeedTrialOpFarGood m h a M q A V :=
  ⟨H.edge, fun z hz => (H.place z hz).of_le hm, H.alpha_le, H.trial_le⟩

theorem SeedTrialOpMild.imp {X : Type*} {P P' : JoinedParams → X → Outer → Prop} {N : ℕ}
    {s : JoinedParams → X → Outer → ℝ} {F : JoinedParams → X → Smooth} (H : SeedTrialOpMild P N s F)
    (h : ∀ q x z, P' q x z → P q x z) : SeedTrialOpMild P' N s F := by
  obtain ⟨c, hc⟩ := H
  exact ⟨c, fun q x z hz => hc q x z (h q x z hz)⟩

/-- Proof of Lemma 6.2 on the outer interval: the derivatives of the trial part `d_b⁻¹ V` along the
fields of the equation are bounded by the derivatives of the components of `V`.
-/
theorem exists_seedTrialOpFarJet_le (m : ℕ) : ∃ c : ℕ, ∀ (q : JoinedParams) (V : Smooth) (z : Outer),
    SeedTrialOpSpot q z → SeedTrialOpFarIn (m + 2) q z.1 →
      seedTrialOpFarJet m q V z ≤ q.ε⁻¹ ^ c * seedTrialOpFieldJet q m V z := by
  let P : JoinedParams → Smooth → Outer → Prop := fun q _ z =>
    SeedTrialOpSpot q z ∧ SeedTrialOpFarIn (m + 2) q z.1
  let s : JoinedParams → Smooth → Outer → ℝ := fun q V z => seedTrialOpFieldJet q m V z
  have hP : ∀ q V z, P q V z → SeedTrialOpSpot q z := fun _ _ _ h => h.1
  have hF : ∀ q V z, P q V z → SeedTrialOpFarIn (m + 1) q z.1 := fun _ _ _ h => h.2.of_le (by omega)
  have hF' : ∀ q V z, P q V z → SeedTrialOpFarIn (m + 1 + 1) q z.1 := fun _ _ _ h => h.2
  have hs : ∀ q V z, P q V z → 0 ≤ s q V z := fun _ _ _ _ => seedTrialOpFieldJet_nonneg _ _ _ _
  have h1 : ∀ (q : JoinedParams) (V : Smooth) (z : Outer), P q V z → (0 : ℝ) ≤ 1 :=
    fun _ _ _ _ => zero_le_one
  have h₀ : SeedTrialOpMild P m s fun _ V => V := ⟨0, fun q V z _ => by
    rw [pow_zero, one_mul]
    exact orderJet_component_le_seedTrialOpFieldJet q m V z none⟩
  have h₁ (n : Frame) : SeedTrialOpMild P m s fun q V => q.outerField n V := ⟨0, fun q V z _ => by
    rw [pow_zero, one_mul]
    exact orderJet_component_le_seedTrialOpFieldJet q m V z (some n)⟩
  have hd : SeedTrialOpMild P (m + 1) (fun _ _ _ => 1) fun q _ => seedTrialOpDampField q :=
    seedTrialOpMild_damp hP hF'
  have hT : SeedTrialOpMild P m (fun _ _ _ => 1) fun q _ => seedTrialOpTurnField q :=
    seedTrialOpMild_turn_one hP hF
  have h₂ (n : Frame) : SeedTrialOpMild P m s fun q V => q.outerField n (seedTrialOpDampField q * V) := by
    refine (SeedTrialOpMild.add hP hs (.mul hP (hd.order_le (Nat.le_succ m)) (h₁ n))
      (.mul hP (.outerField hP h1 hd n) h₀)).congr fun q V => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm V]
  have h₃ (k : Frame) : SeedTrialOpMild P m s fun q V => seedTrialOpShellTrial q V k := by
    refine SeedTrialOpMild.smul (r := fun _ => (1 / 2 : ℝ)) (a := 0) hP ?_ fun q V z _ => by norm_num
    match k with
    | none =>
      exact (SeedTrialOpMild.sub hP hs (h₂ none) (.mul hP hT (h₂ (some none)))).congr fun q V =>
        seedTrialOpHat_none q _
    | some n => exact h₂ (some n)
  obtain ⟨c, hc⟩ := seedTrialOp_exists_uniform (ι := Frame)
    (p := fun k c => ∀ q V z, P q V z → q.orderJet z m (seedTrialOpShellTrial q V k) ≤ q.ε⁻¹ ^ c * s q V z)
    (fun k a b hab h q V z hz => (h q V z hz).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (hP q V z hz).one_le hab) (hs q V z hz))) h₃
  refine ⟨5 + c, fun q V z hz hz' => ?_⟩
  refine (sum_le_sum fun k _ => hc k q V z ⟨hz, hz'⟩).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul, pow_add, mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (pow_nonneg hz.inv_nonneg _) (hs q V z ⟨hz, hz'⟩))
  have h₅ : Fintype.card Frame = 5 := by simp
  rw [h₅]
  exact hz.natCast_le 5

/-- One exponent for all coefficients of an operator. -/
theorem seedTrialOpMild_outerForall {X : Type*} {P : JoinedParams → X → Outer → Prop} {N : ℕ}
    {s : JoinedParams → X → Outer → ℝ} {E : JoinedParams → X → JoinedSmallOperator}
    (hP : ∀ q x z, P q x z → SeedTrialOpSpot q z) (hs : ∀ q x z, P q x z → 0 ≤ s q x z)
    (h₂ : ∀ n p, SeedTrialOpMild P N s fun q x => (E q x).outer₂ n p)
    (h₁ : ∀ p, SeedTrialOpMild P N s fun q x => (E q x).outer₁ p)
    (h₀ : SeedTrialOpMild P N s fun q x => (E q x).outer₀) :
    ∃ c : ℕ, ∀ q x z, P q x z →
      (E q x).OuterForall fun e => q.orderJet z N e ≤ q.ε⁻¹ ^ c * s q x z := by
  have hmono {F : JoinedParams → X → Smooth} (a b : ℕ) (hab : a ≤ b)
      (h : ∀ q x z, P q x z → q.orderJet z N (F q x) ≤ q.ε⁻¹ ^ a * s q x z) :
      ∀ q x z, P q x z → q.orderJet z N (F q x) ≤ q.ε⁻¹ ^ b * s q x z := fun q x z hz =>
    (h q x z hz).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (hP q x z hz).one_le hab)
      (hs q x z hz))
  obtain ⟨c₂, hc₂⟩ := seedTrialOp_exists_uniform (ι := Frame × Frame)
    (fun i a b hab => hmono (F := fun q x => (E q x).outer₂ i.1 i.2) a b hab) fun i => h₂ i.1 i.2
  obtain ⟨c₁, hc₁⟩ := seedTrialOp_exists_uniform (ι := Frame)
    (fun i a b hab => hmono (F := fun q x => (E q x).outer₁ i) a b hab) h₁
  obtain ⟨c₀, hc₀⟩ := h₀
  refine ⟨c₂ + c₁ + c₀, fun q x z hz => ⟨fun n p => ?_, fun p => ?_, ?_⟩⟩
  · exact hmono (F := fun q x => (E q x).outer₂ n p) c₂ _ (by omega) (hc₂ (n, p)) q x z hz
  · exact hmono (F := fun q x => (E q x).outer₁ p) c₁ _ (by omega) (hc₁ p) q x z hz
  · exact hmono (F := fun q x => (E q x).outer₀) c₀ _ (by omega) hc₀ q x z hz

/-- The coefficients of the small operator are bounded if the coefficients in the fields of the scaled equation are,
and if those of the remainder of the leading part are of size `α`. -/
private theorem farE_mild {X : Type*} {P : JoinedParams → X → Outer → Prop} {N : ℕ}
    {s : JoinedParams → X → Outer → ℝ} {A V : JoinedParams → X → Smooth}
    (hP : ∀ q x z, P q x z → SeedTrialOpSpot q z) (hs : ∀ q x z, P q x z → 0 ≤ s q x z)
    (hF : ∀ q x z, P q x z → SeedTrialOpFarIn (N + 1 + 1) q z.1) (hα : ∀ q x z, P q x z → q.α ≤ s q x z)
    (h₂ : ∀ k n, SeedTrialOpMild P N s fun q x => seedTrialOpHat₂ q (A q x) (V q x) k n)
    (h₁ : ∀ k, SeedTrialOpMild P N s fun q x => seedTrialOpHat₁ q (A q x) (V q x) k)
    (hW : SeedTrialOpMild P (N + 1) (fun _ _ _ => 1) fun q x => seedTrialOpWave q (A q x))
    (hR : SeedTrialOpMild P N (fun _ _ _ => 1) fun q x => seedTrialOpWaveRate q (A q x)) :
    ∃ c : ℕ, ∀ q x z, P q x z →
      (seedTrialOpFarE q (A q x) (V q x)).OuterForall fun e => q.orderJet z N e ≤ q.ε⁻¹ ^ c * s q x z := by
  have hup {F : JoinedParams → X → Smooth} (H : SeedTrialOpMild P N (fun q _ _ => q.α) F) :
      SeedTrialOpMild P N s F := H.mono hP (a := 0) fun q x z hz => by
    rw [pow_zero, one_mul]
    exact hα q x z hz
  obtain ⟨a₂, a₁, a₀⟩ := seedTrialOpMild_lift hP hF hs h₂ h₁
  obtain ⟨b₂, b₁, b₀⟩ := seedTrialOpMild_lead hP hF hW hR
  exact seedTrialOpMild_outerForall (E := fun q x => seedTrialOpFarE q (A q x) (V q x)) hP hs
    (fun n p => (SeedTrialOpMild.add hP hs (a₂ n p) (hup (b₂ n p))).congr fun _ _ => rfl)
    (fun p => (SeedTrialOpMild.add hP hs (a₁ p) (hup (b₁ p))).congr fun _ _ => rfl)
    ((SeedTrialOpMild.add hP hs a₀ (hup b₀)).congr fun _ _ => rfl)

/-- The bound with the derivatives of the components of the trial field in the fields of the equation. -/
private theorem exists_farE_size {m h a : ℕ} (hhm : h ≤ m) (hm : m ≤ 2 * h) (ha : 2 ≤ a) :
    ∃ c M : ℕ, ∀ (q : JoinedParams) (x : Smooth × Smooth × Smooth) (z : Outer),
      SeedTrialOpFarPoint (m + 1) h a M q x z → (seedTrialOpFarE q x.1 x.2.1).OuterForall fun e =>
        q.orderJet z m e ≤ q.ε⁻¹ ^ c * seedTrialOpFarSize m q x z := by
  obtain ⟨M₁, hA₂, hA₁, -, -⟩ := exists_seedTrialOpHat_mild (a := a) hhm (by omega) ha
  obtain ⟨M₂, -, -, hB₂, hB₁⟩ := exists_seedTrialOpHat_mild (m := m + 1) (h := h) (a := a) (by omega)
    (by omega) ha
  have h₁ (q : JoinedParams) (x : Smooth × Smooth × Smooth) (z : Outer)
      (H : SeedTrialOpFarPoint (m + 1) h a (M₁ + M₂) q x z) : SeedTrialOpFarPoint m h a M₁ q x z :=
    ⟨(H.left.order_le (Nat.le_succ m)).of_le (by omega),
      (H.right.order_le (Nat.le_succ m)).of_le (by omega), H.region⟩
  have h₂ (q : JoinedParams) (x : Smooth × Smooth × Smooth) (z : Outer)
      (H : SeedTrialOpFarPoint (m + 1) h a (M₁ + M₂) q x z) : SeedTrialOpFarPoint (m + 1) h a M₂ q x z :=
    ⟨H.left.of_le (by omega), H.right.of_le (by omega), H.region⟩
  obtain ⟨c, hc⟩ := farE_mild (P := SeedTrialOpFarPoint (m + 1) h a (M₁ + M₂)) (s := seedTrialOpFarSize m)
    (A := fun _ x => x.1) (V := fun _ x => x.2.1) (fun _ _ _ H => H.spot)
    (fun q _ _ _ => add_nonneg q.alpha_pos.le (seedTrialOpFarJet_nonneg _ _ _ _))
    (fun _ _ z H => (H.left.place z H.region).far.of_le (by omega))
    (fun _ _ _ _ => le_add_of_nonneg_right (seedTrialOpFarJet_nonneg _ _ _ _))
    (fun k l => (hA₂ k l).imp h₁) (fun k => (hA₁ k).imp h₁) (hB₂.imp h₂)
    ((hB₁.imp h₂).order_le (Nat.le_succ m))
  exact ⟨c, M₁ + M₂, hc⟩

/-- Proof of Lemma 6.2 on the outer interval: the coefficients of the small operator on the outer
interval at a point of the region are bounded by `ε ^ (-c)` times `α` plus the trial field at the
same order `m`. Only the derivatives of order at most `h` of the trial field are assumed to be
small. -/
theorem exists_seedTrialOpFarE_point {m h a : ℕ} (hhm : h ≤ m) (hm : m ≤ 2 * h) (ha : 2 ≤ a) :
    ∃ c M : ℕ, ∀ (q : JoinedParams) (A V : Smooth), SeedTrialOpFarGood (m + 1) h a M q A V →
      ∀ z : Outer, SeedTrialOpFarRegion q z → (seedTrialOpFarE q A V).OuterForall fun e =>
        q.orderJet z m e ≤ q.ε⁻¹ ^ c * (q.α + seedTrialOpFieldJet q m V z) := by
  obtain ⟨c, M, hc⟩ := exists_farE_size hhm hm ha
  obtain ⟨c₃, hc₃⟩ := exists_seedTrialOpFarJet_le m
  refine ⟨c + c₃, M, fun q A V H z hz => ?_⟩
  have hx : SeedTrialOpFarPoint (m + 1) h a M q (A, V, V) z := ⟨H, H, hz⟩
  have h₃ : q.ε⁻¹ ^ c * seedTrialOpFarSize m q (A, V, V) z ≤
      q.ε⁻¹ ^ (c + c₃) * (q.α + seedTrialOpFieldJet q m V z) := by
    rw [pow_add, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hx.spot.inv_nonneg _)
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left q.alpha_pos.le (one_le_pow₀ hx.spot.one_le))
      (hc₃ q V z hx.spot ((H.place z hz).far.of_le (by omega)))
  obtain ⟨e₂, e₁, e₀⟩ := hc q (A, V, V) z hx
  exact ⟨fun n p => (e₂ n p).trans h₃, fun p => (e₁ p).trans h₃, e₀.trans h₃⟩

/-- The change of the operator with the trial field contains only the change of its coefficients in the
fields of the scaled equation. -/
private theorem farE_sub (q : JoinedParams) (A V V' : Smooth) :
    (∀ n p, (seedTrialOpFarE q A V + (-1 : ℝ) • seedTrialOpFarE q A V').outer₂ n p =
      seedTrialOpLift₂ q (fun k l => seedTrialOpHat₂ q A V k l - seedTrialOpHat₂ q A V' k l) n p) ∧
    (∀ p, (seedTrialOpFarE q A V + (-1 : ℝ) • seedTrialOpFarE q A V').outer₁ p =
      seedTrialOpLift₁ q (fun k l => seedTrialOpHat₂ q A V k l - seedTrialOpHat₂ q A V' k l)
        (fun k => seedTrialOpHat₁ q A V k - seedTrialOpHat₁ q A V' k) p) ∧
    (seedTrialOpFarE q A V + (-1 : ℝ) • seedTrialOpFarE q A V').outer₀ =
      seedTrialOpLift₀ q (fun k l => seedTrialOpHat₂ q A V k l - seedTrialOpHat₂ q A V' k l)
        fun k => seedTrialOpHat₁ q A V k - seedTrialOpHat₁ q A V' k := by
  refine ⟨fun n p => ?_, fun p => ?_, ?_⟩
  · change (seedTrialOpLift₂ q _ n p + seedTrialOpLead₂ q A n p) + (-1 : ℝ) •
      (seedTrialOpLift₂ q _ n p + seedTrialOpLead₂ q A n p) = _
    simp only [seedTrialOpLift₂, sub_mul, sum_sub_distrib, neg_smul, one_smul]
    abel
  · change (seedTrialOpLift₁ q _ _ p + seedTrialOpLead₁ q A p) + (-1 : ℝ) •
      (seedTrialOpLift₁ q _ _ p + seedTrialOpLead₁ q A p) = _
    simp only [seedTrialOpLift₁, sub_mul, sum_sub_distrib, neg_smul, one_smul]
    abel
  · change (seedTrialOpLift₀ q _ _ + seedTrialOpLead₀ q A) + (-1 : ℝ) •
      (seedTrialOpLift₀ q _ _ + seedTrialOpLead₀ q A) = _
    simp only [seedTrialOpLift₀, sub_mul, sum_sub_distrib, neg_smul, one_smul]
    abel

/-- The coefficients of the difference are bounded if the differences of the coefficients in the fields of the scaled
equation are. -/
private theorem farE_sub_mild {X : Type*} {P : JoinedParams → X → Outer → Prop} {N : ℕ}
    {s : JoinedParams → X → Outer → ℝ} {A V V' : JoinedParams → X → Smooth}
    (hP : ∀ q x z, P q x z → SeedTrialOpSpot q z) (hs : ∀ q x z, P q x z → 0 ≤ s q x z)
    (hF : ∀ q x z, P q x z → SeedTrialOpFarIn (N + 1 + 1) q z.1)
    (h₂ : ∀ k n, SeedTrialOpMild P N s fun q x =>
      seedTrialOpHat₂ q (A q x) (V q x) k n - seedTrialOpHat₂ q (A q x) (V' q x) k n)
    (h₁ : ∀ k, SeedTrialOpMild P N s fun q x =>
      seedTrialOpHat₁ q (A q x) (V q x) k - seedTrialOpHat₁ q (A q x) (V' q x) k) :
    ∃ c : ℕ, ∀ q x z, P q x z →
      (seedTrialOpFarE q (A q x) (V q x) + (-1 : ℝ) • seedTrialOpFarE q (A q x) (V' q x)).OuterForall fun e =>
        q.orderJet z N e ≤ q.ε⁻¹ ^ c * s q x z := by
  obtain ⟨a₂, a₁, a₀⟩ := seedTrialOpMild_lift hP hF hs h₂ h₁
  exact seedTrialOpMild_outerForall
    (E := fun q x => seedTrialOpFarE q (A q x) (V q x) + (-1 : ℝ) • seedTrialOpFarE q (A q x) (V' q x)) hP hs
    (fun n p => (a₂ n p).congr fun q x => (farE_sub q (A q x) (V q x) (V' q x)).1 n p)
    (fun p => (a₁ p).congr fun q x => (farE_sub q (A q x) (V q x) (V' q x)).2.1 p)
    (a₀.congr fun q x => (farE_sub q (A q x) (V q x) (V' q x)).2.2)

/-- Proof of Lemma 6.2 on the outer interval: the change of the small operator on the outer interval
with the trial field, at a point of the region, is bounded by `ε ^ (-c)` times the difference of the
trial fields. -/
theorem exists_seedTrialOpFarE_sub_point (m a : ℕ) (ha : 2 ≤ a) : ∃ c M : ℕ,
    ∀ (q : JoinedParams) (A V V' : Smooth), SeedTrialOpFarGood m m a M q A V →
      SeedTrialOpFarGood m m a M q A V' → ∀ z : Outer, SeedTrialOpFarRegion q z →
        (seedTrialOpFarE q A V + (-1 : ℝ) • seedTrialOpFarE q A V').OuterForall fun e =>
          q.orderJet z m e ≤ q.ε⁻¹ ^ c * seedTrialOpFieldJet q m (V - V') z := by
  obtain ⟨M, hA₂, hA₁⟩ := exists_seedTrialOpHat_step m a ha
  obtain ⟨c₃, hc₃⟩ := exists_seedTrialOpFarJet_le m
  obtain ⟨c, hc⟩ := farE_sub_mild (P := SeedTrialOpFarPoint m m a M) (s := seedTrialOpFarStep m)
    (A := fun _ x => x.1) (V := fun _ x => x.2.1) (V' := fun _ x => x.2.2) (fun _ _ _ H => H.spot)
    (fun _ _ _ _ => seedTrialOpFarJet_nonneg _ _ _ _) (fun _ _ z H => (H.left.place z H.region).far) hA₂ hA₁
  refine ⟨c + c₃, M, fun q A V V' H H' z hz => ?_⟩
  have hx : SeedTrialOpFarPoint m m a M q (A, V, V') z := ⟨H, H', hz⟩
  have h₃ : q.ε⁻¹ ^ c * seedTrialOpFarStep m q (A, V, V') z ≤
      q.ε⁻¹ ^ (c + c₃) * seedTrialOpFieldJet q m (V - V') z := by
    rw [pow_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc₃ q (V - V') z hx.spot (H.place z hz).far)
      (pow_nonneg hx.spot.inv_nonneg _)
  obtain ⟨e₂, e₁, e₀⟩ := hc q (A, V, V') z hx
  exact ⟨fun n p => (e₂ n p).trans h₃, fun p => (e₁ p).trans h₃, e₀.trans h₃⟩

end NLW
