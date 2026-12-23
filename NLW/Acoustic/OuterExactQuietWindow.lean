module

public import NLW.Acoustic.OuterExactQuietGeom
public import NLW.Acoustic.SeedTaperPackets
public import NLW.Acoustic.SeedTaperGood
public import NLW.Acoustic.SeedTaperSlice
import NLW.Acoustic.OuterExactQuietInverse
import NLW.Acoustic.SeedTaperDeriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The class of functions which are smaller than all powers of `ε` away from the packets

Lemma 3.10: away from the balls of radius `d / 10 + 1` the correction `B₁` is `O(ε^∞)` with all
derivatives. The estimates are carried out in the charts of the packet atlas, restricted to small
disks whose points have planar distance more than two from the support of the envelope of the chart.
On this window a family is called quiet if it stays in the class of the layer coefficients after
division by every power of `ε`. Quiet families are closed under sums, products with the class,
derivatives, division by `ε`, traces and the time inverse.
-/

public section

noncomputable section

open Filter Set Metric
open scoped ContDiff Topology

namespace NLW

local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

namespace SeedTaperPacketFamily

variable {ι : Type*} {N Λ : ℕ} {aStar : ℝ} (P : SeedTaperPacketFamily ι N Λ aStar)

/-- A chart position is quiet if it has planar distance more than two from the support of the envelope of
its chart. All positions of the charts without an envelope are quiet. -/
@[expose] def OuterExactQuietPos : P.ChartIndex → ℝ × ℝ → Prop
  | ⟨i, .inl k⟩, y => OuterExactQuietAt ((P.packet i).envelope k) y
  | ⟨_, .inr _⟩, _ => True

/-- The disks of the quiet window: a chart with `ε ≤ δ`, a center and a radius such that all points of the
disk are quiet positions of the chart. -/
@[expose] def OuterExactQuietIndex (δ : ℝ) : Type _ :=
  {p : P.ChartIndex × (ℝ × ℝ) × ℝ // P.eps p.1.1 ≤ δ ∧ 0 < p.2.2 ∧
    ∀ y ∈ ball p.2.1 p.2.2, y ∈ P.atlas.disk p.1 ∧ P.OuterExactQuietPos p.1 y}

/-- The quiet window, with the slices `|x| < 2`. -/
@[expose] def outerExactQuietWindow (δ : ℝ) : SeedTaperWindow (P.OuterExactQuietIndex δ) where
  lo _ := -2
  hi := 2
  disk k := ball k.1.2.1 k.1.2.2
  lo_lt _ := by norm_num
  hi_pos := two_pos
  disk_open _ := isOpen_ball
  disk_convex _ := convex_ball _ _

variable {P} {δ : ℝ}

theorem outerExactQuiet_dom {k : P.OuterExactQuietIndex δ} {q : Lift}
    (hq : q ∈ (P.outerExactQuietWindow δ).dom k) : q ∈ P.atlas.dom k.1.1 :=
  ⟨⟨hq.1.1, (k.2.2.2 q.1.2 hq.1.2).1⟩, mem_univ _⟩

theorem outerExactQuiet_pos {k : P.OuterExactQuietIndex δ} {q : Lift}
    (hq : q ∈ (P.outerExactQuietWindow δ).dom k) : P.OuterExactQuietPos k.1.1 q.1.2 :=
  (k.2.2.2 q.1.2 hq.1.2).2

/-- Families of the class restrict to the quiet window. -/
theorem _root_.NLW.SeedTaperClass.outerExactQuiet_restrict {f : P.ChartIndex → Lift → ℝ}
    (h : SeedTaperClass P.atlas.toSeedTaperWindow f) :
    SeedTaperClass (P.outerExactQuietWindow δ) fun k ↦ f k.1.1 := fun n ↦ by
  obtain ⟨hr, C, hC, b, hb⟩ := h n
  refine ⟨⟨fun k ↦ (hr.smooth k.1.1).mono fun q hq ↦ outerExactQuiet_dom hq,
    fun k z hz t ↦ hr.per₁ k.1.1 z (outerExactQuiet_dom (q := (z, 0)) ⟨hz, mem_univ _⟩).1 t,
    fun k z hz s ↦ hr.per₂ k.1.1 z (outerExactQuiet_dom (q := (z, 0)) ⟨hz, mem_univ _⟩).1 s⟩,
    C, hC, b, fun k q hq ↦ hb k.1.1 q (outerExactQuiet_dom hq)⟩

variable (P δ) in
/-- The small parameter of a disk of the quiet window. -/
@[expose] def outerExactQuietEps (k : P.OuterExactQuietIndex δ) : ℝ := P.eps k.1.1.1

theorem outerExactQuietEps_pos (k : P.OuterExactQuietIndex δ) : 0 < P.outerExactQuietEps δ k :=
  P.eps_pos _

theorem outerExactQuietEps_le_one (k : P.OuterExactQuietIndex δ) : P.outerExactQuietEps δ k ≤ 1 :=
  P.eps_le_one _

variable (P δ) in
/-- A family is quiet if it stays in the class of the window after division by every power of `ε`. -/
@[expose] def OuterExactQuiet (f : P.OuterExactQuietIndex δ → Lift → ℝ) : Prop :=
  ∀ A : ℕ, SeedTaperClass (P.outerExactQuietWindow δ) fun k q ↦ (P.outerExactQuietEps δ k ^ A)⁻¹ * f k q

namespace OuterExactQuiet

variable {f g : P.OuterExactQuietIndex δ → Lift → ℝ}

theorem congr (h : P.OuterExactQuiet δ f)
    (he : ∀ k, EqOn (g k) (f k) ((P.outerExactQuietWindow δ).dom k)) : P.OuterExactQuiet δ g :=
  fun A ↦ (h A).congr fun k _ hq ↦ congrArg ((P.outerExactQuietEps δ k ^ A)⁻¹ * ·) (he k hq)

theorem toClass (h : P.OuterExactQuiet δ f) : SeedTaperClass (P.outerExactQuietWindow δ) f :=
  (h 0).congr fun k q _ ↦ by
    beta_reduce
    rw [pow_zero, inv_one, one_mul]

theorem zero : P.OuterExactQuiet δ fun _ _ ↦ 0 := fun _ ↦
  (seedTaperClass_const (c := fun _ ↦ (0 : ℝ)) (C := 0) fun _ ↦ abs_zero.le).congr
    fun _ _ _ ↦ mul_zero _

theorem add (hf : P.OuterExactQuiet δ f) (hg : P.OuterExactQuiet δ g) :
    P.OuterExactQuiet δ fun k q ↦ f k q + g k q := fun A ↦
  ((hf A).add (hg A)).congr fun _ _ _ ↦ mul_add _ _ _

/-- The product with a family of the class is quiet. -/
theorem class_mul (hf : P.OuterExactQuiet δ f) (hg : SeedTaperClass (P.outerExactQuietWindow δ) g) :
    P.OuterExactQuiet δ fun k q ↦ g k q * f k q := fun A ↦
  (hg.mul (hf A)).congr fun _ _ _ ↦ mul_left_comm _ _ _

theorem neg (hf : P.OuterExactQuiet δ f) : P.OuterExactQuiet δ fun k q ↦ -f k q := fun A ↦
  (hf A).neg.congr fun _ _ _ ↦ mul_neg _ _

theorem sum {B : Type*} (s : Finset B) {F : B → P.OuterExactQuietIndex δ → Lift → ℝ}
    (hF : ∀ b ∈ s, P.OuterExactQuiet δ (F b)) : P.OuterExactQuiet δ fun k q ↦ ∑ b ∈ s, F b k q :=
  fun A ↦ (SeedTaperClass.sum s fun b hb ↦ hF b hb A).congr fun _ _ _ ↦ Finset.mul_sum _ _ _

/-- Division by `ε` preserves quiet families. -/
theorem inv_eps_mul (hf : P.OuterExactQuiet δ f) :
    P.OuterExactQuiet δ fun k q ↦ (P.outerExactQuietEps δ k)⁻¹ * f k q := fun A ↦
  (hf (A + 1)).congr fun k q _ ↦ by
    beta_reduce
    rw [pow_succ, mul_inv, mul_assoc]

/-- Multiplication by a constant depending on the disk which is bounded. -/
theorem const_mul (hf : P.OuterExactQuiet δ f) {c : P.OuterExactQuietIndex δ → ℝ} {C : ℝ}
    (hc : ∀ k, |c k| ≤ C) : P.OuterExactQuiet δ fun k q ↦ c k * f k q :=
  hf.class_mul (seedTaperClass_const hc)

theorem dir (hf : P.OuterExactQuiet δ f) (e : Lift) : P.OuterExactQuiet δ (seedTaperDir e f) :=
  fun A ↦ ((hf A).dir e).congr fun k q hq ↦ by
    have h := (hf.toClass.reg.differentiableAt hq).hasFDerivAt.const_mul
      (P.outerExactQuietEps δ k ^ A)⁻¹
    exact (DFunLike.congr_fun h.fderiv e).symm

private theorem radius_class : SeedTaperClass (P.outerExactQuietWindow δ) fun _ q ↦ q.1.1 := by
  let ℓ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
    (ContinuousLinearMap.fst ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ))
  have hreg : SeedTaperReg (P.outerExactQuietWindow δ) fun _ (q : Lift) ↦ q.1.1 :=
    ⟨fun _ ↦ ℓ.contDiff.contDiffOn, fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩
  have hz : SeedTaperJets (P.outerExactQuietWindow δ) 0 fun _ (q : Lift) ↦ q.1.1 :=
    seedTaperJets_zero_of_abs_le hreg (C := 2) two_pos.le 0 fun k q hq ↦ by
      rw [pow_zero, mul_one]
      exact abs_le.mpr ⟨hq.1.1.1.le, hq.1.1.2.le⟩
  intro n
  induction n with
  | zero => exact hz
  | succ n _ =>
    exact hz.succ_of_dir fun d ↦ ((seedTaperClass_const (W := P.outerExactQuietWindow δ)
      (c := fun _ ↦ d.1.1) (C := |d.1.1|) fun _ ↦ le_rfl) n).congr fun k q _ ↦
        DFunLike.congr_fun (ℓ.hasFDerivAt (x := q)).fderiv d

/-- The trace at `x = 0` preserves the class of the window. -/
theorem _root_.NLW.SeedTaperClass.outerExactQuiet_zero
    (h : SeedTaperClass (P.outerExactQuietWindow δ) f) :
    SeedTaperClass (P.outerExactQuietWindow δ) (seedTaperZero f) :=
  (h.sub (radius_class.mul ((h.dir ((1, 0), 0)).avg 0))).congr fun k q hq ↦ by
    have h1 := h.reg.eq_zero_add hq
    beta_reduce
    linarith only [h1]

/-- The trace at `x = 0` of a quiet family is quiet. -/
theorem slice (hf : P.OuterExactQuiet δ f) : P.OuterExactQuiet δ (seedTaperZero f) :=
  fun A ↦ (hf A).outerExactQuiet_zero

/-- The time inverse of a quiet family is quiet. -/
theorem timeInv (hf : P.OuterExactQuiet δ f) {p : ℕ} (hp : 0 < p) :
    P.OuterExactQuiet δ (seedTaperTimeInv p f) := fun A ↦
  ((hf A).timeInv hp).congr fun k q hq ↦ by
    have hc : Continuous fun θ : ℝ × ℝ ↦ f k (q.1, θ) :=
      (hf.toClass.reg.smooth k).continuousOn.comp_continuous (by fun_prop) fun θ ↦ ⟨hq.1, mem_univ _⟩
    refine (outerExactQuiet_timeInv hc (P.outerExactQuietEps δ k ^ A)⁻¹ 0 fun θ ↦ ?_).symm
    rw [sub_zero]

/-- A smaller bound for `ε` gives a smaller window. -/
theorem mono {F : P.ChartIndex → Lift → ℝ} (h : P.OuterExactQuiet δ fun k ↦ F k.1.1) {δ' : ℝ}
    (hδ : δ' ≤ δ) : P.OuterExactQuiet δ' fun k ↦ F k.1.1 := fun A n ↦ by
  obtain ⟨hr, C, hC, b, hb⟩ := h A n
  let e (k : P.OuterExactQuietIndex δ') : P.OuterExactQuietIndex δ := ⟨k.1, k.2.1.trans hδ, k.2.2⟩
  exact ⟨⟨fun k ↦ hr.smooth (e k), fun k ↦ hr.per₁ (e k), fun k ↦ hr.per₂ (e k)⟩, C, hC, b,
    fun k ↦ hb (e k)⟩

/-- The jets at the points of the trace `x = 0`: for each order and each power one constant for the whole
window. -/
theorem exists_jet_le (hf : P.OuterExactQuiet δ f) (n A : ℕ) : ∃ C ≥ (0 : ℝ), ∀ k,
    ∀ q ∈ (P.outerExactQuietWindow δ).dom k, ∀ j ≤ n,
      ‖iteratedFDeriv ℝ j (f k) q‖ ≤ C * P.outerExactQuietEps δ k ^ A := by
  obtain ⟨hr, C, hC, b, hb⟩ := hf A n
  refine ⟨C * 5 ^ b, by positivity, fun k q hq j hj ↦ ?_⟩
  have he := pow_pos (outerExactQuietEps_pos k) A
  have h₁ : iteratedFDeriv ℝ j ((P.outerExactQuietEps δ k ^ A)⁻¹ • f k) q =
      (P.outerExactQuietEps δ k ^ A)⁻¹ • iteratedFDeriv ℝ j (f k) q :=
    iteratedFDeriv_const_smul_apply ((hf.toClass.reg.contDiffAt hq).of_le (by simp))
  have h₂ := hb k q hq j hj
  change ‖iteratedFDeriv ℝ j ((P.outerExactQuietEps δ k ^ A)⁻¹ • f k) q‖ ≤ _ at h₂
  rw [h₁, norm_smul, norm_inv, Real.norm_of_nonneg he.le, inv_mul_le_iff₀ he] at h₂
  have h₃ : (P.outerExactQuietWindow δ).wt q ^ b ≤ 5 ^ b := by
    refine pow_le_pow_left₀ (zero_le_one.trans ((P.outerExactQuietWindow δ).one_le_wt hq)) ?_ _
    have h₄ : -2 < q.1.1 := hq.1.1.1
    change 1 + 2 - q.1.1 ≤ 5
    linarith only [h₄]
  refine h₂.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ hC) he.le

end OuterExactQuiet

end SeedTaperPacketFamily

end NLW
