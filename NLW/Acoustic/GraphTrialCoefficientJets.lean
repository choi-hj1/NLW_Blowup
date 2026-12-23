module

public import NLW.Acoustic.GraphRegularSelection
public import NLW.Acoustic.GraphSourceCutoffs

import NLW.Physical.Mixed
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Spatial jets of the graph trial coefficients

The spatial cost of a Leibniz term is the cost of its total derivative order.
The graph density uses smooth scalar compositions on compact ranges separated
from zero wherever a reciprocal or a real power is taken.
-/

public section

open Set Metric
open scoped ContDiff RealInnerProductSpace

namespace NLW

local notation "ST" => ℝ × Space

/-- Smooth slices with uniform spatial derivative bounds through order `N`,
with a time-dependent cost `ρ a` per spatial derivative. -/
structure GraphSpatialJets {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (t₀ R : ℝ) (ρ : ℝ → ℝ) (N : WithTop ℕ) (f : ST → F) : Prop where
  smooth : ∀ a > t₀, ContDiffOn ℝ ∞ (fun x ↦ f (a, x)) (ball 0 R)
  bounds : ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧
    ∀ n : ℕ, (n : WithTop ℕ) ≤ N → ∀ a > t₀, ∀ x ∈ ball (0 : Space) R,
      ‖iteratedFDeriv ℝ n (fun y ↦ f (a, y)) x‖ ≤ C n * ρ a ^ n

namespace GraphSpatialJets

variable {t₀ R : ℝ} {ρ : ℝ → ℝ} {N : WithTop ℕ}

/-- Joint smoothness on the cylinder and spatial estimates give smooth slices
with those same estimates. -/
theorem of_contDiffOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ST → F} (hf : ContDiffOn ℝ ∞ f (Ioi t₀ ×ˢ ball 0 R))
    (hb : ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧
      ∀ n : ℕ, (n : WithTop ℕ) ≤ N → ∀ a > t₀, ∀ x ∈ ball (0 : Space) R,
        ‖iteratedFDeriv ℝ n (fun y ↦ f (a, y)) x‖ ≤ C n * ρ a ^ n) :
    GraphSpatialJets t₀ R ρ N f :=
  ⟨fun _a ha ↦ hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun _ hx ↦ ⟨ha, hx⟩), hb⟩

private theorem const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (c : F) :
    GraphSpatialJets t₀ R ρ N (fun _ ↦ c) := by
  refine ⟨fun _ _ ↦ contDiff_const.contDiffOn, ⟨fun n ↦ if n = 0 then ‖c‖ else 0,
    fun n ↦ by dsimp only; split <;> positivity, ?_⟩⟩
  intro n _ a _ x _
  cases n with
  | zero => simp only [norm_iteratedFDeriv_zero, ite_true, pow_zero, mul_one, le_rfl]
  | succ n =>
    simp only [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n), Pi.zero_apply, norm_zero,
      ite_eq_right (Nat.succ_ne_zero n), zero_mul, le_rfl]

private theorem space_id (hρ : ∀ a > t₀, 1 ≤ ρ a) :
    GraphSpatialJets t₀ R ρ N (fun z : ST ↦ z.2) := by
  refine ⟨fun _ _ ↦ contDiff_id.contDiffOn, ⟨fun n ↦ if n = 0 then max 0 R else 1,
    fun n ↦ by dsimp only; split <;> positivity, ?_⟩⟩
  intro n _ a ha x hx
  change ‖iteratedFDeriv ℝ n (id : Space → Space) x‖ ≤ _
  cases n with
  | zero =>
    simpa only [norm_iteratedFDeriv_zero, id_eq, ite_true, pow_zero, mul_one] using
      (mem_ball_zero_iff.mp hx).le.trans (le_max_right 0 R)
  | succ n =>
    rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (id : Space → Space) = _ from funext fun _ ↦ fderiv_id]
    cases n with
    | zero =>
      simp only [norm_iteratedFDeriv_zero, Nat.zero_add, ite_eq_right Nat.one_ne_zero, pow_one, one_mul]
      exact ContinuousLinearMap.norm_id_le.trans (hρ a ha)
    | succ n =>
      simp only [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n), Pi.zero_apply, norm_zero,
        ite_eq_right (Nat.succ_ne_zero _), one_mul]
      exact pow_nonneg (zero_le_one.trans (hρ a ha)) _

private theorem sub {f g : ST → ℝ} (hf : GraphSpatialJets t₀ R ρ N f)
    (hg : GraphSpatialJets t₀ R ρ N g) :
    GraphSpatialJets t₀ R ρ N (fun z ↦ f z - g z) := by
  obtain ⟨A, hA, hfA⟩ := hf.bounds
  obtain ⟨B, hB, hgB⟩ := hg.bounds
  refine ⟨fun a ha ↦ (hf.smooth a ha).sub (hg.smooth a ha),
    ⟨fun n ↦ A n + B n, fun n ↦ add_nonneg (hA n) (hB n), ?_⟩⟩
  intro n hn a ha x hx
  have hfAt := (hf.smooth a ha).contDiffAt (isOpen_ball.mem_nhds hx)
  have hgAt := (hg.smooth a ha).contDiffAt (isOpen_ball.mem_nhds hx)
  change ‖iteratedFDeriv ℝ n ((fun y ↦ f (a, y)) - fun y ↦ g (a, y)) x‖ ≤ _
  rw [iteratedFDeriv_sub_apply (hfAt.of_le (by simp)) (hgAt.of_le (by simp)), add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hfA n hn a ha x hx) (hgB n hn a ha x hx))

private theorem bilinear {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G →L[ℝ] ℝ)
    {f : ST → F} {g : ST → G} (hf : GraphSpatialJets t₀ R ρ N f)
    (hg : GraphSpatialJets t₀ R ρ N g) (hρ : ∀ a > t₀, 0 ≤ ρ a) :
    GraphSpatialJets t₀ R ρ N (fun z ↦ L (f z) (g z)) := by
  obtain ⟨A, hA, hfA⟩ := hf.bounds
  obtain ⟨B, hB, hgB⟩ := hg.bounds
  let C (n : ℕ) := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * A i * B (n - i)
  have hC (n : ℕ) : 0 ≤ C n := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA i)) (hB _)
  refine ⟨fun a ha ↦ (L.contDiff.comp_contDiffOn (hf.smooth a ha)).clm_apply (hg.smooth a ha),
    ⟨fun n ↦ ‖L‖ * C n, fun n ↦ mul_nonneg (norm_nonneg L) (hC n), ?_⟩⟩
  intro n hn a ha x hx
  have h := L.norm_iteratedFDerivWithin_le_of_bilinear (hf.smooth a ha) (hg.smooth a ha)
    isOpen_ball.uniqueDiffOn hx (by simp : (n : ℕ∞ω) ≤ ∞)
  simp only [iteratedFDerivWithin_of_isOpen _ isOpen_ball hx] at h
  refine h.trans ?_
  rw [mul_assoc]
  dsimp only [C]
  rw [Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_) (norm_nonneg L)
  have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hfi := hfA i ((WithTop.coe_le_coe.mpr hin).trans hn) a ha x hx
  have hgi := hgB (n - i) ((WithTop.coe_le_coe.mpr (Nat.sub_le n i)).trans hn) a ha x hx
  calc
    _ ≤ (n.choose i : ℝ) * (A i * ρ a ^ i) * (B (n - i) * ρ a ^ (n - i)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hfi (Nat.cast_nonneg _)) hgi (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hA i) (pow_nonneg (hρ a ha) _)))
    _ = (n.choose i : ℝ) * A i * B (n - i) * (ρ a ^ i * ρ a ^ (n - i)) := by ring
    _ = (n.choose i : ℝ) * A i * B (n - i) * ρ a ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hin]

private theorem mul {f g : ST → ℝ} (hf : GraphSpatialJets t₀ R ρ N f)
    (hg : GraphSpatialJets t₀ R ρ N g) (hρ : ∀ a > t₀, 0 ≤ ρ a) :
    GraphSpatialJets t₀ R ρ N (fun z ↦ f z * g z) :=
  bilinear (ContinuousLinearMap.mul ℝ ℝ) hf hg hρ

private theorem pow {f : ST → ℝ} (hf : GraphSpatialJets t₀ R ρ N f)
    (hρ : ∀ a > t₀, 0 ≤ ρ a) (k : ℕ) : GraphSpatialJets t₀ R ρ N (fun z ↦ f z ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using (const (t₀ := t₀) (R := R) (ρ := ρ) (N := N) (1 : ℝ))
  | succ k ih => simpa only [pow_succ] using ih.mul hf hρ


private theorem norm_zero_le {f : ST → ℝ} (hf : GraphSpatialJets t₀ R ρ N f) (hN : 0 ≤ N) :
    ∃ B : ℝ, ∀ a > t₀, ∀ x ∈ ball (0 : Space) R, |f (a, x)| ≤ B := by
  obtain ⟨A, _, hA⟩ := hf.bounds
  exact ⟨A 0, fun a ha x hx ↦ by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_zero, mul_one] using hA 0 hN a ha x hx⟩

private theorem comp {f : ST → ℝ} {g : ℝ → ℝ} {s K : Set ℝ}
    (hf : GraphSpatialJets t₀ R ρ N f) (hρ : ∀ a > t₀, 0 ≤ ρ a)
    (hs : IsOpen s) (hK : IsCompact K) (hKs : K ⊆ s) (hg : ContDiffOn ℝ ∞ g s)
    (hfK : ∀ a > t₀, ∀ x ∈ ball (0 : Space) R, f (a, x) ∈ K) :
    GraphSpatialJets t₀ R ρ N (fun z ↦ g (f z)) := by
  classical
  obtain ⟨A, hA, hfA⟩ := hf.bounds
  have hb (i : ℕ) : ∃ B ≥ (0 : ℝ), ∀ y ∈ K, ‖iteratedFDerivWithin ℝ i g s y‖ ≤ B := by
    obtain ⟨B, hB⟩ := hK.bddAbove_image
      ((hg.continuousOn_iteratedFDerivWithin (by simp : (i : ℕ∞ω) ≤ ∞) hs.uniqueDiffOn).norm.mono hKs)
    exact ⟨max 0 B, le_max_left _ _, fun y hy ↦ (hB ⟨y, hy, rfl⟩).trans (le_max_right _ _)⟩
  choose B hB hgB using hb
  let D (n : ℕ) := 1 + ∑ i ∈ Finset.range (n + 1), A i
  have hD (n : ℕ) : 1 ≤ D n := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hA i)
  let C (n : ℕ) := ∑ i ∈ Finset.range (n + 1), B i
  have hC (n : ℕ) : 0 ≤ C n := Finset.sum_nonneg fun i _ ↦ hB i
  refine ⟨fun a ha ↦ hg.comp (hf.smooth a ha) (fun x hx ↦ hKs (hfK a ha x hx)),
    ⟨fun n ↦ n.factorial * C n * D n ^ n, fun n ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC n))
      (pow_nonneg (zero_le_one.trans (hD n)) _), ?_⟩⟩
  intro n hn a ha x hx
  have houter (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i g s (f (a, x))‖ ≤ C n :=
    (hgB i _ (hfK a ha x hx)).trans
      (Finset.single_le_sum (fun k _ ↦ hB k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
  have hinner (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i (fun y ↦ f (a, y)) (ball 0 R) x‖ ≤ (D n * ρ a) ^ i := by
    rw [iteratedFDerivWithin_of_isOpen _ isOpen_ball hx, mul_pow]
    refine (hfA i ((WithTop.coe_le_coe.mpr hin).trans hn) a ha x hx).trans
      (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (hρ a ha) _))
    calc
      A i ≤ ∑ k ∈ Finset.range (n + 1), A k :=
        Finset.single_le_sum (fun k _ ↦ hA k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hin))
      _ ≤ D n := le_add_of_nonneg_left zero_le_one
      _ ≤ D n ^ i := by
        simpa only [pow_one] using pow_le_pow_right₀ (hD n) hi
  have h := norm_iteratedFDerivWithin_comp_le hg (hf.smooth a ha)
    (by simp : (n : ℕ∞ω) ≤ ∞) hs.uniqueDiffOn isOpen_ball.uniqueDiffOn
    (fun y hy ↦ hKs (hfK a ha y hy)) hx houter hinner
  rw [iteratedFDerivWithin_of_isOpen _ isOpen_ball hx, mul_pow, ← mul_assoc] at h
  exact h

private theorem comp_global {f : ST → ℝ} {g : ℝ → ℝ}
    (hf : GraphSpatialJets t₀ R ρ N f) (hN : 0 ≤ N) (hρ : ∀ a > t₀, 0 ≤ ρ a)
    (hg : ContDiff ℝ ∞ g) : GraphSpatialJets t₀ R ρ N (fun z ↦ g (f z)) := by
  obtain ⟨B, hB⟩ := hf.norm_zero_le hN
  exact hf.comp hρ isOpen_univ isCompact_Icc (subset_univ (Icc (-B) B)) hg.contDiffOn
    (fun a ha x hx ↦ abs_le.mp (hB a ha x hx))

private theorem rpow {f : ST → ℝ} (hf : GraphSpatialJets t₀ R ρ N f)
    (hN : 0 ≤ N) (hρ : ∀ a > t₀, 0 ≤ ρ a) {b : ℝ} (hb : 0 < b)
    (hlo : ∀ a > t₀, ∀ x ∈ ball (0 : Space) R, b ≤ f (a, x)) (e : ℝ) :
    GraphSpatialJets t₀ R ρ N (fun z ↦ f z ^ e) := by
  obtain ⟨B, hB⟩ := hf.norm_zero_le hN
  refine hf.comp (g := fun y ↦ y ^ e) hρ isOpen_Ioi (K := Icc b B) isCompact_Icc
    (fun y hy ↦ hb.trans_le hy.1) ?_ ?_
  · exact fun y hy ↦ (contDiffAt_id.rpow_const_of_ne (ne_of_gt hy)).contDiffWithinAt
  · exact fun a ha x hx ↦ ⟨hlo a ha x hx, (le_abs_self _).trans (hB a ha x hx)⟩

end GraphSpatialJets

private theorem graph_sigma_spatial_jets {p : ℕ} (hp : 1 < p) {ψ : ST → ℝ}
    {t₀ R ε wMin wMax : ℝ} {ρ : ℝ → ℝ} {N : WithTop ℕ} (hN : 0 ≤ N)
    (hρ : ∀ a > t₀, 1 ≤ ρ a)
    (hε : 0 < ε) (hmin : 0 < wMin) (hmax : 0 < wMax)
    (hgap : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R,
      let g := gradient (fun y ↦ ψ (z.1, y)) z.2
      ‖g‖ + ε ≤ 1 - ⟪g, z.2⟫)
    (hw : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R,
      wMin ≤ phaseGraphSlope 1 ψ z ∧ phaseGraphSlope 1 ψ z ≤ wMax)
    (hψ : GraphSpatialJets t₀ R ρ N ψ)
    (hg : GraphSpatialJets t₀ R ρ N (fun z ↦ gradient (fun y ↦ ψ (z.1, y)) z.2))
    (hslope : GraphSpatialJets t₀ R ρ N (phaseGraphSlope 1 ψ)) :
    GraphSpatialJets t₀ R ρ N (physicalGraphSigma p ψ) ∧
      ∃ b > 0, ∀ a > t₀, ∀ x ∈ ball (0 : Space) R, b ≤ physicalGraphSigma p ψ (a, x) := by
  have hρ₀ a ha := zero_le_one.trans (hρ a ha)
  have hInner : GraphSpatialJets t₀ R ρ N (fun z ↦ ⟪gradient (fun y ↦ ψ (z.1, y)) z.2, z.2⟫) :=
    GraphSpatialJets.bilinear (innerSL ℝ) hg (GraphSpatialJets.space_id hρ) hρ₀
  have hSelf : GraphSpatialJets t₀ R ρ N (fun z ↦
      ⟪gradient (fun y ↦ ψ (z.1, y)) z.2, gradient (fun y ↦ ψ (z.1, y)) z.2⟫) :=
    GraphSpatialJets.bilinear (innerSL ℝ) hg hg hρ₀
  have hrad : GraphSpatialJets t₀ R ρ N (physicalGraphRadicand ψ) := by
    have h := (((GraphSpatialJets.const (1 : ℝ)).sub hInner).pow hρ₀ 2).sub hSelf
    change GraphSpatialJets t₀ R ρ N (fun z ↦ physicalGraphRadicand ψ z)
    simpa only [real_inner_self_eq_norm_sq, physicalGraphRadicand] using h
  have hradlo a (ha : t₀ < a) x (hx : x ∈ ball (0 : Space) R) :=
    sq_le_physicalGraphRadicand_of_timelike_gap hε.le (hgap (a, x) ⟨ha, hx⟩)
  have hη := pow_pos hε 2
  have hsqrt := hrad.rpow hN hρ₀ hη hradlo (1 / 2)
  have hinv := hslope.rpow hN hρ₀ hmin (fun a ha x hx ↦ (hw (a, x) ⟨ha, hx⟩).1) (-1)
  let tm : ST → ℝ := fun z ↦ Real.sqrt (physicalGraphRadicand ψ z) / phaseGraphSlope 1 ψ z
  have htm : GraphSpatialJets t₀ R ρ N tm := by
    simpa only [tm, ← Real.sqrt_eq_rpow, Real.rpow_neg_one, ← div_eq_mul_inv] using hsqrt.mul hinv hρ₀
  obtain ⟨B, hB⟩ := hψ.norm_zero_le hN
  let α : ℝ := 2 / ((p : ℝ) - 1)
  let k := Real.sqrt (ε ^ 2) / wMax
  have hk : 0 < k := div_pos (Real.sqrt_pos.2 hη) hmax
  have hlower a (ha : t₀ < a) x (hx : x ∈ ball (0 : Space) R) :=
    physicalGraphMass_sigma_lower hp hη hmin (hB a ha x hx)
      (hradlo a ha x hx) (hw (a, x) ⟨ha, hx⟩).1 (hw (a, x) ⟨ha, hx⟩).2
  have htmlo a (ha : t₀ < a) x (hx : x ∈ ball (0 : Space) R) : k ≤ tm (a, x) := by
    have h := (hlower a ha x hx).1
    change k ≤ Real.exp (-((a, x).1 + ψ (a, x))) * physicalGraphMass ψ (a, x) at h
    rw [exp_neg_mul_physicalGraphMass] at h
    exact h
  have hExp := hψ.comp_global hN hρ₀ (g := fun u ↦ Real.exp (-2 * (1 - α) * u))
    ((contDiff_const.mul contDiff_id).exp)
  have hTmpow := htm.rpow hN hρ₀ hk htmlo (2 + 2 * α)
  exact ⟨(hExp.mul hTmpow hρ₀).mul hslope hρ₀,
    Real.exp (-|-2 * (1 - α)| * B) * k ^ (2 + 2 * α) * wMin,
    mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hk _)) hmin,
    fun a ha x hx ↦ (hlower a ha x hx).2⟩

/-- The actual binomial coefficient of the trial has the same spatial cost
per derivative as the graph displacement, its first jet, and the trial profile. -/
theorem graph_physical_binomial_spatial_jets {p : ℕ} (hp : 1 < p) {ψ V : ST → ℝ}
    {t₀ R ε wMin wMax : ℝ} {ρ : ℝ → ℝ} {N : WithTop ℕ} (hN : 0 ≤ N)
    (hρ : ∀ a > t₀, 1 ≤ ρ a)
    (hε : 0 < ε) (hmin : 0 < wMin) (hmax : 0 < wMax)
    (hgap : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R,
      let g := gradient (fun y ↦ ψ (z.1, y)) z.2
      ‖g‖ + ε ≤ 1 - ⟪g, z.2⟫)
    (hw : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R,
      wMin ≤ phaseGraphSlope 1 ψ z ∧ phaseGraphSlope 1 ψ z ≤ wMax)
    (hψ : GraphSpatialJets t₀ R ρ N ψ)
    (hg : GraphSpatialJets t₀ R ρ N (fun z ↦ gradient (fun y ↦ ψ (z.1, y)) z.2))
    (hslope : GraphSpatialJets t₀ R ρ N (phaseGraphSlope 1 ψ))
    (hV : GraphSpatialJets t₀ R ρ N V) (l : ℕ) :
    GraphSpatialJets t₀ R ρ N (graphPhysicalBinomial p ψ V l) := by
  have hρ₀ a ha := zero_le_one.trans (hρ a ha)
  obtain ⟨hσ, b, hb, hlo⟩ := graph_sigma_spatial_jets hp hN hρ hε hmin hmax hgap hw hψ hg hslope
  have hσpow := hσ.rpow hN hρ₀ hb hlo ((1 - (l : ℝ)) / 2)
  exact ((GraphSpatialJets.const (p.choose l : ℝ)).mul hσpow hρ₀).mul (hV.pow hρ₀ _) hρ₀

/-- The bounds for a smoothed trial's displacement, spatial gradient, time slope,
and trial value on the larger ball. These are the slices used in the density
and the nonlinear coefficients. -/
structure GraphTrialSpatialJets {h δ t₀ : ℝ} (graph : RegularGraphTrial h δ t₀)
    (R : ℝ) (ρ : ℝ → ℝ) (N : WithTop ℕ) : Prop where
  phase : GraphSpatialJets t₀ R ρ N graph.ψ
  spatial_gradient : GraphSpatialJets t₀ R ρ N
    (fun z ↦ gradient (fun y ↦ graph.ψ (z.1, y)) z.2)
  slope : GraphSpatialJets t₀ R ρ N (phaseGraphSlope 1 graph.ψ)
  trial : GraphSpatialJets t₀ R ρ N graph.V

/-- Jointly smooth displacement and trial value supply the spatial smoothness of
the first-jet fields. Only the bounds on the four input fields are needed for
this constructor. -/
theorem GraphTrialSpatialJets.of_contDiffOn {h δ t₀ R : ℝ} {ρ : ℝ → ℝ} {N : WithTop ℕ}
    {graph : RegularGraphTrial h δ t₀}
    (hψ : ContDiffOn ℝ ∞ graph.ψ (Ioi t₀ ×ˢ ball 0 R))
    (hV : ContDiffOn ℝ ∞ graph.V (Ioi t₀ ×ˢ ball 0 R))
    {A G W D : ℕ → ℝ}
    (hA : ∀ n, 0 ≤ A n) (hG : ∀ n, 0 ≤ G n) (hW : ∀ n, 0 ≤ W n) (hD : ∀ n, 0 ≤ D n)
    (hbound : ∀ n : ℕ, (n : WithTop ℕ) ≤ N → ∀ a > t₀, ∀ x ∈ ball (0 : Space) R,
      ‖iteratedFDeriv ℝ n (fun y ↦ graph.ψ (a, y)) x‖ ≤ A n * ρ a ^ n ∧
      ‖iteratedFDeriv ℝ n (fun y ↦ gradient (fun u ↦ graph.ψ (a, u)) y) x‖ ≤ G n * ρ a ^ n ∧
      ‖iteratedFDeriv ℝ n (fun y ↦ phaseGraphSlope 1 graph.ψ (a, y)) x‖ ≤ W n * ρ a ^ n ∧
      ‖iteratedFDeriv ℝ n (fun y ↦ graph.V (a, y)) x‖ ≤ D n * ρ a ^ n) :
    GraphTrialSpatialJets graph R ρ N := by
  have hopen : IsOpen (Ioi t₀ ×ˢ ball (0 : Space) R) := isOpen_Ioi.prod isOpen_ball
  have hg : ContDiffOn ℝ ∞ (fun z : ST ↦ gradient (fun y ↦ graph.ψ (z.1, y)) z.2)
      (Ioi t₀ ×ˢ ball 0 R) := by
    rintro ⟨a, x⟩ hz
    exact (contDiffAt_spatial_gradient (u := Function.curry graph.ψ)
      (hψ.contDiffAt (hopen.mem_nhds hz))).contDiffWithinAt
  have hw : ContDiffOn ℝ ∞ (phaseGraphSlope 1 graph.ψ) (Ioi t₀ ×ˢ ball 0 R) :=
    fun z hz ↦ (contDiffAt_physical_graph_slope (hψ.contDiffAt (hopen.mem_nhds hz))).contDiffWithinAt
  exact ⟨GraphSpatialJets.of_contDiffOn hψ ⟨A, hA, fun n hn a ha x hx ↦ (hbound n hn a ha x hx).1⟩,
    GraphSpatialJets.of_contDiffOn hg ⟨G, hG, fun n hn a ha x hx ↦ (hbound n hn a ha x hx).2.1⟩,
    GraphSpatialJets.of_contDiffOn hw ⟨W, hW, fun n hn a ha x hx ↦ (hbound n hn a ha x hx).2.2.1⟩,
    GraphSpatialJets.of_contDiffOn hV ⟨D, hD, fun n hn a ha x hx ↦ (hbound n hn a ha x hx).2.2.2⟩⟩

/-- At fixed time the signed coefficient in the scalar equation has spatial jet
norm exactly `H⁻²` times that of the unscaled binomial coefficient. -/
theorem norm_iteratedFDeriv_graphScalarPower_eq {p : ℕ} {ψ V : ST → ℝ}
    {h δ a : ℝ} {x : Space} {l : Fin (p + 1)} (hl : 2 ≤ l.val) (n : ℕ)
    (hc : ContDiffAt ℝ n (fun y ↦ graphPhysicalBinomial p ψ V l.val (a, y)) x) :
    ‖iteratedFDeriv ℝ n (fun y ↦ graphScalarPower p ψ h δ V l (a, y)) x‖ =
      (sourceScheduleScale h δ a ^ 2)⁻¹ *
        ‖iteratedFDeriv ℝ n (fun y ↦ graphPhysicalBinomial p ψ V l.val (a, y)) x‖ := by
  have hl₀ : l.val ≠ 0 := by omega
  have hl₁ : l.val ≠ 1 := by omega
  let d : ℝ := (sourceScheduleScale h δ a ^ 2)⁻¹
  have hd : 0 ≤ d := inv_nonneg.mpr (sq_nonneg _)
  have heq : (fun y ↦ graphScalarPower p ψ h δ V l (a, y)) =
      fun y ↦ (-d) • graphPhysicalBinomial p ψ V l.val (a, y) := by
    funext y
    simp only [graphScalarPower, ite_eq_right hl₀, ite_eq_right hl₁,
      graphPhysicalBinomial, smul_eq_mul, neg_mul]
    rfl
  rw [heq, iteratedFDeriv_const_smul_apply' hc, norm_smul, norm_neg,
    Real.norm_eq_abs, abs_of_nonneg hd]

/-- The smoothed trial's uniform jets through order two and its spatial cost
`H^(-n/2)` at every order give the two binomial-coefficient bounds required
by `exists_scheduled_regular_graph_source_data_of_uncut_jets`. The same
all-order constants give the sharper bound before inserting `H⁻²`. -/
theorem exists_regular_graph_trial_binomial_jet_bounds
    {p : ℕ} (hp : 1 < p) {h δ t₀ R : ℝ} (hh : 0 < h)
    (graph : RegularGraphTrial h δ t₀)
    (hH : ∀ a > t₀, sourceScheduleScale h δ a ≤ 1)
    (hgap : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R,
      let g := gradient (fun y ↦ graph.ψ (z.1, y)) z.2
      ‖g‖ + graph.ε ≤ 1 - ⟪g, z.2⟫)
    (hw : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R,
      graph.wMin ≤ phaseGraphSlope 1 graph.ψ z ∧ phaseGraphSlope 1 graph.ψ z ≤ graph.wMax)
    (hlow : GraphTrialSpatialJets graph R (fun _ ↦ 1) 2)
    (hall : GraphTrialSpatialJets graph R (fun a ↦ sourceScheduleScale h δ a ^ (-1 / 2 : ℝ)) ⊤) :
    ∃ (L : ℕ → ℝ) (U : ℕ → ℕ → ℝ),
      (∀ n, 0 ≤ L n) ∧ (∀ l n, 0 ≤ U l n) ∧
      (∀ l ∈ Finset.Icc 2 p, ∀ a > t₀, ∀ n ≤ 2, ∀ x ∈ ball (0 : Space) R,
        ‖iteratedFDeriv ℝ n (fun y ↦ graphPhysicalBinomial p graph.ψ graph.V l (a, y)) x‖ ≤ L n) ∧
      (∀ l n, ∀ a > t₀, ∀ x ∈ ball (0 : Space) R,
        ‖iteratedFDeriv ℝ n (fun y ↦ graphPhysicalBinomial p graph.ψ graph.V l (a, y)) x‖ ≤
          U l n * sourceScheduleScale h δ a ^ (-(n : ℝ) / 2)) ∧
      (∀ l ∈ Finset.Icc 2 p, ∀ n : ℕ, ∀ a > t₀, ∀ x ∈ ball (0 : Space) R,
        ‖iteratedFDeriv ℝ n (fun y ↦ graphPhysicalBinomial p graph.ψ graph.V l (a, y)) x‖ ≤
          U l n * sourceScheduleScale h δ a ^ (-2 - (n : ℝ) / 2)) ∧
      (∀ (l : Fin (p + 1)), 2 ≤ l.val → ∀ n : ℕ, ∀ a > t₀, ∀ x ∈ ball (0 : Space) R,
        ‖iteratedFDeriv ℝ n (fun y ↦ graphScalarPower p graph.ψ h δ graph.V l (a, y)) x‖ ≤
          U l.val n * sourceScheduleScale h δ a ^ (-2 - (n : ℝ) / 2)) := by
  let H := sourceScheduleScale h δ
  have hpos (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hρ (a : ℝ) (ha : t₀ < a) : 1 ≤ H a ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_zero (H a)]
    exact Real.rpow_le_rpow_of_exponent_ge (hpos a) (hH a ha) (by norm_num)
  have hlowCoeff (l : ℕ) := graph_physical_binomial_spatial_jets hp
    (show (0 : WithTop ℕ) ≤ 2 from WithTop.coe_le_coe.mpr (Nat.zero_le 2)) (fun _ _ ↦ le_rfl)
    graph.gap_pos graph.min_slope_pos graph.max_slope_pos hgap hw
    hlow.phase hlow.spatial_gradient hlow.slope hlow.trial l
  have hallCoeff (l : ℕ) := graph_physical_binomial_spatial_jets hp
    (show (0 : WithTop ℕ) ≤ ⊤ from le_top) hρ
    graph.gap_pos graph.min_slope_pos graph.max_slope_pos hgap hw
    hall.phase hall.spatial_gradient hall.slope hall.trial l
  choose A hA hlowA using fun l ↦ (hlowCoeff l).bounds
  choose U hU hallU using fun l ↦ (hallCoeff l).bounds
  have hsharp (l n : ℕ) (a : ℝ) (ha : t₀ < a) (x : Space) (hx : x ∈ ball (0 : Space) R) :
      ‖iteratedFDeriv ℝ n (fun y ↦ graphPhysicalBinomial p graph.ψ graph.V l (a, y)) x‖ ≤
        U l n * H a ^ (-(n : ℝ) / 2) := by
    have h := hallU l n le_top a ha x hx
    have he : (-(1 : ℝ) / 2) * n = -(n : ℝ) / 2 := by ring
    rwa [← Real.rpow_mul_natCast (hpos a).le, he] at h
  let L (n : ℕ) := ∑ l ∈ Finset.Icc 2 p, A l n
  refine ⟨L, U, fun n ↦ Finset.sum_nonneg fun l _ ↦ hA l n, hU, ?_, hsharp, ?_, ?_⟩
  · intro l hl a ha n hn x hx
    have hn' : (n : WithTop ℕ) ≤ 2 := WithTop.coe_le_coe.mpr hn
    have h := hlowA l n hn' a ha x hx
    simp only [one_pow, mul_one] at h
    exact h.trans (Finset.single_le_sum (fun k _ ↦ hA k n) hl)
  · intro l _ n a ha x hx
    exact (hsharp l n a ha x hx).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge (hpos a) (hH a ha) (by linarith)) (hU l n))
  · intro l hl n a ha x hx
    have hc := ((hallCoeff l.val).smooth a ha).contDiffAt (isOpen_ball.mem_nhds hx)
    rw [norm_iteratedFDeriv_graphScalarPower_eq hl n (hc.of_le (by simp))]
    refine (mul_le_mul_of_nonneg_left (hsharp l.val n a ha x hx)
      (inv_nonneg.mpr (sq_nonneg _))).trans_eq ?_
    change (H a ^ 2)⁻¹ * (U l.val n * H a ^ (-(n : ℝ) / 2)) = _
    rw [← Real.rpow_natCast (H a) 2, ← Real.rpow_neg (hpos a).le,
      mul_comm ((H a) ^ (-(2 : ℕ) : ℝ)), mul_assoc, ← Real.rpow_add (hpos a)]
    congr 2
    ring

end NLW
