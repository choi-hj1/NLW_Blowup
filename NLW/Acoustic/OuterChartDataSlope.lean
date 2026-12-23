module

public import NLW.Acoustic.OuterChartDataCompose

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Families of maps with uniformly bounded derivatives

Section 4.1, (4.6): classes of families of maps with uniformly bounded derivatives, closed under
composition, sums, products and derivatives. They are used to bound the outgoing waves uniformly
over all envelopes with given derivative bounds, as compositions of one smooth function with a
family of inner maps; the application to the waves is in `OuterChartDataFamily`. The index set may
contain the scale, the chart and the envelope.
-/

public section

namespace NLW

open Set
open scoped BigOperators Topology ContDiff Nat

variable {P E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ} {V K : P → Set E}

/-- A family of maps, smooth on the open sets `V i`, whose derivatives of
orders one through `n` have a common bound on the sets `K i`. -/
@[expose] def OuterChartJetSlope (n : ℕ) (V K : P → Set E) (h : P → E → F) : Prop :=
  (∀ i, ContDiffOn ℝ ∞ (h i) (V i)) ∧
    ∃ C, ∀ m, 1 ≤ m → m ≤ n → ∀ i, ∀ e ∈ K i, ‖iteratedFDeriv ℝ m (h i) e‖ ≤ C

theorem OuterChartJetBounded.slope {g : P → E → ℝ} (hg : OuterChartJetBounded n V K g) : OuterChartJetSlope n V K g :=
  ⟨hg.1, hg.2.imp fun _ hC m _ hm ↦ hC m hm⟩

theorem OuterChartJetBounded.bound {g : P → E → ℝ} (hg : OuterChartJetBounded n V K g) :
    ∃ C, 0 ≤ C ∧ ∀ i, ∀ e ∈ K i, |g i e| ≤ C := by
  obtain ⟨C, hC⟩ := hg.2
  refine ⟨max C 0, le_max_right _ _, fun i e he ↦ ?_⟩
  have h := hC 0 (Nat.zero_le n) i e he
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  exact h.trans (le_max_left _ _)

namespace OuterChartJetSlope

variable {h h' : P → E → F}

theorem bounded {g : P → E → ℝ} (hg : OuterChartJetSlope n V K g) {C : ℝ}
    (hC : ∀ i, ∀ e ∈ K i, |g i e| ≤ C) : OuterChartJetBounded n V K g := by
  obtain ⟨D, hD⟩ := hg.2
  refine ⟨hg.1, max C D, fun m hm i e he ↦ ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm'
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    exact (hC i e he).trans (le_max_left _ _)
  · exact (hD m hm' hm i e he).trans (le_max_right _ _)

theorem mono {k : ℕ} (hh : OuterChartJetSlope n V K h) (hk : k ≤ n) : OuterChartJetSlope k V K h :=
  ⟨hh.1, hh.2.imp fun _ hC m h₁ hm ↦ hC m h₁ (hm.trans hk)⟩

/-- Maps which agree on the open sets have the same derivatives there. -/
theorem congr (hh : OuterChartJetSlope n V K h) (hV : ∀ i, IsOpen (V i)) (hKV : ∀ i, K i ⊆ V i)
    (he : ∀ i, EqOn (h' i) (h i) (V i)) : OuterChartJetSlope n V K h' := by
  refine ⟨fun i ↦ (hh.1 i).congr (he i), hh.2.imp fun _ hC m h₁ hm i e hK ↦ ?_⟩
  have h := ((he i).eventuallyEq_of_mem ((hV i).mem_nhds (hKV i hK))).iteratedFDeriv ℝ m
  rw [h.eq_of_nhds]
  exact hC m h₁ hm i e hK

/-- Bounded linear maps. -/
theorem linear (L : P → E →L[ℝ] F) {C : ℝ} (hL : ∀ i, ‖L i‖ ≤ C) :
    OuterChartJetSlope n V K fun i e ↦ L i e := by
  refine ⟨fun i ↦ (L i).contDiff.contDiffOn, max C 0, fun m h₁ _ i e _ ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h₁
  rw [← norm_iteratedFDeriv_fderiv]
  have hd : fderiv ℝ (fun e ↦ L i e) = fun _ ↦ L i := funext fun e ↦ (L i).fderiv
  rw [hd]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [norm_iteratedFDeriv_zero]
    exact (hL i).trans (le_max_left _ _)
  · rw [iteratedFDeriv_const_of_ne hm.ne']
    simp

/-- Families of constants. -/
theorem const (c : P → F) : OuterChartJetSlope n V K fun i _ ↦ c i := by
  refine ⟨fun i ↦ contDiffOn_const, 0, fun m h₁ _ i e _ ↦ ?_⟩
  rw [iteratedFDeriv_const_of_ne (Nat.one_le_iff_ne_zero.mp h₁)]
  simp

private theorem at_point (hV : ∀ i, IsOpen (V i)) (hKV : ∀ i, K i ⊆ V i)
    (hh : ∀ i, ContDiffOn ℝ ∞ (h i) (V i)) {i : P} {e : E} (he : e ∈ K i) :
    ContDiffAt ℝ ∞ (h i) e := (hh i).contDiffAt ((hV i).mem_nhds (hKV i he))

/-- Composition with bounded linear maps on the left. -/
theorem clm (hh : OuterChartJetSlope n V K h) (hV : ∀ i, IsOpen (V i)) (hKV : ∀ i, K i ⊆ V i)
    (L : P → F →L[ℝ] G) {C : ℝ} (hL : ∀ i, ‖L i‖ ≤ C) : OuterChartJetSlope n V K fun i e ↦ L i (h i e) := by
  obtain ⟨D, hD⟩ := hh.2
  refine ⟨fun i ↦ (L i).contDiff.comp_contDiffOn (hh.1 i), C * D, fun m h₁ hm i e he ↦ ?_⟩
  have hb := (L i).norm_iteratedFDeriv_comp_left
    ((at_point hV hKV hh.1 he).of_le (show (m : ℕ∞ω) ≤ ∞ by simp)) le_rfl
  exact hb.trans (mul_le_mul (hL i) (hD m h₁ hm i e he) (norm_nonneg _)
    ((norm_nonneg _).trans (hL i)))

theorem add (hh : OuterChartJetSlope n V K h) (hh' : OuterChartJetSlope n V K h') (hV : ∀ i, IsOpen (V i))
    (hKV : ∀ i, K i ⊆ V i) : OuterChartJetSlope n V K fun i e ↦ h i e + h' i e := by
  obtain ⟨C, hC⟩ := hh.2
  obtain ⟨D, hD⟩ := hh'.2
  refine ⟨fun i ↦ (hh.1 i).add (hh'.1 i), C + D, fun m h₁ hm i e he ↦ ?_⟩
  have e₁ := iteratedFDeriv_add_apply
    ((at_point hV hKV hh.1 he).of_le (show (m : ℕ∞ω) ≤ ∞ by simp))
    ((at_point hV hKV hh'.1 he).of_le (show (m : ℕ∞ω) ≤ ∞ by simp))
  change ‖iteratedFDeriv ℝ m (h i + h' i) e‖ ≤ _
  rw [e₁]
  exact (norm_add_le _ _).trans (add_le_add (hC m h₁ hm i e he) (hD m h₁ hm i e he))

/-- Pairs of maps. -/
theorem prodMk {k : P → E → G} (hh : OuterChartJetSlope n V K h) (hk : OuterChartJetSlope n V K k)
    (hV : ∀ i, IsOpen (V i)) (hKV : ∀ i, K i ⊆ V i) :
    OuterChartJetSlope n V K fun i e ↦ (h i e, k i e) := by
  have h₁ := hh.clm hV hKV (fun _ ↦ ContinuousLinearMap.inl ℝ F G) (fun _ ↦ le_rfl)
  have h₂ := hk.clm hV hKV (fun _ ↦ ContinuousLinearMap.inr ℝ F G) (fun _ ↦ le_rfl)
  refine (h₁.add h₂ hV hKV).congr hV hKV fun i e _ ↦ ?_
  simp

private theorem norm_jet_sub_const (f : E → F) (c : F) (k : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ (k + 1) (fun y ↦ f y - c) x‖ = ‖iteratedFDeriv ℝ (k + 1) f x‖ := by
  rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv (f := f)]
  congr 2
  exact funext fun y ↦ fderiv_sub_const _

/-- Composition of two families. The outer maps need not be bounded. -/
theorem comp {W L : P → Set F} {g : P → F → G} (hg : OuterChartJetSlope n W L g)
    (hh : OuterChartJetSlope n V K h) (hW : ∀ i, IsOpen (W i)) (hLW : ∀ i, L i ⊆ W i)
    (hV : ∀ i, IsOpen (V i)) (hKV : ∀ i, K i ⊆ V i) (hmap : ∀ i, MapsTo (h i) (V i) (W i))
    (hK : ∀ i, MapsTo (h i) (K i) (L i)) : OuterChartJetSlope n V K fun i e ↦ g i (h i e) := by
  obtain ⟨C, hC⟩ := hg.2
  obtain ⟨D, hD⟩ := hh.2
  set A := max C 0
  set B := max D 1
  refine ⟨fun i ↦ (hg.1 i).comp (hh.1 i) (hmap i), n ! * A * B ^ n, fun m h₁ hm i e he ↦ ?_⟩
  set g' : F → G := fun y ↦ g i y - g i (h i e)
  have hg' : ContDiffOn ℝ ∞ g' (W i) := (hg.1 i).sub contDiffOn_const
  have hA (k : ℕ) (hk : k ≤ m) : ‖iteratedFDerivWithin ℝ k g' (W i) (h i e)‖ ≤ A := by
    rw [iteratedFDerivWithin_of_isOpen k (hW i) (hLW i (hK i he))]
    rcases k with - | k
    · rw [norm_iteratedFDeriv_zero]
      simp [g', A]
    · rw [norm_jet_sub_const]
      exact (hC (k + 1) (by omega) (hk.trans hm) i _ (hK i he)).trans (le_max_left _ _)
  have hB (k : ℕ) (h₁ : 1 ≤ k) (hk : k ≤ m) :
      ‖iteratedFDerivWithin ℝ k (h i) (V i) e‖ ≤ B ^ k := by
    rw [iteratedFDerivWithin_of_isOpen k (hV i) (hKV i he)]
    exact ((hD k h₁ (hk.trans hm) i e he).trans (le_max_left _ _)).trans
      (le_self_pow₀ (le_max_right _ _) (Nat.one_le_iff_ne_zero.mp h₁))
  have hfin := norm_iteratedFDerivWithin_comp_le hg' (hh.1 i) (n := m) (by simp)
    (hW i).uniqueDiffOn (hV i).uniqueDiffOn (hmap i) (hKV i he) hA hB
  rw [iteratedFDerivWithin_of_isOpen m (hV i) (hKV i he)] at hfin
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h₁
  have e₁ := norm_jet_sub_const (fun e ↦ g i (h i e)) (g i (h i e)) k e
  refine (e₁.symm.trans_le hfin).trans ?_
  have hA₀ : 0 ≤ A := le_max_right _ _
  have hB₀ : 1 ≤ B := le_max_right _ _
  refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ hA₀) (pow_le_pow_right₀ hB₀ hm)
    (by positivity) (by positivity)
  exact_mod_cast Nat.factorial_le hm

/-- A derivative in a bounded family of directions costs one order. -/
theorem directional {g : P → E → ℝ} (hg : OuterChartJetSlope (n + 1) V K g) (hV : ∀ i, IsOpen (V i))
    (hKV : ∀ i, K i ⊆ V i) (b : P → E) {D : ℝ} (hb : ∀ i, ‖b i‖ ≤ D) :
    OuterChartJetBounded n V K fun i e ↦ fderiv ℝ (g i) e (b i) := by
  obtain ⟨C, hC⟩ := hg.2
  have hd (i : P) : ContDiffOn ℝ ∞ (fderiv ℝ (g i)) (V i) :=
    (hg.1 i).fderiv_of_isOpen (hV i) (by simp)
  let L (i : P) : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (b i)
  have hL (i : P) : ‖L i‖ ≤ D := (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (b i))
    fun T ↦ by rw [mul_comm]; exact T.le_opNorm (b i)).trans (hb i)
  refine ⟨fun i ↦ (L i).contDiff.comp_contDiffOn (hd i), D * C, fun m hm i e he ↦ ?_⟩
  have h := (L i).norm_iteratedFDeriv_comp_left ((at_point hV hKV hd he).of_le
    (show (m : ℕ∞ω) ≤ ∞ by simp)) le_rfl
  refine h.trans (mul_le_mul (hL i) ?_ (norm_nonneg _) ((norm_nonneg (L i)).trans (hL i)))
  rw [norm_iteratedFDeriv_fderiv]
  exact hC (m + 1) (by omega) (by omega) i e he

end OuterChartJetSlope

namespace OuterChartJetBounded

variable {f g : P → E → ℝ}

theorem congr (hg : OuterChartJetBounded n V K g) (hV : ∀ i, IsOpen (V i)) (hKV : ∀ i, K i ⊆ V i)
    (he : ∀ i, EqOn (f i) (g i) (V i)) : OuterChartJetBounded n V K f := by
  obtain ⟨C, _, hC⟩ := hg.bound
  exact (hg.slope.congr hV hKV he).bounded fun i e hK ↦ by
    rw [he i (hKV i hK)]
    exact hC i e hK

theorem const {c : P → ℝ} {C : ℝ} (hc : ∀ i, |c i| ≤ C) : OuterChartJetBounded n V K fun i _ ↦ c i :=
  (OuterChartJetSlope.const c).bounded fun i _ _ ↦ hc i

/-- Composition with a family of inner maps with bounded derivatives. -/
theorem comp_slope {W L : P → Set F} {g : P → F → ℝ} (hg : OuterChartJetBounded n W L g) {h : P → E → F}
    (hh : OuterChartJetSlope n V K h) (hW : ∀ i, IsOpen (W i)) (hLW : ∀ i, L i ⊆ W i)
    (hV : ∀ i, IsOpen (V i)) (hKV : ∀ i, K i ⊆ V i) (hmap : ∀ i, MapsTo (h i) (V i) (W i))
    (hK : ∀ i, MapsTo (h i) (K i) (L i)) : OuterChartJetBounded n V K fun i e ↦ g i (h i e) := by
  obtain ⟨C, _, hC⟩ := hg.bound
  exact (hg.slope.comp hh hW hLW hV hKV hmap hK).bounded fun i e he ↦ hC i _ (hK i he)

theorem add (hf : OuterChartJetBounded n V K f) (hg : OuterChartJetBounded n V K g) (hV : ∀ i, IsOpen (V i))
    (hKV : ∀ i, K i ⊆ V i) : OuterChartJetBounded n V K fun i e ↦ f i e + g i e := by
  obtain ⟨C, _, hC⟩ := hf.bound
  obtain ⟨D, _, hD⟩ := hg.bound
  exact (hf.slope.add hg.slope hV hKV).bounded fun i e he ↦
    (abs_add_le _ _).trans (add_le_add (hC i e he) (hD i e he))

theorem mul (hf : OuterChartJetBounded n V K f) (hg : OuterChartJetBounded n V K g) (hV : ∀ i, IsOpen (V i))
    (hKV : ∀ i, K i ⊆ V i) : OuterChartJetBounded n V K fun i e ↦ f i e * g i e := by
  obtain ⟨C, hC⟩ := hf.2
  obtain ⟨D, hD⟩ := hg.2
  set A := max C 0
  set B := max D 0
  have hA : 0 ≤ A := le_max_right _ _
  have hB : 0 ≤ B := le_max_right _ _
  refine ⟨fun i ↦ (hf.1 i).mul (hg.1 i), 2 ^ n * (A * B), fun m hm i e he ↦ ?_⟩
  have h := norm_iteratedFDerivWithin_mul_le (hf.1 i) (hg.1 i) (hV i).uniqueDiffOn (hKV i he)
    (n := m) (by simp)
  simp only [iteratedFDerivWithin_of_isOpen _ (hV i) (hKV i he)] at h
  refine h.trans ?_
  calc
    _ ≤ ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (A * B) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul
        ((hC k (hk'.trans hm) i e he).trans (le_max_left _ _))
        ((hD (m - k) (by omega) i e he).trans (le_max_left _ _)) (norm_nonneg _) hA)
        (Nat.cast_nonneg _)
    _ = 2 ^ m * (A * B) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hm) (mul_nonneg hA hB)

theorem const_mul (hg : OuterChartJetBounded n V K g) (hV : ∀ i, IsOpen (V i)) (hKV : ∀ i, K i ⊆ V i)
    {c : P → ℝ} {C : ℝ} (hc : ∀ i, |c i| ≤ C) : OuterChartJetBounded n V K fun i e ↦ c i * g i e :=
  (const hc).mul hg hV hKV

theorem sum {κ : Type*} (s : Finset κ) {F : κ → P → E → ℝ}
    (hF : ∀ k ∈ s, OuterChartJetBounded n V K (F k)) (hV : ∀ i, IsOpen (V i)) (hKV : ∀ i, K i ⊆ V i) :
    OuterChartJetBounded n V K fun i e ↦ ∑ k ∈ s, F k i e := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact const (c := fun _ ↦ 0) (C := 0) fun _ ↦ by simp
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (hF k (Finset.mem_insert_self k s)).add
      (ih fun q hq ↦ hF q (Finset.mem_insert_of_mem hq)) hV hKV

/-- One smooth function with periods, bounded derivatives on a set which the
periods move into a compact set. -/
theorem of_compact_add {V K K₀ : Set E} (hV : IsOpen V) (hK₀ : IsCompact K₀) (hKV : K₀ ⊆ V)
    {g : E → ℝ} (hg : ContDiffOn ℝ ∞ g V)
    (hτ : ∀ e ∈ K, ∃ τ, e + τ ∈ K₀ ∧ ∀ q, g (q + τ) = g q) (n : ℕ) :
    OuterChartJetBounded n (fun _ : P ↦ V) (fun _ ↦ K) fun _ ↦ g := by
  obtain ⟨_, C, hC⟩ := of_compact (P := Unit) hV hK₀ hKV hg n
  refine ⟨fun _ ↦ hg, C, fun m hm _ e he ↦ ?_⟩
  obtain ⟨τ, h₁, h₂⟩ := hτ e he
  have h := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := g) m τ e
  rw [show (fun q ↦ g (q + τ)) = g from funext h₂] at h
  rw [h]
  exact hC m hm () _ h₁

end OuterChartJetBounded

end NLW
