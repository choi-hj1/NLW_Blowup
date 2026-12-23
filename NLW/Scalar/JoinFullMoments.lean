module

public import NLW.Scalar.JoinErrorOperator

import NLW.Scalar.FourierField
import Mathlib.Tactic.Ring

/-! # Tail moments for the grouped joining coefficients

The cycles densities use the derivative normalization of the joining
symbols. The same normalization applies to the spatial constants in the
transport term, represented by the atom of the shift measure at zero.
-/

public section

namespace NLW

open Set Filter MeasureTheory
open scoped ContDiff Topology

local notation "ST" => ℝ × Space
local notation "I₁" => Option (Fin 3)
local notation "I₂" => Option (Fin 3 ⊕ (Fin 3 × Fin 3))
local notation "lam" => japaneseBracket
local notation "H[" h ", " δ "]" => sourceScheduleScale h δ

private theorem join_slot_moments {K : Set Space} (hK : IsCompact K)
    {T : Set ℝ} {H : ℝ → ℝ} (hH : ∀ a ∈ T, H a ∈ Ioc (0 : ℝ) 1)
    (d : ℕ) {U : ST → ℝ} {b : ℝ → ℝ}
    (hj : JoinCoefficientJetBounds K T H 0 (fun a x ↦ U (a, x)) b) :
    ∃ (M : ℝ) (C : ℕ → ℝ), 0 ≤ M ∧ (∀ n, 0 ≤ C n) ∧
      (∀ a ∈ T, Integrable (fun z ↦ ‖z‖ * ‖joinRealCycleDensity d U b (a, z)‖) ∧
        (∫ z, ‖z‖ * ‖joinRealCycleDensity d U b (a, z)‖) ≤ M) ∧
      ∀ n a, a ∈ T →
        Integrable (fun z ↦ lam z ^ n * ‖joinRealCycleDensity d U b (a, z)‖) ∧
        (∫ z, lam z ^ n * ‖joinRealCycleDensity d U b (a, z)‖) ≤
          C n * H a ^ (-(((n + 5 : ℕ) : ℝ) / 2)) := by
  obtain ⟨hs, he, N, J, hN, hJ, hlo, hhi⟩ := hj.cycle_jets hH
  obtain ⟨D, hD, hu⟩ := exists_joinCycleDensity_uniform_moments hK d
  obtain ⟨C, hC, hg⟩ := exists_joinCycleDensity_growing_moments hK d hs he hH hJ hhi
  refine ⟨D * N, C, mul_nonneg hD hN, hC, ?_, ?_⟩
  · intro a ha
    simpa only [joinRealCycleDensity, pow_one] using
      (hu hN ((hs a ha).of_le (by simp)) (he a ha) (hlo a ha) 1 (by decide)).2
  · intro n a ha
    obtain ⟨hi, hb⟩ := hg n a ha
    refine ⟨hi, hb.trans (mul_le_mul_of_nonneg_left ?_ (hC n))⟩
    apply Real.rpow_le_rpow_of_exponent_ge (hH a ha).1 (hH a ha).2
    push_cast
    linarith

/-- Finitely many actual coefficient slots have a common first moment bound
and a common sequence of higher moment bounds on every slice of the tail. -/
theorem exists_joinRealCycleDensity_tail_moments {ι : Type*} [Fintype ι]
    {K : Set Space} (hK : IsCompact K) {a₀ : ℝ} {H : ℝ → ℝ}
    (hH : ∀ a ∈ Ioi a₀, H a ∈ Ioc (0 : ℝ) 1)
    (d : ι → ℕ) {U : ι → ST → ℝ} {b : ι → ℝ → ℝ}
    (hj : ∀ i, JoinCoefficientJetBounds K (Ioi a₀) H 0 (fun a x ↦ U i (a, x)) (b i)) :
    let c := fun i ↦ joinRealCycleDensity (d i) (U i) (b i)
    ∃ (M : ℝ) (C : ℕ → ℝ), 0 ≤ M ∧ (∀ n, 0 ≤ C n) ∧
      (∀ i, ∀ᵐ a ∂volume.restrict (Ioi a₀),
        Integrable (fun z ↦ ‖z‖ * ‖c i (a, z)‖) ∧
        (∫ z, ‖z‖ * ‖c i (a, z)‖) ≤ M) ∧
      ∀ i n, ∀ᵐ a ∂volume.restrict (Ioi a₀),
        Integrable (fun z ↦ lam z ^ n * ‖c i (a, z)‖) ∧
        (∫ z, lam z ^ n * ‖c i (a, z)‖) ≤ C n * H a ^ (-(((n + 5 : ℕ) : ℝ) / 2)) := by
  classical
  dsimp only
  choose M C hM hC hfirst hfull using fun i ↦ join_slot_moments hK hH (d i) (hj i)
  refine ⟨∑ i, M i, fun n ↦ ∑ i, C i n,
    Finset.sum_nonneg (fun i _ ↦ hM i), fun n ↦ Finset.sum_nonneg (fun i _ ↦ hC i n), ?_, ?_⟩
  · intro i
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with a ha
    obtain ⟨hi, hb⟩ := hfirst i a ha
    exact ⟨hi, hb.trans (Finset.single_le_sum (fun j _ ↦ hM j) (Finset.mem_univ i))⟩
  · intro i n
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with a ha
    obtain ⟨hi, hb⟩ := hfull i n a ha
    exact ⟨hi, hb.trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ ↦ hC j n) (Finset.mem_univ i))
      (Real.rpow_nonneg (hH a ha).1.le _))⟩

private theorem join_transport_slot_decay {K : Set Space} (hK : IsCompact K)
    {T : Set ℝ} {H : ℝ → ℝ} (hH : ∀ a ∈ T, H a ∈ Ioc (0 : ℝ) 1)
    {U : I₁ → ST → ℝ} {b : I₁ → ℝ → ℝ}
    (hj : ∀ i, JoinCoefficientJetBounds K T H 0 (fun a x ↦ U i (a, x)) (b i)) :
    let c := fun i : I₁ ↦ joinRealCycleDensity (i.elim 0 (fun _ ↦ 1)) (U i) (b i)
    let β := fun i a ↦ ((joinTransportCoefficientScale i * b i a : ℝ) : ℂ)
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ a ∈ T, ∀ z i, ‖joinMainShiftCoefficient c β i (a, z)‖ ≤ D * lam z ^ (-9 : ℤ) := by
  classical
  dsimp only
  choose N J hN hJ hlo hhi using fun i ↦ ((hj i).cycle_jets hH).2.2
  choose D hD hdec using fun i : I₁ ↦
    exists_joinCycleDensity_pointwise_le hK (i.elim 0 (fun _ ↦ 1)) 9
  obtain ⟨x, hx⟩ : ∃ x, x ∉ K := by
    by_contra! he
    exact hK.ne_univ (eq_univ_of_forall he)
  let A (i : I₁) := (D i + |joinTransportCoefficientScale i|) * N i
  have hA (i : I₁) : 0 ≤ A i := mul_nonneg (add_nonneg (hD i) (abs_nonneg _)) (hN i)
  refine ⟨∑ i, A i, Finset.sum_nonneg (fun i _ ↦ hA i), ?_⟩
  intro a ha z i
  have hsum : A i ≤ ∑ j, A j :=
    Finset.single_le_sum (fun j _ ↦ hA j) (Finset.mem_univ i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hsum (zpow_nonneg (japaneseBracket_pos z).le _))
  by_cases hz : z = 0
  · subst z
    have hc : ‖(b i a : ℂ)‖ ≤ N i := by
      rw [← congrArg Complex.ofReal ((hj i).exterior a ha x hx)]
      simpa only [norm_iteratedFDeriv_zero] using hlo i a ha 0 (by decide) x
    simp only [joinMainShiftCoefficient, eq_self, ite_true, Complex.ofReal_mul,
      norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hzero : lam (0 : Space) = 1 := by simp [japaneseBracket]
    rw [hzero, one_zpow, mul_one]
    have hc' : |b i a| ≤ N i := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using hc
    exact (mul_le_mul_of_nonneg_left hc' (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hD i)) (hN i))
  · simp only [joinMainShiftCoefficient, ite_eq_right hz, joinRealCycleDensity]
    have hs := ((hj i).cycle_jets hH).1 a ha
    have he := ((hj i).cycle_jets hH).2.1 a ha
    refine (hdec i (hN i) (hs.of_le (by simp)) he
      (fun j hj x ↦ hlo i a ha j (hj.trans (by decide)) x) z).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) (hN i))
      (zpow_nonneg (japaneseBracket_pos z).le _)

/-- The grouped first-order density and its normalized constant atom have a
common transport envelope, integrable with both degree-two and degree-four
weights against the full shift measure. -/
theorem exists_join_transport_envelope {K : Set Space} (hK : IsCompact K)
    {a₀ : ℝ} {H : ℝ → ℝ} (hH : ∀ a ∈ Ioi a₀, H a ∈ Ioc (0 : ℝ) 1)
    {U : I₁ → ST → ℝ} {b : I₁ → ℝ → ℝ}
    (hj : ∀ i, JoinCoefficientJetBounds K (Ioi a₀) H 0 (fun a x ↦ U i (a, x)) (b i)) :
    let c := fun i : I₁ ↦ joinRealCycleDensity (i.elim 0 (fun _ ↦ 1)) (U i) (b i)
    let β := fun i a ↦ ((joinTransportCoefficientScale i * b i a : ℝ) : ℂ)
    ∃ (B : Space → ℝ) (N : ℝ), 0 ≤ N ∧
      (∀ᵐ a ∂volume.restrict (Ioi a₀), ∀ᵐ z ∂joinMainShiftMeasure,
        ‖joinMainShiftCoefficient c β none (a, z)‖ +
          (1 + lam z / 2) * ‖joinMainTransportLinear (joinMainShiftCoefficient c β) (a, z)‖ ≤ B z) ∧
      (∀ n ∈ ({2, 4} : Set ℕ), Integrable (fun z ↦ B z * (2 * lam z) ^ n) joinMainShiftMeasure) ∧
      ∀ n ∈ ({2, 4} : Set ℕ), (∫ z, B z * (2 * lam z) ^ n ∂joinMainShiftMeasure) ≤ N := by
  intro c β
  obtain ⟨D, hD, hdec⟩ := join_transport_slot_decay hK hH hj
  let B (z : Space) := 7 * D * lam z ^ (-8 : ℤ)
  have hB (z : Space) : 0 ≤ B z := by
    exact mul_nonneg (mul_nonneg (by norm_num) hD) (zpow_nonneg (japaneseBracket_pos z).le _)
  have hi (n : ℕ) (hn : n ≤ 4) :
      Integrable (fun z ↦ B z * (2 * lam z) ^ n) joinMainShiftMeasure := by
    have hV : Integrable (fun z ↦ B z * (2 * lam z) ^ n) := by
      refine (integrable_japaneseBracket_neg_four.const_mul (7 * D * 2 ^ n)).mono' ?_ ?_
      · exact (((lipschitzWith_japaneseBracket.continuous.zpow₀
          (-8 : ℤ) (fun z ↦ Or.inl (japaneseBracket_pos z).ne')).const_mul (7 * D)).mul
          ((lipschitzWith_japaneseBracket.continuous.const_mul 2).pow n)).aestronglyMeasurable
      · apply Eventually.of_forall
        intro z
        rw [Real.norm_of_nonneg (mul_nonneg (hB z) (pow_nonneg (mul_nonneg (by norm_num) (japaneseBracket_pos z).le) n))]
        calc
          _ = (7 * D * 2 ^ n) * lam z ^ ((n : ℤ) - 8) := by
            dsimp only [B]
            rw [mul_pow, zpow_sub₀ (japaneseBracket_pos z).ne', zpow_natCast, zpow_neg]
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (zpow_le_zpow_right₀ (one_le_japaneseBracket z) (by omega))
            (by positivity)
    exact integrable_add_measure.mpr ⟨hV, integrable_dirac eNorm_lt_top⟩
  let N := (∫ z, B z * (2 * lam z) ^ (2 : ℕ) ∂joinMainShiftMeasure) +
    (∫ z, B z * (2 * lam z) ^ (4 : ℕ) ∂joinMainShiftMeasure)
  have hnon (n : ℕ) : 0 ≤ ∫ z, B z * (2 * lam z) ^ n ∂joinMainShiftMeasure :=
    integral_nonneg fun z ↦ mul_nonneg (hB z) (pow_nonneg (mul_nonneg (by norm_num) (japaneseBracket_pos z).le) n)
  refine ⟨B, N, add_nonneg (hnon 2) (hnon 4), ?_, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with a ha
    apply Eventually.of_forall
    intro z
    let w := D * lam z ^ (-9 : ℤ)
    have hw : 0 ≤ w := mul_nonneg hD (zpow_nonneg (japaneseBracket_pos z).le _)
    have hL : ‖joinMainTransportLinear (joinMainShiftCoefficient c β) (a, z)‖ ≤ 3 * w := by
      refine (norm_joinMainTransportLinear_le _ _).trans ?_
      calc
        _ ≤ ∑ _ : Fin 3, w := Finset.sum_le_sum fun i _ ↦ hdec a ha z (some i)
        _ = 3 * w := by simp
    have hlam := one_le_japaneseBracket z
    have hfactor : 0 ≤ 1 + lam z / 2 := by linarith only [hlam]
    calc
      _ ≤ w + (1 + lam z / 2) * (3 * w) :=
        add_le_add (hdec a ha z none) (mul_le_mul_of_nonneg_left hL hfactor)
      _ ≤ (7 * lam z) * w := by
        calc
          _ = (1 + (1 + lam z / 2) * 3) * w := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hlam]) hw
      _ = B z := by
        have he : lam z * lam z ^ (-9 : ℤ) = lam z ^ (-8 : ℤ) := by
          conv_lhs =>
            lhs
            rw [← zpow_one (lam z)]
          rw [← zpow_add₀ (japaneseBracket_pos z).ne']
          norm_num
        dsimp only [B, w]
        rw [← he]
        ring
  · intro n hn
    simp only [mem_insert_iff, mem_singleton_iff] at hn
    exact hi n (by omega)
  · intro n hn
    simp only [mem_insert_iff, mem_singleton_iff] at hn
    rcases hn with rfl | rfl
    · exact le_add_of_nonneg_right (hnon 4)
    · exact le_add_of_nonneg_left (hnon 2)

/-- A finite family of coefficient slots shares scale thresholds for the
far-shift moments at any fixed order, target power, and cutoff multiple. -/
theorem exists_joinRealCycleDensity_tail_delays {ι : Type*} [Fintype ι] [Nonempty ι]
    {K : Set Space} (hK : IsCompact K) {T : Set ℝ} {H : ℝ → ℝ}
    (hH : ∀ a ∈ T, H a ∈ Ioc (0 : ℝ) 1)
    (d : ι → ℕ) {U : ι → ST → ℝ} {b : ι → ℝ → ℝ}
    (hj : ∀ j, JoinCoefficientJetBounds K T H 0 (fun a x ↦ U j (a, x)) (b j))
    (k R : ℕ) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ ε : ℕ → ℝ, (∀ i, ε i ∈ Ioc (0 : ℝ) 1) ∧
      ∀ a ∈ T, ∀ i : ℕ, H a ≤ ε i → ∀ j,
        H a ^ (-((i : ℝ) / 32)) *
          (∫ z in {z : Space | c₀ * (H a ^ 4)⁻¹ ≤ ‖z‖},
            lam z ^ k * ‖joinRealCycleDensity (d j) (U j) (b j) (a, z)‖) ≤ H a ^ R := by
  classical
  have hslot (j : ι) :
      ∃ ε : ℕ → ℝ, (∀ i, ε i ∈ Ioc (0 : ℝ) 1) ∧
        ∀ a ∈ T, ∀ i : ℕ, H a ≤ ε i →
          H a ^ (-((i : ℝ) / 32)) *
            (∫ z in {z : Space | c₀ * (H a ^ 4)⁻¹ ≤ ‖z‖},
              lam z ^ k * ‖joinRealCycleDensity (d j) (U j) (b j) (a, z)‖) ≤ H a ^ R := by
    obtain ⟨hs, he, _, _, _, hJ, _, hhi⟩ := (hj j).cycle_jets hH
    exact exists_joinCycleDensity_tail_delay hK (d j) hs he hH hJ hhi k R hc₀
  choose ε hε ht using hslot
  let s : Finset ι := Finset.univ
  have hs : s.Nonempty := Finset.univ_nonempty
  let η (i : ℕ) := s.inf' hs (fun j ↦ ε j i)
  have hle (i : ℕ) (j : ι) : η i ≤ ε j i := Finset.inf'_le _ (Finset.mem_univ j)
  refine ⟨η, ?_, ?_⟩
  · intro i
    refine ⟨?_, (hle i hs.choose).trans (hε hs.choose i).2⟩
    exact (Finset.lt_inf'_iff hs).2 fun j _ ↦ (hε j i).1
  · intro a ha i hsmall j
    exact ht j a ha i (hsmall.trans (hle i j))

/-- Each smallness threshold at the exponential scale gives a time delay
that can be imposed together with any prescribed stage lower bound. -/
theorem exists_join_scale_delays {h δ : ℝ} (hδ : 0 < δ)
    (ε : ℕ → ℝ) (hε : ∀ i, 0 < ε i) (A₀ : ℕ → ℝ) :
    ∃ A : ℕ → ℝ, (∀ i, A₀ i ≤ A i) ∧
      ∀ i a, A i ≤ a → H[h, δ] a ≤ ε i := by
  have hlim : Tendsto H[h, δ] atTop (𝓝 0) := by
    change Tendsto (fun a : ℝ ↦ h * Real.exp (-δ * a)) atTop (𝓝 0)
    simpa only [Function.comp_apply, id_eq, neg_mul, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hδ)).const_mul h
  choose T hT using fun i ↦ eventually_atTop.mp ((tendsto_order.1 hlim).2 (ε i) (hε i))
  exact ⟨fun i ↦ max (A₀ i) (T i), fun i ↦ le_max_left _ _,
    fun i a ha ↦ (hT i a ((le_max_right _ _).trans ha)).le⟩

/-- The exact graph coefficient slots used in the low error supply the
common first and higher moments and the full transport envelope. A single
scale delay enforces each far-moment requirement across both tables. The
first-order atom carries the cycles factor of its continuous density. -/
theorem exists_joinGraphLowError_tail_moments
    {K : Set Space} (hK : IsCompact K) {a₀ h δ : ℝ}
    (hH : ∀ a ∈ Ioi a₀, H[h, δ] a ∈ Ioc (0 : ℝ) 1)
    (b : ℝ) {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ}
    {W : ℝ → Space → ℝ} {β βt : Fin 3 → ℝ → ℝ}
    {dInf : Fin 3 → Fin 3 → ℝ → ℝ} {WInf : ℝ → ℝ}
    (hB : ∀ i, JoinCoefficientJetBounds K (Ioi a₀) H[h, δ] 2 (fun a x ↦ B (a, x) i) (β i))
    (hBt : ∀ i, JoinCoefficientJetBounds K (Ioi a₀) H[h, δ] 1
      (fun a x ↦ (fderiv ℝ B (a, x) (1, 0)) i) (βt i))
    (hd : ∀ i j, JoinCoefficientJetBounds K (Ioi a₀) H[h, δ] 1 (fun a x ↦ d i j (a, x)) (dInf i j))
    (hW : JoinCoefficientJetBounds K (Ioi a₀) H[h, δ] 0 W WInf) :
    let U₁ := fun i (x : ST) ↦ (joinT1JetIndex i).coefficient b B d W x.1 x.2
    let U₂ := fun i (x : ST) ↦ joinT2JetSlot (fun j ↦ j.coefficient b B d W x.1 x.2) i
    let b₁ := fun i ↦ (joinT1JetIndex i).exteriorConstant b β βt dInf WInf
    let b₂ := fun i a ↦ joinT2JetSlot (fun j ↦ j.exteriorConstant b β βt dInf WInf a) i
    let c₁ := fun (i : I₁) ↦ joinRealCycleDensity (i.elim 0 (fun _ ↦ 1)) (U₁ i) (b₁ i)
    let c₂ := fun (i : I₂) ↦ joinRealCycleDensity
      (i.elim 0 (fun j ↦ j.elim (fun _ ↦ 1) (fun _ ↦ 2))) (U₂ i) (b₂ i)
    let c := Sum.elim c₁ c₂
    let atom := fun i a ↦ ((joinTransportCoefficientScale i * b₁ i a : ℝ) : ℂ)
    ∃ (M N : ℝ) (C : ℕ → ℝ) (E : Space → ℝ), 0 ≤ M ∧ 0 ≤ N ∧ (∀ n, 0 ≤ C n) ∧
      (∀ j, ∀ᵐ a ∂volume.restrict (Ioi a₀),
        Integrable (fun z ↦ ‖z‖ * ‖c j (a, z)‖) ∧ (∫ z, ‖z‖ * ‖c j (a, z)‖) ≤ M) ∧
      (∀ j n, ∀ᵐ a ∂volume.restrict (Ioi a₀),
        Integrable (fun z ↦ lam z ^ n * ‖c j (a, z)‖) ∧
        (∫ z, lam z ^ n * ‖c j (a, z)‖) ≤ C n * H[h, δ] a ^ (-(((n + 5 : ℕ) : ℝ) / 2))) ∧
      (∀ᵐ a ∂volume.restrict (Ioi a₀), ∀ᵐ z ∂joinMainShiftMeasure,
        ‖joinMainShiftCoefficient c₁ atom none (a, z)‖ +
          (1 + lam z / 2) * ‖joinMainTransportLinear (joinMainShiftCoefficient c₁ atom) (a, z)‖ ≤ E z) ∧
      (∀ n ∈ ({2, 4} : Set ℕ), Integrable (fun z ↦ E z * (2 * lam z) ^ n) joinMainShiftMeasure) ∧
      (∀ n ∈ ({2, 4} : Set ℕ), (∫ z, E z * (2 * lam z) ^ n ∂joinMainShiftMeasure) ≤ N) ∧
      ∀ (k R : ℕ) (c₀ : ℝ), 0 < c₀ →
        ∃ ε : ℕ → ℝ, (∀ i, ε i ∈ Ioc (0 : ℝ) 1) ∧
          ∀ a ∈ Ioi a₀, ∀ i : ℕ, H[h, δ] a ≤ ε i → ∀ j,
            H[h, δ] a ^ (-((i : ℝ) / 32)) *
              (∫ z in {z : Space | c₀ * (H[h, δ] a ^ 4)⁻¹ ≤ ‖z‖},
                lam z ^ k * ‖c j (a, z)‖) ≤ H[h, δ] a ^ R := by
  intro U₁ U₂ b₁ b₂ c₁ c₂ c atom
  have hj := join_temporal_coefficient_jets hK.isClosed hH b hB hBt hd hW
  have hj₁ (i : I₁) : JoinCoefficientJetBounds K (Ioi a₀) H[h, δ] 0
      (fun a x ↦ U₁ i (a, x)) (b₁ i) := hj (joinT1JetIndex i)
  have hj₂ (i : I₂) : JoinCoefficientJetBounds K (Ioi a₀) H[h, δ] 0
      (fun a x ↦ U₂ i (a, x)) (b₂ i) := joinT2JetSlot_bounds hH hj i
  let U := Sum.elim U₁ U₂
  let βs := Sum.elim b₁ b₂
  let order : I₁ ⊕ I₂ → ℕ := Sum.elim
    (fun i ↦ i.elim 0 (fun _ ↦ 1))
    (fun i ↦ i.elim 0 (fun j ↦ j.elim (fun _ ↦ 1) (fun _ ↦ 2)))
  have hjs (j : I₁ ⊕ I₂) : JoinCoefficientJetBounds K (Ioi a₀) H[h, δ] 0
      (fun a x ↦ U j (a, x)) (βs j) := by
    cases j with
    | inl i => exact hj₁ i
    | inr i => exact hj₂ i
  have hc (j : I₁ ⊕ I₂) : c j = joinRealCycleDensity (order j) (U j) (βs j) := by
    cases j <;> rfl
  obtain ⟨M, C, hM, hC, hfirst, hfull⟩ := exists_joinRealCycleDensity_tail_moments hK hH order hjs
  obtain ⟨E, N, hN, he, hi, hn⟩ := exists_join_transport_envelope hK hH hj₁
  refine ⟨M, N, C, E, hM, hN, hC, ?_, ?_, he, hi, hn, ?_⟩
  · intro j
    rw [hc]
    exact hfirst j
  · intro j n
    rw [hc]
    exact hfull j n
  · intro k R c₀ hc₀
    obtain ⟨ε, hε, ht⟩ := exists_joinRealCycleDensity_tail_delays hK hH order hjs k R hc₀
    refine ⟨ε, hε, fun a ha i hs j ↦ ?_⟩
    rw [hc]
    exact ht a ha i hs j

private theorem contDiff_join_spatial_partial {F : ST → ℝ} (hF : ContDiff ℝ ∞ F)
    (i : Fin 3) : ContDiff ℝ ∞ (fun p : ST ↦ temporalSlicePartial i (fun x ↦ F (p.1, x)) p.2) := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ i
  have hs : (fun p : ST ↦ temporalSlicePartial i (fun x ↦ F (p.1, x)) p.2) =
      fun p ↦ fderiv ℝ F p (0, e) := by
    funext p
    have h := (hF.differentiable (by simp) p).hasFDerivAt.comp p.2
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
    change fderiv ℝ (F ∘ fun x ↦ (p.1, x)) p.2 e = _
    rw [h.fderiv]
    rfl
  rw [hs]
  exact (hF.fderiv_right (by simp)).clm_apply contDiff_const

private theorem contDiff_join_temporal_coefficient
    (b : ℝ) {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ} {W : ℝ → Space → ℝ}
    (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (hW : ContDiff ℝ ∞ (Function.uncurry W)) (q : JoinTemporalCoefficient) :
    ContDiff ℝ ∞ (fun p : ST ↦ q.coefficient b B d W p.1 p.2) := by
  have hv (i : Fin 3) : ContDiff ℝ ∞ (fun p ↦ B p i) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).contDiff.comp hB
  have hvt (i : Fin 3) : ContDiff ℝ ∞ (fun p ↦ (fderiv ℝ B p (1, 0)) i) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).contDiff.comp
      ((hB.fderiv_right (by simp)).clm_apply contDiff_const)
  have hdiv : ContDiff ℝ ∞ (fun p : ST ↦ joinDriftDiv B p.1 p.2) := by
    simpa only [joinDriftDiv, Finset.sum_apply] using
      ContDiff.sum (s := Finset.univ) (fun i _ ↦ contDiff_join_spatial_partial (hv i) i)
  have hdivt : ContDiff ℝ ∞ (fun p : ST ↦
      ∑ i : Fin 3, temporalSlicePartial i (fun x ↦ (fderiv ℝ B (p.1, x) (1, 0)) i) p.2) :=
    ContDiff.sum (fun i _ ↦ contDiff_join_spatial_partial (hvt i) i)
  let s (p : ST) := ((1 / 2 : ℝ) • joinDriftDiv B p.1 + (fun _ : Space ↦ b)) p.2
  have hs : ContDiff ℝ ∞ s := (contDiff_const.smul hdiv).add contDiff_const
  cases q with
  | t1Drift i => exact contDiff_const.smul (hv i)
  | t1Scalar => exact hdiv.add contDiff_const
  | dt1Drift i => exact contDiff_const.smul (hvt i)
  | dt1Scalar => exact hdivt
  | t2TimeDrift i => exact hvt i
  | t2TimeScalar => exact contDiff_const.smul hdivt
  | t2DriftPartial i j => exact (hv i).mul (contDiff_join_spatial_partial (hv j) i)
  | t2DriftProduct i j => exact (hv i).mul (hv j)
  | t2ShiftPartial i => exact (hv i).mul (contDiff_join_spatial_partial hs i)
  | t2DriftShift i => exact (hv i).mul hs
  | t2ShiftDrift i => exact hs.mul (hv i)
  | t2ShiftSquare => exact hs.mul hs
  | t2MetricPartial i j => exact contDiff_join_spatial_partial (hd j i) i
  | t2Metric i j => exact hd j i
  | t2Potential => exact hW

private theorem measurable_join_second_slot {X : Type*} [MeasurableSpace X]
    {q : JoinTemporalCoefficient → X → ℝ} (hq : ∀ j, Measurable (q j)) (i : I₂) :
    Measurable (fun p ↦ joinT2JetSlot (fun j ↦ q j p) i) := by
  rcases i with _ | (j | ⟨i, j⟩)
  · exact ((hq _).add (Finset.measurable_fun_sum _ fun i _ ↦ hq (.t2ShiftPartial i))).add
      ((hq _).add (hq _))
  · exact ((hq _).add (Finset.measurable_fun_sum _ fun i _ ↦
      (hq (.t2DriftPartial i j)).sub (hq (.t2MetricPartial i j)))).add ((hq _).add (hq _))
  · exact (hq _).sub (hq _)

/-- Jointly smooth physical fields and measurable exterior data yield joint
measurability of both grouped cycles densities and the normalized atom. -/
theorem measurable_joinGraphLowError_coefficients
    (b : ℝ) {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ} {W : ℝ → Space → ℝ}
    {β βt : Fin 3 → ℝ → ℝ} {dInf : Fin 3 → Fin 3 → ℝ → ℝ} {WInf : ℝ → ℝ}
    (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (hW : ContDiff ℝ ∞ (Function.uncurry W))
    (hβ : ∀ i, Measurable (β i)) (hβt : ∀ i, Measurable (βt i))
    (hdInf : ∀ i j, Measurable (dInf i j)) (hWInf : Measurable WInf) :
    let U₁ := fun i (x : ST) ↦ (joinT1JetIndex i).coefficient b B d W x.1 x.2
    let U₂ := fun i (x : ST) ↦ joinT2JetSlot (fun j ↦ j.coefficient b B d W x.1 x.2) i
    let b₁ := fun i ↦ (joinT1JetIndex i).exteriorConstant b β βt dInf WInf
    let b₂ := fun i a ↦ joinT2JetSlot (fun j ↦ j.exteriorConstant b β βt dInf WInf a) i
    (∀ i, Measurable (U₁ i) ∧ Measurable (b₁ i)) ∧
    (∀ i, Measurable (U₂ i) ∧ Measurable (b₂ i)) ∧
    (∀ i : I₁, Measurable (joinRealCycleDensity (i.elim 0 (fun _ ↦ 1)) (U₁ i) (b₁ i))) ∧
    (∀ i : I₂, Measurable (joinRealCycleDensity
      (i.elim 0 (fun j ↦ j.elim (fun _ ↦ 1) (fun _ ↦ 2))) (U₂ i) (b₂ i))) ∧
    ∀ i, Measurable (fun a ↦ joinTransportCoefficientScale i * b₁ i a) := by
  intro U₁ U₂ b₁ b₂
  have hU (q : JoinTemporalCoefficient) :
      Measurable (fun p : ST ↦ q.coefficient b B d W p.1 p.2) :=
    (contDiff_join_temporal_coefficient b hB hd hW q).continuous.measurable
  have hb (q : JoinTemporalCoefficient) : Measurable (q.exteriorConstant b β βt dInf WInf) := by
    cases q with
    | t1Drift i => exact measurable_const.smul (hβ i)
    | dt1Drift i => exact measurable_const.smul (hβt i)
    | t2TimeDrift i => exact hβt i
    | t2DriftProduct i j => exact (hβ i).mul (hβ j)
    | t2DriftShift i => exact (hβ i).mul measurable_const
    | t2ShiftDrift i => exact measurable_const.mul (hβ i)
    | t2Metric i j => exact hdInf j i
    | t2Potential => exact hWInf
    | _ => exact measurable_const
  have h₁ (i : I₁) : Measurable (U₁ i) ∧ Measurable (b₁ i) :=
    ⟨hU (joinT1JetIndex i), hb (joinT1JetIndex i)⟩
  have h₂ (i : I₂) : Measurable (U₂ i) ∧ Measurable (b₂ i) :=
    ⟨measurable_join_second_slot hU i, measurable_join_second_slot hb i⟩
  exact ⟨h₁, h₂, fun i ↦ measurable_joinRealCycleDensity _ (h₁ i).1 (h₁ i).2,
    fun i ↦ measurable_joinRealCycleDensity _ (h₂ i).1 (h₂ i).2, fun i ↦ (h₁ i).2.const_mul _⟩

end NLW
