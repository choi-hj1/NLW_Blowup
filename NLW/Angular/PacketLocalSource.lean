module

public import NLW.Angular.InwardLogHeat

import NLW.Angular.HeatRegularity
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Local multiplicity in packet heat forcing

A chart contribution vanishes outside chord radius four times the chart scale.
All source jets at a point can therefore be estimated using only the centers
within five times that scale.
-/

public section

open Function Set
open scoped BigOperators ContDiff

namespace NLW

/-- Indices of chart centers at chord distance less than `5 * D / J` from `y`. -/
@[expose] noncomputable def nearbyPacketCenters {ι : Type*}
    (s : Finset ι) (p : ι → UnitSphere) (J D : ℝ) (y : UnitSphere) : Finset ι :=
  s.filter fun i ↦ dist y (p i) < 5 * D / J

/-- Membership means that the index belongs to the original family and
its center is within the chord radius used for localization. -/
theorem mem_nearbyPacketCenters {ι : Type*} {s : Finset ι} {p : ι → UnitSphere}
    {J D : ℝ} {y : UnitSphere} {i : ι} :
    i ∈ nearbyPacketCenters s p J D y ↔ i ∈ s ∧ dist y (p i) < 5 * D / J :=
  Finset.mem_filter

/-- On the ball of radius `D / J` about `y`, only the nearby charts contribute
to the tapered mean. This equality holds at every time. -/
theorem sumChartTaperedJointMean_eqOn_nearbyPacketCenters {ι : Type*} {a J D : ℝ}
    (hJ : 1 ≤ J) (hD : 1 ≤ D) (s : Finset ι) (p : ι → UnitSphere)
    (R : ι → SlowProfile a) (t : ℝ) (y : UnitSphere) :
    EqOn (fun z : UnitSphere ↦ sumChartTaperedJointMean hJ hD s p R t z)
      (fun z : UnitSphere ↦ sumChartTaperedJointMean hJ hD
        (nearbyPacketCenters s p J D y) p R t z) (Metric.ball y (D / J)) := by
  classical
  intro z hz
  unfold sumChartTaperedJointMean
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i hi hfar
  have hcenter : 5 * D / J ≤ dist y (p i) :=
    le_of_not_gt (fun h ↦ hfar (mem_nearbyPacketCenters.mpr ⟨hi, h⟩))
  have hnear : dist y z < D / J := by
    rw [dist_comm]
    exact Metric.mem_ball.mp hz
  have houter : 4 * D / J ≤ dist z (p i) := by
    have htriangle := dist_triangle y z (p i)
    linarith only [hcenter, hnear, htriangle, mul_div_assoc 5 D J, mul_div_assoc 4 D J]
  exact chartTaperedSource_eq_zero (p i) (chart_taper_inner_pos hJ hD)
    (chart_taper_inner_lt_outer hJ hD) _ t houter

/-- The mixed time and scaled sphere jet of the tapered mean costs only
the number of nearby packet centers. -/
theorem exists_bound_iteratedDerivWithin_scaledSphereWord_sumChartTaperedJointMean_local
    (L : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {ι : Type*} {a J D : ℝ} (hJ : 1 ≤ J) (hD : 1 ≤ D)
        (s : Finset ι) (p : ι → UnitSphere) (R : ι → SlowProfile a)
        (W : ℝ → ℝ) (_hW : ∀ t ≥ a, 0 < W t) (m q : ℕ),
        (∀ i ∈ s, ∀ n ≤ m + L, ∀ z : profileDomain a,
          (R i).jetSeminorm n q z ≤ W z.val.1) →
        ∀ w : List (Fin 3 × Fin 3), w.length ≤ L → ∀ t ≥ a, ∀ y : UnitSphere,
          |iteratedDerivWithin m (fun u ↦ scaledSphereWord J w
            (fun z ↦ sumChartTaperedJointMean hJ hD s p R u z) y) (Ici a) t| ≤
            C * ((nearbyPacketCenters s p J D y).card : ℝ) * W t := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_bound_iteratedDerivWithin_scaledSphereWord_sumChartTaperedJointMean L
  refine ⟨C, hC, ?_⟩
  intro ι a J D hJ hD s p R W hW m q hjet w hw t ht y
  have hy : y ∈ Metric.ball y (D / J) :=
    Metric.mem_ball_self (div_pos (zero_lt_one.trans_le hD) (zero_lt_one.trans_le hJ))
  have heq : EqOn
      (fun u ↦ scaledSphereWord J w
        (fun z ↦ sumChartTaperedJointMean hJ hD s p R u z) y)
      (fun u ↦ scaledSphereWord J w
        (fun z ↦ sumChartTaperedJointMean hJ hD
          (nearbyPacketCenters s p J D y) p R u z) y) (Ici a) :=
    fun u _ ↦ scaledSphereWord_eqOn_of_isOpen J w Metric.isOpen_ball
      (sumChartTaperedJointMean_eqOn_nearbyPacketCenters hJ hD s p R u y) hy
  rw [iteratedDerivWithin_congr heq ht]
  exact hbound hJ hD (nearbyPacketCenters s p J D y) p R W hW m q
    (fun i hi ↦ hjet i (mem_nearbyPacketCenters.mp hi).1) w hw t ht y

/-- A slow chart centered at the evaluation point contributes exactly one
to the local count of packet charts. -/
theorem nearbyPacketCenters_option_univ {ι : Type*} [Fintype ι]
    {J D : ℝ} (hJ : 1 ≤ J) (hD : 1 ≤ D) (p : ι → UnitSphere) (y : UnitSphere) :
    nearbyPacketCenters Finset.univ (fun k : Option ι ↦ k.elim y p) J D y =
      (nearbyPacketCenters Finset.univ p J D y).insertNone := by
  classical
  have hr : 0 < 5 * D / J := by positivity
  ext k
  cases k <;> simp [nearbyPacketCenters, hr]

open SlowProfile

variable {a : ℝ}

private theorem inwardLogBudget_nonneg (i n : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ inwardLogBudget i n C := by
  unfold inwardLogBudget
  positivity

private theorem inwardLogHeatBudget_pos (i N : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    0 < inwardLogHeatBudget i N C :=
  add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ ↦ inwardLogBudget_nonneg _ _ hC)

private theorem inwardLogBudget_le_inwardLogHeatBudget (i : ℕ) {n N : ℕ} (hn : n ≤ N)
    {C : ℝ} (hC : 0 ≤ C) :
    inwardLogBudget i (n + 1) C ≤ inwardLogHeatBudget i N C := by
  have hb : inwardLogBudget i (n + 1) C ≤ ∑ m ∈ Finset.range (N + 1), inwardLogBudget i (m + 1) C :=
    Finset.single_le_sum (fun m _ ↦ inwardLogBudget_nonneg i (m + 1) hC)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  exact hb.trans (le_add_of_nonneg_left zero_le_one)

private theorem inward_log_heat_jetSeminorm_sub_le (u v : SlowProfile a) (n q : ℕ)
    (z : profileDomain a) :
    (u - v).jetSeminorm n q z ≤ u.jetSeminorm n q z + v.jetSeminorm n q z := by
  have hv : (-v).jetSeminorm n q z = v.jetSeminorm n q z := by
    rw [show -v = (-1 : ℚ) • v from by simp, jetSeminorm_rat_smul]
    norm_num
  rw [sub_eq_add_neg, ← hv]
  exact jetSeminorm_add_le _ _ _ _ _

/-- The actual radially subtracted packet forcing has a pointwise jet bound
with the local packet count plus one global slow contribution. A bound on the
local packet count at every spherical point gives smoothness and weighted jet
bounds for its spherical heat inverse, with the same multiplicity factor. -/
theorem exists_uniform_inwardPacketHeatSource_and_inverse_jets_of_local_count :
    ∃ B : ℕ → ℝ, (∀ L, 0 ≤ B L) ∧
    ∃ K : ℕ → ℕ → ℕ → ℝ, (∀ m L h, 0 ≤ K m L h) ∧
      ∀ {ι : Type*} [Fintype ι] {a J D D₁ b e : ℝ}
        (_ha : 0 ≤ a) (hJ : 1 ≤ J) (hD : 1 ≤ D) (_hD₁ : 1 ≤ D₁)
        (hb : 0 < b) (hbe : b < e) (heJ : e < J)
        (P d Λ : ℕ) (c : ℕ → ℝ) (ℓ : ℝ) (H : ℕ → ℝ × Space → ℂ)
        (hH : ∀ j, ContDiffOn ℝ ∞ (H j) (Ici a ×ˢ (univ : Set Space)))
        (F : ι → ℕ → SlowProfile a) (p : ι → UnitSphere) (i : ℕ) (_hi : 2 ≤ i)
        (C : ℕ → ℕ → ℝ) (_hC : ∀ N h, 0 ≤ C N h),
        let O := inwardProfileOperators a P d Λ
        let Gb := radialPotentialCoeff a c ℓ
        let V := fun (y : UnitSphere) j ↦ zeroMode (inwardChartSlowPotential y J hb hbe (H j))
          (contDiffOn_inwardChartSlowPotential y hb hbe heJ (hH j))
        (∀ N h (k : ι ⊕ UnitSphere) j, j < i → ∀ n ≤ N + 1, ∀ z : profileDomain a,
          ∀ v : InwardFactor,
          (inwardVelocityFactor O (k.elim F (fun _ ↦ 0)) (V (k.elim p id)) Gb j v).jetSeminorm n 0 z ≤
            match v with
            | .fast => C N h * D₁ ^ (8 * (j - 1)) / (1 + z.val.1) ^ (2 * i + h)
            | .slow => C N h * D₁ ^ (8 * (j - 2) + 2) / (1 + z.val.1 / D₁ ^ 2) ^ (2 * i + h)
            | .radial => C N h * (1 + z.val.1) ^ (j - 2)) →
        let A := fun t x ↦ (inwardPacketHeatSourceAmbient P d Λ c ℓ H hH F p
          (chart_taper_inner_pos hJ hD) (chart_taper_inner_lt_outer hJ hD) hb hbe heJ i t x).re
        let U := angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a A
        (∀ (m L h : ℕ) (w : List (Fin 3 × Fin 3)), w.length ≤ L → ∀ t ≥ a, ∀ y : UnitSphere,
          |iteratedDerivWithin m (fun u ↦ scaledSphereWord J w (fun z ↦ A u z) y) (Ici a) t| ≤
            B L * ((nearbyPacketCenters Finset.univ p J D y).card + 1 : ℝ) *
              inwardLogHeatBudget i (m + L) (C (m + L) h) * D₁ ^ (8 * (i - 2)) *
                ((1 + t / D₁ ^ 2) ^ h)⁻¹) ∧
        ∀ Mmax : ℕ, (∀ y : UnitSphere, (nearbyPacketCenters Finset.univ p J D y).card ≤ Mmax) →
        ∃ G : ℝ × Space → ℝ, ContDiffOn ℝ ∞ G (Ici a ×ˢ (univ : Set Space)) ∧
          (∀ t ≥ a, ∀ y : UnitSphere, G (t, y) = U t y) ∧
          ∀ (m L h : ℕ) (w : List (Fin 3 × Fin 3)), w.length ≤ L → ∀ t ≥ a, ∀ y : UnitSphere,
            |scaledSphereWord J w
              (fun z ↦ iteratedDerivWithin m (fun u ↦ U u z) (Ici a) t) y| ≤
              K m L h * ((Mmax : ℝ) + 1) *
                inwardLogHeatBudget i (L + 3 * m) (C (L + 3 * m) (h + 2)) *
                D₁ ^ (8 * (i - 2) + 2) * ((1 + t / D₁ ^ 2) ^ h)⁻¹ := by
  choose B hB hsource using exists_bound_iteratedDerivWithin_scaledSphereWord_sumChartTaperedJointMean_local
  choose K hK hinverse using exists_uniform_angularHeatInverse_jets
  refine ⟨fun L ↦ 2 * B L, fun L ↦ mul_nonneg (by norm_num) (hB L),
    fun m L h ↦ 2 * K m h * B (L + 2 * m),
    fun m L h ↦ mul_nonneg (mul_nonneg (by norm_num) (hK m h)) (hB _), ?_⟩
  intro ι inst a J D D₁ b e ha hJ hD hD₁ hb hbe heJ P d Λ c ℓ H hH F p i hi C hC O Gb V hv A U
  let W := fun N h (t : ℝ) ↦ inwardLogHeatBudget i N (C N h) * D₁ ^ (8 * (i - 2)) *
    ((1 + t / D₁ ^ 2) ^ h)⁻¹
  have hW (N h : ℕ) (t : ℝ) (ht : a ≤ t) : 0 < W N h t := by
    have ht₀ := ha.trans ht
    have hD₀ := zero_lt_one.trans_le hD₁
    have hpos := inwardLogHeatBudget_pos i N (hC N h)
    dsimp only [W]
    positivity
  let Q := fun (k : ι ⊕ UnitSphere) ↦
    inwardLogHeatProfile P d Λ (k.elim F (fun _ ↦ 0)) (V (k.elim p id)) Gb i
  have hQ (N h : ℕ) (k : ι ⊕ UnitSphere) (n : ℕ) (hn : n ≤ N) (z : profileDomain a) :
      (Q k).jetSeminorm n 0 z ≤ W N h z.val.1 := by
    have hz := ha.trans z.property.1
    have hh := jetSeminorm_inwardLogHeatProfile_le P d Λ (k.elim F (fun _ ↦ 0))
      (V (k.elim p id)) Gb i n 0 h z hz hD₁ (hC N h)
      (fun j hj l hl v ↦ hv N h k j hj l (hl.trans (Nat.succ_le_succ hn)) z v)
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (inwardLogBudget_le_inwardLogHeatBudget i hn (hC N h)) (by positivity))
      (by positivity))
  let R := fun (y : UnitSphere) (k : Option ι) ↦
    k.elim (Q (.inr y)) (fun k ↦ Q (.inl k) - Q (.inr (p k)))
  have hR (N h : ℕ) (y : UnitSphere) (k : Option ι) (n : ℕ) (hn : n ≤ N) (z : profileDomain a) :
      (R y k).jetSeminorm n 0 z ≤ 2 * W N h z.val.1 := by
    cases k with
    | none =>
      exact (hQ N h (.inr y) n hn z).trans
        (le_mul_of_one_le_left (hW N h z.val.1 z.property.1).le (by norm_num))
    | some k =>
      rw [two_mul]
      exact (inward_log_heat_jetSeminorm_sub_le _ _ n 0 z).trans
        (add_le_add (hQ N h (.inl k) n hn z) (hQ N h (.inr (p k)) n hn z))
  have hjet (N L h m : ℕ) (hm : m + L ≤ N)
      (w : List (Fin 3 × Fin 3)) (hw : w.length ≤ L) (t : ℝ) (ht : a ≤ t) (y : UnitSphere) :
      |iteratedDerivWithin m (fun u ↦ scaledSphereWord J w (fun z ↦ A u z) y) (Ici a) t| ≤
        B L * ((nearbyPacketCenters Finset.univ p J D y).card + 1 : ℝ) * (2 * W N h t) := by
    let S := Metric.ball y (min (b / J) (3 * D / J))
    have hy : y ∈ S := Metric.mem_ball_self (lt_min (div_pos hb (zero_lt_one.trans_le hJ))
      (chart_taper_inner_pos hJ hD))
    let Ay := sumChartTaperedJointMean hJ hD Finset.univ (fun k : Option ι ↦ k.elim y p) (R y)
    have heq (u : ℝ) (hu : a ≤ u) : EqOn (fun z : UnitSphere ↦ A u z) (fun z : UnitSphere ↦ Ay u z) S := by
      intro z hz
      have hh := inwardPacketHeatSourceAmbient_re_eq_local_sum hJ hD hb hbe heJ P d Λ c ℓ
        H hH F p i y u hu z hz
      refine hh.trans ?_
      apply congrFun (congrFun (congrArg (sumChartTaperedJointMean hJ hD Finset.univ
        (fun k : Option ι ↦ k.elim y p)) ?_) u) (z : Space)
      funext k
      cases k with
      | none => rfl
      | some k =>
        exact inwardOscillatoryHeatProfile_eq_sub_inwardLogHeatProfile P d Λ c ℓ (F k)
          (fun j ↦ inwardChartSlowPotential (p k) J hb hbe (H j))
          (fun j ↦ contDiffOn_inwardChartSlowPotential (p k) hb hbe heJ (hH j)) i
    have htime : EqOn (fun u ↦ scaledSphereWord J w (fun z ↦ A u z) y)
        (fun u ↦ scaledSphereWord J w (fun z ↦ Ay u z) y) (Ici a) :=
      fun u hu ↦ scaledSphereWord_eqOn_of_isOpen J w Metric.isOpen_ball (heq u hu) hy
    rw [iteratedDerivWithin_congr htime ht]
    simpa only [nearbyPacketCenters_option_univ hJ hD, Finset.card_insertNone,
      Nat.cast_add, Nat.cast_one] using
      hsource L hJ hD Finset.univ (fun k : Option ι ↦ k.elim y p) (R y) (fun u ↦ 2 * W N h u)
        (fun u hu ↦ mul_pos (by norm_num) (hW N h u hu)) m 0
        (fun k _ n hn z ↦ hR N h y k n (hn.trans hm) z) w hw t ht y
  refine ⟨fun m L h w hw t ht y ↦ (hjet (m + L) L h m le_rfl w hw t ht y).trans_eq
    (by dsimp only [W]; ac_rfl), ?_⟩
  intro Mmax hcount
  have hjet_uniform (N L h m : ℕ) (hm : m + L ≤ N)
      (w : List (Fin 3 × Fin 3)) (hw : w.length ≤ L) (t : ℝ) (ht : a ≤ t) (y : UnitSphere) :
      |iteratedDerivWithin m (fun u ↦ scaledSphereWord J w (fun z ↦ A u z) y) (Ici a) t| ≤
        B L * ((Mmax : ℝ) + 1) * (2 * W N h t) := by
    have hy : ((nearbyPacketCenters Finset.univ p J D y).card : ℝ) ≤ Mmax :=
      Nat.cast_le.mpr (hcount y)
    exact (hjet N L h m hm w hw t ht y).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add_left hy 1) (hB L))
        (mul_nonneg (by norm_num) (hW N h t ht).le))
  have hA : ContDiffOn ℝ ∞ (uncurry A) (Ici a ×ˢ (univ : Set Space)) :=
    Complex.reCLM.contDiff.comp_contDiffOn
      (contDiffOn_inwardPacketHeatSourceAmbient P d Λ c ℓ H hH F p
        (chart_taper_inner_pos hJ hD) (chart_taper_inner_lt_outer hJ hD) hb hbe heJ i)
  obtain ⟨f₀, hf₀, htrace⟩ := exists_contDiff_eqOn_timeSlab_unitSphere
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hA)
  let f := fun (t : ℝ) (x : Space) ↦ (f₀ (t, x)).re
  have hf : ContDiff ℝ ∞ (uncurry f) := Complex.reCLM.contDiff.comp hf₀
  have he (t : ℝ) (ht : a ≤ t) (y : UnitSphere) : f t y = A t y :=
    (congrArg Complex.re (htrace ⟨t, ht⟩ y)).trans (Complex.ofReal_re _)
  have hdec : HasScaledSphereSourceDecay J a (D₁ ^ 2) f := by
    apply HasScaledSphereSourceDecay.congr (f := A) _ (fun t ht y ↦ (he t ht y).symm)
    intro w h
    let N := w.length
    refine ⟨B N * ((Mmax : ℝ) + 1 : ℝ) * 2 * inwardLogHeatBudget i N (C N h) * D₁ ^ (8 * (i - 2)),
      ?_, ?_⟩
    · have := hB N
      have := inwardLogHeatBudget_pos i N (hC N h)
      positivity
    · intro t ht y
      simpa only [iteratedDerivWithin_zero, zero_add, W, mul_assoc] using
        hjet_uniform N N h 0 (by rw [zero_add]) w le_rfl t ht y
  have hb₁ : 1 ≤ D₁ ^ 2 := one_le_pow₀ hD₁
  have heU (t : ℝ) (ht : a ≤ t) (y : UnitSphere) :
      angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a f t y = U t y :=
    angularHeatInverse_congr_on_timeSlab he ht y
  obtain ⟨G, hG, hGf⟩ := exists_contDiffOn_angularHeatInverse_joint_extension hf
    (zero_lt_one.trans_le hJ) ha hb₁ (zero_lt_one.trans_le hb₁) le_rfl hdec
  refine ⟨G, hG, fun t ht y ↦ (hGf t ht y).trans (heU t ht y), ?_⟩
  intro m L h w hw t ht y
  let N := L + 3 * m
  let L₀ := L + 2 * m
  let M := B L₀ * ((Mmax : ℝ) + 1 : ℝ) * 2 * inwardLogHeatBudget i N (C N (h + 2))
  have hforcing (k : ℕ) (hk : k ≤ m) (v : List (Fin 3 × Fin 3)) (hv : v.length ≤ L₀)
      (t : ℝ) (ht : a ≤ t) (y : UnitSphere) :
      |iteratedDerivWithin k (fun u ↦ scaledSphereWord J v (fun z ↦ f u z) y) (Ici a) t| ≤
        M * D₁ ^ (8 * (i - 2)) * ((1 + t / D₁ ^ 2) ^ (h + 2))⁻¹ := by
    have heq : EqOn (fun u ↦ scaledSphereWord J v (fun z ↦ f u z) y)
        (fun u ↦ scaledSphereWord J v (fun z ↦ A u z) y) (Ici a) :=
      fun u hu ↦ congrFun (congrArg (scaledSphereWord J v) (funext (he u hu))) y
    rw [iteratedDerivWithin_congr heq ht]
    have hN : k + L₀ ≤ N := by dsimp only [L₀, N]; omega
    exact (hjet_uniform N L₀ (h + 2) k hN v hv t ht y).trans_eq (by dsimp only [W, M]; ac_rfl)
  obtain ⟨_, _, _, hbound⟩ := hinverse m h (i - 2) L M hJ hD₁ ha hf hdec hforcing
  have htime : (fun z : UnitSphere ↦ iteratedDerivWithin m (fun u ↦ U u z) (Ici a) t) =
      fun z : UnitSphere ↦ iteratedDerivWithin m
        (fun u ↦ angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a f u z) (Ici a) t :=
    funext fun z ↦ iteratedDerivWithin_congr (fun u hu ↦ (heU u hu z).symm) ht
  rw [htime]
  exact (hbound w hw t ht y).trans_eq (by dsimp only [M, N, L₀]; ac_rfl)

end NLW
