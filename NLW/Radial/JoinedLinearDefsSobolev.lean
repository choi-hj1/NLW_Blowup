module

public import NLW.Radial.JoinedLinearDefsNorm
public import NLW.Radial.JoinedLinearDefsPeriodic
import NLW.Radial.JoinedLinearBridgeTorus
import NLW.Radial.SmallProductBox
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The supremum of the derivatives on the outer interval

Proposition 5.8, (5.43) (the local Sobolev bound). For a function on the outer interval which is
periodic in the torus variables, the derivatives of order at most `k` at the points of the unit
sphere with `x_- + 1 ≤ x ≤ x_c` are bounded by the `L²` norms of the derivatives of order at most `k
+ 5`. The constant depends on all the parameters.
-/

public section

open Filter Finset MeasureTheory
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3

section Words

variable {A I : Type*} [CommRing A] [Algebra ℝ A] [Fintype I] (p : Seminorm ℝ A)
  (D : I → Derivation ℝ A A)

/-- A word of length at most `k` is bounded by the derivatives of order at most `k`. -/
theorem seminorm_word_le_smallJet (b : List I) {k : ℕ} (hb : b.length ≤ k) (f : A) :
    p (derivationWord D b f) ≤ smallJet p D k f := by
  have h (b : List I) (k : ℕ) (f : A) :
      smallJet p D k (derivationWord D b f) ≤ smallJet p D (k + b.length) f := by
    induction b generalizing k with
    | nil => exact le_rfl
    | cons j b ih =>
      refine (smallJet_field_le p D k j _).trans ((ih (k + 1)).trans_eq ?_)
      rw [List.length_cons, add_right_comm, add_assoc]
  exact (h b 0 f).trans (smallJet_mono p D (by omega) f)

/-- The derivatives of order at most `k` are bounded by the words of length at most `k`. -/
theorem exists_smallJet_le_words (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Seminorm ℝ A) (f : A),
    smallJet p D k f ≤ C * ∑ w : JoinedLinearWord I k, p (w.map D f) := by
  have h (p : Seminorm ℝ A) (f : A) {k : ℕ} (b : List I) (hb : b.length ≤ k) :
      p (derivationWord D b f) ≤ ∑ w : JoinedLinearWord I k, p (w.map D f) := by
    have h₁ := single_le_sum (f := fun w : JoinedLinearWord I k => p (w.map D f))
      (fun _ _ => apply_nonneg _ _) (mem_univ (⟨⟨b.length, Nat.lt_succ_of_le hb⟩, b.get⟩ :
        JoinedLinearWord I k))
    have h₂ : JoinedLinearWord.map D (⟨⟨b.length, Nat.lt_succ_of_le hb⟩, b.get⟩ :
        JoinedLinearWord I k) f = derivationWord D b f := by
      change derivationWord D (List.ofFn b.get) f = _
      rw [List.ofFn_get]
    rwa [h₂] at h₁
  induction k with
  | zero =>
    refine ⟨1, zero_le_one, fun p f => ?_⟩
    rw [one_mul]
    exact h p f [] le_rfl
  | succ k ih =>
    obtain ⟨C, hC, ih⟩ := ih
    refine ⟨1 + ∑ _i : I, C * ∑ _w : JoinedLinearWord I k, 1, by positivity, fun p f => ?_⟩
    set S := ∑ w : JoinedLinearWord I (k + 1), p (w.map D f) with hS
    rw [add_mul, one_mul, sum_mul]
    refine add_le_add (h p f [] (Nat.zero_le _)) (sum_le_sum fun i _ => (ih p (D i f)).trans ?_)
    rw [mul_assoc, sum_mul]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun w _ => ?_) hC
    rw [one_mul]
    have h₁ (b : List I) : derivationWord D (b ++ [i]) f = derivationWord D b (D i f) := by
      induction b with
      | nil => rfl
      | cons j b ih => exact congrArg (D j) ih
    have h₂ := h p f (k := k + 1) (List.ofFn w.2 ++ [i]) (by
      rw [List.length_append, List.length_ofFn, List.length_singleton]
      exact Nat.succ_le_succ (Nat.le_of_lt_succ w.1.2))
    rwa [h₁] at h₂

end Words

section Integral

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] {M : Measure E}
  [Fintype I] (hM : ∀ f : joinedSmoothAlgebra E, MemLp (f : E → ℝ) 2 M)

private theorem lintegral_sq (g : joinedSmoothAlgebra E) :
    ∫⁻ z, ENNReal.ofReal ((g : E → ℝ) z ^ 2) ∂M =
      ENNReal.ofReal (joinedWeightedSeminorm hM g ^ 2) := by
  have h₁ : eLpNorm (g : E → ℝ) 2 M ^ (2 : ℝ) = ∫⁻ z, ‖(g : E → ℝ) z‖ₑ ^ (2 : ℝ) ∂M := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero (hM g).aestronglyMeasurable
    simpa using h
  have h₂ (z : E) : ENNReal.ofReal ((g : E → ℝ) z ^ 2) = ‖(g : E → ℝ) z‖ₑ ^ (2 : ℝ) := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two,
      Real.norm_eq_abs, sq_abs]
  simp only [h₂]
  rw [← h₁, joinedWeightedSeminorm_apply, Lp.norm_toLp, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (hM g).eLpNorm_ne_top, ← ENNReal.rpow_natCast]
  norm_num

/-- The square integral of the derivatives of order at most `k`. -/
theorem exists_lintegral_jet_sq_le
    (D : I → Derivation ℝ (joinedSmoothAlgebra E) (joinedSmoothAlgebra E)) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : joinedSmoothAlgebra E,
      ∫⁻ z, ENNReal.ofReal (smallJet (joinedLinearPoint z) D k f ^ 2) ∂M ≤
        ENNReal.ofReal (C * smallJet (joinedWeightedSeminorm hM) D k f ^ 2) := by
  obtain ⟨C, hC, h⟩ := exists_smallJet_le_words D k
  set n : ℝ := ((Fintype.card (JoinedLinearWord I k) : ℕ) : ℝ) with hn
  refine ⟨C ^ 2 * n * n, by positivity, fun f => ?_⟩
  set P := smallJet (joinedWeightedSeminorm hM) D k f with hP
  have h₁ (z : E) : smallJet (joinedLinearPoint z) D k f ^ 2 ≤
      C ^ 2 * n * ∑ w : JoinedLinearWord I k, (w.map D f : E → ℝ) z ^ 2 := by
    refine (pow_le_pow_left₀ (smallJet_nonneg _ _ _ _) (h (joinedLinearPoint z) f) 2).trans ?_
    rw [mul_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h₂ := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : JoinedLinearWord I k => (1 : ℝ))
      fun w => joinedLinearPoint z (w.map D f)
    simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at h₂
    refine h₂.trans_eq (congrArg _ (sum_congr rfl fun w _ => ?_))
    exact sq_abs _
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal (C ^ 2 * n) * ∑ w : JoinedLinearWord I k,
        ENNReal.ofReal ((w.map D f : E → ℝ) z ^ 2) ∂M := lintegral_mono fun z => by
      refine (ENNReal.ofReal_le_ofReal (h₁ z)).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    _ = ENNReal.ofReal (C ^ 2 * n) * ∑ w : JoinedLinearWord I k,
        ENNReal.ofReal (joinedWeightedSeminorm hM (w.map D f) ^ 2) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum' _ fun w _ =>
        ((hM (w.map D f)).aestronglyMeasurable.aemeasurable.pow_const 2).ennreal_ofReal]
      simp only [lintegral_sq hM]
    _ ≤ ENNReal.ofReal (C ^ 2 * n) * ∑ _w : JoinedLinearWord I k, ENNReal.ofReal (P ^ 2) := by
      refine mul_le_mul_right (sum_le_sum fun w _ => ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (apply_nonneg _ _) (seminorm_word_le_smallJet _ D _ ?_ f) 2)) _
      rw [List.length_ofFn]
      exact Nat.le_of_lt_succ w.1.2
    _ = _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul
        (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

end Integral

section Box

/-- The words in `∂_x` and the letters for the sphere of radius `S'` are bounded by the derivatives
along the letters for the sphere of radius `S ≤ S'`. -/
private theorem box_word_le (q : JoinedParams) {S' : ℝ} (hS : q.S ≤ S') (i : ℕ) (b : List Letters)
    (f : Smooth) (z : Outer) :
    |(derivationPower joinedSmoothRadial i (derivationWord (joinedSmoothLetter S') b f) :
      Outer → ℝ) z| ≤ smallJet (joinedLinearPoint z) q.outerLetter (i + b.length) f := by
  have hS₀ := q.S_pos
  have hl (j : Letters) (k : ℕ) (g : Smooth) : smallJet (joinedLinearPoint z) q.outerLetter k
      (joinedSmoothLetter S' j g) ≤ smallJet (joinedLinearPoint z) q.outerLetter (k + 1) g := by
    cases j with
    | inl i => exact smallJet_field_le _ q.outerLetter k (some (Sum.inl i)) g
    | inr i =>
      have h : joinedSmoothLetter S' (Sum.inr i) g =
          (q.S / S') • joinedSmoothLetter q.S (Sum.inr i) g := Subtype.ext <| funext fun w => by
        change fderiv ℝ (g : Outer → ℝ) w (0 + joinedOuterRotation S' i w) =
          q.S / S' * fderiv ℝ (g : Outer → ℝ) w (0 + joinedOuterRotation q.S i w)
        have h₁ : joinedOuterRotation S' i w = (q.S / S') • joinedOuterRotation q.S i w := by
          rw [joinedOuterRotation_apply, joinedOuterRotation_apply]
          refine Prod.ext (smul_zero (q.S / S')).symm (Prod.ext (smul_zero (q.S / S')).symm ?_)
          change S'⁻¹ • joinedRotation i w.2.2 = (q.S / S') • q.S⁻¹ • joinedRotation i w.2.2
          rw [smul_smul]
          congr 1
          field_simp
        rw [zero_add, zero_add, h₁, map_smul, smul_eq_mul]
      rw [h, smallJet_smul, abs_of_nonneg (div_nonneg hS₀.le (hS₀.le.trans hS))]
      exact (mul_le_of_le_one_left (smallJet_nonneg _ _ _ _)
        ((div_le_one (hS₀.trans_le hS)).2 hS)).trans
          (smallJet_field_le _ q.outerLetter k (some (Sum.inr i)) g)
  have hw (k : ℕ) : smallJet (joinedLinearPoint z) q.outerLetter k
      (derivationWord (joinedSmoothLetter S') b f) ≤
        smallJet (joinedLinearPoint z) q.outerLetter (k + b.length) f := by
    induction b generalizing k with
    | nil => exact le_rfl
    | cons j b ih =>
      refine (hl j k _).trans ((ih (k + 1)).trans_eq ?_)
      rw [List.length_cons, add_right_comm, add_assoc]
  have hp (k : ℕ) (g : Smooth) : smallJet (joinedLinearPoint z) q.outerLetter k
      (derivationPower joinedSmoothRadial i g) ≤
        smallJet (joinedLinearPoint z) q.outerLetter (k + i) g := by
    induction i generalizing k with
    | zero => exact le_rfl
    | succ i ih =>
      refine (smallJet_field_le _ q.outerLetter k none _).trans ((ih (k + 1)).trans_eq ?_)
      rw [add_right_comm, add_assoc]
  have h := (hp 0 (derivationWord (joinedSmoothLetter S') b f)).trans (hw (0 + i))
  rwa [zero_add] at h

private theorem cellMeasure_scale {S S' : ℝ} (hS : 0 < S) :
    smallCellMeasure S' = ENNReal.ofReal ((S' / S) ^ 2) • smallCellMeasure S := by
  have h : physicalSphereArea S' = ENNReal.ofReal ((S' / S) ^ 2) • physicalSphereArea S := by
    rw [physicalSphereArea, physicalSphereArea, smul_smul, ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 2
    field_simp
  rw [smallCellMeasure, smallCellMeasure, smallSphereMeasure, smallSphereMeasure, h,
    Measure.map_smul _ measurable_subtypeVal.aemeasurable, Measure.prod_smul_right]

private theorem exists_box_constant : ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : ℝ), 4 ≤ S → ∀ (f : Smooth) (z : Outer),
    z.2 ∈ smallCellSet → ‖(f : Outer → ℝ) z‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal K *
      ∫⁻ y in {y | (z, y) ∈ smallBoxRelation S}, smallDensity S f y
        ∂(volume : Measure ℝ).prod (smallCellMeasure S) :=
  ⟨4556032, by norm_num, fun S hS f z hz => by
    rw [ENNReal.ofReal_ofNat]
    exact enorm_sq_le_smallBox hS f hz⟩

/-- The value at a point of the outer interval away from `x_-` is bounded by the `L²` norms of the
derivatives of order at most five. -/
private theorem exists_outer_value_le (q : JoinedParams) (i₀ : Option UnitSphere) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Smooth) (w : Outer), w.1 ∈ Set.Icc (q.left + 1) q.right →
      w.2 ∈ smallCellSet → |(f : Outer → ℝ) w| ≤
        C * smallJet (joinedWeightedSeminorm (q.outerMeasure_memLp i₀)) q.outerLetter 5 f := by
  obtain ⟨C, hC, h⟩ := exists_lintegral_jet_sq_le (q.outerMeasure_memLp i₀) q.outerLetter 5
  obtain ⟨K, hK, hbox₀⟩ := exists_box_constant
  set S' := max 4 q.S with hS'
  set c : ℝ := (S' / q.S) ^ 2 with hc
  set n : ℝ := ((∑ _i : Fin 2, ∑ n : Fin 5, Fintype.card (Fin n → Letters) : ℕ) : ℝ) with hn
  set T : ℝ := K * (n * (c * (q.weightRatio * C))) with hT
  have hr := q.weightRatio_pos
  have hT₀ : 0 ≤ T := by positivity
  refine ⟨Real.sqrt T, Real.sqrt_nonneg _, fun f w hw hw' => ?_⟩
  let G : Outer → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (smallJet (joinedLinearPoint y) q.outerLetter 5 f ^ 2)
  set P := smallJet (joinedWeightedSeminorm (q.outerMeasure_memLp i₀)) q.outerLetter 5 f with hP
  have hdens (y : Outer) : smallDensity S' f y ≤ ENNReal.ofReal n * G y := by
    have h₁ (i : Fin 2) (n : Fin 5) (b : Fin n → Letters) :
        ‖(derivationPower joinedSmoothRadial i (derivationWord (joinedSmoothLetter S')
          (List.ofFn b) f) : Outer → ℝ) y‖ₑ ^ (2 : ℝ) ≤ G y := by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
      refine (box_word_le q (le_max_right _ _) i (List.ofFn b) f y).trans (smallJet_mono _ _ ?_ f)
      rw [List.length_ofFn]
      omega
    refine (sum_le_sum fun i _ => sum_le_sum fun n _ => sum_le_sum fun b _ => h₁ i n b).trans_eq ?_
    simp only [sum_const, card_univ, nsmul_eq_mul]
    rw [hn, ENNReal.ofReal_natCast]
    push_cast
    simp only [sum_mul, mul_assoc, sum_const, card_univ, nsmul_eq_mul, Finset.mul_sum]
  have hbox : {y | (w, y) ∈ smallBoxRelation S'} ⊆ Set.Icc q.left q.right ×ˢ (Set.univ : Set Cell) :=
    fun y hy => ⟨⟨by linarith [hw.1, hy.1.1], hy.1.2.trans hw.2⟩, Set.mem_univ _⟩
  have hnone : ((volume : Measure ℝ).prod (smallCellMeasure q.S)).restrict
      (Set.Icc q.left q.right ×ˢ Set.univ) = q.outerMeasure none := by
    rw [JoinedParams.outerMeasure, joinedOuterMeasure]
    have h₁ : (fun z : Outer => ENNReal.ofReal (q.outerWeight none z.2)) = 1 :=
      funext fun _ => ENNReal.ofReal_one
    rw [h₁, withDensity_one]
  have hint : ∫⁻ y in {y | (w, y) ∈ smallBoxRelation S'}, smallDensity S' f y
      ∂(volume : Measure ℝ).prod (smallCellMeasure S') ≤
        ENNReal.ofReal (n * (c * (q.weightRatio * C)) * P ^ 2) := by
    calc
      _ ≤ ∫⁻ y in Set.Icc q.left q.right ×ˢ (Set.univ : Set Cell), ENNReal.ofReal n * G y
          ∂(volume : Measure ℝ).prod (smallCellMeasure S') :=
        (lintegral_mono fun y => hdens y).trans (lintegral_mono_set hbox)
      _ = ENNReal.ofReal n * (ENNReal.ofReal c * ∫⁻ y, G y ∂q.outerMeasure none) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, cellMeasure_scale q.S_pos,
          Measure.prod_smul_right, Measure.restrict_smul, lintegral_smul_measure, hnone]
        rfl
      _ ≤ ENNReal.ofReal n * (ENNReal.ofReal c * (ENNReal.ofReal q.weightRatio *
          ENNReal.ofReal (C * P ^ 2))) := by
        refine mul_le_mul_right (mul_le_mul_right ?_ _) _
        refine (lintegral_mono' (q.outerMeasure_le none i₀) le_rfl).trans ?_
        rw [lintegral_smul_measure]
        exact mul_le_mul_right (h f) _
      _ = _ := by
        rw [← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
  have hval := hbox₀ S' (le_max_left 4 q.S) f w hw'
  have hsq : ENNReal.ofReal ((f : Outer → ℝ) w ^ 2) ≤ ENNReal.ofReal (T * P ^ 2) := by
    have h₁ : ENNReal.ofReal ((f : Outer → ℝ) w ^ 2) = ‖(f : Outer → ℝ) w‖ₑ ^ (2 : ℝ) := by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two,
        Real.norm_eq_abs, sq_abs]
    rw [h₁]
    refine hval.trans ((mul_le_mul_right hint _).trans_eq ?_)
    rw [← ENNReal.ofReal_mul hK, hT, ← mul_assoc]
  have h₂ := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hT₀ (sq_nonneg _))).1 hsq
  have hP₀ : 0 ≤ P := smallJet_nonneg _ _ _ _
  refine abs_le_of_sq_le_sq (h₂.trans_eq ?_) (mul_nonneg (Real.sqrt_nonneg _) hP₀)
  rw [mul_pow, Real.sq_sqrt hT₀]

/-- Proposition 5.8, (5.43): the derivatives of order at most `k` of a periodic function at the
points of the unit sphere with `x_- + 1 ≤ x ≤ x_c` are bounded by the `L²` norms of the derivatives
of order at most `k + 5`. -/
theorem JoinedParams.exists_outer_jet_le (q : JoinedParams) (i₀ : Option UnitSphere) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F ∈ smallPeriodic, ∀ w : Outer, w.1 ∈ Set.Icc (q.left + 1) q.right →
      ‖w.2.2‖ = 1 → smallJet (joinedLinearPoint w) q.outerLetter k F ≤
        C * smallJet (joinedWeightedSeminorm (q.outerMeasure_memLp i₀)) q.outerLetter (k + 5) F := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_outer_value_le q i₀
  have hper (F : Smooth) (hF : F ∈ smallPeriodic) (w : Outer) (hw : w.1 ∈ Set.Icc (q.left + 1) q.right)
      (hw' : ‖w.2.2‖ = 1) : |(F : Outer → ℝ) w| ≤
        C₀ * smallJet (joinedWeightedSeminorm (q.outerMeasure_memLp i₀)) q.outerLetter 5 F := by
    have h := smallPeriodic_eq_of_mk_eq hF w.1 w.2.2 (joinedLinearTorusMk_rep (joinedLinearTorusMk w.2.1))
    have h₁ : (F : Outer → ℝ) w = (F : Outer → ℝ)
        (w.1, joinedLinearTorusRep (joinedLinearTorusMk w.2.1), w.2.2) := h.symm
    rw [h₁]
    exact h₀ F _ hw ⟨joinedLinearTorusRep_mem _, mem_sphere_zero_iff_norm.2 hw'⟩
  have hl (j : Option Letters) {F : Smooth} (hF : F ∈ smallPeriodic) :
      q.outerLetter j F ∈ smallPeriodic := by
    cases j with
    | none => exact radial_mem_smallPeriodic hF
    | some j => exact letter_mem_smallPeriodic q.S j hF
  refine ⟨C₀ * (1 + Fintype.card (Option Letters)) ^ k, by positivity, ?_⟩
  induction k with
  | zero =>
    intro F hF w hw hw'
    rw [pow_zero, mul_one]
    exact hper F hF w hw hw'
  | succ k ih =>
    intro F hF w hw hw'
    set p := joinedWeightedSeminorm (q.outerMeasure_memLp i₀)
    set N : ℝ := ((Fintype.card (Option Letters) : ℕ) : ℝ) with hN
    have h₁ (n : ℕ) : (1 : ℝ) ≤ (1 + N) ^ n :=
      one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
    have hP : 0 ≤ smallJet p q.outerLetter (k + 1 + 5) F := smallJet_nonneg _ _ _ _
    have h₂ : joinedLinearPoint w F ≤ C₀ * (1 + N) ^ k * smallJet p q.outerLetter (k + 1 + 5) F := by
      refine (hper F hF w hw hw').trans ?_
      refine mul_le_mul (le_mul_of_one_le_right hC₀ (h₁ k)) (smallJet_mono p _ (by omega) F)
        (smallJet_nonneg _ _ _ _) (by positivity)
    have h₃ (j : Option Letters) : smallJet (joinedLinearPoint w) q.outerLetter k (q.outerLetter j F) ≤
        C₀ * (1 + N) ^ k * smallJet p q.outerLetter (k + 1 + 5) F := by
      refine (ih _ (hl j hF) w hw hw').trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact (smallJet_field_le p q.outerLetter (k + 5) j F).trans_eq (by rw [add_right_comm])
    refine (add_le_add h₂ (sum_le_sum fun j _ => h₃ j)).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    ring

end Box

end NLW
