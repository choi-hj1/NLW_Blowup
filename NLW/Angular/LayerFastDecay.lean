module

public import NLW.Angular.LayerNormalized

import NLW.Angular.JetMultipliers
import NLW.Angular.JetProducts
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Jet bounds for the nonconstant departure layer

The angular projection and the temporal primitive act on each slow slice.
Their jet bounds preserve the radial exponential weight while charging fast
derivatives and the small divisor to the lattice weight.
-/

public section

open scoped ContDiff

namespace NLW

open SlowProfile

variable {a : ℝ}

namespace SlowProfile

/-- Removing the zero angular labels is contractive in every jet seminorm. -/
theorem jetSeminorm_sub_angularMean_le (f : SlowProfile a) (n k : ℕ)
    (x : profileDomain a) :
    (f - angularMean f).jetSeminorm n k x ≤ f.jetSeminorm n k x := by
  have he : f - angularMean f = mask {q : WaveLattice | q.1 ≠ 0} f := by
    apply SlowProfile.ext
    intro y q
    change (eval y (f - angularMean f)) q = _
    rw [map_sub, RapidSeries.sub_apply, eval_apply, eval_apply, angularMean_apply, mask_apply]
    by_cases hq : q.1 = 0
    · have hm : q ∉ {q : WaveLattice | q.1 ≠ 0} := fun h ↦ h hq
      simp only [hq, ite_true, sub_self, Set.indicator_of_notMem hm]
    · have hm : q ∈ {q : WaveLattice | q.1 ≠ 0} := hq
      simp only [hq, ite_false, sub_zero, Set.indicator_of_mem hm]
  rw [he]
  exact jetSeminorm_mask_le _ _ _ _ _

/-- The normalized primitive already removes the zero angular labels of its input. -/
theorem fastTemporalInverse_sub_angularMean (P : ℕ) (f : SlowProfile a) :
    fastTemporalInverse P (f - angularMean f) = fastTemporalInverse P f := by
  apply SlowProfile.ext
  intro x q
  rw [fastTemporalInverse_apply, fastTemporalInverse_apply]
  by_cases hq : q.1 = 0
  · rw [lattice_temporal_primitive_eq_zero P _ hq, lattice_temporal_primitive_eq_zero P _ hq]
  · simp only [latticeTemporalPrimitive]
    congr 1
    change (eval x (f - angularMean f)) q = f x q
    rw [map_sub, RapidSeries.sub_apply, eval_apply, eval_apply, angularMean_apply, ite_eq_right hq,
      sub_zero]

/-- Projected temporal inversion costs one lattice weight. -/
theorem jetSeminorm_fastTemporalInverse_sub_angularMean_le (P : ℕ) (f : SlowProfile a)
    (n k : ℕ) (x : profileDomain a) :
    (fastTemporalInverse P (f - angularMean f)).jetSeminorm n k x ≤
      (P : ℝ) * f.jetSeminorm n (k + 1) x := by
  rw [fastTemporalInverse_sub_angularMean]
  exact jetSeminorm_fastTemporalInverse_le P f n k x

/-- An ordered word of fast angular derivatives costs one lattice weight per letter. -/
theorem jetSeminorm_fastAngularWord_le (vs : List (ℝ × ℝ)) (f : SlowProfile a)
    (n k : ℕ) (x : profileDomain a) :
    (vs.foldr (fun v g ↦ fastDirectionalDerivation 0 v 0 g) f).jetSeminorm n k x ≤
      (vs.map (fun v ↦ |v.1| + |v.2|)).prod * f.jetSeminorm n (k + vs.length) x := by
  induction vs generalizing k with
  | nil => simp
  | cons v vs ih =>
    simp only [List.foldr_cons, List.map_cons, List.prod_cons, List.length_cons]
    calc
      _ ≤ (|v.1| + |v.2|) *
          (vs.foldr (fun v g ↦ fastDirectionalDerivation 0 v 0 g) f).jetSeminorm n (k + 1) x :=
        jetSeminorm_fastAngularDerivation_le 0 v _ n k x
      _ ≤ (|v.1| + |v.2|) * ((vs.map (fun w ↦ |w.1| + |w.2|)).prod *
          f.jetSeminorm n (k + 1 + vs.length) x) :=
        mul_le_mul_of_nonneg_left (ih (k + 1)) (add_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = _ := by rw [mul_assoc, show k + 1 + vs.length = k + (vs.length + 1) by omega]

private theorem angularWord_constant_nonneg (vs : List (ℝ × ℝ)) :
    0 ≤ (vs.map (fun v ↦ |v.1| + |v.2|)).prod := by
  induction vs with
  | nil => exact zero_le_one
  | cons v vs ih =>
    exact mul_nonneg (add_nonneg (abs_nonneg v.1) (abs_nonneg v.2)) ih

/-- Angular derivatives after the projected inverse cost the word length plus one. -/
theorem jetSeminorm_fastAngularWord_fastTemporalInverse_sub_angularMean_le
    (vs : List (ℝ × ℝ)) (P : ℕ) (f : SlowProfile a) (n k : ℕ) (x : profileDomain a) :
    (vs.foldr (fun v g ↦ fastDirectionalDerivation 0 v 0 g)
      (fastTemporalInverse P (f - angularMean f))).jetSeminorm n k x ≤
      ((vs.map (fun v ↦ |v.1| + |v.2|)).prod * (P : ℝ)) *
        f.jetSeminorm n (k + vs.length + 1) x := by
  rw [mul_assoc]
  exact (jetSeminorm_fastAngularWord_le vs _ n k x).trans
    (mul_le_mul_of_nonneg_left
      (jetSeminorm_fastTemporalInverse_sub_angularMean_le P f n (k + vs.length) x)
      (angularWord_constant_nonneg vs))

end SlowProfile

section Operators

variable {Γ : ℝ × ℝ → ℝ} (hΓ : ContDiff ℝ ∞ Γ) (P Λ : ℕ)
variable (cTime c₁ c₂ zFull speedCorrection : SlowProfile a)
variable (radialTaylor zerothTaylor : ℕ → SlowProfile a)

local notation "L" => layerProfileFormalData hΓ P Λ cTime c₁ c₂ zFull speedCorrection
  radialTaylor zerothTaylor

/-- The angular square of the concrete layer model costs two lattice weights. -/
theorem jetSeminorm_layerProfile_angularSquare_le (f : SlowProfile a) (n k : ℕ)
    (x : profileDomain a) :
    ((L).angularSquare f).jetSeminorm n k x ≤
      (2 * |(Λ : ℝ) / (P : ℝ)| ^ 2) * f.jetSeminorm n (k + 2) x := by
  have h₁ := (jetSeminorm_fastSpatialDerivation₁_le P Λ
    (fastSpatialDerivation₁ P Λ f) n k x).trans
    (mul_le_mul_of_nonneg_left (jetSeminorm_fastSpatialDerivation₁_le P Λ f n (k + 1) x)
      (abs_nonneg _))
  have h₂ := (jetSeminorm_fastSpatialDerivation₂_le P Λ
    (fastSpatialDerivation₂ P Λ f) n k x).trans
    (mul_le_mul_of_nonneg_left (jetSeminorm_fastSpatialDerivation₂_le P Λ f n (k + 1) x)
      (abs_nonneg _))
  change (fastSpatialDerivation₁ P Λ (fastSpatialDerivation₁ P Λ f) +
    fastSpatialDerivation₂ P Λ (fastSpatialDerivation₂ P Λ f)).jetSeminorm n k x ≤ _
  exact (jetSeminorm_add_le _ _ n k x).trans ((add_le_add h₁ h₂).trans_eq (by ring))

/-- The fast transport charges one lattice weight to the differentiated profile.
Coefficient jets are bounded through the output slow order at the output lattice weight. -/
theorem jetSeminorm_layerProfile_angularTransport_le (f : SlowProfile a) (n k : ℕ)
    (x : profileDomain a) {A B C F : ℝ}
    (hA : ∀ i ≤ n, cTime.jetSeminorm i k x ≤ A)
    (hB : ∀ i ≤ n, c₁.jetSeminorm i k x ≤ B)
    (hC : ∀ i ≤ n, c₂.jetSeminorm i k x ≤ C)
    (hF : ∀ i ≤ n, f.jetSeminorm i (k + 1) x ≤ F) :
    ((L).angularTransport f).jetSeminorm n k x ≤
      (2 : ℝ) ^ n * (A * |(P : ℝ)⁻¹| + (B + C) * |(Λ : ℝ) / (P : ℝ)|) * F := by
  have ht := jetSeminorm_mul_le_of_le cTime (fastTemporalDerivation P f) n k x hA fun i hi ↦
    (jetSeminorm_fastTemporalDerivation_le P f i k x).trans
      (mul_le_mul_of_nonneg_left (hF i hi) (abs_nonneg _))
  have h₁ := jetSeminorm_mul_le_of_le c₁ (fastSpatialDerivation₁ P Λ f) n k x hB fun i hi ↦
    (jetSeminorm_fastSpatialDerivation₁_le P Λ f i k x).trans
      (mul_le_mul_of_nonneg_left (hF i hi) (abs_nonneg _))
  have h₂ := jetSeminorm_mul_le_of_le c₂ (fastSpatialDerivation₂ P Λ f) n k x hC fun i hi ↦
    (jetSeminorm_fastSpatialDerivation₂_le P Λ f i k x).trans
      (mul_le_mul_of_nonneg_left (hF i hi) (abs_nonneg _))
  change (cTime * fastTemporalDerivation P f + c₁ * fastSpatialDerivation₁ P Λ f +
    c₂ * fastSpatialDerivation₂ P Λ f).jetSeminorm n k x ≤ _
  have hp := (jetSeminorm_add_le _ _ n k x).trans (add_le_add ht h₁)
  exact (jetSeminorm_add_le _ _ n k x).trans ((add_le_add hp h₂).trans_eq (by ring))

end Operators

/-- The slow weight for the departure-layer tail, allowing the rate to vary with the
slow angular position as in the logarithmic root. -/
@[expose] noncomputable def layerInwardWeight (Γ : ℝ × ℝ → ℝ) (x : profileDomain a) : ℝ :=
  Real.exp (x.val.1 / Γ x.val.2)

/-- Every slow jet and lattice weight is bounded on the given region by the prescribed
weight times a polynomial in the absolute radial coordinate. Taking the weight to be
one allows the polynomially bounded coefficient jets of the finite expansion. -/
@[expose] def HasLayerJetBound (S : Set (profileDomain a)) (w : profileDomain a → ℝ)
    (f : SlowProfile a) : Prop :=
  ∀ n k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ m : ℕ, ∀ x ∈ S,
    f.jetSeminorm n k x ≤ C * (1 + |x.val.1|) ^ m * w x

namespace HasLayerJetBound

variable {S : Set (profileDomain a)} {w v : profileDomain a → ℝ}
variable {f g : SlowProfile a}

private theorem envelope_le {x : profileDomain a} {C D W : ℝ} {m l : ℕ}
    (hC : C ≤ D) (hD : 0 ≤ D) (hm : m ≤ l) (hW : 0 ≤ W) :
    C * (1 + |x.val.1|) ^ m * W ≤ D * (1 + |x.val.1|) ^ l * W := by
  have hx : 1 ≤ 1 + |x.val.1| := le_add_of_nonneg_right (abs_nonneg _)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hC (pow_le_pow_right₀ hx hm) (pow_nonneg (zero_le_one.trans hx) _) hD) hW

/-- A single envelope controls the finitely many slow orders up to the chosen order. -/
theorem uniform (hf : HasLayerJetBound S w f) (hw : ∀ x ∈ S, 0 ≤ w x)
    (n k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ m : ℕ, ∀ i ≤ n, ∀ x ∈ S,
      f.jetSeminorm i k x ≤ C * (1 + |x.val.1|) ^ m * w x := by
  induction n with
  | zero =>
    obtain ⟨C, hC, m, hb⟩ := hf 0 k
    exact ⟨C, hC, m, fun _ hi ↦ Nat.eq_zero_of_le_zero hi ▸ hb⟩
  | succ n ih =>
    obtain ⟨C, hC, m, hb⟩ := ih
    obtain ⟨D, hD, l, hd⟩ := hf (n + 1) k
    have hmax := hC.trans (le_max_left C D)
    refine ⟨max C D, hmax, max m l, fun i hi x hx ↦ ?_⟩
    rcases eq_or_lt_of_le hi with rfl | hi
    · exact (hd x hx).trans (envelope_le (le_max_right _ _) hmax (le_max_right _ _) (hw x hx))
    · exact (hb i (Nat.le_of_lt_succ hi) x hx).trans
        (envelope_le (le_max_left _ _) hmax (le_max_left _ _) (hw x hx))

/-- A uniform jet estimate with fixed order shifts preserves the slow weight. -/
theorem of_jetSeminorm_le (hf : HasLayerJetBound S w f)
    (N K : ℕ → ℕ) (D : ℕ → ℕ → ℝ) (hD : ∀ n k, 0 ≤ D n k)
    (hle : ∀ n k, ∀ x ∈ S,
      g.jetSeminorm n k x ≤ D n k * f.jetSeminorm (N n) (K k) x) :
    HasLayerJetBound S w g := by
  intro n k
  obtain ⟨C, hC, m, hb⟩ := hf (N n) (K k)
  refine ⟨D n k * C, mul_nonneg (hD n k) hC, m, fun x hx ↦ ?_⟩
  exact (hle n k x hx).trans ((mul_le_mul_of_nonneg_left (hb x hx) (hD n k)).trans_eq
    (by simp only [mul_assoc]))

/-- The sum of two profiles with the same weight retains that weight. -/
theorem add (hf : HasLayerJetBound S w f) (hg : HasLayerJetBound S w g)
    (hw : ∀ x ∈ S, 0 ≤ w x) : HasLayerJetBound S w (f + g) := by
  intro n k
  obtain ⟨C, hC, m, hb⟩ := hf n k
  obtain ⟨D, hD, l, hd⟩ := hg n k
  refine ⟨C + D, add_nonneg hC hD, max m l, fun x hx ↦ ?_⟩
  have h₁ := (hb x hx).trans (envelope_le le_rfl hC (le_max_left m l) (hw x hx))
  have h₂ := (hd x hx).trans (envelope_le le_rfl hD (le_max_right m l) (hw x hx))
  exact (jetSeminorm_add_le f g n k x).trans ((add_le_add h₁ h₂).trans_eq (by ring))

/-- Rational scalar multiplication retains the weight. -/
theorem rat_smul (hf : HasLayerJetBound S w f) (r : ℚ) :
    HasLayerJetBound S w (r • f) :=
  hf.of_jetSeminorm_le id id (fun _ _ ↦ ‖(r : ℂ)‖) (fun _ _ ↦ norm_nonneg _)
    fun n k x _ ↦ (jetSeminorm_rat_smul f r n k x).le

/-- Negation retains the weight. -/
theorem neg (hf : HasLayerJetBound S w f) : HasLayerJetBound S w (-f) := by
  simpa only [neg_one_smul] using hf.rat_smul (-1)

/-- Finite sums retain a common weight. -/
theorem sum {ι : Type*} (s : Finset ι) (F : ι → SlowProfile a)
    (hw : ∀ x ∈ S, 0 ≤ w x) (hF : ∀ i ∈ s, HasLayerJetBound S w (F i)) :
    HasLayerJetBound S w (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact fun n k ↦ ⟨0, le_rfl, 0, by simp only [jetSeminorm_zero, zero_mul, le_refl, implies_true]⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self _ _)).add
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)) hw

/-- Under the convolution Leibniz rule, weights multiply and radial polynomial degrees add.
The bound at slow order `n` uses orders through `n` of both factors. -/
theorem mul (hf : HasLayerJetBound S w f) (hg : HasLayerJetBound S v g)
    (hw : ∀ x ∈ S, 0 ≤ w x) (hv : ∀ x ∈ S, 0 ≤ v x) :
    HasLayerJetBound S (fun x ↦ w x * v x) (f * g) := by
  intro n k
  obtain ⟨C, hC, m, hb⟩ := hf.uniform hw n k
  obtain ⟨D, hD, l, hd⟩ := hg.uniform hv n k
  refine ⟨(2 : ℝ) ^ n * (C * D), mul_nonneg (pow_nonneg zero_le_two _) (mul_nonneg hC hD),
    m + l, fun x hx ↦ ?_⟩
  refine (jetSeminorm_mul_le_of_le f g n k x (fun i hi ↦ hb i hi x hx)
    (fun i hi ↦ hd i hi x hx)).trans_eq ?_
  rw [pow_add]
  ring

/-- A polynomially bounded factor can multiply a decaying profile at the same weight. -/
theorem mul_of_polynomial (hf : HasLayerJetBound S (fun _ ↦ 1) f)
    (hg : HasLayerJetBound S w g) (hw : ∀ x ∈ S, 0 ≤ w x) :
    HasLayerJetBound S w (f * g) := by
  simpa only [one_mul] using hf.mul hg (fun _ _ ↦ zero_le_one) hw

/-- Slow differentiation costs one slow order and leaves the lattice weight unchanged. -/
theorem directionalDerivation (hf : HasLayerJetBound S w f) (d : ProfilePoint) :
    HasLayerJetBound S w (SlowProfile.directionalDerivation d f) :=
  hf.of_jetSeminorm_le (· + 1) id (fun _ _ ↦ ‖d‖) (fun _ _ ↦ norm_nonneg _)
    fun n k x _ ↦ jetSeminorm_directionalDerivation_le d f n k x

/-- Angular projection retains the slow weight without loss in either order. -/
theorem sub_angularMean (hf : HasLayerJetBound S w f) :
    HasLayerJetBound S w (f - angularMean f) :=
  hf.of_jetSeminorm_le id id (fun _ _ ↦ 1) (fun _ _ ↦ zero_le_one)
    fun n k x _ ↦ by simpa only [id_eq, one_mul] using jetSeminorm_sub_angularMean_le f n k x

/-- The actual normalized inverse retains the radial envelope with one lattice weight of loss. -/
theorem fastTemporalInverse (hf : HasLayerJetBound S w f) (P : ℕ) :
    HasLayerJetBound S w (SlowProfile.fastTemporalInverse P f) :=
  hf.of_jetSeminorm_le id (· + 1) (fun _ _ ↦ (P : ℝ)) (fun _ _ ↦ Nat.cast_nonneg P)
    fun n k x _ ↦ jetSeminorm_fastTemporalInverse_le P f n k x

/-- All ordered fast-angle derivatives of the projected primitive retain the radial envelope. -/
theorem fastAngularWord_fastTemporalInverse_sub_angularMean
    (hf : HasLayerJetBound S w f) (vs : List (ℝ × ℝ)) (P : ℕ) :
    HasLayerJetBound S w
      (vs.foldr (fun d g ↦ fastDirectionalDerivation 0 d 0 g)
        (SlowProfile.fastTemporalInverse P (f - angularMean f))) :=
  hf.of_jetSeminorm_le id (fun k ↦ k + vs.length + 1)
    (fun _ _ ↦ (vs.map (fun d ↦ |d.1| + |d.2|)).prod * (P : ℝ))
    (fun _ _ ↦ mul_nonneg (SlowProfile.angularWord_constant_nonneg vs) (Nat.cast_nonneg P))
    fun n k x _ ↦ jetSeminorm_fastAngularWord_fastTemporalInverse_sub_angularMean_le vs P f n k x

end HasLayerJetBound

/-- The inward exponential weight is strictly positive at every slow point. -/
theorem layerInwardWeight_pos (Γ : ℝ × ℝ → ℝ) (x : profileDomain a) :
    0 < layerInwardWeight Γ x :=
  Real.exp_pos _

namespace HasLayerJetBound

variable {S : Set (profileDomain a)} {w : profileDomain a → ℝ} {f : SlowProfile a}

/-- Each fast angular derivative preserves the envelope at the cost of one lattice weight. -/
theorem fastAngularDerivation (hf : HasLayerJetBound S w f) (d : ℝ × ℝ) :
    HasLayerJetBound S w (fastDirectionalDerivation 0 d 0 f) :=
  hf.of_jetSeminorm_le id (· + 1) (fun _ _ ↦ |d.1| + |d.2|)
    (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
    fun n k x _ ↦ jetSeminorm_fastAngularDerivation_le 0 d f n k x

/-- A finite word of fast angular derivatives retains the same slow envelope. -/
theorem fastAngularWord (hf : HasLayerJetBound S w f) (ds : List (ℝ × ℝ)) :
    HasLayerJetBound S w (ds.foldr (fun d g ↦ fastDirectionalDerivation 0 d 0 g) f) :=
  hf.of_jetSeminorm_le id (fun k ↦ k + ds.length)
    (fun _ _ ↦ (ds.map (fun d ↦ |d.1| + |d.2|)).prod)
    (fun _ _ ↦ SlowProfile.angularWord_constant_nonneg ds)
    fun n k x _ ↦ jetSeminorm_fastAngularWord_le ds f n k x

/-- Multiplication by the constant profile two retains the envelope. -/
theorem two_mul (hf : HasLayerJetBound S w f) : HasLayerJetBound S w (2 * f) := by
  convert hf.rat_smul 2 using 1
  rw [Algebra.smul_def, map_ofNat]

/-- Multiplication by the rational half retains the envelope. -/
theorem half_mul (hf : HasLayerJetBound S w f) :
    HasLayerJetBound S w (algebraMap ℚ (SlowProfile a) (1 / 2 : ℚ) * f) := by
  rw [← Algebra.smul_def]
  exact hf.rat_smul _

end HasLayerJetBound


/-- At every solved residual degree, a bound on the temporal source gives the same
bound for the nonconstant velocity after any fixed fast angular word. -/
theorem layer_nonconstant_fastAngularWord_decay_of_sources
    {P N : ℕ} (hP : 0 < P) {S : Set (profileDomain a)} {w : profileDomain a → ℝ}
    {u source : ℕ → SlowProfile a}
    (heq : ∀ j ≤ N, fastTemporalDerivation P (u (j + 1)) = source j)
    (hsource : ∀ j ≤ N, HasLayerJetBound S w (source j))
    (ds : List (ℝ × ℝ)) (j : ℕ) (hj : j ≤ N) :
    HasLayerJetBound S w
      (ds.foldr (fun d g ↦ fastDirectionalDerivation 0 d 0 g)
        (u (j + 1) - angularMean (u (j + 1)))) := by
  have he := fastTemporalInverse_fastTemporalDerivation hP (u (j + 1))
  rw [heq j hj] at he
  rw [← he]
  exact ((hsource j hj).fastTemporalInverse P).fastAngularWord ds

section Normalized

variable {Γ : ℝ × ℝ → ℝ} (hΓ : ContDiff ℝ ∞ Γ) (P Λ : ℕ)
variable (cTime c₁ c₂ zFull speedCorrection : SlowProfile a)
variable (radialTaylor zerothTaylor : ℕ → SlowProfile a)
variable {S : Set (profileDomain a)} {w : profileDomain a → ℝ}

local notation "L" => layerProfileFormalData hΓ P Λ cTime c₁ c₂ zFull speedCorrection
  radialTaylor zerothTaylor

/-- The concrete angular square preserves the envelope by shifting the input lattice order by two. -/
theorem HasLayerJetBound.layerProfile_angularSquare {f : SlowProfile a}
    (hf : HasLayerJetBound S w f) : HasLayerJetBound S w ((L).angularSquare f) :=
  hf.of_jetSeminorm_le id (· + 2) (fun _ _ ↦ 2 * |(Λ : ℝ) / (P : ℝ)| ^ 2)
    (fun _ _ ↦ mul_nonneg zero_le_two (sq_nonneg _))
    fun n k x _ ↦ jetSeminorm_layerProfile_angularSquare_le hΓ P Λ cTime c₁ c₂ zFull
      speedCorrection radialTaylor zerothTaylor f n k x

/-- The actual fast transport preserves the envelope when its three coefficients have
polynomially bounded jets. One additional lattice weight is needed on the transported profile. -/
theorem HasLayerJetBound.layerProfile_angularTransport {f : SlowProfile a}
    (hf : HasLayerJetBound S w f) (hw : ∀ x ∈ S, 0 ≤ w x)
    (ht : HasLayerJetBound S (fun _ ↦ 1) cTime)
    (h₁ : HasLayerJetBound S (fun _ ↦ 1) c₁) (h₂ : HasLayerJetBound S (fun _ ↦ 1) c₂) :
    HasLayerJetBound S w ((L).angularTransport f) := by
  have hdt : HasLayerJetBound S w (fastTemporalDerivation P f) :=
    hf.of_jetSeminorm_le id (· + 1) (fun _ _ ↦ |(P : ℝ)⁻¹|) (fun _ _ ↦ abs_nonneg _)
      fun n k x _ ↦ jetSeminorm_fastTemporalDerivation_le P f n k x
  have hd₁ := hf.fastAngularDerivation ((Λ : ℝ) / (P : ℝ), 0)
  have hd₂ := hf.fastAngularDerivation (0, (Λ : ℝ) / (P : ℝ))
  change HasLayerJetBound S w
    (cTime * fastTemporalDerivation P f + c₁ * fastSpatialDerivation₁ P Λ f +
      c₂ * fastSpatialDerivation₂ P Λ f)
  exact ((ht.mul_of_polynomial hdt hw).add (h₁.mul_of_polynomial hd₁ hw) hw).add
    (h₂.mul_of_polynomial hd₂ hw) hw

/-- The first normalized nonconstant velocity and all its fast angular derivatives
inherit the inward exponential bound of the leading velocity. -/
theorem layer_first_nonconstant_fastAngularWord_decay
    {u : ℕ → SlowProfile a} (ds : List (ℝ × ℝ))
    (hfirst : u 1 - angularMean (u 1) = fastTemporalInverse P (-(2 * (L).z * u 0)))
    (hz : HasLayerJetBound S (fun _ ↦ 1) zFull)
    (hu₀ : HasLayerJetBound S (layerInwardWeight Γ) (u 0)) :
    HasLayerJetBound S (layerInwardWeight Γ)
      (ds.foldr (fun d g ↦ fastDirectionalDerivation 0 d 0 g) (u 1 - angularMean (u 1))) := by
  rw [hfirst]
  have hw : ∀ x ∈ S, 0 ≤ layerInwardWeight Γ x := fun x _ ↦ (layerInwardWeight_pos Γ x).le
  have hsource : HasLayerJetBound S (layerInwardWeight Γ) (-(2 * (L).z * u 0)) :=
    ((hz.sub_angularMean.two_mul).mul_of_polynomial hu₀ hw).neg
  exact (hsource.fastTemporalInverse P).fastAngularWord ds

/-- The successor formula of the normalized layer preserves the inward exponential bound,
including every word of fast angular derivatives. The known residual, the current mean,
and the current potential supply the three decaying inputs. -/
theorem layer_nonconstant_successor_fastAngularWord_decay
    {u h : ℕ → SlowProfile a} (j : ℕ) (ds : List (ℝ × ℝ))
    (hstep :
      let b := angularMean (u j)
      let F := (L).knownCoeff u h j (u j - b)
      u (j + 1) - angularMean (u (j + 1)) =
        fastTemporalInverse P (-(F - angularMean F) - 2 * (L).z * b +
          algebraMap ℚ (SlowProfile a) (1 / 2 : ℚ) * (L).angularSquare (h j)))
    (hz : HasLayerJetBound S (fun _ ↦ 1) zFull)
    (hF : HasLayerJetBound S (layerInwardWeight Γ)
      ((L).knownCoeff u h j (u j - angularMean (u j))))
    (hb : HasLayerJetBound S (layerInwardWeight Γ) (angularMean (u j)))
    (hh : HasLayerJetBound S (layerInwardWeight Γ) (h j)) :
    HasLayerJetBound S (layerInwardWeight Γ)
      (ds.foldr (fun d g ↦ fastDirectionalDerivation 0 d 0 g)
        (u (j + 1) - angularMean (u (j + 1)))) := by
  rw [hstep]
  have hw : ∀ x ∈ S, 0 ≤ layerInwardWeight Γ x := fun x _ ↦ (layerInwardWeight_pos Γ x).le
  have hz' : HasLayerJetBound S (fun _ ↦ 1) (2 * (L).z) := hz.sub_angularMean.two_mul
  have hzb := (hz'.mul_of_polynomial hb hw).neg
  have hsq := (hh.layerProfile_angularSquare hΓ P Λ cTime c₁ c₂ zFull speedCorrection
    radialTaylor zerothTaylor).half_mul
  simpa only [sub_eq_add_neg] using
    ((((hF.sub_angularMean.neg).add hzb hw).add hsq hw).fastTemporalInverse P).fastAngularWord ds

/-- The normalized successor with a fast angular word of length `s` uses residual
and mean lattice order `k+s+1` and potential lattice order `k+s+3`.
The same slow order is used for the residual and potential, with all lower
slow orders included for the product with the mean. -/
theorem jetSeminorm_layer_nonconstant_successor_le
    {u h : ℕ → SlowProfile a} (j : ℕ) (ds : List (ℝ × ℝ)) (n k : ℕ)
    (x : profileDomain a) {Z B : ℝ}
    (hstep :
      let b := angularMean (u j)
      let F := (L).knownCoeff u h j (u j - b)
      u (j + 1) - angularMean (u (j + 1)) =
        fastTemporalInverse P (-(F - angularMean F) - 2 * (L).z * b +
          algebraMap ℚ (SlowProfile a) (1 / 2 : ℚ) * (L).angularSquare (h j)))
    (hz : ∀ i ≤ n, zFull.jetSeminorm i (k + ds.length + 1) x ≤ Z)
    (hb : ∀ i ≤ n, (angularMean (u j)).jetSeminorm i (k + ds.length + 1) x ≤ B) :
    (ds.foldr (fun d g ↦ fastDirectionalDerivation 0 d 0 g)
      (u (j + 1) - angularMean (u (j + 1)))).jetSeminorm n k x ≤
      ((ds.map (fun d ↦ |d.1| + |d.2|)).prod * (P : ℝ)) *
        (((L).knownCoeff u h j (u j - angularMean (u j))).jetSeminorm n
          (k + ds.length + 1) x + (2 : ℝ) ^ n * (2 * Z * B) +
          |(Λ : ℝ) / (P : ℝ)| ^ 2 * (h j).jetSeminorm n (k + ds.length + 3) x) := by
  let b := angularMean (u j)
  let F := (L).knownCoeff u h j (u j - b)
  let l := k + ds.length + 1
  have hneg (g : SlowProfile a) : (-g).jetSeminorm n l x = g.jetSeminorm n l x := by
    rw [← neg_one_smul ℚ g, jetSeminorm_rat_smul]
    norm_num
  have hz2 (i : ℕ) (hi : i ≤ n) : (2 * (L).z).jetSeminorm i l x ≤ 2 * Z := by
    have he : (2 : SlowProfile a) * (L).z = (2 : ℚ) • (L).z := by
      rw [Algebra.smul_def, map_ofNat]
    rw [he, jetSeminorm_rat_smul]
    norm_num
    exact (jetSeminorm_sub_angularMean_le zFull i l x).trans (hz i hi)
  have hmean := jetSeminorm_mul_le_of_le (2 * (L).z) b n l x hz2 hb
  have hsq := jetSeminorm_layerProfile_angularSquare_le hΓ P Λ cTime c₁ c₂ zFull speedCorrection
    radialTaylor zerothTaylor (h j) n l x
  have hhalf : (algebraMap ℚ (SlowProfile a) (1 / 2 : ℚ) * (L).angularSquare (h j)).jetSeminorm
      n l x ≤ |(Λ : ℝ) / (P : ℝ)| ^ 2 * (h j).jetSeminorm n (l + 2) x := by
    have hn : ‖((1 / 2 : ℚ) : ℂ)‖ = (1 / 2 : ℝ) := by norm_num [norm_div]
    rw [← Algebra.smul_def, jetSeminorm_rat_smul, hn]
    exact (mul_le_mul_of_nonneg_left hsq (by norm_num)).trans_eq (by ring)
  rw [hstep]
  refine (jetSeminorm_fastAngularWord_le ds _ n k x).trans ?_
  rw [mul_assoc _ (P : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (SlowProfile.angularWord_constant_nonneg ds)
  refine (jetSeminorm_fastTemporalInverse_le P _ n (k + ds.length) x).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg P)
  change (-(F - angularMean F) - 2 * (L).z * b +
    algebraMap ℚ (SlowProfile a) (1 / 2 : ℚ) * (L).angularSquare (h j)).jetSeminorm n l x ≤ _
  rw [sub_eq_add_neg (-(F - angularMean F))]
  have hpair := jetSeminorm_add_le (-(F - angularMean F)) (-(2 * (L).z * b)) n l x
  rw [hneg, hneg] at hpair
  exact (jetSeminorm_add_le _ _ n l x).trans
    (add_le_add (hpair.trans (add_le_add (jetSeminorm_sub_angularMean_le F n l x) hmean)) hhalf)

end Normalized

end NLW
