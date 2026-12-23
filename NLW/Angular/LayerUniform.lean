module

public import NLW.Angular.LayerFastDecay

import NLW.Angular.JetMultipliers
import Mathlib.Tactic.Ring

/-! # Uniform jet bounds on the inward layer

The polynomial envelope is common to the entire family, even when the profile
domains and the exponential rates vary.
-/

public section

namespace NLW.SlowProfile

/-- On the nonpositive radial region, each slow jet and lattice weight has one
weighted polynomial envelope for the whole family. -/
@[expose] def LayerUniformBound {ι : Type} (a : ι → ℝ) (w : ι → ProfilePoint → ℝ)
    (f : ∀ i, SlowProfile (a i)) : Prop :=
  ∀ n k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ m : ℕ, ∀ i, ∀ x : profileDomain (a i),
    x.val.1 ≤ 0 → (f i).jetSeminorm n k x ≤ C * (1 + |x.val.1|) ^ m * w i x.val

namespace LayerUniformBound

variable {ι : Type} {a : ι → ℝ} {w v : ι → ProfilePoint → ℝ}
variable {f g : ∀ i, SlowProfile (a i)}

private theorem envelope_le (r : ℝ) {C D W : ℝ} {m l : ℕ}
    (hC : C ≤ D) (hD : 0 ≤ D) (hm : m ≤ l) (hW : 0 ≤ W) :
    C * (1 + |r|) ^ m * W ≤ D * (1 + |r|) ^ l * W := by
  have hr : 1 ≤ 1 + |r| := le_add_of_nonneg_right (abs_nonneg r)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hC (pow_le_pow_right₀ hr hm) (pow_nonneg (zero_le_one.trans hr) _) hD) hW

/-- At fixed lattice weight, a single envelope controls all slow orders through
the chosen order on every member of the family. -/
theorem uniform (hf : LayerUniformBound a w f)
    (hw : ∀ i (x : profileDomain (a i)), x.val.1 ≤ 0 → 0 ≤ w i x.val) (n k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ m : ℕ, ∀ p ≤ n, ∀ i, ∀ x : profileDomain (a i),
      x.val.1 ≤ 0 → (f i).jetSeminorm p k x ≤ C * (1 + |x.val.1|) ^ m * w i x.val := by
  induction n with
  | zero =>
    obtain ⟨C, hC, m, hb⟩ := hf 0 k
    exact ⟨C, hC, m, fun _ hp ↦ Nat.eq_zero_of_le_zero hp ▸ hb⟩
  | succ n ih =>
    obtain ⟨C, hC, m, hb⟩ := ih
    obtain ⟨D, _, l, hd⟩ := hf (n + 1) k
    have hmax := hC.trans (le_max_left C D)
    refine ⟨max C D, hmax, max m l, fun p hp i x hx ↦ ?_⟩
    rcases eq_or_lt_of_le hp with rfl | hp
    · exact (hd i x hx).trans
        (envelope_le _ (le_max_right _ _) hmax (le_max_right _ _) (hw i x hx))
    · exact (hb p (Nat.le_of_lt_succ hp) i x hx).trans
        (envelope_le _ (le_max_left _ _) hmax (le_max_left _ _) (hw i x hx))

/-- The family bound gives the layer jet bound on the nonpositive region of
each individual domain. -/
theorem hasLayerJetBound (hf : LayerUniformBound a w f) (i : ι) :
    HasLayerJetBound {x : profileDomain (a i) | x.val.1 ≤ 0} (fun x ↦ w i x.val) (f i) := by
  intro n k
  obtain ⟨C, hC, m, hb⟩ := hf n k
  exact ⟨C, hC, m, hb i⟩

/-- Increasing a weight on the inward region preserves the bound. -/
theorem mono_weight (hf : LayerUniformBound a w f)
    (hle : ∀ i (x : profileDomain (a i)), x.val.1 ≤ 0 → w i x.val ≤ v i x.val) :
    LayerUniformBound a v f := by
  intro n k
  obtain ⟨C, hC, m, hb⟩ := hf n k
  refine ⟨C, hC, m, fun i x hx ↦ (hb i x hx).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (hle i x hx)
    (mul_nonneg hC (pow_nonneg (add_nonneg zero_le_one (abs_nonneg _)) _))

/-- A jet estimate with a family-independent multiplier and input orders
preserves the weight. -/
theorem of_jetSeminorm_le (hf : LayerUniformBound a w f)
    (N K : ℕ → ℕ) (D : ℕ → ℕ → ℝ) (hD : ∀ n k, 0 ≤ D n k)
    (hle : ∀ n k i (x : profileDomain (a i)), x.val.1 ≤ 0 →
      (g i).jetSeminorm n k x ≤ D n k * (f i).jetSeminorm (N n) (K k) x) :
    LayerUniformBound a w g := by
  intro n k
  obtain ⟨C, hC, m, hb⟩ := hf (N n) (K k)
  refine ⟨D n k * C, mul_nonneg (hD n k) hC, m, fun i x hx ↦ ?_⟩
  exact (hle n k i x hx).trans
    ((mul_le_mul_of_nonneg_left (hb i x hx) (hD n k)).trans_eq (by simp only [mul_assoc]))

/-- Addition preserves a common nonnegative weight. -/
theorem add (hf : LayerUniformBound a w f) (hg : LayerUniformBound a w g)
    (hw : ∀ i (x : profileDomain (a i)), x.val.1 ≤ 0 → 0 ≤ w i x.val) :
    LayerUniformBound a w (fun i ↦ f i + g i) := by
  intro n k
  obtain ⟨C, hC, m, hb⟩ := hf n k
  obtain ⟨D, hD, l, hd⟩ := hg n k
  refine ⟨C + D, add_nonneg hC hD, max m l, fun i x hx ↦ ?_⟩
  have h₁ := (hb i x hx).trans (envelope_le _ le_rfl hC (le_max_left m l) (hw i x hx))
  have h₂ := (hd i x hx).trans (envelope_le _ le_rfl hD (le_max_right m l) (hw i x hx))
  exact (jetSeminorm_add_le (f i) (g i) n k x).trans
    ((add_le_add h₁ h₂).trans_eq (by ring))

/-- Multiplication by a fixed rational scalar preserves the weight. -/
theorem rat_smul (hf : LayerUniformBound a w f) (r : ℚ) :
    LayerUniformBound a w (fun i ↦ r • f i) :=
  hf.of_jetSeminorm_le id id (fun _ _ ↦ ‖(r : ℂ)‖) (fun _ _ ↦ norm_nonneg _)
    fun n k i x _ ↦ (jetSeminorm_rat_smul (f i) r n k x).le

/-- Negation preserves the weight. -/
theorem neg (hf : LayerUniformBound a w f) :
    LayerUniformBound a w (fun i ↦ -f i) := by
  simpa only [neg_one_smul] using hf.rat_smul (-1)

/-- Subtraction preserves a common nonnegative weight. -/
theorem sub (hf : LayerUniformBound a w f) (hg : LayerUniformBound a w g)
    (hw : ∀ i (x : profileDomain (a i)), x.val.1 ≤ 0 → 0 ≤ w i x.val) :
    LayerUniformBound a w (fun i ↦ f i - g i) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg hw

/-- Convolution multiplies the weights and adds the radial polynomial degrees. -/
theorem mul (hf : LayerUniformBound a w f) (hg : LayerUniformBound a v g)
    (hw : ∀ i (x : profileDomain (a i)), x.val.1 ≤ 0 → 0 ≤ w i x.val)
    (hv : ∀ i (x : profileDomain (a i)), x.val.1 ≤ 0 → 0 ≤ v i x.val) :
    LayerUniformBound a (fun i x ↦ w i x * v i x) (fun i ↦ f i * g i) := by
  intro n k
  obtain ⟨C, hC, m, hb⟩ := hf.uniform hw n k
  obtain ⟨D, hD, l, hd⟩ := hg.uniform hv n k
  refine ⟨(2 : ℝ) ^ n * (C * D), mul_nonneg (pow_nonneg zero_le_two _) (mul_nonneg hC hD),
    m + l, fun i x hx ↦ ?_⟩
  refine (jetSeminorm_mul_le_of_le (f i) (g i) n k x (fun p hp ↦ hb p hp i x hx)
    (fun p hp ↦ hd p hp i x hx)).trans_eq ?_
  rw [pow_add]
  ring

/-- A polynomially bounded left factor preserves the right factor's weight. -/
theorem mul_of_polynomial (hf : LayerUniformBound a (fun _ _ ↦ 1) f)
    (hg : LayerUniformBound a w g)
    (hw : ∀ i (x : profileDomain (a i)), x.val.1 ≤ 0 → 0 ≤ w i x.val) :
    LayerUniformBound a w (fun i ↦ f i * g i) := by
  simpa only [one_mul] using hf.mul hg (fun _ _ _ ↦ zero_le_one) hw

/-- A polynomially bounded right factor preserves the left factor's weight. -/
theorem mul_polynomial (hf : LayerUniformBound a w f)
    (hg : LayerUniformBound a (fun _ _ ↦ 1) g)
    (hw : ∀ i (x : profileDomain (a i)), x.val.1 ≤ 0 → 0 ≤ w i x.val) :
    LayerUniformBound a w (fun i ↦ f i * g i) := by
  simpa only [mul_one] using hf.mul hg hw (fun _ _ _ ↦ zero_le_one)

/-- If the right factor's weight lies in `[0, 1]`, the product retains the
left factor's nonnegative weight. -/
theorem mul_of_weight_le_one (hf : LayerUniformBound a w f) (hg : LayerUniformBound a v g)
    (hw : ∀ i (x : profileDomain (a i)), x.val.1 ≤ 0 → 0 ≤ w i x.val)
    (hv : ∀ i (x : profileDomain (a i)), x.val.1 ≤ 0 → 0 ≤ v i x.val)
    (hv₁ : ∀ i (x : profileDomain (a i)), x.val.1 ≤ 0 → v i x.val ≤ 1) :
    LayerUniformBound a w (fun i ↦ f i * g i) :=
  (hf.mul hg hw hv).mono_weight fun i x hx ↦ mul_le_of_le_one_right (hw i x hx) (hv₁ i x hx)

/-- Two profiles with the same inward exponential weight retain that weight
under convolution, using only nonnegativity of the rate in the denominator. -/
theorem mul_inwardWeight {Γ : ι → ℝ × ℝ → ℝ}
    (hf : LayerUniformBound a (fun i x ↦ Real.exp (x.1 / Γ i x.2)) f)
    (hg : LayerUniformBound a (fun i x ↦ Real.exp (x.1 / Γ i x.2)) g)
    (hΓ : ∀ i (x : profileDomain (a i)), x.val.1 ≤ 0 → 0 ≤ Γ i x.val.2) :
    LayerUniformBound a (fun i x ↦ Real.exp (x.1 / Γ i x.2)) (fun i ↦ f i * g i) :=
  hf.mul_of_weight_le_one hg (fun _ _ _ ↦ (Real.exp_pos _).le) (fun _ _ _ ↦ (Real.exp_pos _).le)
    (fun i x hx ↦ Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg hx (hΓ i x hx)))

/-- A fixed slow direction costs one slow order. -/
theorem directionalDerivation (hf : LayerUniformBound a w f) (d : ProfilePoint) :
    LayerUniformBound a w (fun i ↦ SlowProfile.directionalDerivation d (f i)) :=
  hf.of_jetSeminorm_le (· + 1) id (fun _ _ ↦ ‖d‖) (fun _ _ ↦ norm_nonneg _)
    fun n k i x _ ↦ jetSeminorm_directionalDerivation_le d (f i) n k x

/-- A fixed fast angular derivative costs one lattice weight. -/
theorem fastAngularDerivation (hf : LayerUniformBound a w f) (d : ℝ × ℝ) :
    LayerUniformBound a w (fun i ↦ fastDirectionalDerivation 0 d 0 (f i)) :=
  hf.of_jetSeminorm_le id (· + 1) (fun _ _ ↦ |d.1| + |d.2|)
    (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
    fun n k i x _ ↦ jetSeminorm_fastAngularDerivation_le 0 d (f i) n k x

/-- The normalized fast temporal inverse costs one lattice weight, with a
multiplier given by the fixed temporal scale parameter. -/
theorem fastTemporalInverse (hf : LayerUniformBound a w f) (P : ℕ) :
    LayerUniformBound a w (fun i ↦ SlowProfile.fastTemporalInverse P (f i)) :=
  hf.of_jetSeminorm_le id (· + 1) (fun _ _ ↦ (P : ℝ)) (fun _ _ ↦ Nat.cast_nonneg P)
    fun n k i x _ ↦ jetSeminorm_fastTemporalInverse_le P (f i) n k x

/-- Angular averaging preserves each jet's order and radial weight. -/
theorem angularMean (hf : LayerUniformBound a w f) :
    LayerUniformBound a w (fun i ↦ SlowProfile.angularMean (f i)) := by
  intro n k
  obtain ⟨C, hC, m, hb⟩ := hf n k
  refine ⟨C, hC, m, fun i x hx ↦ ?_⟩
  have he : SlowProfile.angularMean (f i) = mask {q : WaveLattice | q.1 = 0} (f i) := by
    apply SlowProfile.ext
    intro y q
    rw [angularMean_apply, mask_apply]
    by_cases hq : q.1 = 0
    · rw [ite_eq_left hq, Set.indicator_of_mem (show q ∈ {q : WaveLattice | q.1 = 0} from hq)]
    · rw [ite_eq_right hq, Set.indicator_of_notMem (show q ∉ {q : WaveLattice | q.1 = 0} from hq)]
  change (SlowProfile.angularMean (f i)).jetSeminorm n k x ≤ _
  rw [he]
  exact (jetSeminorm_mask_le _ _ _ _ _).trans (hb i x hx)

/-- Removing the angular mean preserves each jet's order and radial weight. -/
theorem sub_angularMean (hf : LayerUniformBound a w f) :
    LayerUniformBound a w (fun i ↦ f i - SlowProfile.angularMean (f i)) := by
  intro n k
  obtain ⟨C, hC, m, hb⟩ := hf n k
  exact ⟨C, hC, m, fun i x hx ↦
    (jetSeminorm_sub_angularMean_le (f i) n k x).trans (hb i x hx)⟩

end LayerUniformBound

end NLW.SlowProfile
