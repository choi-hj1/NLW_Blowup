module

public import NLW.Angular.LayerModel
public import NLW.Angular.ProfileSeminorm

import NLW.Angular.JetMultipliers
import NLW.Angular.JetProducts
import NLW.Angular.LayerUniformDifferential

/-! # Uniform profile algebra on a compact radial interval

Bounds are uniform in the profile index and the slow spatial variables. The
interval constrains only the radial variable. Coefficient estimates use finitely
many inputs and keep the same radial interval.
-/

public section

open scoped BigOperators ContDiff

namespace NLW.SlowProfile

/-- Each slow jet order and lattice weight has a family-wide bound on
the radial interval `[0, R]`. -/
@[expose] def LayerCompactBound {ι : Type} (a : ι → ℝ) (R : ℝ)
    (f : ∀ i, SlowProfile (a i)) : Prop :=
  ∀ n k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ x : profileDomain (a i),
    x.val.1 ∈ Set.Icc 0 R → (f i).jetSeminorm n k x ≤ C

namespace LayerCompactBound

variable {ι : Type} {a : ι → ℝ} {R S : ℝ}
variable {f g : ∀ i, SlowProfile (a i)}

/-- A common constant controls all slow orders through `n` at lattice weight `k`. -/
theorem uniform (hf : LayerCompactBound a R f) (n k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ≤ n, ∀ i, ∀ x : profileDomain (a i),
      x.val.1 ∈ Set.Icc 0 R → (f i).jetSeminorm p k x ≤ C := by
  induction n with
  | zero =>
    obtain ⟨C, hC, hb⟩ := hf 0 k
    exact ⟨C, hC, fun _ hp ↦ Nat.eq_zero_of_le_zero hp ▸ hb⟩
  | succ n ih =>
    obtain ⟨C, hC, hb⟩ := ih
    obtain ⟨D, _, hd⟩ := hf (n + 1) k
    refine ⟨max C D, hC.trans (le_max_left _ _), fun p hp i x hx ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le hp with hp | rfl
    · exact (hb p (Nat.le_of_lt_succ hp) i x hx).trans (le_max_left _ _)
    · exact (hd i x hx).trans (le_max_right _ _)

/-- Shrinking the radial interval preserves the family bound. -/
theorem mono_radius (hf : LayerCompactBound a R f) (hSR : S ≤ R) :
    LayerCompactBound a S f := by
  intro n k
  obtain ⟨C, hC, hb⟩ := hf n k
  exact ⟨C, hC, fun i x hx ↦ hb i x ⟨hx.1, hx.2.trans hSR⟩⟩

/-- A pointwise jet estimate with family-independent orders and multiplier
transfers the compact bound. -/
theorem of_jetSeminorm_le (hf : LayerCompactBound a R f)
    (N K : ℕ → ℕ) (D : ℕ → ℕ → ℝ) (hD : ∀ n k, 0 ≤ D n k)
    (hle : ∀ n k i (x : profileDomain (a i)), x.val.1 ∈ Set.Icc 0 R →
      (g i).jetSeminorm n k x ≤ D n k * (f i).jetSeminorm (N n) (K k) x) :
    LayerCompactBound a R g := by
  intro n k
  obtain ⟨C, hC, hb⟩ := hf (N n) (K k)
  exact ⟨D n k * C, mul_nonneg (hD n k) hC, fun i x hx ↦
    (hle n k i x hx).trans (mul_le_mul_of_nonneg_left (hb i x hx) (hD n k))⟩

/-- The zero profile has a compact bound. -/
theorem zero : LayerCompactBound a R (fun _ ↦ 0) := by
  intro n k
  exact ⟨0, le_rfl, fun i x _ ↦ (jetSeminorm_zero n k x).le⟩

/-- The convolution unit has a compact bound. -/
theorem one : LayerCompactBound a R (fun _ ↦ 1) := by
  intro n k
  refine ⟨1, zero_le_one, fun i x _ ↦ ?_⟩
  cases n with
  | zero => rw [jetSeminorm_one_zero]
  | succ n =>
    rw [jetSeminorm_one_of_ne _ _ _ (Nat.succ_ne_zero n)]
    exact zero_le_one

/-- Addition preserves compact bounds. -/
theorem add (hf : LayerCompactBound a R f) (hg : LayerCompactBound a R g) :
    LayerCompactBound a R (fun i ↦ f i + g i) := by
  intro n k
  obtain ⟨C, hC, hb⟩ := hf n k
  obtain ⟨D, hD, hd⟩ := hg n k
  exact ⟨C + D, add_nonneg hC hD, fun i x hx ↦
    (jetSeminorm_add_le (f i) (g i) n k x).trans (add_le_add (hb i x hx) (hd i x hx))⟩

/-- A fixed rational scalar preserves compact bounds. -/
theorem rat_smul (hf : LayerCompactBound a R f) (r : ℚ) :
    LayerCompactBound a R (fun i ↦ r • f i) :=
  hf.of_jetSeminorm_le id id (fun _ _ ↦ ‖(r : ℂ)‖) (fun _ _ ↦ norm_nonneg _)
    fun n k i x _ ↦ (jetSeminorm_rat_smul (f i) r n k x).le

/-- Negation preserves compact bounds. -/
theorem neg (hf : LayerCompactBound a R f) :
    LayerCompactBound a R (fun i ↦ -f i) := by
  simpa only [neg_one_smul] using hf.rat_smul (-1)

/-- Subtraction preserves compact bounds. -/
theorem sub (hf : LayerCompactBound a R f) (hg : LayerCompactBound a R g) :
    LayerCompactBound a R (fun i ↦ f i - g i) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Convolution preserves compact bounds, using the input jets through the
output slow order. -/
theorem mul (hf : LayerCompactBound a R f) (hg : LayerCompactBound a R g) :
    LayerCompactBound a R (fun i ↦ f i * g i) := by
  intro n k
  obtain ⟨C, hC, hb⟩ := hf.uniform n k
  obtain ⟨D, hD, hd⟩ := hg.uniform n k
  exact ⟨(2 : ℝ) ^ n * (C * D), mul_nonneg (pow_nonneg zero_le_two _) (mul_nonneg hC hD),
    fun i x hx ↦ jetSeminorm_mul_le_of_le (f i) (g i) n k x
      (fun p hp ↦ hb p hp i x hx) (fun p hp ↦ hd p hp i x hx)⟩

/-- A finite sum of compactly bounded families has a compact bound. -/
theorem sum {κ : Type*} (s : Finset κ) {F : κ → ∀ i, SlowProfile (a i)}
    (hF : ∀ j ∈ s, LayerCompactBound a R (F j)) :
    LayerCompactBound a R (fun i ↦ ∑ j ∈ s, F j i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (a := a) (R := R))
  | insert j s hj ih =>
    simpa only [Finset.sum_insert hj] using
      (hF j (Finset.mem_insert_self _ _)).add (ih fun k hk ↦ hF k (Finset.mem_insert_of_mem hk))

/-- A fixed slow directional derivative costs one slow order. -/
theorem directionalDerivation (hf : LayerCompactBound a R f) (d : ProfilePoint) :
    LayerCompactBound a R (fun i ↦ SlowProfile.directionalDerivation d (f i)) :=
  hf.of_jetSeminorm_le (· + 1) id (fun _ _ ↦ ‖d‖) (fun _ _ ↦ norm_nonneg _)
    fun n k i x _ ↦ jetSeminorm_directionalDerivation_le d (f i) n k x

/-- A fixed joint fast directional derivative costs one lattice weight. -/
theorem fastDirectionalDerivation (hf : LayerCompactBound a R f) (d : ℕ)
    (v : ℝ × ℝ) (t : ℝ) :
    LayerCompactBound a R (fun i ↦ SlowProfile.fastDirectionalDerivation d v t (f i)) :=
  hf.of_jetSeminorm_le id (· + 1) (fun _ _ ↦ |v.1| + |v.2| + |t / (d : ℝ)|)
    (fun _ _ ↦ add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
    fun n k i x _ ↦ jetSeminorm_fastDirectionalDerivation_le d v t (f i) n k x

/-- A fixed fast angular derivative costs one lattice weight. -/
theorem fastAngularDerivation (hf : LayerCompactBound a R f) (v : ℝ × ℝ) :
    LayerCompactBound a R (fun i ↦ SlowProfile.fastDirectionalDerivation 0 v 0 (f i)) :=
  hf.fastDirectionalDerivation 0 v 0

/-- Fast temporal differentiation costs one lattice weight. -/
theorem fastTemporalDerivation (hf : LayerCompactBound a R f) (P : ℕ) :
    LayerCompactBound a R (fun i ↦ SlowProfile.fastTemporalDerivation P (f i)) :=
  hf.of_jetSeminorm_le id (· + 1) (fun _ _ ↦ |(P : ℝ)⁻¹|) (fun _ _ ↦ abs_nonneg _)
    fun n k i x _ ↦ jetSeminorm_fastTemporalDerivation_le P (f i) n k x

/-- The normalized fast temporal inverse costs one lattice weight. -/
theorem fastTemporalInverse (hf : LayerCompactBound a R f) (P : ℕ) :
    LayerCompactBound a R (fun i ↦ SlowProfile.fastTemporalInverse P (f i)) :=
  hf.of_jetSeminorm_le id (· + 1) (fun _ _ ↦ (P : ℝ)) (fun _ _ ↦ Nat.cast_nonneg P)
    fun n k i x _ ↦ jetSeminorm_fastTemporalInverse_le P (f i) n k x

/-- Angular averaging is contractive at each slow jet order and lattice weight. -/
theorem angularMean (hf : LayerCompactBound a R f) :
    LayerCompactBound a R (fun i ↦ SlowProfile.angularMean (f i)) := by
  intro n k
  obtain ⟨C, hC, hb⟩ := hf n k
  refine ⟨C, hC, fun i x hx ↦ ?_⟩
  have he : SlowProfile.angularMean (f i) = mask {q : WaveLattice | q.1 = 0} (f i) := by
    apply SlowProfile.ext
    intro y q
    rw [angularMean_apply, mask_apply]
    by_cases hq : q.1 = 0
    · rw [ite_eq_left hq, Set.indicator_of_mem (show q ∈ {q : WaveLattice | q.1 = 0} from hq)]
    · rw [ite_eq_right hq, Set.indicator_of_notMem (show q ∉ {q : WaveLattice | q.1 = 0} from hq)]
  change (SlowProfile.angularMean (f i)).jetSeminorm n k x ≤ C
  rw [he]
  exact (jetSeminorm_mask_le _ _ _ _ _).trans (hb i x hx)

/-- Removing the angular mean is contractive at each slow jet order and lattice weight. -/
theorem sub_angularMean (hf : LayerCompactBound a R f) :
    LayerCompactBound a R (fun i ↦ f i - SlowProfile.angularMean (f i)) := by
  intro n k
  obtain ⟨C, hC, hb⟩ := hf n k
  exact ⟨C, hC, fun i x hx ↦ (jetSeminorm_sub_angularMean_le (f i) n k x).trans (hb i x hx)⟩

/-- Shifting the formal series up one degree preserves the compact bound. -/
theorem layerShift {U : ℕ → ∀ i, SlowProfile (a i)} (n : ℕ)
    (hU : ∀ j ≤ n, LayerCompactBound a R (U j)) :
    LayerCompactBound a R (fun i ↦ NLW.layerShift (fun j ↦ U j i) n) := by
  cases n with
  | zero => simpa only [NLW.layerShift] using (zero (a := a) (R := R))
  | succ n => simpa only [NLW.layerShift] using hU n (Nat.le_succ n)

/-- A Cauchy coefficient uses compact bounds on both sequences through degree `n`. -/
theorem layerCauchyCoeff {U V : ℕ → ∀ i, SlowProfile (a i)} (n : ℕ)
    (hU : ∀ j ≤ n, LayerCompactBound a R (U j))
    (hV : ∀ j ≤ n, LayerCompactBound a R (V j)) :
    LayerCompactBound a R (fun i ↦ NLW.layerCauchyCoeff (fun j ↦ U j i) (fun j ↦ V j i) n) := by
  simp only [NLW.layerCauchyCoeff]
  refine sum (Finset.range (n + 1)) (F := fun j i ↦ U j i * V (n - j) i) ?_
  intro j hj
  exact (hU j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).mul (hV (n - j) (Nat.sub_le n j))

/-- A coefficient of a Cauchy power uses compact bounds through degree `n`. -/
theorem cauchyPowCoeff {U : ℕ → ∀ i, SlowProfile (a i)} (p n : ℕ)
    (hU : ∀ j ≤ n, LayerCompactBound a R (U j)) :
    LayerCompactBound a R (fun i ↦ NLW.cauchyPowCoeff (fun j ↦ U j i) p n) := by
  induction p generalizing n with
  | zero =>
    by_cases hn : n = 0
    · simpa only [NLW.cauchyPowCoeff_zero, hn, ite_true] using (one (a := a) (R := R))
    · simpa only [NLW.cauchyPowCoeff_zero, hn, ite_false] using (zero (a := a) (R := R))
  | succ p ih =>
    simpa only [NLW.cauchyPowCoeff_succ, NLW.layerCauchyCoeff] using
      (layerCauchyCoeff (U := U) (V := fun j i ↦ NLW.cauchyPowCoeff (fun k ↦ U k i) p j)
        n hU (fun j hj ↦ ih j fun k hk ↦ hU k (hk.trans hj)))

/-- Formal Taylor substitution through degree `n` uses only compact bounds
on Taylor factors and profile coefficients through that degree. -/
theorem layerTaylorCoeff {T U : ℕ → ∀ i, SlowProfile (a i)} (n : ℕ)
    (hT : ∀ j ≤ n, LayerCompactBound a R (T j))
    (hU : ∀ j ≤ n, LayerCompactBound a R (U j)) :
    LayerCompactBound a R
      (fun i ↦ NLW.layerTaylorCoeff (fun j ↦ T j i) (fun j ↦ U j i) n) := by
  have hpert : ∀ j ≤ n, LayerCompactBound a R (fun i ↦ if j = 0 then 0 else U j i) := by
    intro j hj
    by_cases hj0 : j = 0
    · simpa only [hj0, ite_true] using (zero (a := a) (R := R))
    · simpa only [hj0, ite_false] using hU j hj
  simp only [NLW.layerTaylorCoeff]
  refine sum (Finset.range (n + 1))
    (F := fun p i ↦ T p i * NLW.cauchyPowCoeff (fun j ↦ if j = 0 then 0 else U j i) p n) ?_
  intro p hp
  exact (hT p (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp))).mul
    (cauchyPowCoeff (U := fun j i ↦ if j = 0 then 0 else U j i) p n hpert)

section FormalData

variable {Γ : ι → ℝ × ℝ → ℝ}
variable (hΓ : ∀ i, ContDiff ℝ ∞ (Γ i)) (P Λ : ℕ)
variable (cTime c₁ c₂ zFull speedCorrection : ∀ i, SlowProfile (a i))
variable (radialTaylor zerothTaylor : ∀ i, ℕ → SlowProfile (a i))

local notation "L" => fun i ↦ layerProfileFormalData (hΓ i) P Λ (cTime i) (c₁ i) (c₂ i)
  (zFull i) (speedCorrection i) (radialTaylor i) (zerothTaylor i)

private theorem fastSpatial₁ (hf : LayerCompactBound a R f) (P Λ : ℕ) :
    LayerCompactBound a R (fun i ↦ fastSpatialDerivation₁ P Λ (f i)) :=
  hf.fastAngularDerivation ((Λ : ℝ) / (P : ℝ), 0)

private theorem fastSpatial₂ (hf : LayerCompactBound a R f) (P Λ : ℕ) :
    LayerCompactBound a R (fun i ↦ fastSpatialDerivation₂ P Λ (f i)) :=
  hf.fastAngularDerivation (0, (Λ : ℝ) / (P : ℝ))

private theorem slowSpatial₁ (hf : LayerCompactBound a R f) :
    LayerCompactBound a R (fun i ↦ spatialDerivation₁ (a i) (f i)) :=
  hf.directionalDerivation (0, 1, 0)

private theorem slowSpatial₂ (hf : LayerCompactBound a R f) :
    LayerCompactBound a R (fun i ↦ spatialDerivation₂ (a i) (f i)) :=
  hf.directionalDerivation (0, 0, 1)

/-- The layer radial derivative preserves compact bounds. -/
theorem layerProfile_radial (hf : LayerCompactBound a R f) :
    LayerCompactBound a R (fun i ↦ (L i).radial (f i)) :=
  hf.directionalDerivation (1, 0, 0)

/-- Fast transport preserves compact bounds if its multiplying coefficients
are compactly bounded. -/
theorem layerProfile_angularTransport (hf : LayerCompactBound a R f)
    (hTime : LayerCompactBound a R cTime) (h₁ : LayerCompactBound a R c₁)
    (h₂ : LayerCompactBound a R c₂) :
    LayerCompactBound a R (fun i ↦ (L i).angularTransport (f i)) :=
  ((hTime.mul (hf.fastTemporalDerivation P)).add (h₁.mul (hf.fastSpatial₁ P Λ))).add
    (h₂.mul (hf.fastSpatial₂ P Λ))

/-- Slow transport preserves compact bounds if its multiplying coefficients
are compactly bounded. -/
theorem layerProfile_slowTransport (hf : LayerCompactBound a R f)
    (h₁ : LayerCompactBound a R c₁) (h₂ : LayerCompactBound a R c₂) :
    LayerCompactBound a R (fun i ↦ (L i).slowTransport (f i)) :=
  (h₁.mul hf.slowSpatial₁).add (h₂.mul hf.slowSpatial₂)

/-- The angular square preserves compact bounds at a cost of two lattice weights. -/
theorem layerProfile_angularSquare (hf : LayerCompactBound a R f) :
    LayerCompactBound a R (fun i ↦ (L i).angularSquare (f i)) :=
  ((hf.fastSpatial₁ P Λ).fastSpatial₁ P Λ).add ((hf.fastSpatial₂ P Λ).fastSpatial₂ P Λ)

/-- The mixed square preserves compact bounds at a cost of one slow order and
one lattice weight. -/
theorem layerProfile_mixedSquare (hf : LayerCompactBound a R f) :
    LayerCompactBound a R (fun i ↦ (L i).mixedSquare (f i)) :=
  ((hf.slowSpatial₁.fastSpatial₁ P Λ).add (hf.fastSpatial₁ P Λ).slowSpatial₁).add
    ((hf.slowSpatial₂.fastSpatial₂ P Λ).add (hf.fastSpatial₂ P Λ).slowSpatial₂)

/-- The slow square preserves compact bounds at a cost of two slow orders. -/
theorem layerProfile_slowSquare (hf : LayerCompactBound a R f) :
    LayerCompactBound a R (fun i ↦ (L i).slowSquare (f i)) :=
  hf.slowSpatial₁.slowSpatial₁.add hf.slowSpatial₂.slowSpatial₂

/-- The centered layer coefficient inherits the compact bound of the full coefficient. -/
theorem layerProfile_z (hz : LayerCompactBound a R zFull) :
    LayerCompactBound a R (fun i ↦ (L i).z) :=
  hz.sub_angularMean

/-- Uniform bounds on the slow rate jets control the lifted zero mode. -/
theorem layerProfile_gamma
    (hΓjets : ∀ n : ℕ, ∃ B : ℝ, ∀ i y, ‖iteratedFDeriv ℝ n (Γ i) y‖ ≤ B) :
    LayerCompactBound a R (fun i ↦ (L i).gamma) := by
  intro n k
  obtain ⟨B, hB⟩ := hΓjets n
  refine ⟨max 0 B, le_max_left _ _, fun i x _ ↦ ?_⟩
  exact (jetSeminorm_layerProfileGamma_le (hΓ i) n k x).trans
    ((hB i x.val.2).trans (le_max_right 0 B))

variable {u h : ℕ → ∀ i, SlowProfile (a i)} {v b F : ∀ i, SlowProfile (a i)}

private theorem half_mul (hf : LayerCompactBound a R f) :
    LayerCompactBound a R (fun i ↦ algebraMap ℚ (SlowProfile (a i)) (1 / 2 : ℚ) * f i) := by
  simpa only [Algebra.smul_def] using hf.rat_smul (1 / 2)

/-- The unshifted remainder uses compact bounds through its own degree. -/
theorem layerProfile_remainderCoeff (j : ℕ)
    (hc₁ : LayerCompactBound a R c₁) (hc₂ : LayerCompactBound a R c₂)
    (hspeed : LayerCompactBound a R speedCorrection)
    (hR : ∀ k ≤ j, LayerCompactBound a R (fun i ↦ radialTaylor i k))
    (hZ : ∀ k ≤ j, LayerCompactBound a R (fun i ↦ zerothTaylor i k))
    (hu : ∀ k ≤ j, LayerCompactBound a R (u k))
    (hh : ∀ k ≤ j, LayerCompactBound a R (h k)) :
    LayerCompactBound a R (fun i ↦ (L i).remainderCoeff (fun k ↦ u k i) (fun k ↦ h k i) j) := by
  have hRadial : ∀ k ≤ j, LayerCompactBound a R (fun i ↦ (L i).radial (u k i)) :=
    fun k hk ↦ layerProfile_radial hΓ P Λ cTime c₁ c₂ zFull speedCorrection
      radialTaylor zerothTaylor (hu k hk)
  have hr := layerCauchyCoeff
    (U := fun k i ↦ NLW.layerTaylorCoeff (radialTaylor i) (fun l ↦ u l i) k)
    (V := fun k i ↦ (L i).radial (u k i)) j
    (fun k hk ↦ layerTaylorCoeff k (fun l hl ↦ hR l (hl.trans hk))
      (fun l hl ↦ hu l (hl.trans hk))) hRadial
  have hz := layerCauchyCoeff
    (U := fun k i ↦ NLW.layerTaylorCoeff (zerothTaylor i) (fun l ↦ u l i) k) (V := u) j
    (fun k hk ↦ layerTaylorCoeff k (fun l hl ↦ hZ l (hl.trans hk))
      (fun l hl ↦ hu l (hl.trans hk))) hu
  have ht := layerProfile_slowTransport hΓ P Λ cTime c₁ c₂ zFull speedCorrection
    radialTaylor zerothTaylor (hu j le_rfl) hc₁ hc₂
  have hm : ∀ k ≤ j, LayerCompactBound a R (fun i ↦ (L i).mixedSquare (h k i)) :=
    fun k hk ↦ layerProfile_mixedSquare hΓ P Λ cTime c₁ c₂ zFull speedCorrection
      radialTaylor zerothTaylor (hh k hk)
  have hs : ∀ k ≤ j, LayerCompactBound a R (fun i ↦ (L i).slowSquare (h k i)) :=
    fun k hk ↦ layerProfile_slowSquare hΓ P Λ cTime c₁ c₂ zFull speedCorrection
      radialTaylor zerothTaylor (hh k hk)
  have hsShift : ∀ k ≤ j, LayerCompactBound a R
      (fun i ↦ NLW.layerShift (fun l ↦ (L i).slowSquare (h l i)) k) :=
    fun k hk ↦ layerShift k (fun l hl ↦ hs l (hl.trans hk))
  have ha := layerProfile_angularSquare hΓ P Λ cTime c₁ c₂ zFull speedCorrection
    radialTaylor zerothTaylor (hh j le_rfl)
  have hp := hspeed.mul ((ha.add (layerShift j hm)).add (layerShift j hsShift))
  exact ((hr.add hz).add ht).sub (half_mul (((hm j le_rfl).add (hsShift j le_rfl)).add hp))

/-- The known forcing in positive degree uses earlier velocity, potential,
and Taylor coefficients, together with the current centered velocity. -/
theorem layerProfile_knownCoeff
    (hΓjets : ∀ n : ℕ, ∃ B : ℝ, ∀ i y, ‖iteratedFDeriv ℝ n (Γ i) y‖ ≤ B)
    {j : ℕ} (hj : 0 < j)
    (hcTime : LayerCompactBound a R cTime) (hc₁ : LayerCompactBound a R c₁)
    (hc₂ : LayerCompactBound a R c₂) (hzFull : LayerCompactBound a R zFull)
    (hspeed : LayerCompactBound a R speedCorrection)
    (hR : ∀ k < j, LayerCompactBound a R (fun i ↦ radialTaylor i k))
    (hZ : ∀ k < j, LayerCompactBound a R (fun i ↦ zerothTaylor i k))
    (hu : ∀ k < j, LayerCompactBound a R (u k))
    (hh : ∀ k < j, LayerCompactBound a R (h k)) (hv : LayerCompactBound a R v) :
    LayerCompactBound a R (fun i ↦ (L i).knownCoeff (fun k ↦ u k i) (fun k ↦ h k i) j (v i)) := by
  have hrad {f : ∀ i, SlowProfile (a i)} (hf : LayerCompactBound a R f) :
      LayerCompactBound a R (fun i ↦ (L i).radial (f i)) :=
    layerProfile_radial hΓ P Λ cTime c₁ c₂ zFull speedCorrection radialTaylor zerothTaylor hf
  have hgamma := layerProfile_gamma (R := R) hΓ P Λ cTime c₁ c₂ zFull speedCorrection
    radialTaylor zerothTaylor hΓjets
  have hz := layerProfile_z hΓ P Λ cTime c₁ c₂ zFull speedCorrection radialTaylor zerothTaylor hzFull
  have hz₂ : LayerCompactBound a R (fun i ↦ 2 * (L i).z) := by
    simpa only [two_mul] using hz.add hz
  have hc := ((hrad (hu 0 hj)).sub one).add hz₂
  have ht := layerProfile_angularTransport hΓ P Λ cTime c₁ c₂ zFull speedCorrection
    radialTaylor zerothTaylor hv hcTime hc₁ hc₂
  have hsum : LayerCompactBound a R
      (fun i ↦ ∑ k ∈ Finset.Ico 1 j, u k i * (L i).radial (u (j - k) i)) := by
    refine sum (Finset.Ico 1 j) (F := fun k i ↦ u k i * (L i).radial (u (j - k) i)) ?_
    intro k hk
    obtain ⟨hk₁, hkj⟩ := Finset.mem_Ico.mp hk
    exact (hu k hkj).mul (hrad (hu (j - k) (by omega)))
  have hr : LayerCompactBound a R
      (fun i ↦ NLW.layerShift ((L i).remainderCoeff (fun k ↦ u k i) (fun k ↦ h k i)) j) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    change LayerCompactBound a R (fun i ↦ (L i).remainderCoeff (fun l ↦ u l i) (fun l ↦ h l i) k)
    exact layerProfile_remainderCoeff hΓ P Λ cTime c₁ c₂ zFull speedCorrection
      radialTaylor zerothTaylor k hc₁ hc₂ hspeed (fun l hl ↦ hR l (Nat.lt_succ_of_le hl))
      (fun l hl ↦ hZ l (Nat.lt_succ_of_le hl)) (fun l hl ↦ hu l (Nat.lt_succ_of_le hl))
      (fun l hl ↦ hh l (Nat.lt_succ_of_le hl))
  have hlead := (hgamma.add (hu 0 hj)).mul (hrad hv)
  exact (((hlead.add (hc.mul hv)).add ht).add hsum).add hr

/-- The potential source uses the graph speed and the velocities through
the requested degree. -/
theorem layerProfile_potentialRhsCoeff (j : ℕ) (hspeed : LayerCompactBound a R speedCorrection)
    (hu : ∀ k ≤ j, LayerCompactBound a R (u k)) :
    LayerCompactBound a R (fun i ↦ (L i).potentialRhsCoeff (fun k ↦ u k i) j) :=
  half_mul ((hu j le_rfl).add (hspeed.mul (layerShift j hu)))

/-- The next centered velocity obtained by fast temporal inversion preserves
compact bounds from the known forcing, current mean, and current potential. -/
theorem layerProfile_nextCentered (hF : LayerCompactBound a R F) (hb : LayerCompactBound a R b)
    (hh : LayerCompactBound a R f) (hzFull : LayerCompactBound a R zFull) :
    LayerCompactBound a R (fun i ↦ SlowProfile.fastTemporalInverse P
      (-(F i - SlowProfile.angularMean (F i)) - 2 * (L i).z * b i +
        algebraMap ℚ (SlowProfile (a i)) (1 / 2 : ℚ) * (L i).angularSquare (f i))) := by
  have hz := layerProfile_z hΓ P Λ cTime c₁ c₂ zFull speedCorrection radialTaylor zerothTaylor hzFull
  have hz₂ : LayerCompactBound a R (fun i ↦ 2 * (L i).z) := by
    simpa only [two_mul] using hz.add hz
  have ha := layerProfile_angularSquare hΓ P Λ cTime c₁ c₂ zFull speedCorrection
    radialTaylor zerothTaylor hh
  exact ((hF.sub_angularMean.neg.sub (hz₂.mul hb)).add (half_mul ha)).fastTemporalInverse P

end FormalData

end LayerCompactBound

end NLW.SlowProfile
