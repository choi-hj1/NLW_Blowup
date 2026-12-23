module

public import NLW.Angular.InwardPhysicalHistory
public import NLW.Angular.InwardPhysicalTrace
public import NLW.Angular.LayerTaper
public import NLW.Radial.Asymptotic
public import NLW.Radial.Differentiated
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

import NLW.Radial.LogProduct
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Reciprocal coefficient of the inward seed -/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

/-- The left cutoff `χ` of Lemma 5.1, a function of the radial variable `κ`. -/
@[expose] noncomputable def seedWaveLeftCutoff (ε κ : ℝ) : ℝ :=
  Real.smoothTransition (2 * (κ - (1 - ε ^ (1 / 8 : ℝ))) / ε ^ (1 / 8 : ℝ))

/-- The seed cutoff is zero through the left end of the inward slab. -/
theorem seedWaveLeftCutoff_eq_zero {ε κ : ℝ} (hε : 0 < ε)
    (hκ : κ ≤ 1 - ε ^ (1 / 8 : ℝ)) : seedWaveLeftCutoff ε κ = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    (sub_nonpos.mpr hκ)) (Real.rpow_nonneg hε.le _)

/-- The cutoff reaches one at the halfway point of the transition. -/
theorem seedWaveLeftCutoff_eq_one {ε κ : ℝ} (hε : 0 < ε)
    (hκ : 1 - ε ^ (1 / 8 : ℝ) / 2 ≤ κ) : seedWaveLeftCutoff ε κ = 1 := by
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hε _)).2
  linarith only [hκ]

/-- Exact first-order reciprocal expansion around a nonzero reference. -/
theorem seed_wave_reciprocal_identity {b d : ℝ} (hb : b ≠ 0) (ha : b + d ≠ 0) :
    1 / b - 1 / (b + d) = d / b ^ 2 - d ^ 2 / (b ^ 2 * (b + d)) := by
  field_simp
  ring

/-- Uniform bounds on the operator norms of derivatives through a fixed order
in a chart whose independent variables are already scaled. -/
@[expose] def SeedWaveJetBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (s : Set E) (f : E → ℝ) (A : ℝ) : Prop :=
  ∀ i ≤ m, ∀ x ∈ s, ‖iteratedFDerivWithin ℝ i f s x‖ ≤ A

section Jet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {m : ℕ} {s : Set E} {f g : E → ℝ} {A B : ℝ}

private theorem seedJet_value (h : SeedWaveJetBound m s f A) {x : E} (hx : x ∈ s) :
    |f x| ≤ A := by
  simpa only [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] using h 0 (Nat.zero_le _) x hx

private theorem seedJet_add (hs : UniqueDiffOn ℝ s)
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s)
    (hA : SeedWaveJetBound m s f A) (hB : SeedWaveJetBound m s g B) :
    SeedWaveJetBound m s (fun x ↦ f x + g x) (A + B) := by
  intro i hi x hx
  have hf' : ContDiffWithinAt ℝ i f s x := (hf.contDiffWithinAt hx).of_le (by simp)
  have hg' : ContDiffWithinAt ℝ i g s x := (hg.contDiffWithinAt hx).of_le (by simp)
  rw [fun_iteratedFDerivWithin_add_apply hf' hg' hs hx]
  exact (norm_add_le _ _).trans (add_le_add (hA i hi x hx) (hB i hi x hx))

private theorem seedJet_smul (hs : UniqueDiffOn ℝ s) (hf : ContDiffOn ℝ ∞ f s)
    (hA : SeedWaveJetBound m s f A) (c : ℝ) :
    SeedWaveJetBound m s (fun x ↦ c * f x) (|c| * A) := by
  intro i hi x hx
  have hf' : ContDiffWithinAt ℝ i f s x := (hf.contDiffWithinAt hx).of_le (by simp)
  change ‖iteratedFDerivWithin ℝ i (c • f) s x‖ ≤ _
  rw [iteratedFDerivWithin_const_smul_apply hf' hs hx, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hA i hi x hx) (abs_nonneg _)

private theorem seedJet_mul (hs : UniqueDiffOn ℝ s)
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s)
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hA : SeedWaveJetBound m s f A) (hB : SeedWaveJetBound m s g B) :
    SeedWaveJetBound m s (fun x ↦ f x * g x) ((2 : ℝ) ^ m * (A * B)) := by
  intro i hi x hx
  calc
    _ ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) *
          ‖iteratedFDerivWithin ℝ j f s x‖ * ‖iteratedFDerivWithin ℝ (i - j) g s x‖ :=
      norm_iteratedFDerivWithin_mul_le hf hg hs hx (by simp)
    _ ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * (A * B) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hA j ((Finset.mem_range_succ_iff.mp hj).trans hi) x hx)
          (hB (i - j) ((Nat.sub_le _ _).trans hi) x hx) (norm_nonneg _) ha)
        (Nat.cast_nonneg _)
    _ = (2 : ℝ) ^ i * (A * B) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi)
      (mul_nonneg ha hb)

private theorem seedJet_inv_of_near_one (m : ℕ) :
    ∃ U ≥ (1 : ℝ), ∀ {s : Set E} {f : E → ℝ}, UniqueDiffOn ℝ s →
      ContDiffOn ℝ ∞ f s → SeedWaveJetBound m s (fun x ↦ f x - 1) (1 / 2) →
      SeedWaveJetBound m s (fun x ↦ (f x)⁻¹) U := by
  let t := Icc (1 / 2 : ℝ) 2
  have ht : UniqueDiffOn ℝ t := uniqueDiffOn_Icc (by norm_num)
  have hg : ContDiffOn ℝ ∞ (fun y : ℝ ↦ y⁻¹) t :=
    contDiffOn_id.inv (fun y hy ↦ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hy.1).ne')
  have hb (i : Fin (m + 1)) : ∃ C : ℝ, ∀ y ∈ t,
      ‖iteratedFDerivWithin ℝ (i : ℕ) (fun y : ℝ ↦ y⁻¹) t y‖ ≤ C := by
    have hcont := (hg.continuousOn_iteratedFDerivWithin (m := (i : ℕ))
      (by simp) ht).norm
    obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hcont
    exact ⟨C, fun y hy ↦ hC ⟨y, hy, rfl⟩⟩
  choose C hC using hb
  let D := 1 + ∑ i : Fin (m + 1), |C i|
  have hD : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  refine ⟨(m.factorial : ℝ) * D, ?_, ?_⟩
  · exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos m) hD
  intro s f hs hf h
  have hmap : MapsTo f s t := by
    intro x hx
    obtain ⟨hlo, hhi⟩ := abs_le.mp (seedJet_value h hx)
    exact ⟨by linarith only [hlo], by linarith only [hhi]⟩
  intro i hi x hx
  have hc (j : ℕ) (hj : j ≤ i) :
      ‖iteratedFDerivWithin ℝ j (fun y : ℝ ↦ y⁻¹) t (f x)‖ ≤ D := by
    let k : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le (hj.trans hi)⟩
    exact (hC k (f x) (hmap hx)).trans ((le_abs_self _).trans
      ((Finset.single_le_sum (fun a _ ↦ abs_nonneg (C a)) (Finset.mem_univ k)).trans
        (le_add_of_nonneg_left zero_le_one)))
  have hd (j : ℕ) (hj : 1 ≤ j) (hji : j ≤ i) :
      ‖iteratedFDerivWithin ℝ j f s x‖ ≤ (1 : ℝ) ^ j := by
    have he := iteratedFDerivWithin_sub_const_apply (f := f) hj hs hx (1 : ℝ)
    rw [← he, one_pow]
    exact (h j (hji.trans hi) x hx).trans (by norm_num)
  calc
    _ ≤ (i.factorial : ℝ) * D * (1 : ℝ) ^ i :=
      norm_iteratedFDerivWithin_comp_le hg hf (by simp) ht hs hmap hx hc hd
    _ ≤ _ := by
      rw [one_pow, mul_one]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hi) (zero_le_one.trans hD)


/-- The cutoff reciprocal difference has a jet remainder with the three
coefficient losses and the independent interior taper loss. Here `q` is
the sum of the packet velocities with their spatial and right cutoffs,
`e` is the higher-order velocity correction, and `t` is the interior taper
error. The radial input is the jet estimate for `κ * Rb - 1`. -/
theorem exists_seed_wave_reciprocal_jet_bound (m : ℕ) (A : ℝ) (hA : 1 ≤ A) :
    ∃ C ≥ (0 : ℝ), ∀ {s : Set E} {χ κ Rb q e t : E → ℝ} {ε K D₁ L : ℝ},
      UniqueDiffOn ℝ s → 0 < ε → ε ≤ 1 → 0 ≤ K → 0 ≤ L →
      ε * D₁ ^ 8 ≤ 1 → A * (L * K) + 2 ^ m * (A * K) * (3 * A * ε) ≤ 1 / 2 →
      (∀ x ∈ s, 0 < κ x) →
      ContDiffOn ℝ ∞ χ s → ContDiffOn ℝ ∞ κ s → ContDiffOn ℝ ∞ Rb s →
      ContDiffOn ℝ ∞ q s → ContDiffOn ℝ ∞ e s → ContDiffOn ℝ ∞ t s →
      SeedWaveJetBound m s χ A → SeedWaveJetBound m s κ (A * K) →
      SeedWaveJetBound m s (fun x ↦ κ x * Rb x - 1) (A * (L * K)) →
      SeedWaveJetBound m s q A → SeedWaveJetBound m s e (A * (ε ^ 2 * D₁ ^ 8)) →
      SeedWaveJetBound m s t (A * ε ^ 3) →
      SeedWaveJetBound m s
        (fun x ↦ χ x * (1 / Rb x - 1 / (Rb x + (ε * q x + e x + t x))) -
          ε * (χ x * κ x ^ 2 * q x))
        (C * (ε ^ 2 * K ^ 2 * D₁ ^ 8 + ε ^ 2 * K ^ 3 + ε * L * K ^ 3 + ε ^ 3 * K ^ 2)) := by
  obtain ⟨U, hU, hInv⟩ := seedJet_inv_of_near_one (E := E) m
  let B : ℝ := 2 ^ m
  have hB : 0 ≤ B := by positivity
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hU₀ : 0 ≤ U := zero_le_one.trans hU
  let C := B ^ 5 * A ^ 4 * U ^ 2 + 9 * B ^ 8 * A ^ 6 * U ^ 3 + 3 * B ^ 7 * A ^ 5 * U ^ 2
  have hC : 0 ≤ C := by positivity
  refine ⟨C, hC, ?_⟩
  intro s χ κ Rb q e t ε K D₁ L hs hε hε₁ hK hL hD₁ hsmall hκ hχs hκs hRbs hqs hes hts
    hχ hκb hrad hq he ht
  let δ := fun x ↦ ε * q x + e x + t x
  let Y := fun x ↦ κ x * Rb x
  let Z := fun x ↦ Y x + κ x * δ x
  have hε₀ := hε.le
  have hE : 0 ≤ ε ^ 2 * D₁ ^ 8 := by positivity
  have hT : 0 ≤ ε ^ 3 := by positivity
  have hR : 0 ≤ A * (L * K) := by positivity
  have hδs : ContDiffOn ℝ ∞ δ s := ((hqs.const_smul ε).add hes).add hts
  have hYs : ContDiffOn ℝ ∞ Y s := hκs.mul hRbs
  have hZs : ContDiffOn ℝ ∞ Z s := hYs.add (hκs.mul hδs)
  have hδ : SeedWaveJetBound m s δ (3 * A * ε) := by
    have hq' := seedJet_smul hs hqs hq ε
    rw [abs_of_pos hε] at hq'
    have hb := seedJet_add hs ((hqs.const_smul ε).add hes) hts
      (seedJet_add hs (hqs.const_smul ε) hes hq' he) ht
    have h₂ : A * (ε ^ 2 * D₁ ^ 8) ≤ A * ε := by
      calc
        _ = (A * ε) * (ε * D₁ ^ 8) := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) hD₁
    have h₃ : A * ε ^ 3 ≤ A * ε := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε₀ hε₁ (by decide : 1 ≤ 3)
        |>.trans_eq (pow_one ε)) hA₀
    exact fun i hi x hx ↦ (hb i hi x hx).trans (by linarith only [h₂, h₃])
  have hκδ := seedJet_mul hs hκs hδs (mul_nonneg hA₀ hK) (by positivity) hκb hδ
  have hY : SeedWaveJetBound m s (fun x ↦ Y x - 1) (1 / 2) := by
    intro i hi x hx
    exact (hrad i hi x hx).trans (by dsimp [B] at *; linarith only [hsmall,
      show 0 ≤ (2 : ℝ) ^ m * (A * K) * (3 * A * ε) by positivity])
  have hZ : SeedWaveJetBound m s (fun x ↦ Z x - 1) (1 / 2) := by
    have hZ' := seedJet_add hs (hYs.sub contDiffOn_const) (hκs.mul hδs) hrad hκδ
    have heq : EqOn (fun x ↦ Z x - 1) (fun x ↦ Y x - 1 + κ x * δ x) s :=
      fun x _ ↦ by dsimp only [Z]; ring
    exact fun i hi x hx ↦ by
      rw [heq.iteratedFDerivWithin i hx]
      exact (hZ' i hi x hx).trans (by simpa only [mul_assoc] using hsmall)
  have hYpos x (hx : x ∈ s) : 0 < Y x := by
    have h := (abs_le.mp (seedJet_value hY hx)).1
    linarith only [h]
  have hZpos x (hx : x ∈ s) : 0 < Z x := by
    have h := (abs_le.mp (seedJet_value hZ hx)).1
    linarith only [h]
  let u := fun x ↦ (Y x)⁻¹
  let v := fun x ↦ (Z x)⁻¹
  have hus : ContDiffOn ℝ ∞ u s := hYs.inv (fun x hx ↦ (hYpos x hx).ne')
  have hvs : ContDiffOn ℝ ∞ v s := hZs.inv (fun x hx ↦ (hZpos x hx).ne')
  have hu := hInv hs hYs hY
  have hv := hInv hs hZs hZ
  have hκu := seedJet_mul hs hκs hus (mul_nonneg hA₀ hK) hU₀ hκb hu
  have hκus := hκs.mul hus
  have hκv := seedJet_mul hs hκs hvs (mul_nonneg hA₀ hK) hU₀ hκb hv
  let a := fun x ↦ (κ x * u x) * (κ x * u x)
  have has : ContDiffOn ℝ ∞ a s := hκus.mul hκus
  have ha := seedJet_mul hs hκus hκus (by positivity : 0 ≤ B * (A * K * U))
    (by positivity) hκu hκu
  have hχa := seedJet_mul hs hχs has hA₀
    (by positivity : 0 ≤ B * (B * (A * K * U) * (B * (A * K * U)))) hχ ha
  have hχas := hχs.mul has
  have hlin := seedJet_mul hs hχas (hes.add hts) (by positivity) (by positivity)
    hχa (seedJet_add hs hes hts he ht)
  have hδδ := seedJet_mul hs hδs hδs (by positivity : 0 ≤ 3 * A * ε) (by positivity) hδ hδ
  have hquad := seedJet_mul hs hχas ((hκs.mul hvs).mul (hδs.mul hδs))
    (by positivity) (by positivity) hχa
    (seedJet_mul hs (hκs.mul hvs) (hδs.mul hδs) (by positivity) (by positivity) hκv hδδ)
  have hYadd : SeedWaveJetBound m s (fun x ↦ Y x + 1) (3 : ℝ) := by
    have hconst (c : ℝ) : SeedWaveJetBound m s (fun _ : E ↦ c) |c| := by
      intro i hi x hx
      cases i with
      | zero => rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs]
      | succ i =>
        simp only [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero _), Pi.zero_apply, norm_zero]
        exact abs_nonneg _
    have hb := seedJet_add hs (hYs.sub contDiffOn_const) contDiffOn_const hY (hconst 2)
    have heq : EqOn (fun x ↦ Y x + 1) (fun x ↦ Y x - 1 + 2) s :=
      fun x _ ↦ by ring
    intro i hi x hx
    rw [heq.iteratedFDerivWithin i hx]
    exact (hb i hi x hx).trans (by norm_num)
  let rad := fun x ↦ (χ x * a x) * (q x * ((Y x - 1) * (Y x + 1)))
  have hrads : ContDiffOn ℝ ∞ rad s :=
    hχas.mul (hqs.mul ((hYs.sub contDiffOn_const).mul (hYs.add contDiffOn_const)))
  have hr := seedJet_smul hs hrads
    (seedJet_mul hs hχas (hqs.mul ((hYs.sub contDiffOn_const).mul (hYs.add contDiffOn_const)))
      (by positivity) (by positivity) hχa
      (seedJet_mul hs hqs ((hYs.sub contDiffOn_const).mul (hYs.add contDiffOn_const))
        hA₀ (by positivity) hq
        (seedJet_mul hs (hYs.sub contDiffOn_const) (hYs.add contDiffOn_const)
          hR (by norm_num) hrad hYadd))) ε
  intro i hi x hx
  have heq : EqOn
      (fun x ↦ χ x * (1 / Rb x - 1 / (Rb x + δ x)) - ε * (χ x * κ x ^ 2 * q x))
      (fun x ↦ (χ x * a x) * (e x + t x) -
        (χ x * a x) * ((κ x * v x) * (δ x * δ x)) - ε * rad x) s := by
    intro y hy
    have hb : Rb y ≠ 0 := by
      intro hz
      have hp := hYpos y hy
      simp [Y, hz] at hp
    have hz : Rb y + δ y ≠ 0 := by
      intro hzero
      have hp := hZpos y hy
      change 0 < κ y * Rb y + κ y * δ y at hp
      rw [← mul_add, hzero, mul_zero] at hp
      exact (lt_irrefl _ hp)
    change χ y * (1 / Rb y - 1 / (Rb y + δ y)) - ε * (χ y * κ y ^ 2 * q y) = _
    rw [seed_wave_reciprocal_identity hb hz]
    dsimp only [a, rad, u, v, Z, Y]
    rw [← mul_add (κ y) (Rb y) (δ y)]
    field_simp [(hκ y hy).ne', hb, hz]
    dsimp only [δ]
    ring
  change ‖iteratedFDerivWithin ℝ i
    (fun x ↦ χ x * (1 / Rb x - 1 / (Rb x + δ x)) - ε * (χ x * κ x ^ 2 * q x)) s x‖ ≤ _
  rw [heq.iteratedFDerivWithin i hx]
  have hsub (f g : E → ℝ) (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) :
      ‖iteratedFDerivWithin ℝ i (fun x ↦ f x - g x) s x‖ ≤
        ‖iteratedFDerivWithin ℝ i f s x‖ + ‖iteratedFDerivWithin ℝ i g s x‖ := by
    rw [fun_iteratedFDerivWithin_sub_apply ((hf.contDiffWithinAt hx).of_le (by simp))
      ((hg.contDiffWithinAt hx).of_le (by simp)) hs hx]
    exact norm_sub_le _ _
  have hls := hχas.mul (hes.add hts)
  have hquads := hχas.mul ((hκs.mul hvs).mul (hδs.mul hδs))
  refine (hsub _ _ (hls.sub hquads) (hrads.const_smul ε)).trans
    (add_le_add ((hsub _ _ hls hquads).trans (add_le_add (hlin i hi x hx) (hquad i hi x hx)))
      (hr i hi x hx)) |>.trans ?_
  rw [abs_of_pos hε]
  have hc₁ : B ^ 5 * A ^ 4 * U ^ 2 ≤ C :=
    (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  have hc₂ : 9 * B ^ 8 * A ^ 6 * U ^ 3 ≤ C :=
    (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  have hc₃ : 3 * B ^ 7 * A ^ 5 * U ^ 2 ≤ C := le_add_of_nonneg_left (by positivity)
  calc
    _ = (B ^ 5 * A ^ 4 * U ^ 2) * (ε ^ 2 * K ^ 2 * D₁ ^ 8) +
        (9 * B ^ 8 * A ^ 6 * U ^ 3) * (ε ^ 2 * K ^ 3) +
        (3 * B ^ 7 * A ^ 5 * U ^ 2) * (ε * L * K ^ 3) +
        (B ^ 5 * A ^ 4 * U ^ 2) * (ε ^ 3 * K ^ 2) := by dsimp only [B]; ring
    _ ≤ _ := by
      rw [mul_add, mul_add, mul_add]
      exact add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right hc₁ (by positivity))
        (mul_le_mul_of_nonneg_right hc₂ (by positivity)))
        (mul_le_mul_of_nonneg_right hc₃ (by positivity)))
        (mul_le_mul_of_nonneg_right hc₁ (by positivity))

end Jet

/-- One more scaled jet controls differentiation along any fixed unit direction,
including the axial direction in the inverse coordinates. -/
theorem SeedWaveJetBound.directional {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {s : Set E} {f : E → ℝ} {A : ℝ} {v : E}
    (hs : UniqueDiffOn ℝ s) (hf : ContDiffOn ℝ ∞ f s) (hv : ‖v‖ ≤ 1)
    (h : SeedWaveJetBound (m + 1) s f A) :
    SeedWaveJetBound m s (fun x ↦ fderivWithin ℝ f s x v) A := by
  intro i hi x hx
  have hdiff : ContDiffOn ℝ ∞ (fderivWithin ℝ f s) s :=
    hf.fderivWithin hs (by simp)
  let ev := ContinuousLinearMap.apply ℝ ℝ v
  change ‖iteratedFDerivWithin ℝ i (ev ∘ fderivWithin ℝ f s) s x‖ ≤ A
  have hev : ‖ev‖ ≤ 1 := by
    apply ev.opNorm_le_bound zero_le_one
    intro l
    rw [one_mul]
    exact (l.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) hv)
  rw [ev.iteratedFDerivWithin_comp_left (hdiff.contDiffWithinAt hx) hs hx (by simp)]
  calc
    _ ≤ ‖iteratedFDerivWithin ℝ i (fderivWithin ℝ f s) s x‖ :=
      (ev.norm_compContinuousMultilinearMap_le _).trans
        (mul_le_of_le_one_left (norm_nonneg _) hev)
    _ = ‖iteratedFDerivWithin ℝ (i + 1) f s x‖ :=
      norm_iteratedFDerivWithin_fderivWithin hs hx
    _ ≤ A := h _ (Nat.succ_le_succ hi) x hx

/-- At the physical scales the four separate reciprocal errors, each divided
by epsilon, converge to zero. -/
theorem tendsto_seed_wave_error_budget (ℓ : ℝ) :
    Tendsto (fun ε : ℝ ↦
      let K := radialCut ε
      let D₁ := ε ^ (-1 / 128 : ℝ)
      let L := ε ^ 2 * ℓ
      (ε ^ 2 * K ^ 2 * D₁ ^ 8 + ε ^ 2 * K ^ 3 + ε * L * K ^ 3 + ε ^ 3 * K ^ 2) / ε)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hpow (p : ℝ) (hp : 0 < p) :
      Tendsto (fun ε : ℝ ↦ ε ^ p) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.zero_rpow hp.ne'] using
      (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.mono_left nhdsWithin_le_nhds
  have h := (((hpow (7 / 8) (by norm_num)).add (hpow (29 / 32) (by norm_num))).add
      ((hpow (61 / 32) (by norm_num)).mul_const ℓ)).add (hpow (31 / 16) (by norm_num))
  simp only [zero_add, zero_mul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ε hε
  have hε' : 0 < ε := hε
  have hK₂ : radialCut ε ^ 2 = ε ^ (-1 / 16 : ℝ) := by
    rw [radialCut, ← Real.rpow_natCast, ← Real.rpow_mul hε'.le]
    norm_num
  have hK₃ : radialCut ε ^ 3 = ε ^ (-3 / 32 : ℝ) := by
    rw [radialCut, ← Real.rpow_natCast, ← Real.rpow_mul hε'.le]
    norm_num
  have hD : (ε ^ (-1 / 128 : ℝ)) ^ 8 = ε ^ (-1 / 16 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε'.le]
    norm_num
  have h₁ : ε ^ (7 / 8 : ℝ) = ε * ε ^ (-1 / 16 : ℝ) * ε ^ (-1 / 16 : ℝ) := by
    calc
      _ = ε ^ ((1 : ℝ) + (-1 / 16) + (-1 / 16)) := by norm_num
      _ = _ := by rw [Real.rpow_add hε', Real.rpow_add hε', Real.rpow_one]
  have h₂ : ε ^ (29 / 32 : ℝ) = ε * ε ^ (-3 / 32 : ℝ) := by
    calc
      _ = ε ^ ((1 : ℝ) + (-3 / 32)) := by norm_num
      _ = _ := by rw [Real.rpow_add hε', Real.rpow_one]
  have h₃ : ε ^ (61 / 32 : ℝ) = ε ^ 2 * ε ^ (-3 / 32 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hε']
    norm_num
  have h₄ : ε ^ (31 / 16 : ℝ) = ε ^ 2 * ε ^ (-1 / 16 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hε']
    norm_num
  dsimp only
  rw [hK₂, hK₃, hD, h₁, h₂, h₃, h₄]
  field_simp [hε'.ne']

/-- The order-zero radial expansion gives the scaled relative reciprocal
input `|κ Rb - 1| ≤ 9 L κ` directly on the reference interval. -/
theorem eventually_seed_wave_radial_product {ℓ c : ℝ} (hℓ : 0 < ℓ) (hc : 0 < c) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let L := ε ^ 2 * ℓ
      ∀ α : ℝ, 0 < α → α < 1 / 2 →
        |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
        |Real.log (1 / (α * L)) - 1 / ε| ≤ α →
        ∀ v : ℝ → ℝ,
          (∀ t : ℝ, 0 < t →
            DifferentiableAt ℝ v t ∧ 0 < v t ∧ v t < 1 - α ∧ 0 < deriv v t ∧
              ((1 - (1 + 2 * α) * (v t) ^ 2) / (1 - (v t) ^ 2)) * deriv v t =
                2 * (1 - α) - 2 * v t * (Real.cosh t / Real.sinh t)) →
          (∀ t : ℝ, 0 < t → (1 - α) * radialReference t ≤ v t ∧ v t ≤ radialReference t) →
          ∀ κ ∈ Icc c (8 * radialCut ε),
            let Rb := radialRatio α L v (radialXi α L κ)
            |κ * Rb - 1| ≤ 9 * L * κ := by
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    eventually_radial_expansion 0 hℓ (D := 8 / ℓ) le_rfl hc] with ε hε hexp
  intro L α hα hhalf hround hlog v hv hcomp κ hκ
  let R := radialRatio α L v (radialXi α L κ)
  obtain ⟨_, hκR, _, hR, he⟩ := hexp α hα hhalf hround hlog v hv hcomp κ hκ
  change 0 < R at hR
  change |κ - radialExpansion (2 * L) 0 R| ≤
    (1 + ↑(0 + 1 : ℕ).factorial * 2 ^ (2 * 0 + 3 : ℕ)) * L ^ (0 + 1 : ℕ) / R ^ (0 + 2 : ℕ) at he
  have he' : |κ - 1 / R| ≤ 9 * L / R ^ 2 := by
    norm_num [radialExpansion] at he ⊢
    exact he
  have hε' : 0 < ε := hε
  have hL : 0 ≤ L := mul_nonneg (sq_nonneg ε) hℓ.le
  have hInv : 1 / R ≤ κ := (div_le_iff₀ hR).2 hκR.le
  calc
    |κ * R - 1| = |(κ - 1 / R) * R| := by rw [sub_mul, div_mul_cancel₀ _ hR.ne']
    _ = |κ - 1 / R| * R := by rw [abs_mul, abs_of_pos hR]
    _ ≤ (9 * L / R ^ 2) * R := mul_le_mul_of_nonneg_right he' hR.le
    _ = (9 * L) * (1 / R) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hInv (by positivity)


/-- The physical velocity of a finite, spatially tapered fast potential has the
pure axial leading mixed jet with error of order `ε² D₁⁸`. The slow position
and phase directions in this estimate are already in scaled coordinates. -/
theorem abs_inwardPhysicalJet_fast_velocity_sub_le_scale
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a ε C : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hC : 0 ≤ C)
    (F : ℕ → (ℝ × ℝ) × E → ℝ) (M : ℕ)
    (hF : ∀ j ≤ M, ContDiffOn ℝ ∞ (F j) ((Ici a ×ˢ (univ : Set ℝ)) ×ˢ univ))
    {z : ℝ × E} (hz : a ≤ z.1) (r : ℕ) {n : ℕ} {v : Fin n → E} (hv : ∀ i, ‖v i‖ ≤ 1)
    (hjet : ∀ j ≤ M,
      ‖iteratedFDerivWithin ℝ (n + (r + 1)) (F j) ((Ici a ×ˢ (univ : Set ℝ)) ×ˢ univ)
        ((z.1, ε⁻¹ * (z.1 - 1)), z.2)‖ ≤ C * (ε ^ (-1 / 128 : ℝ)) ^ (8 * j)) :
    let G := fun w ↦ ∑ j ∈ Finset.range (M + 1), ε ^ (j + 2) * inwardPhysicalAxial ε (F j) w
    let q := 2 * iteratedFDerivWithin ℝ (n + (r + 1)) (F 0)
        ((Ici a ×ˢ (univ : Set ℝ)) ×ˢ univ) ((z.1, ε⁻¹ * (z.1 - 1)), z.2)
        (Fin.append (fun i ↦ ((0, 0), v i)) (fun _ : Fin (r + 1) ↦ ((0, 1), 0)))
    |inwardPhysicalJet a ε r (inwardGraphRadial a G) z v - ε * q| ≤
      (2 * (C * (n + (r + 1) : ℕ) + (M : ℝ) * C)) * ε ^ 2 *
        (ε ^ (-1 / 128 : ℝ)) ^ 8 := by
  let D₁ := ε ^ (-1 / 128 : ℝ)
  have hD : 1 ≤ D₁ := by
    change 1 ≤ ε ^ (-1 / 128 : ℝ)
    rw [show (-1 / 128 : ℝ) = -(1 / 128) by ring, Real.rpow_neg hε.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hε _)).2
      (Real.rpow_le_one hε.le hε₁ (by norm_num))
  have hC' : 0 ≤ C * D₁ ^ 8 := by positivity
  have hj' (j : ℕ) (hj : j ≤ M) :
      ‖iteratedFDerivWithin ℝ (n + (r + 1)) (F j) ((Ici a ×ˢ (univ : Set ℝ)) ×ˢ univ)
        ((z.1, ε⁻¹ * (z.1 - 1)), z.2)‖ ≤
        (C * D₁ ^ 8) * (if j ≤ 1 then 1 else D₁ ^ (8 * j)) := by
    refine (hjet j hj).trans ?_
    split_ifs with h
    · rw [mul_one]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD (by omega)) hC
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity)
        (one_le_pow₀ hD)) hC
  intro G q
  have h := abs_inwardPhysicalJet_fast_velocity_sub_le hε hε₁ hC' F M hF hz r hv hj'
  dsimp only at h
  have hεr := pow_pos hε r
  have hb := mul_le_mul_of_nonneg_right h hεr.le
  rw [div_mul_cancel₀ _ hεr.ne'] at hb
  rw [inwardPhysicalJet_eq_pow_mul]
  convert hb using 1
  · have habs (x : ℝ) : |x| * ε ^ r = |x * ε ^ r| := by rw [abs_mul, abs_of_pos hεr]
    rw [habs]
    congr 1
    rw [sub_mul, div_mul_cancel₀ _ hεr.ne']
    dsimp only [q, G]
    ring
  · dsimp only [D₁]
    ring


/-- A prescribed scaling loss still leaves an order-three bound for the
velocity obtained by differentiating the actual interior tapered potential.
The radial prefactor includes the Jacobian of the layer coordinate. -/
theorem exists_abs_iteratedDeriv_seed_interior_taper_le (m : ℕ)
    (p loss M Γmax : ℝ) (hM : 0 < M) (hΓmax : 0 < Γmax)
    (hmargin : loss + 3 < M / Γmax) :
    ∃ C ≥ (0 : ℝ), ∀ {ε Γ r H J : ℝ} {f b : ℝ → ℝ},
      0 < ε → ε ≤ 1 → 0 < Γ → Γ ≤ Γmax → 0 ≤ H → 0 ≤ J →
      -M * Real.log ε⁻¹ + 3 ≤ 0 → ContDiffAt ℝ ∞ f r → ContDiffAt ℝ m b r →
      (r ≤ -M * Real.log ε⁻¹ + 3 → ∀ k ≤ m + 1,
        |iteratedDeriv k f r| ≤ H * ((1 + |r|) ^ p * Real.exp (r / Γ))) →
      (∀ k ≤ m, |iteratedDeriv k b r| ≤ J) →
      ∀ n ≤ m, ε ^ (-loss) *
        |iteratedDeriv n (fun x ↦ b x *
          deriv (fun y ↦ layerTaper (-M * Real.log ε⁻¹) y * f y) x) r| ≤
          (C * J * H) * ε ^ (3 : ℕ) := by
  obtain ⟨C, hC, h⟩ := exists_bound_iteratedDeriv_layerTaper_velocity
    m p loss 3 M Γmax hM hΓmax hmargin
  refine ⟨C, hC, ?_⟩
  intro ε Γ r H J f b hε hε₁ hΓ hΓle hH hJ hleft hf hb hjet hbjet n hn
  rw [← Real.rpow_natCast]
  exact h hε hε₁ hΓ hΓle hH hJ hleft hf hb hjet hbjet n hn


private theorem exists_abs_iteratedDeriv_seed_affine_transition_le (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ a b x : ℝ,
      |iteratedDeriv n (fun y ↦ Real.smoothTransition (a * y + b)) x| ≤ C * |a| ^ n := by
  let g := Real.smoothTransition
  have hg : ContDiff ℝ n g := Real.smoothTransition.contDiff
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image
    (hg.continuous_iteratedDeriv' n).abs.continuousOn (K := Icc (0 : ℝ) 1)
  have hbound (y : ℝ) : |iteratedDeriv n g y| ≤ max 1 B := by
    by_cases hy : y ∈ Icc (0 : ℝ) 1
    · exact (hB (mem_image_of_mem _ hy)).trans (le_max_right _ _)
    · have hy' : y < 0 ∨ 1 < y := by
        by_contra! hn
        exact hy ⟨hn.1, hn.2⟩
      rcases hy' with hy' | hy'
      · have he : g =ᶠ[𝓝 y] fun _ ↦ 0 :=
          (gt_mem_nhds hy').mono (fun _ hz ↦ Real.smoothTransition.zero_of_nonpos hz.le)
        rw [he.iteratedDeriv_eq n, iteratedDeriv_fun_const_zero, abs_zero]
        exact zero_le_one.trans (le_max_left _ _)
      · have he : g =ᶠ[𝓝 y] fun _ ↦ 1 :=
          (lt_mem_nhds hy').mono (fun _ hz ↦ Real.smoothTransition.one_of_one_le hz.le)
        rw [he.iteratedDeriv_eq n, iteratedDeriv_const]
        split_ifs <;> simp only [abs_zero, abs_one]
        · exact le_max_left _ _
        · exact zero_le_one.trans (le_max_left _ _)
  refine ⟨max 1 B, zero_le_one.trans (le_max_left _ _), ?_⟩
  intro a b x
  rw [iteratedDeriv_comp_const_mul
    (f := fun y ↦ g (y + b)) (hg.comp (contDiff_id.add contDiff_const)),
    iteratedDeriv_comp_add_const, abs_mul, abs_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (hbound _) (by positivity)

/-- In the inverse coordinate, every axial derivative on the left cutoff
gains a factor of epsilon to the power seven eighths. -/
theorem exists_abs_iteratedDeriv_seedWaveLeftCutoff_scaled_le (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {ε : ℝ}, 0 < ε → ∀ x : ℝ,
      |iteratedDeriv n (fun y ↦ seedWaveLeftCutoff ε (1 + ε * y)) x| ≤
        C * (ε ^ (7 / 8 : ℝ)) ^ n := by
  obtain ⟨B, hB, hb⟩ := exists_abs_iteratedDeriv_seed_affine_transition_le n
  refine ⟨B * 2 ^ n, by positivity, ?_⟩
  intro ε hε x
  have hu := Real.rpow_pos_of_pos hε (1 / 8 : ℝ)
  have hscale : ε / ε ^ (1 / 8 : ℝ) = ε ^ (7 / 8 : ℝ) := by
    calc
      _ = ε ^ (1 : ℝ) / ε ^ (1 / 8 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_sub hε]; norm_num
  have heq : (fun y ↦ seedWaveLeftCutoff ε (1 + ε * y)) =
      fun y ↦ Real.smoothTransition ((2 * ε ^ (7 / 8 : ℝ)) * y + 2) := by
    funext y
    unfold seedWaveLeftCutoff
    congr 1
    rw [← hscale]
    field_simp [hu.ne']
    ring
  rw [heq]
  refine (hb _ _ _).trans_eq ?_
  rw [abs_of_nonneg (by positivity), mul_pow, mul_assoc]

/-- The right taper has axial jet cost epsilon divided by the cutoff radius
in the same inverse coordinate. -/
theorem exists_abs_iteratedDeriv_seedWaveRightCutoff_scaled_le (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {ε K : ℝ}, 0 < ε → 0 < K → ∀ x : ℝ,
      |iteratedDeriv n (fun y ↦ inwardRadialCutoff ((1 + ε * y) / K)) x| ≤
        C * (ε / K) ^ n := by
  obtain ⟨B, hB, hb⟩ := exists_abs_iteratedDeriv_seed_affine_transition_le n
  refine ⟨B * 4 ^ n, by positivity, ?_⟩
  intro ε K hε hK x
  have heq : (fun y ↦ inwardRadialCutoff ((1 + ε * y) / K)) =
      fun y ↦ Real.smoothTransition ((-4 * (ε / K)) * y + (2 - 4 / K)) := by
    funext y
    unfold inwardRadialCutoff
    congr 1
    ring
  rw [heq]
  refine (hb _ _ _).trans_eq ?_
  rw [abs_mul, abs_of_pos (div_pos hε hK), mul_pow, mul_assoc]
  norm_num


/-- For one wave written as amplitude times carrier, differentiation of the
carrier gives the leading axial coefficient. The remaining jet is bounded
by the product of the carrier budget and the differentiated amplitude budget. -/
theorem seed_wave_directional_mul_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {s : Set E} {a e : E → ℝ} {v : E} {A B : ℝ}
    (hs : UniqueDiffOn ℝ s) (ha : ContDiffOn ℝ ∞ a s) (he : ContDiffOn ℝ ∞ e s)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha' : SeedWaveJetBound m s (fun x ↦ fderivWithin ℝ a s x v) A)
    (he' : SeedWaveJetBound m s e B) :
    SeedWaveJetBound m s
      (fun x ↦ fderivWithin ℝ (fun y ↦ a y * e y) s x v - a x * fderivWithin ℝ e s x v)
      (2 ^ m * (A * B)) := by
  have hD : ContDiffOn ℝ ∞ (fun x ↦ fderivWithin ℝ a s x v) s :=
    (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp_contDiffOn (ha.fderivWithin hs (by simp))
  have hprod := seedJet_mul hs hD he hA hB ha' he'
  have hEq : EqOn
      (fun x ↦ fderivWithin ℝ (fun y ↦ a y * e y) s x v - a x * fderivWithin ℝ e s x v)
      (fun x ↦ fderivWithin ℝ a s x v * e x) s := by
    intro x hx
    have hax := ha.differentiableOn (by simp) x hx
    have hex := he.differentiableOn (by simp) x hx
    change fderivWithin ℝ (a * e) s x v - a x * fderivWithin ℝ e s x v = _
    rw [fderivWithin_mul (hs x hx) hax hex]
    change a x * fderivWithin ℝ e s x v + e x * fderivWithin ℝ a s x v -
      a x * fderivWithin ℝ e s x v = _
    ring
  intro i hi x hx
  rw [hEq.iteratedFDerivWithin i hx]
  exact hprod i hi x hx


/-- One physical inward history gives a common bound on the weighted sum of
all higher fast terms at the velocity scale in every fixed slow and lattice
jet order. The first omitted order contributes the full loss `D₁⁸`, and the
remaining factors are bounded by the successive gain `ε D₁⁸ ≤ 1`. -/
theorem exists_weighted_seed_wave_fast_tail {N Λ : ℕ}
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) (M : ℕ) :
    let hN₀ : 0 < N := (by decide : 0 < (56033280 : ℕ)).trans_le hN
    let A := incidentLabels hN₀ hΛ
    ∃ (aStar : ℝ) (c : ℕ → ℝ),
      let ℓ : ℝ := (aStar / 16) / ((Λ : ℝ) ^ 2 * N)
      0 < aStar ∧ aStar ≤ 1 ∧ 0 < ℓ ∧ c 0 = 1 ∧ c 1 = 2 ∧
      ∀ (ι : Type*) (ε J D D₁ : ι → ℝ) (d : ℝ) (hd : 1 ≤ d),
        (∀ u, d ≤ D u) → (∀ u, 120 * D u ≤ D₁ u) → (∀ u, D₁ u ≤ J u) →
        (∀ u, 0 < ε u ∧ ε u * D₁ u ^ 8 ≤ 1) →
        ∃ (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) d) (a₀ : ℝ),
          a₀ ∈ Ico (1 / 2 : ℝ) 1 ∧ ∀ a ∈ Ico a₀ 1,
          ∃ (p : ∀ u k, InitialProfile a A ((P u).envelope k))
            (S : ℕ → InwardSequenceStage a (fun u => (P u).count)),
            InwardSequenceStage.History P D₁ hN₀ hΛ p c ℓ M S ∧
            ∀ n j b s : ℕ, ∃ C ≥ (0 : ℝ), ∀ r ≤ M, ∀ u k,
              ∀ z : profileDomain a,
                (∑ l ∈ Finset.range (r + 2), ε u ^ (l + 2) *
                  (profileSlowWeight (tsupport ((P u).envelope k)) b s z *
                    ((S r).fast u k (l + 1)).jetSeminorm n j z)) ≤
                  C * ε u ^ 2 * D₁ u ^ 8 := by
  intro hN₀ A
  obtain ⟨aStar, c, haStar, haStar₁, hℓ, hc₀, hc₁, _, hhist⟩ :=
    exists_weighted_inward_packet_history_physical hN hΛ M
  refine ⟨aStar, c, haStar, haStar₁, hℓ, hc₀, hc₁, ?_⟩
  intro ι ε J D D₁ d hd hD hD₁ hJ hε
  obtain ⟨P, a₀, ha₀, ha⟩ := hhist ι J D D₁ d hd hD hD₁ hJ
  refine ⟨P, a₀, ha₀, ?_⟩
  intro a ha'
  obtain ⟨p, _, S, hist, _, _, _, _, _, hjet⟩ := ha a ha'
  refine ⟨p, S, hist, ?_⟩
  intro n j b s
  obtain ⟨C, hC, h⟩ := hjet n j b s
  refine ⟨(M + 2 : ℝ) * C, by positivity, ?_⟩
  intro r hr u k z
  have hu := (hε u).1.le
  have hterm (l : ℕ) (hl : l ∈ Finset.range (r + 2)) :
      ε u ^ (l + 2) * (profileSlowWeight (tsupport ((P u).envelope k)) b s z *
        ((S r).fast u k (l + 1)).jetSeminorm n j z) ≤ C * ε u ^ 2 * D₁ u ^ 8 := by
    have hl' : l + 1 ≤ r + 2 := Finset.mem_range.mp hl
    calc
      _ ≤ ε u ^ (l + 2) * (C * D₁ u ^ (8 * (l + 1))) :=
        mul_le_mul_of_nonneg_left (h r hr u k (l + 1) hl' n le_rfl j le_rfl z) (pow_nonneg hu _)
      _ = (ε u * D₁ u ^ 8) ^ l * (C * ε u ^ 2 * D₁ u ^ 8) := by
        rw [pow_add (ε u) l 2, Nat.mul_succ, pow_add, pow_mul, mul_pow]
        ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity)
        (pow_le_one₀ (by positivity) (hε u).2)
  calc
    _ ≤ ∑ _l ∈ Finset.range (r + 2), C * ε u ^ 2 * D₁ u ^ 8 :=
      Finset.sum_le_sum hterm
    _ = (r + 2 : ℝ) * (C * ε u ^ 2 * D₁ u ^ 8) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat]
    _ ≤ (M + 2 : ℝ) * (C * ε u ^ 2 * D₁ u ^ 8) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hr 2) (by positivity)
    _ = _ := by ring


/-- The smallness requirements for the finite fast sum and the normalized
reciprocals both hold at the physical scales for every fixed order. -/
theorem eventually_seed_wave_budget_small (m : ℕ) (A ℓ : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ε * (ε ^ (-1 / 128 : ℝ)) ^ 8 ≤ 1 ∧
        A * ((ε ^ 2 * ℓ) * radialCut ε) + 2 ^ m * (A * radialCut ε) * (3 * A * ε) ≤ 1 / 2 := by
  have hp : Tendsto (fun ε : ℝ ↦ ε ^ (15 / 16 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hpos : (0 : ℝ) < 15 / 16 := by norm_num
    simpa only [Real.zero_rpow hpos.ne'] using
      (Real.continuousAt_rpow_const 0 (15 / 16 : ℝ) (Or.inr hpos.le)).tendsto.mono_left
        nhdsWithin_le_nhds
  have h₂ := ((tendsto_sq_mul_radialCut_zero ℓ).const_mul A).add
    (tendsto_mul_radialCut_zero.const_mul ((2 : ℝ) ^ m * A * (3 * A)))
  simp only [mul_zero, zero_add] at h₂
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    hp.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    h₂.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with ε hε hD hK
  have hε' : 0 < ε := hε
  have hpow : (ε ^ (-1 / 128 : ℝ)) ^ 8 = ε ^ (-1 / 16 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε'.le]
    norm_num
  constructor
  · rw [hpow]
    have heq : ε * ε ^ (-1 / 16 : ℝ) = ε ^ (15 / 16 : ℝ) := by
      calc
        _ = ε ^ (1 : ℝ) * ε ^ (-1 / 16 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hε']; norm_num
    rw [heq]
    exact hD.le
  · have heq : (2 : ℝ) ^ m * (A * radialCut ε) * (3 * A * ε) =
        (2 : ℝ) ^ m * A * (3 * A) * (ε * radialCut ε) := by ring
    rw [heq]
    exact hK.le

/-- On the open exterior of the right taper the actual differentiated
inward potential has the radial velocity exactly. -/
theorem inwardGraphRadial_seed_right_eq_radial {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a K κ : ℝ} {Gb : ℝ → ℝ} {G : ℝ × E → ℝ}
    (hK : 0 < K) (hGb : ContDiffOn ℝ ∞ Gb (Ici a)) (hG : ContDiffOn ℝ ∞ G (Ici a ×ˢ univ))
    (ha : a ≤ κ) (hκ : K / 2 < κ) (y : E) :
    inwardGraphRadial a (inwardTaperedGraph K Gb G) (κ, y) =
      2 * derivWithin Gb (Ici a) κ := by
  rw [inwardGraphRadial_tapered hGb hG ha]
  have hx : 1 / 2 < κ / K := (lt_div_iff₀ hK).2 (by linarith only [hκ])
  have he : inwardRadialCutoff =ᶠ[𝓝 (κ / K)] fun _ ↦ 0 :=
    (lt_mem_nhds hx).mono (fun _ ht ↦ inwardRadialCutoff_eq_zero ht.le)
  rw [inwardRadialCutoff_eq_zero hx.le, he.deriv_eq, deriv_const, zero_div]
  ring


/-- Any fixed multiple of the reciprocal budget is uniformly smaller than
a prescribed multiple of epsilon on the physical parameter range. -/
theorem eventually_seed_wave_error_budget_le (C ℓ : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      let K := radialCut ε
      let D₁ := ε ^ (-1 / 128 : ℝ)
      let L := ε ^ 2 * ℓ
      C * (ε ^ 2 * K ^ 2 * D₁ ^ 8 + ε ^ 2 * K ^ 3 + ε * L * K ^ 3 + ε ^ 3 * K ^ 2) ≤ η * ε := by
  have ht := (tendsto_seed_wave_error_budget ℓ).const_mul C
  rw [mul_zero] at ht
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    ht.eventually (Iio_mem_nhds hη)] with ε hε hb
  have hp : 0 < ε := hε
  intro K D₁ L
  apply (div_le_iff₀ hp).1
  rw [mul_div_assoc]
  exact (mem_Iio.mp hb).le

/-- Every fixed logarithmic jet of the actual radial baseline product has
size bounded by a constant times `L κ` on the seed interval. -/
theorem exists_eventually_seed_wave_radial_log_jet (n : ℕ) {ℓ c : ℝ}
    (hℓ : 0 < ℓ) (hc : 0 < c) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let L := ε ^ 2 * ℓ
      ∀ α : ℝ, 0 < α → α < 1 / 2 →
        |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
        |Real.log (1 / (α * L)) - 1 / ε| ≤ α →
        ∀ v : ℝ → ℝ, ContDiff ℝ ∞ v →
          (∀ t : ℝ, 0 < t →
            DifferentiableAt ℝ v t ∧ 0 < v t ∧ v t < 1 - α ∧ 0 < deriv v t ∧
              ((1 - (1 + 2 * α) * (v t) ^ 2) / (1 - (v t) ^ 2)) * deriv v t =
                2 * (1 - α) - 2 * v t * (Real.cosh t / Real.sinh t)) →
          (∀ t : ℝ, 0 < t → (1 - α) * radialReference t ≤ v t ∧ v t ≤ radialReference t) →
          ∀ κ ∈ Icc c (8 * radialCut ε),
            |radialLogDeriv n (fun k ↦ k * radialRatio α L v (radialXi α L k) - 1) κ| ≤
              C * (L * κ) := by
  obtain ⟨a, C, ha, hC, h⟩ := eventually_radial_differentiated_polynomial n 0
  refine ⟨C, hC, ?_⟩
  filter_upwards [h ℓ c hℓ hc] with ε hb
  intro L α hα hhalf hround hlog v hvs hv hcmp κ hκ
  have he := (hb α hα hhalf hround hlog v hvs hv hcmp κ hκ).1
  simpa [radialTaylorValue, ha] using he


/-- The directional coefficient error is the derivative of the reciprocal
remainder plus the slow amplitude term. A bound through order `m + 1`
for the former therefore gives a bound through order `m` for the derivative. -/
theorem seed_wave_directional_sub_carrier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {s : Set E} {P a e : E → ℝ} {v : E} {ε A B R : ℝ}
    (hs : UniqueDiffOn ℝ s) (hv : ‖v‖ ≤ 1) (hε : 0 ≤ ε)
    (hP : ContDiffOn ℝ ∞ P s) (ha : ContDiffOn ℝ ∞ a s) (he : ContDiffOn ℝ ∞ e s)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hR : SeedWaveJetBound (m + 1) s (fun x ↦ P x - ε * (a x * e x)) R)
    (ha' : SeedWaveJetBound m s (fun x ↦ fderivWithin ℝ a s x v) A)
    (he' : SeedWaveJetBound m s e B) :
    SeedWaveJetBound m s
      (fun x ↦ fderivWithin ℝ P s x v - ε * (a x * fderivWithin ℝ e s x v))
      (R + ε * (2 ^ m * (A * B))) := by
  let p := fun x ↦ a x * e x
  let F := fun x ↦ P x - ε * p x
  let Df := fun x ↦ fderivWithin ℝ F s x v
  let Dp := fun x ↦ fderivWithin ℝ p s x v
  let G := fun x ↦ Dp x - a x * fderivWithin ℝ e s x v
  have hp : ContDiffOn ℝ ∞ p s := ha.mul he
  have hF : ContDiffOn ℝ ∞ F s := hP.sub (hp.const_smul ε)
  have hD {f : E → ℝ} (h : ContDiffOn ℝ ∞ f s) :
      ContDiffOn ℝ ∞ (fun x ↦ fderivWithin ℝ f s x v) s :=
    (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp_contDiffOn (h.fderivWithin hs (by simp))
  have hG : ContDiffOn ℝ ∞ G s := (hD hp).sub (ha.mul (hD he))
  have h1 := hR.directional hs hF hv
  have h2 := seed_wave_directional_mul_error hs ha he hA hB ha' he'
  have h3 := seedJet_smul hs hG h2 ε
  rw [abs_of_nonneg hε] at h3
  have hb := seedJet_add hs (hD hF) (hG.const_smul ε) h1 h3
  have heq : EqOn
      (fun x ↦ fderivWithin ℝ P s x v - ε * (a x * fderivWithin ℝ e s x v))
      (fun x ↦ Df x + ε * G x) s := by
    intro x hx
    have hPx := hP.differentiableOn (by simp) x hx
    have hpx := hp.differentiableOn (by simp) x hx
    have hsp : DifferentiableWithinAt ℝ (ε • p) s x :=
      (hp.const_smul ε).differentiableOn (by simp) x hx
    unfold Df G Dp F
    change _ = fderivWithin ℝ (P - ε • p) s x v + _
    rw [fderivWithin_sub (hs x hx) hPx hsp]
    have hsc : fderivWithin ℝ (ε • p) s x = ε • fderivWithin ℝ p s x := by
      exact (((hpx.hasFDerivWithinAt).const_smul ε).fderivWithin (hs x hx))
    rw [hsc]
    change _ = (fderivWithin ℝ P s x v - ε * fderivWithin ℝ p s x v) + _
    ring
  intro i hi x hx
  rw [heq.iteratedFDerivWithin i hx]
  exact hb i hi x hx


/-- Bounded logarithmic jets control the ordinary radial derivatives
with the weights appropriate to the affine inverse coordinate. -/
theorem exists_abs_iteratedDeriv_seed_le_of_log_jets (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {f : ℝ → ℝ} {κ ε B : ℝ}, ContDiffOn ℝ ∞ f (Ioi 0) →
      0 < κ → 0 ≤ ε → ε ≤ κ → 0 ≤ B →
      (∀ j ≤ n, |radialLogDeriv j f κ| ≤ B) →
      |ε ^ n * iteratedDeriv n f κ| ≤ C * B := by
  let s := Ioi (0 : ℝ)
  have hs : UniqueDiffOn ℝ s := isOpen_Ioi.uniqueDiffOn
  have h1 : (1 : ℝ) ∈ s := zero_lt_one
  let D := 1 + ∑ j ∈ Finset.range (n + 1), ‖iteratedFDerivWithin ℝ j Real.log s 1‖
  have hD : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  refine ⟨(n.factorial : ℝ) * D ^ n, by positivity, ?_⟩
  intro f κ ε B hf hκ hε hεκ hB hlog
  let g := fun x : ℝ ↦ f (Real.exp x)
  let w := fun y : ℝ ↦ Real.log y + Real.log κ
  have hg : ContDiff ℝ ∞ g := contDiffOn_univ.mp
    (hf.comp Real.contDiff_exp.contDiffOn (fun x _ ↦ Real.exp_pos x))
  have hw : ContDiffOn ℝ ∞ w s := by
    have hlogSmooth : ContDiffOn ℝ ∞ Real.log s :=
      fun y hy ↦ (Real.contDiffAt_log.mpr (ne_of_gt (show 0 < y from hy))).contDiffWithinAt
    exact hlogSmooth.add contDiffOn_const
  have hw1 : w 1 = Real.log κ := by simp [w]
  have hgj (j : ℕ) (hj : j ≤ n) :
      ‖iteratedFDerivWithin ℝ j g univ (w 1)‖ ≤ B := by
    have hdiff : ContDiffAt ℝ j f κ :=
      ((hf.contDiffAt (Ioi_mem_nhds hκ)).of_le (by simp))
    rw [hw1, iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    have hh := radial_log_deriv_exp j (s := Real.log κ)
      (show ContDiffAt ℝ j f (Real.exp (Real.log κ)) from (Real.exp_log hκ).symm ▸ hdiff)
    rw [Real.exp_log hκ] at hh
    exact hh ▸ hlog j hj
  have hwj (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) :
      ‖iteratedFDerivWithin ℝ j w s 1‖ ≤ D ^ j := by
    rw [iteratedFDerivWithin_add_const_apply hj hs h1]
    have hb := Finset.single_le_sum
      (f := fun j ↦ ‖iteratedFDerivWithin ℝ j Real.log s 1‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_range_succ_iff.mpr hjn)
    exact hb.trans ((le_add_of_nonneg_left zero_le_one).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hD hj))
  have hcomp := norm_iteratedFDerivWithin_comp_le
    (n := n) hg.contDiffOn hw (by simp) uniqueDiffOn_univ hs (mapsTo_univ _ _) h1 hgj hwj
  have heq : EqOn (g ∘ w) (fun y ↦ f (κ * y)) s := by
    intro y hy
    change f (Real.exp (Real.log y + Real.log κ)) = _
    rw [Real.exp_add, Real.exp_log (show 0 < y from hy), Real.exp_log hκ, mul_comm y κ]
  rw [heq.iteratedFDerivWithin n h1, iteratedFDerivWithin_of_isOpen n isOpen_Ioi h1,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at hcomp
  have hκs : MapsTo (κ * ·) s s := fun y hy ↦ mul_pos hκ hy
  have hscale := iteratedDerivWithin_comp_const_smul (n := n) h1 hs
    (hf.of_le (by simp)) κ hκs
  rw [iteratedDerivWithin_of_isOpen isOpen_Ioi h1, smul_eq_mul, mul_one,
    iteratedDerivWithin_of_isOpen isOpen_Ioi hκ] at hscale
  rw [hscale] at hcomp
  calc
    |ε ^ n * iteratedDeriv n f κ| ≤ |κ ^ n * iteratedDeriv n f κ| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hε _),
        abs_of_nonneg (pow_nonneg hκ.le _)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hε hεκ _) (abs_nonneg _)
    _ ≤ _ := hcomp.trans_eq (by ring)

end NLW
