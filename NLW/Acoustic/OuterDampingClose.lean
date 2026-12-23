module

public import NLW.Acoustic.OuterDampingPatchwork
public import NLW.Acoustic.OuterDampingState
import all NLW.Acoustic.FinitePhysicalTensorSolution
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The continued profile is close to the undamped graph

Corollary 6.4, the limit `δ → 0`: on the continuation interval the phases at small damping are close
to the undamped phase with finitely many derivatives. The accuracy is prescribed first; the
constants depend on the undamped solution and on the number of derivatives.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "P" => AcousticPhysicalSectionPoint
local notation "X" => OuterTorus × UnitSphere
local notation "L" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ

/-- Composition with a map which is smooth at the points of a compact set
bounds the derivatives there by those of the outer function. -/
theorem exists_iteratedFDeriv_comp_bound {V V' Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Φ : V → V'} {K : Set V} (hK : IsCompact K) (hΦ : ∀ q ∈ K, ContDiffAt ℝ ∞ Φ q) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ q ∈ K, ∀ g : V' → Y, ContDiffAt ℝ n g (Φ q) → ∀ B ≥ (0 : ℝ),
      (∀ i ≤ n, ‖iteratedFDeriv ℝ i g (Φ q)‖ ≤ B) →
        ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun z ↦ g (Φ z)) q‖ ≤ C * B := by
  have hb (i : ℕ) : ∃ D, ∀ q ∈ K, ‖iteratedFDeriv ℝ i Φ q‖ ≤ D :=
    hK.exists_bound_of_continuousOn fun q hq ↦
      (((hΦ q hq).of_le (m := i) (by simp)).continuousAt_iteratedFDeriv le_rfl).continuousWithinAt
  choose D hD using hb
  let Z := 1 + ∑ i ∈ Finset.range (n + 1), |D i|
  have hZ₁ : 1 ≤ Z := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
  have hZ (i : ℕ) (hi : i ≤ n) : |D i| ≤ Z :=
    (Finset.single_le_sum (f := fun i ↦ |D i|) (fun i _ ↦ abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨∑ i ∈ Finset.range (n + 1), (i.factorial : ℝ) * Z ^ i,
    Finset.sum_nonneg fun i _ ↦ by positivity, fun q hq g hg B hB hgB i hi ↦ ?_⟩
  obtain ⟨t, ht, hgt⟩ := hg.eventually (by simp) |>.exists_mem
  obtain ⟨T, hTt, hTo, hqT⟩ := _root_.mem_nhds_iff.mp ht
  have hgT : ContDiffOn ℝ n g T := fun z hz ↦ (hgt z (hTt hz)).contDiffWithinAt
  have hΦn : ContDiffAt ℝ n Φ q := (hΦ q hq).of_le (by simp)
  obtain ⟨s, hs, hΦs⟩ := ((hΦn.eventually (by simp)).and
    (hΦn.continuousAt.eventually (hTo.mem_nhds hqT))).exists_mem
  obtain ⟨S, hSs, hSo, hqS⟩ := _root_.mem_nhds_iff.mp hs
  have hΦS : ContDiffOn ℝ n Φ S := fun z hz ↦ (hΦs z (hSs hz)).1.contDiffWithinAt
  have hmap : MapsTo Φ S T := fun z hz ↦ (hΦs z (hSs hz)).2
  have h := norm_iteratedFDerivWithin_comp_le hgT hΦS (by exact_mod_cast hi : (i : ℕ∞ω) ≤ n)
    hTo.uniqueDiffOn hSo.uniqueDiffOn hmap hqS (C := B) (D := Z) (fun j hj ↦ by
      rw [iteratedFDerivWithin_of_isOpen j hTo hqT]
      exact hgB j (hj.trans hi)) (fun j hj₁ hj ↦ by
      rw [iteratedFDerivWithin_of_isOpen j hSo hqS]
      exact ((hD j q hq).trans ((le_abs_self _).trans (hZ j (hj.trans hi)))).trans
        (le_self_pow₀ hZ₁ (by omega)))
  rw [iteratedFDerivWithin_of_isOpen i hSo hqS] at h
  refine h.trans ?_
  calc
    _ = (i.factorial : ℝ) * Z ^ i * B := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun i ↦ (i.factorial : ℝ) * Z ^ i)
        (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))) hB

/-- The point of the slab over a point of the profile. -/
def dampingSlabMap (height : P → ℝ) (q : P) : P :=
  (dampingTime height (dampingUnitMap q), (dampingUnitMap q).2)

theorem contDiffAt_dampingSlabMap {height : P → ℝ} (hh : ContDiff ℝ ∞ height)
    (hrate : ∀ x : P, fderiv ℝ height x (1, (0, 0), 0) < 0) {q : P} (hq : q.2.2 ≠ 0) {t : ℝ}
    (ht : height (t, (dampingUnitMap q).2) = q.1) :
    ContDiffAt ℝ ∞ (dampingSlabMap height) q ∧
      dampingSlabMap height q = (t, (dampingUnitMap q).2) := by
  have hN := contDiffAt_dampingUnitMap hq
  have hq' : dampingUnitMap q = (height (t, (dampingUnitMap q).2), (dampingUnitMap q).2) :=
    Prod.ext ht.symm rfl
  have hτ := (contDiffAt_dampingTime hh hrate (t, (dampingUnitMap q).2)).1
  have hτt := dampingTime_height hh hrate (t, (dampingUnitMap q).2)
  rw [← hq'] at hτ hτt
  exact ⟨(hτ.comp q hN).prodMk hN.snd, Prod.ext hτt rfl⟩

variable {k : ℕ} {ε α ℓ J a D : ℝ} {Ω : ℝ × ℝ}

/-- Corollary 6.4, the limit `δ → 0`, closeness on the continuation interval. There is a constant
`K` depending on the undamped solution, on the last height and on the order `n`, such that the
following holds. Let the comparison potential be `η`-close to the graph `u.graph` on the slab, and
let the low words of the glued section be at most `η₀`. At the points with `a < t < D`, angles in
the closed unit square and heights at least `-1/4` the profile differs from the undamped graph by at
most `K (η + η₀)` with `n` derivatives. -/
theorem OuterDampingUndamped.exists_profile_close (u : OuterDampingUndamped k ε α ℓ J a D Ω)
    {n : ℕ} (hnk : n ≤ k) :
    ∃ K ≥ (0 : ℝ), ∀ {f : P → ℝ} {base : ℝ → P → ℝ} {cap η η₀ : ℝ} {m r : ℕ}
      {C : DampingCaps u f base cap η₀ m r} {δ : ℝ} {G : List L → ℝ → C(X, Vec)}
      {V : ℝ → C(X, Vec)} {b : P → ℝ} {tm t₁ e : ℝ}, C.Glued δ G V → ContDiff ℝ ∞ f →
      δ ∈ Icc 0 cap → 0 ≤ η → 0 ≤ η₀ → n ≤ r → n ≤ m - 5 →
      (∀ t ∈ Icc a D, ∀ (θ : ℝ × ℝ) (y : UnitSphere), ∀ i ≤ k,
        ‖iteratedFDeriv ℝ i (fun x ↦ f x - u.graph x)
          (u.height (t, θ, (y : Space)), θ, (y : Space))‖ ≤ η) →
      DampingPieces u.height f b (fun z ↦ dampingLift (G []) z 0)
        (FiniteGraphNormalization.outgoing.potentialVariationScale ε) a tm t₁ D e →
      ∀ t ∈ Ioo a D, ∀ θ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ y : UnitSphere,
        -(1 / 4) ≤ u.height (t, θ, (y : Space)) → ∀ i ≤ n,
          ‖iteratedFDeriv ℝ i (fun q ↦ dampingProfile u.height f b
            (fun z ↦ dampingLift (G []) z 0)
              (FiniteGraphNormalization.outgoing.potentialVariationScale ε) tm e q -
            u.graph (dampingUnitMap q)) (u.height (t, θ, (y : Space)), θ, (y : Space))‖ ≤
              K * (η + η₀) := by
  have hJ : J ≠ 0 := by linarith only [u.radius_large]
  let σ := FiniteGraphNormalization.outgoing.potentialVariationScale ε
  let ζ : ℝ × ((ℝ × ℝ) × UnitSphere) → P := fun q ↦
    (u.height (q.1, q.2.1, (q.2.2 : Space)), q.2.1, (q.2.2 : Space))
  have hζ : Continuous ζ := by
    have h : Continuous fun q : ℝ × ((ℝ × ℝ) × UnitSphere) ↦
        ((q.1, q.2.1, (q.2.2 : Space)) : P) :=
      continuous_fst.prodMk (continuous_snd.fst.prodMk
        (continuous_subtypeVal.comp continuous_snd.snd))
    exact (u.height_smooth.continuous.comp h).prodMk h.snd
  let T : Set P := ζ '' (Icc a D ×ˢ ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ univ))
  have hcs : CompactSpace UnitSphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  have hT : IsCompact T := (isCompact_Icc.prod
    ((isCompact_Icc.prod isCompact_Icc).prod isCompact_univ)).image hζ
  have hne (y : UnitSphere) : (y : Space) ≠ 0 := norm_ne_zero_iff.mp (by
    rw [mem_sphere_zero_iff_norm.mp y.property]
    exact one_ne_zero)
  have hTpt {q : P} (hq : q ∈ T) : ∃ t ∈ Icc a D, q.2.2 ≠ 0 ∧
      u.height (t, (dampingUnitMap q).2) = q.1 := by
    obtain ⟨⟨t, θ, y⟩, ⟨ht, -⟩, rfl⟩ := hq
    refine ⟨t, ht, hne y, ?_⟩
    rw [show ζ (t, θ, y) = (u.height (t, θ, (y : Space)), θ, (y : Space)) from rfl,
      dampingUnitMap_coe]
  obtain ⟨C₁, hC₁, h₁⟩ := exists_iteratedFDeriv_comp_bound (Y := ℝ) (Φ := dampingUnitMap) hT
    (fun q hq ↦ contDiffAt_dampingUnitMap (hTpt hq).choose_spec.2.1) n
  obtain ⟨C₂, hC₂, h₂⟩ := exists_iteratedFDeriv_comp_bound (Y := Vec)
    (Φ := dampingSlabMap u.height) hT (fun q hq ↦ by
      obtain ⟨t, -, hq0, hκ⟩ := hTpt hq
      exact (contDiffAt_dampingSlabMap u.height_smooth u.height_rate hq0 hκ).1) n
  obtain ⟨K₀, hK₀, hK₀b⟩ := exists_glued_lift_bound J hJ n
  let pr : Vec →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let K₁ := |σ| * (‖pr‖ * (C₂ * K₀))
  have hK₁ : 0 ≤ K₁ := by positivity
  refine ⟨C₁ + K₁, by positivity, ?_⟩
  intro f base cap η η₀ m r C δ G V b tm t₁ e h hf hδ hη hη₀ hr hm hclose hp t ht θ hθ y hκ i hi
  have htI := Ioo_subset_Icc_self ht
  let q : P := (u.height (t, θ, (y : Space)), θ, (y : Space))
  have hqT : q ∈ T := ⟨(t, θ, y), ⟨htI, hθ, mem_univ _⟩, rfl⟩
  have hNq : dampingUnitMap q = q := dampingUnitMap_coe _ θ y
  have hκq : u.height (t, (dampingUnitMap q).2) = q.1 := by rw [hNq]
  obtain ⟨hΦ, hΦq⟩ := contDiffAt_dampingSlabMap u.height_smooth u.height_rate (q := q) (hne y) hκq
  rw [hNq] at hΦq
  have hyn : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  have hin : (i : ℕ∞ω) ≤ n := by exact_mod_cast hi
  let S := dampingLift (G [])
  have hSq : ContDiffAt ℝ n S (dampingSlabMap u.height q) := by
    rw [hΦq]
    exact (h.contDiffAt_lift hf hδ (q := (t, θ, (y : Space))) ht (hne y)).of_le
      (by exact_mod_cast hr)
  -- The two parts of the difference.
  let g₁ : P → ℝ := fun x ↦ f x - u.graph x
  have hg₁ : ContDiff ℝ n g₁ := (hf.of_le (by simp)).sub
    (u.graph_smooth.of_le (by exact_mod_cast hnk))
  have hb₁ : ‖iteratedFDeriv ℝ i (fun z ↦ g₁ (dampingUnitMap z)) q‖ ≤ C₁ * η := by
    refine h₁ q hqT g₁ hg₁.contDiffAt η hη (fun j hj ↦ ?_) i hi
    rw [hNq]
    exact hclose t htI θ y j (hj.trans hnk)
  have hb₂ : ‖iteratedFDeriv ℝ i (fun z ↦ S (dampingSlabMap u.height z)) q‖ ≤ C₂ * (K₀ * η₀) := by
    refine h₂ q hqT S hSq (K₀ * η₀) (by positivity) (fun j hj ↦ ?_) i hi
    rw [hΦq]
    exact hK₀b h hf hδ hη₀ hr hm j hj (t, θ, (y : Space)) ht
      (by rw [show ‖((t, θ, (y : Space)) : P).2.2‖ = 1 from hyn]; norm_num)
      (by rw [show ‖((t, θ, (y : Space)) : P).2.2‖ = 1 from hyn]; norm_num)
  have hSΦ : ContDiffAt ℝ n (fun z ↦ S (dampingSlabMap u.height z)) q :=
    hSq.comp q (hΦ.of_le (by simp))
  have hg₁N : ContDiffAt ℝ n (fun z ↦ g₁ (dampingUnitMap z)) q :=
    hg₁.contDiffAt.comp q ((contDiffAt_dampingUnitMap (hne y)).of_le (by simp))
  have hev : (fun z ↦ dampingProfile u.height f b (fun z ↦ dampingLift (G []) z 0) σ tm e z -
      u.graph (dampingUnitMap z)) =ᶠ[𝓝 q] (fun z ↦ g₁ (dampingUnitMap z)) +
        fun z ↦ σ • pr (S (dampingSlabMap u.height z)) := by
    have hcut : ∀ᶠ z : P in 𝓝 q, -(1 / 4) - e < z.1 :=
      continuous_fst.continuousAt.eventually (Ioi_mem_nhds (by
        have := hp.cut_pos
        change -(1 / 4) - e < u.height (t, θ, (y : Space))
        linarith only [this, hκ]))
    filter_upwards [hp.eventuallyEq_slab (hne y) ht hκq, hcut] with z hz hzc
    rw [hz, dampingCutoff_eq_one hp.cut_pos hzc.le, one_mul]
    simp only [Pi.add_apply, smul_eq_mul, g₁]
    change _ = f (dampingUnitMap z) - u.graph (dampingUnitMap z) + σ * S (dampingSlabMap u.height z) 0
    rw [show S (dampingSlabMap u.height z) 0 = dampingLift (G [])
      (dampingTime u.height (dampingUnitMap z), (dampingUnitMap z).2) 0 from rfl]
    ring
  have hprS : ContDiffAt ℝ n (fun z ↦ pr (S (dampingSlabMap u.height z))) q :=
    pr.contDiff.contDiffAt.comp q hSΦ
  have hb₃ : ‖iteratedFDeriv ℝ i (fun z ↦ pr (S (dampingSlabMap u.height z))) q‖ ≤
      ‖pr‖ * (C₂ * (K₀ * η₀)) := by
    have h' := pr.norm_iteratedFDeriv_comp_left (f := fun z ↦ S (dampingSlabMap u.height z))
      hSΦ hin
    exact h'.trans (mul_le_mul_of_nonneg_left hb₂ (norm_nonneg _))
  rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_add_apply (hg₁N.of_le hin)
    ((hprS.const_smul σ).of_le hin), show iteratedFDeriv ℝ i (fun z ↦ σ • pr (S (dampingSlabMap u.height z))) q = _ from
      iteratedFDeriv_const_smul_apply (a := σ) (hprS.of_le hin)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ C₁ * η + |σ| * (‖pr‖ * (C₂ * (K₀ * η₀))) :=
      add_le_add hb₁ (mul_le_mul_of_nonneg_left hb₃ (abs_nonneg _))
    _ = C₁ * η + K₁ * η₀ := by
      simp only [K₁]
      ring
    _ ≤ (C₁ + K₁) * (η + η₀) := by
      have h₃ := mul_nonneg hC₁ hη₀
      have h₄ := mul_nonneg hK₁ hη
      linarith only [h₃, h₄, add_mul C₁ K₁ (η + η₀), mul_add C₁ η η₀, mul_add K₁ η η₀]

end NLW
