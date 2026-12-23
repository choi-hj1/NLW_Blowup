module

public import NLW.Angular.AdjustedEquation
public import NLW.Angular.TimeWordDecay

import NLW.Angular.AdjustedDecay
import NLW.Angular.AdjustedHigher
import NLW.Angular.HeatExtensionBounds
import NLW.Angular.InverseHigher
import NLW.Angular.NormalExtension
import NLW.Angular.TraceRegularity
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Uniform spherical heat jets for the inward expansion

Quantitative bounds use finitely many source words and time derivatives.
Qualitative source decay supplies the smooth heat extensions on the closed
forward slab. The conclusions bound words of the differentiated time slice,
as needed for the spatial pullback to a cutoff chart.
-/

public section

open Function Set
open scoped ContDiff

namespace NLW

/-- A fixed smooth source with rapid joint jets supplies finite-budget
rotation and time bounds with one constant for every rotation scale
`J ≥ 1` and time scale `b ≥ 1`. The source bound is taken at unit
scales and then transported by the exact scaling of rotation words. -/
theorem HasRapidTimeJets.exists_uniform_scaledSphereWord_source_jets
    {a : ℝ} {f : ℝ → Space → ℝ}
    (hrapid : HasRapidTimeJets a (Metric.sphere 0 1) (fun p ↦ (f p.1 p.2 : ℂ)))
    (hf : ContDiff ℝ ∞ (uncurry f)) (ha : 0 ≤ a) (N L h : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {J b : ℝ}, 1 ≤ J → 1 ≤ b →
      ∀ k ≤ N, ∀ w : List (Fin 3 × Fin 3), w.length ≤ L → ∀ t ≥ a, ∀ y : UnitSphere,
        |iteratedDerivWithin k
          (fun s ↦ scaledSphereWord J w (fun z ↦ f s (z : Space)) y) (Ici a) t| ≤
          M * ((1 + t / b) ^ h)⁻¹ := by
  obtain ⟨M, hM, hbound⟩ := hrapid.exists_uniform_iteratedDerivWithin_scaledSphereWord_le
    hf (J := 1) (b := 1) zero_lt_one ha zero_lt_one N L h
  refine ⟨M, hM, ?_⟩
  intro J b hJ hb k hk w hw t ht y
  have hJpow : 1 ≤ J ^ w.length := one_le_pow₀ hJ
  have hscale :
      (fun s ↦ scaledSphereWord 1 w (fun z ↦ f s (z : Space)) y) =
        (fun s ↦ J ^ w.length * scaledSphereWord J w (fun z ↦ f s (z : Space)) y) := by
    funext s
    have hslice : ContDiff ℝ ∞ (f s) := hf.comp (contDiff_const.prodMk contDiff_id)
    rw [scaledSphereWord_restrict 1 w hslice, scaledSphereWord_restrict J w hslice,
      scaledAngularWord_one_eq_mul (zero_lt_one.trans_le hJ) w hslice]
  have hunit := hbound k hk w hw t ht y
  rw [hscale, iteratedDerivWithin_const_mul_field, abs_mul,
    abs_of_nonneg (zero_le_one.trans hJpow), div_one] at hunit
  have ht₀ := ha.trans ht
  have hbase : 0 < 1 + t / b :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg ht₀ (zero_le_one.trans hb))
  have hweight : ((1 + t) ^ h)⁻¹ ≤ ((1 + t / b) ^ h)⁻¹ :=
    inv_anti₀ (pow_pos hbase h)
      (pow_le_pow_left₀ hbase.le (add_le_add le_rfl (div_le_self ht₀ hb)) h)
  exact (le_mul_of_one_le_left (abs_nonneg _) hJpow).trans
    (hunit.trans (mul_le_mul_of_nonneg_left hweight hM))

/-- At expansion order `j`, source size `M * D₁^(8*j)` at time scale
`D₁²` gives inverse size `C * M * D₁^(8*j+2)` at the same scale.
For a time derivative of order `m` and words of length at most `L`, the
source budget is time order `m`, word length `L + 2*m`, and decay
exponent `h + 2`. The constant is independent of the expansion order,
the scales, the initial time, and the source. -/
theorem exists_uniform_angularHeatInverse_jets (m h : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (j L : ℕ) (M : ℝ) {J D₁ a : ℝ} {f : ℝ → Space → ℝ},
        1 ≤ J → 1 ≤ D₁ → 0 ≤ a →
        ContDiff ℝ ∞ (uncurry f) → HasScaledSphereSourceDecay J a (D₁ ^ 2) f →
        (∀ k ≤ m, ∀ v : List (Fin 3 × Fin 3), v.length ≤ L + 2 * m →
          ∀ t ≥ a, ∀ y : UnitSphere,
            |iteratedDerivWithin k
              (fun s ↦ scaledSphereWord J v (fun z ↦ f s (z : Space)) y) (Ici a) t| ≤
              M * D₁ ^ (8 * j) * ((1 + t / D₁ ^ 2) ^ (h + 2))⁻¹) →
        let U := angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a f
        ∃ G : ℝ × Space → ℝ, ContDiffOn ℝ ∞ G (Ici a ×ˢ (univ : Set Space)) ∧
          (∀ t ≥ a, ∀ y : UnitSphere, G (t, y) = U t y) ∧
          ∀ w : List (Fin 3 × Fin 3), w.length ≤ L → ∀ t ≥ a, ∀ y : UnitSphere,
            |scaledSphereWord J w (fun z ↦ iteratedDerivWithin m (fun s ↦ U s z) (Ici a) t) y| ≤
              C * M * D₁ ^ (8 * j + 2) * ((1 + t / D₁ ^ 2) ^ h)⁻¹ := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_iteratedDerivWithin_scaledSphereWord_angularHeatInverse_le m h
  refine ⟨C, hC, ?_⟩
  intro j L M J D₁ a f hJ hD ha hf hdec hsource
  dsimp only
  have hJ₀ := zero_lt_one.trans_le hJ
  have hb : 1 ≤ D₁ ^ 2 := one_le_pow₀ hD
  obtain ⟨G, hG, he⟩ := exists_contDiffOn_angularHeatInverse_joint_extension
    hf hJ₀ ha hb (zero_lt_one.trans_le hb) le_rfl hdec
  refine ⟨G, hG, he, fun w hw t ht y ↦ ?_⟩
  rw [scaledSphereWord_iteratedDerivWithin_comm hG he m w ht y]
  have hjet := hbound hf hJ₀ ha hb le_rfl hdec ht w
    (fun k hk v hv s hs z ↦ hsource k hk v (hv.trans (Nat.add_le_add_right hw _)) s hs z) y
  simpa only [pow_add, mul_assoc] using hjet

/-- The actual adjusted heat solution has a single smooth initial inverse
representative and a single smooth ambient extension that work for all jet
orders. At time order zero the estimate costs `D₁²`; at positive time
orders the scale factor is one. For time order `m` and words of length at
most `L`, the scale-one source budget is time order `m`, word length
`L + 2 * max 1 m`, and decay exponent `h + 2`. The datum `F` needs
words through length `L + 2 * (m - 1)`. -/
theorem exists_uniform_angularHeatAdjusted_jets :
    ∃ C : ℕ → ℕ → ℝ, (∀ m h, 0 ≤ C m h) ∧
      ∀ {J D₁ a : ℝ} {f : ℝ → Space → ℝ} {F : Space → ℝ},
        1 ≤ J → 1 ≤ D₁ → 0 ≤ a → a ≤ 1 →
        ContDiff ℝ ∞ (uncurry f) → ContDiff ℝ ∞ F → HasScaledSphereSourceDecay J a 1 f →
        ∃ Uₐ : Space → ℝ, ContDiff ℝ ∞ Uₐ ∧
          (∀ y : UnitSphere, Uₐ (y : Space) = angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a f a y) ∧
          let H := angularHeatAdjusted J D₁ a f F Uₐ
          ∃ G : ℝ × Space → ℝ, ContDiffOn ℝ ∞ G (Ici a ×ˢ (univ : Set Space)) ∧
            (∀ t ≥ a, ∀ y : UnitSphere, G (t, y) = H t y) ∧
            ∀ (m L h : ℕ) (M : ℝ), 0 ≤ M →
              (∀ v : List (Fin 3 × Fin 3), v.length ≤ L + 2 * (m - 1) → ∀ y : UnitSphere,
                |scaledSphereWord J v (fun z ↦ F (z : Space)) y| ≤ M) →
              (∀ k ≤ m, ∀ v : List (Fin 3 × Fin 3), v.length ≤ L + 2 * max 1 m →
                ∀ t ≥ a, ∀ y : UnitSphere,
                  |iteratedDerivWithin k
                    (fun s ↦ scaledSphereWord J v (fun z ↦ f s (z : Space)) y) (Ici a) t| ≤
                    M * ((1 + t) ^ (h + 2))⁻¹) →
              ∀ w : List (Fin 3 × Fin 3), w.length ≤ L → ∀ t ≥ a, ∀ y : UnitSphere,
                |scaledSphereWord J w
                  (fun z ↦ iteratedDerivWithin m (fun s ↦ H s z) (Ici a) t) y| ≤
                  C m h * M * (if m = 0 then D₁ ^ 2 else 1) * ((1 + t / D₁ ^ 2) ^ h)⁻¹ := by
  choose C₀ hC₀ hzero using exists_angularHeatAdjusted_word_decay
  choose Cpos hCpos hsucc using exists_abs_iteratedDerivWithin_succ_scaledSphereWord_angularHeatAdjusted_le
  refine ⟨fun m h ↦ Nat.casesOn m (C₀ h) (fun n ↦ Cpos n h), ?_, ?_⟩
  · intro m h
    cases m with
    | zero => exact hC₀ h
    | succ n => exact hCpos n h
  intro J D₁ a f F hJ hD ha ha₁ hf hF hdec
  have hJ₀ := zero_lt_one.trans_le hJ
  have hb : 1 ≤ D₁ ^ 2 := one_le_pow₀ hD
  obtain ⟨Uₐ, hUₐ, hext⟩ := exists_contDiff_angularHeatInverse_initial_extension hf hJ₀ ha hb hdec
  obtain ⟨G, hG, he⟩ :=
    exists_contDiffOn_angularHeatAdjusted_joint_extension hf hF hUₐ hJ₀ ha hb zero_lt_one hb hdec
  refine ⟨Uₐ, hUₐ, hext, G, hG, he, ?_⟩
  intro m L h M hM htarget hsource w hw t ht y
  rw [scaledSphereWord_iteratedDerivWithin_comm hG he m w ht y]
  have hFword (v : List (Fin 3 × Fin 3)) (hv : v.length ≤ L + 2 * (m - 1)) (z : UnitSphere) :
      |scaledAngularWord J v F (z : Space)| ≤ M := by
    simpa only [scaledSphereWord_restrict J v hF] using htarget v hv z
  cases m with
  | zero =>
    have hfword (v : List (Fin 3 × Fin 3)) (hv : v.length ≤ w.length + 2)
        (s : ℝ) (hs : a ≤ s) (z : UnitSphere) :
        |scaledAngularWord J v (f s) (z : Space)| ≤ M * ((1 + s) ^ (h + 2))⁻¹ := by
      have hslice : ContDiff ℝ ∞ (f s) := hf.comp (contDiff_const.prodMk contDiff_id)
      simpa only [iteratedDerivWithin_zero, scaledSphereWord_restrict J v hslice] using
        hsource 0 le_rfl v (by omega) s hs z
    simp only [iteratedDerivWithin_zero, ite_true]
    change _ ≤ C₀ h * M * D₁ ^ 2 * ((1 + t / D₁ ^ 2) ^ h)⁻¹
    exact ((hzero h hf hF hUₐ hJ₀ ha ha₁ hb hM hdec hext w
      (hFword w (by omega)) hfword t ht y).1).trans_eq (by ac_rfl)
  | succ n =>
    simp only [Nat.succ_ne_zero, ite_false, mul_one]
    exact hsucc n h hf hF hUₐ hJ₀ ha ha₁ hb hdec hext w
      (fun v hv ↦ hFword v (by omega))
      (fun k hk v hv ↦ hsource k hk v (by omega)) t ht y

end NLW
