module

public import NLW.Angular.FirstOrderUniform
public import NLW.Angular.InwardRealization

import NLW.Angular.UniformCharacteristics
import NLW.Angular.InverseLabelJets
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import NLW.Angular.UniformLineFourier
import NLW.Angular.IncidentComposition
import NLW.Angular.FirstInwardCancellation
import Mathlib.Tactic.Ring
import NLW.Angular.JetProducts
import NLW.Angular.UniformHeatJets
import NLW.Angular.HeatIntrinsic
import NLW.Angular.ResonantDefect
import NLW.Angular.EnvelopeWords

/-! # Uniform first inward jets for physical packet data -/

public section

open Set
open scoped BigOperators ContDiff

namespace NLW

open SlowProfile

noncomputable section

private abbrev WavePoint := ℝ × (ℝ × ℝ) × ℝ

private theorem norm_mul_jetWithin_le {s : Set WavePoint} {f g : WavePoint → ℝ}
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) (hs : UniqueDiffOn ℝ s)
    {x : WavePoint} (hx : x ∈ s) (m : ℕ) (U V : ℕ → ℝ) {w : ℝ}
    (hU : ∀ k, 0 ≤ U k)
    (hF : ∀ k, ‖iteratedFDerivWithin ℝ k f s x‖ ≤ U k)
    (hG : ∀ k, ‖iteratedFDerivWithin ℝ k g s x‖ ≤ V k * w) :
    ‖iteratedFDerivWithin ℝ m (fun y => f y * g y) s x‖ ≤
      (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (U k * V (m - k))) * w := by
  refine (norm_iteratedFDerivWithin_mul_le hf hg hs hx (by simp)).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k _
  calc
    _ ≤ (m.choose k : ℝ) * (U k * (V (m - k) * w)) := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact mul_le_mul (hF k) (hG (m - k)) (norm_nonneg _) (hU k)
    _ = _ := by simp only [mul_assoc]

private theorem norm_clm_comp_jet_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : WavePoint →L[ℝ] F) {f : F → ℝ} (hf : ContDiff ℝ ∞ f) (j : ℕ) (y : WavePoint) :
    ‖iteratedFDeriv ℝ j (f ∘ P) y‖ ≤ ‖iteratedFDeriv ℝ j f (P y)‖ * ‖P‖ ^ j := by
  rw [P.iteratedFDeriv_comp_right hf y (by simp)]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (iteratedFDeriv ℝ j f (P y)).norm_compContinuousLinearMap_le (fun _ => P)

private theorem norm_wave_amplitude_jet_le (Y : WavePoint →L[ℝ] ℝ × ℝ)
    (Θ : WavePoint →L[ℝ] ℝ) {A : ℝ × ℝ → ℝ} (hA : ContDiff ℝ ∞ A)
    (B : ℕ → ℝ) (hB : ∀ m, 0 ≤ B m)
    (hAjet : ∀ m y, ‖iteratedFDeriv ℝ m A y‖ ≤ B m) (k : ℕ) (y : WavePoint) :
    ‖iteratedFDeriv ℝ k (fun q : WavePoint => A (Y q) * Real.cos (Θ q)) y‖ ≤
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (B j * ‖Y‖ ^ j * ‖Θ‖ ^ (k - j)) := by
  have hY (j : ℕ) : ‖iteratedFDeriv ℝ j (A ∘ Y) y‖ ≤ B j * ‖Y‖ ^ j :=
    (norm_clm_comp_jet_le Y hA j y).trans (mul_le_mul_of_nonneg_right (hAjet j _) (pow_nonneg (norm_nonneg _) _))
  have hΘ (j : ℕ) : ‖iteratedFDeriv ℝ j (Real.cos ∘ Θ) y‖ ≤ ‖Θ‖ ^ j := by
    refine (norm_clm_comp_jet_le Θ Real.contDiff_cos j y).trans ?_
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg Θ) j) (Real.abs_iteratedDeriv_cos_le_one j _)
  have he := norm_mul_jetWithin_le (f := A ∘ Y) (g := Real.cos ∘ Θ)
    (hA.comp Y.contDiff).contDiffOn (Real.contDiff_cos.comp Θ.contDiff).contDiffOn
    uniqueDiffOn_univ (mem_univ y) k (fun j => B j * ‖Y‖ ^ j) (fun j => ‖Θ‖ ^ j)
    (w := 1) (fun j => mul_nonneg (hB j) (pow_nonneg (norm_nonneg _) _))
    (fun j => by rw [iteratedFDerivWithin_univ]; exact hY j)
    (fun j => by rw [iteratedFDerivWithin_univ, mul_one]; exact hΘ j)
  simpa only [iteratedFDerivWithin_univ, mul_one, Function.comp_apply] using he

private theorem exists_uniform_burgWave_jet {b ν : ℝ} (hb : 0 < b) (v : ℝ × ℝ)
    (B : ℕ → ℝ) (hB : ∀ m, 0 ≤ B m) :
    ∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧
      ∀ a (A : ℝ × ℝ → ℝ), 1 / 2 ≤ a → ContDiff ℝ ∞ A →
        (∀ m y, ‖iteratedFDeriv ℝ m A y‖ ≤ B m) →
        (∀ t ≥ a, ∀ y, |ν * A y * burgIntegral b t| ≤ 1 / 4) →
        ∀ m (x : WavePoint) (_hx : a ≤ x.1),
          ‖iteratedFDerivWithin ℝ m (burgWave b ν v A)
            (Ici a ×ˢ (univ : Set ((ℝ × ℝ) × ℝ))) x‖ ≤
              C m * Real.exp (-b * (x.1 - 1)) := by
  let T : WavePoint →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ((ℝ × ℝ) × ℝ)
  let Y : WavePoint →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ((ℝ × ℝ) × ℝ))
  let Θ : WavePoint →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ((ℝ × ℝ) × ℝ))
  let E (m : ℕ) := b ^ m * ‖T‖ ^ m
  let U (m : ℕ) := ∑ k ∈ Finset.range (m + 1),
    (m.choose k : ℝ) * (B k * ‖Y‖ ^ k * ‖Θ‖ ^ (m - k))
  have hE (m : ℕ) : 0 ≤ E m := by dsimp [E]; positivity
  have hU (m : ℕ) : 0 ≤ U m := Finset.sum_nonneg fun k _ =>
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (hB k) (pow_nonneg (norm_nonneg _) _)) (pow_nonneg (norm_nonneg _) _))
  choose V hV hVjet using fun m : ℕ =>
    exists_uniform_bound_iteratedFDerivWithin_burgCharacteristicLabel_with_time
      (n := ν) hb v B (m + 1) (Nat.succ_pos m)
  let D (m : ℕ) := 1 + ∑ k ∈ Finset.range m, V k
  have hD (m : ℕ) : 1 ≤ D m :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => hV k)
  let K (m : ℕ) := (m.factorial : ℝ) * (∑ i ∈ Finset.range (m + 1), U i) * D m ^ m
  have hK (m : ℕ) : 0 ≤ K m := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun k _ => hU k))
    (pow_nonneg (zero_le_one.trans (hD m)) _)
  refine ⟨fun m => ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (K k * E (m - k)),
    fun m => Finset.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hK k) (hE _)), ?_⟩
  intro a A ha hA hAjet hquarter m x hx
  let s := Ici a ×ˢ (univ : Set ((ℝ × ℝ) × ℝ))
  have hs : UniqueDiffOn ℝ s := (uniqueDiffOn_Ici a).prod uniqueDiffOn_univ
  let L := fun q : WavePoint => (q.1, burgCharacteristicLabel b ν v A q)
  have hL : ContDiffOn ℝ ∞ L s :=
    (contDiffOn_burgCharacteristicLabel_with_time hA
      (fun q hq => (hquarter q.1 hq _).trans_lt (by norm_num)))
  let u := fun q : WavePoint => A (Y q) * Real.cos (Θ q)
  have hu : ContDiff ℝ ∞ u := (hA.comp Y.contDiff).mul (Real.contDiff_cos.comp Θ.contDiff)
  have hujet (k : ℕ) (y : WavePoint) : ‖iteratedFDeriv ℝ k u y‖ ≤ U k :=
    norm_wave_amplitude_jet_le Y Θ hA B hB hAjet k y
  have hcomp (k : ℕ) : ‖iteratedFDerivWithin ℝ k (u ∘ L) s x‖ ≤ K k := by
    apply norm_iteratedFDerivWithin_comp_le hu.contDiffOn hL (by simp)
      uniqueDiffOn_univ hs (mapsTo_univ L s) ⟨hx, mem_univ _⟩
    · intro i hi
      rw [iteratedFDerivWithin_univ]
      exact (hujet i (L x)).trans (Finset.single_le_sum (fun j _ => hU j)
        (Finset.mem_range_succ_iff.mpr hi))
    · intro i hi hik
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      refine (hVjet j a A ha hA hAjet hquarter x ⟨hx, mem_univ _⟩).trans ?_
      calc
        V j ≤ ∑ l ∈ Finset.range k, V l :=
          Finset.single_le_sum (fun l _ => hV l) (Finset.mem_range.mpr (by omega))
        _ ≤ D k := le_add_of_nonneg_left zero_le_one
        _ ≤ D k ^ (j + 1) := by
          rw [pow_succ]
          exact le_mul_of_one_le_left (zero_le_one.trans (hD k)) (one_le_pow₀ (hD k))
  let e := fun q : WavePoint => Real.exp (-b * (T q - 1))
  have he : ContDiff ℝ ∞ e := (contDiff_const.mul (T.contDiff.sub contDiff_const)).exp
  have hejet (k : ℕ) : ‖iteratedFDerivWithin ℝ k e s x‖ ≤ E k * e x := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hs (he.contDiffAt.of_le (by simp)) ⟨hx, mem_univ _⟩]
    exact norm_iteratedFDeriv_incident_exp_comp_le T hb k x
  change ‖iteratedFDerivWithin ℝ m (fun q => (u ∘ L) q * e q) s x‖ ≤ _
  exact norm_mul_jetWithin_le (hu.contDiffOn.comp hL (mapsTo_univ L s)) he.contDiffOn hs
    ⟨hx, mem_univ _⟩ m K E hK hcomp hejet

private theorem exists_weighted_exp_bound {b : ℝ} (hb : 0 < b) (l : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ t ≥ 1 / 2, (1 + |t|) ^ l * Real.exp (-b * (t - 1)) ≤ C := by
  let K := Real.exp (b / 2) * (l.factorial : ℝ) / (b / 2) ^ l
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨max (2 ^ l * Real.exp b) (2 ^ l * K), (by positivity : 0 ≤ 2 ^ l * Real.exp b) |>.trans
    (le_max_left _ _), fun t ht => ?_⟩
  have ht₀ : 0 ≤ t := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans ht
  rw [abs_of_nonneg ht₀]
  by_cases h : t ≤ 1
  · apply le_trans _ (le_max_left _ _)
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _)
      (Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hb.le ht₀])) (Real.exp_pos _).le (by positivity)
  · have ht₁ := le_of_not_ge h
    apply le_trans _ (le_max_right _ _)
    have hpart := pow_mul_abs_iteratedDeriv_incident_exp_le hb ht₁ 0 l
    simp only [iteratedDeriv_zero, abs_of_pos (Real.exp_pos _), pow_zero, one_mul] at hpart
    calc
      _ ≤ (2 * t) ^ l * Real.exp (-b * (t - 1)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) (Real.exp_pos _).le
      _ = 2 ^ l * (t ^ l * Real.exp (-b * (t - 1))) := by rw [mul_pow, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hpart.trans
        (mul_le_of_le_one_right hK (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (half_pos hb).le) (sub_nonneg.mpr ht₁))))) (by positivity)

private theorem exists_uniform_incident_line_jet {N Λ : ℕ} (A : IncidentLabels N Λ)
    (k : AngularIndex N) (hb : 0 < angularDamping N Λ k) (B : ℕ → ℝ) (hB : ∀ m, 0 ≤ B m)
    (l n j : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ a (lam : ℝ × ℝ → ℝ), 1 / 2 ≤ a →
      ContDiff ℝ ∞ (incidentAmplitude N Λ lam) →
      (∀ m y, ‖iteratedFDeriv ℝ m (incidentAmplitude N Λ lam) y‖ ≤ B m) →
      (∀ t ≥ a, ∀ y, |angularTemporal N k * incidentAmplitude N Λ lam y *
        burgIntegral (angularDamping N Λ k) t| ≤ 1 / 4) →
      ∀ z : profileDomain a,
        (1 + |z.val.1|) ^ l * profileJetSeminorm a
          (fun x => incidentLineCoefficients A k (incidentWave N Λ lam k) x.1 x.2
            (angularOffset N k)) n j z ≤ C := by
  obtain ⟨K, hK, hjet⟩ := exists_uniform_burgWave_jet (ν := angularTemporal N k) hb
    (incidentVelocity N Λ k) B hB
  obtain ⟨E, hE, hexp⟩ := exists_weighted_exp_bound hb l
  let C := latticeWeight (A.q k) ^ j *
    max (K n * E) (2 ^ (j + 2) * ((1 : ℝ) ^ (j + 2) * (K (n + (j + 2)) * E))) *
    lineFourierSummationConstant
  have hC : 0 ≤ C := mul_nonneg
    (mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_lattice_weight _)) _)
      ((mul_nonneg (hK n) hE).trans (le_max_left _ _))) (tsum_nonneg fun _ => by positivity)
  refine ⟨C, hC, ?_⟩
  intro a lam ha hlam hjets hquarter z
  let e := LinearIsometryEquiv.prodAssoc ℝ ℝ (ℝ × ℝ) ℝ
  let g := incidentWave N Λ lam k ∘ e
  let s := Ici a ×ˢ (univ : Set ((ℝ × ℝ) × ℝ))
  have hs : UniqueDiffOn ℝ s := (uniqueDiffOn_Ici a).prod uniqueDiffOn_univ
  have hpre : e ⁻¹' s = profileDomain a ×ˢ (univ : Set ℝ) := by
    ext x
    exact ⟨fun hx => ⟨⟨hx.1, trivial⟩, trivial⟩, fun hx => ⟨hx.1.1, trivial⟩⟩
  have hg : ContDiffOn ℝ ∞ g (profileDomain a ×ˢ univ) := by
    rw [← hpre]
    apply ContDiffOn.comp _ e.contDiff.contDiffOn (mapsTo_preimage e s)
    intro x hx
    exact (contDiffAt_burgWave hlam
      ((hquarter x.1 hx.1 _).trans_lt (by norm_num))).contDiffWithinAt
  have hper (y : ProfilePoint) (hy : y ∈ profileDomain a) :
      Function.Periodic (fun t => g (y, t)) (2 * Real.pi) :=
    by
      change Function.Periodic (fun t => burgWave (angularDamping N Λ k) (angularTemporal N k)
        (incidentVelocity N Λ k) (incidentAmplitude N Λ lam) (y.1, y.2, t)) _
      exact periodic_burgWave ((hquarter y.1 hy.1 _).trans_lt (by norm_num))
  let W := (1 + |z.val.1|) ^ l
  have hW : 0 < W := by dsimp [W]; positivity
  have hmix (m : ℕ) (t : ℝ) (v : Fin n → ProfilePoint) :
      W * ‖lineMixedJet a g n m z v t‖ ≤ K (n + m) * E * ∏ i, ‖v i‖ := by
    have hh := norm_lineMixedJet_le_joint hg n m z.property v t
    have hnorm : ‖iteratedFDerivWithin ℝ (n + m) g (profileDomain a ×ˢ univ)
        ((z : ProfilePoint), t)‖ ≤ K (n + m) *
          Real.exp (-angularDamping N Λ k * (z.val.1 - 1)) := by
      rw [← hpre, e.norm_iteratedFDerivWithin_comp_right _ hs
        (x := ((z : ProfilePoint), t)) ⟨z.property.1, mem_univ _⟩]
      exact hjet a _ ha hlam hjets hquarter _ _ z.property.1
    calc
      _ ≤ W * ((K (n + m) * Real.exp (-angularDamping N Λ k * (z.val.1 - 1))) *
          ∏ i, ‖v i‖) :=
        mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_right hnorm
          (Finset.prod_nonneg fun i _ => norm_nonneg (v i)))) hW.le
      _ = K (n + m) * (W * Real.exp (-angularDamping N Λ k * (z.val.1 - 1))) *
          ∏ i, ‖v i‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hexp _ (ha.trans z.property.1)) (hK _))
        (Finset.prod_nonneg fun i _ => norm_nonneg (v i))
  have h := (profileJetSeminorm_covered_line_le_of_mixed_bounds (A.angular_ne_zero k)
    (M := 1) (N := 1) Real.two_pi_pos (by simp) (angularOffset N k) hg hper n j z.property
    hW (mul_nonneg (hK n) hE)
    (fun t _ v => by simpa only [Nat.add_zero] using hmix 0 t v)
    (fun t _ v => hmix (j + 2) t v)).2
  change W * profileJetSeminorm a _ n j z ≤ C
  have hfun : coveredLineCoefficients (A.q k) 1 (angularOffset N k)
      (fun x => g ((x.1, x.2.1), x.2.2)) =
      (fun x => incidentLineCoefficients A k (incidentWave N Λ lam k) x.1 x.2
        (angularOffset N k)) := by
    funext x q
    simp only [coveredLineCoefficients, incidentLineCoefficients, Nat.cast_one, one_mul]
    rfl
  rw [hfun] at h
  simpa only [C, Nat.cast_one] using h

/-- For fixed labels and common bounds on amplitude jets, the actual incident
velocity has common lattice and time weighted jets on every closed quarter slab. -/
theorem exists_uniform_jetSeminorm_incident_qIn {ι : Type*} {a : ι → ℝ} {N Λ : ℕ}
    (hN : 0 < N) (hΛ : 4 ≤ Λ) {lam : ι → ℝ × ℝ → ℝ}
    (p : ∀ i, InitialProfile (a i) (incidentLabels hN hΛ) (lam i))
    (ha : ∀ i, 1 / 2 ≤ a i) (hlam : ∀ i, ContDiff ℝ ∞ (lam i))
    (B : ℕ → ℝ) (hB : ∀ m, 0 ≤ B m)
    (hAmp : ∀ i m y, ‖iteratedFDeriv ℝ m (incidentAmplitude N Λ (lam i)) y‖ ≤ B m)
    (hquarter : ∀ i (k : AngularIndex N), ∀ t ≥ a i, ∀ y,
      |angularTemporal N k * incidentAmplitude N Λ (lam i) y *
        burgIntegral (angularDamping N Λ k) t| ≤ 1 / 4)
    (l n j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i (z : profileDomain (a i)),
      (p i).qIn.jetSeminorm n j z ≤ C * (1 + |z.val.1|) ^ (-(l : ℤ)) := by
  let A := incidentLabels hN hΛ
  have hΛr : (0 : ℝ) < Λ := Nat.cast_pos.mpr (zero_lt_four.trans_le hΛ)
  have hb (k : AngularIndex N) : 0 < angularDamping N Λ k :=
    (div_pos (pow_pos hΛr 2) (by norm_num)).trans_le
      (angular_damping_bounds (Nat.one_le_iff_ne_zero.mpr hN.ne') Λ k).1
  choose C hC hbound using fun k => exists_uniform_incident_line_jet A k (hb k) B hB l n j
  refine ⟨∑ k, C k, Finset.sum_nonneg (fun k _ => hC k), ?_⟩
  intro i z
  let amp := incidentAmplitude N Λ (lam i)
  have hamp : ContDiff ℝ ∞ amp := (contDiff_const.mul (hlam i)).div_const _
  let f (k : AngularIndex N) (x : ProfilePoint) :=
    incidentLineCoefficients A k (incidentWave N Λ (lam i) k) x.1 x.2 (angularOffset N k)
  have hf (k : AngularIndex N) : RapidProfile (a i) univ (f k) :=
    rapid_profile_burgWave_line (A.angular_ne_zero k) (hb k) hamp (subset_univ _)
      (fun m => ⟨B m, hB m, hAmp i m⟩) (fun x hx => hquarter i k x.1 hx.1 _)
  let F (k : AngularIndex N) := ofRapid (f k) (hf k)
  have heq : (p i).qIn = ∑ k, F k := by
    apply SlowProfile.ext
    intro x q
    rw [(p i).qIn_apply, incidentCoefficients]
    let φ : RapidSeries →+ ℂ :=
      ⟨⟨fun r => r q, RapidSeries.zero_apply q⟩, fun r s => RapidSeries.add_apply r s q⟩
    change _ = φ (eval x (∑ k, F k))
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    exact (ofRapid_apply (f k) (hf k) x q).symm
  rw [heq]
  apply (jetSeminorm_sum_le Finset.univ F n j z).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k _
  rw [jetSeminorm_eq_of_representative (F k) (f k) (fun x q => (ofRapid_apply _ _ x q).symm)]
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  rw [mul_comm]
  exact hbound k (a i) (lam i) (ha i) hamp (hAmp i) (hquarter i k) z


private theorem inward_oscillatory_heat_source_two {N Λ : ℕ} {a ℓ : ℝ}
    {A : IncidentLabels N Λ} {lam : ℝ × ℝ → ℝ} (p : InitialProfile a A lam)
    (c : ℕ → ℝ) (F : ℕ → SlowProfile a) (hF : F 0 = p.F0)
    (H : ℕ → ProfilePoint → ℂ) (hH : ∀ j, ContDiffOn ℝ ∞ (H j) (profileDomain a))
    (z : profileDomain a) :
    inwardOscillatoryHeatSource A.P A.d Λ c ℓ F H hH 2 z =
      kappaDerivation a (kappa a ^ 2 * p.qIn ^ 2) z 0 / 4 := by
  let D := inwardProfileOperators a A.P A.d Λ
  let Gb := radialPotentialCoeff a c ℓ
  let H₀ := fun j => zeroMode (H j) (hH j)
  let R := profileVelocity D F H₀ Gb
  let Rb := profileVelocity D 0 H₀ Gb
  have hR₀ : truncateProfile 2 R 0 = 0 := by simp [truncateProfile, R, profileVelocity]
  have hRb₀ : truncateProfile 2 Rb 0 = 0 := by simp [truncateProfile, Rb, profileVelocity]
  have hR₁ : truncateProfile 2 R 1 = p.qIn := by
    rw [show truncateProfile 2 R 1 = R 1 by simp [truncateProfile],
      show R 1 = 2 * D.fast (F 0) from profileVelocity_one D F H₀ Gb, hF]
    exact p.two_mul_fastAxialDerivation_F0
  have hRb₁ : truncateProfile 2 Rb 1 = 0 := by
    rw [show truncateProfile 2 Rb 1 = Rb 1 by simp [truncateProfile],
      show Rb 1 = 2 * D.fast ((0 : ℕ → SlowProfile a) 0) from profileVelocity_one D 0 H₀ Gb]
    simp
  change inwardJointHeatSource 2 R Rb z = _
  rw [inwardJointHeatSource, logCoeff_two _ _ hR₀, logCoeff_two _ _ hRb₀, hR₁, hRb₁]
  simp only [mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, mul_pow]
  rw [← Algebra.smul_def, Derivation.map_smul]
  let u := kappaDerivation a (kappa a ^ 2 * p.qIn ^ 2)
  change SlowProfile.eval z ((1 / 2 : ℚ) • u) 0 / 2 = SlowProfile.eval z u 0 / 4
  rw [map_smul, RapidSeries.rat_smul_apply]
  push_cast
  ring

private theorem first_source_eq_of_incident_mean_deriv
    {N Λ : ℕ} {a : ℝ} {labels : IncidentLabels N Λ} {lam : ℝ × ℝ → ℝ}
    (P : InitialProfile a labels lam) (y : ℝ × ℝ) {G : ℝ → ℝ} (hG : Continuous G)
    (heq : ∀ s > a, G s = (1 / 4) * deriv (fun t ↦ t ^ 2 *
      angularMean (fun θ ↦ NLW.qIn N Λ lam t y θ 0 ^ 2)) s)
    (t : ℝ) (ht : a ≤ t) :
    (G t : ℂ) = kappaDerivation a (kappa a ^ 2 * P.qIn ^ 2)
      ⟨(t, y), ht, mem_univ _⟩ 0 / 4 := by
  let v := kappaDerivation a (kappa a ^ 2 * P.qIn ^ 2)
  let V (s : ℝ) := v.representative (s, y) 0 / 4
  have hV : ContinuousOn V (Ici a) := by
    apply ContinuousOn.div_const
    exact (v.locallyRapid_representative.contDiffOn 0).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn
      (show MapsTo (fun s : ℝ ↦ (s, y)) (Ici a) (profileDomain a) from
        fun s hs ↦ ⟨hs, mem_univ _⟩)
  have hzero (s : ℝ) (hs : s ∈ Ioi a) : (G s : ℂ) - V s = 0 := by
    let z : profileDomain a := ⟨(s, y), hs.le, mem_univ _⟩
    have hmem : Ici a ∈ nhds s := Filter.mem_of_superset (Ioi_mem_nhds hs) Ioi_subset_Ici_self
    change (G s : ℂ) - v.representative z 0 / 4 = 0
    rw [v.representative_apply z, P.kappaDerivation_incident_square_apply_zero z 0,
      derivWithin_of_mem_nhds hmem, heq s hs]
    push_cast
    ring
  have hc : ContinuousWithinAt (fun s ↦ (G s : ℂ) - V s) (Ioi a) t :=
    (((Complex.ofRealCLM.continuous.comp hG).continuousOn.sub hV) t ht).mono Ioi_subset_Ici_self
  have hclosure : t ∈ closure (Ioi a) := by rwa [closure_Ioi]
  have hh : (G t : ℂ) - V t = 0 := hc.eq_const_of_mem_closure hclosure hzero
  change (G t : ℂ) - V t = 0 at hh
  let z : profileDomain a := ⟨(t, y), ht, mem_univ _⟩
  change (G t : ℂ) = v z 0 / 4
  rw [← v.representative_apply z]
  exact sub_eq_zero.mp hh

private theorem inward_slow_heat_source_two {Y : Type*} (a : ℝ)
    (c : ℕ → ℝ) (ℓ : ℝ) (H : ℕ → ℝ × Y → ℂ) (t : ℝ) (y : Y) :
    inwardSlowHeatSource a c ℓ H 2 t y = 0 := by
  have htr (u : ℝ) :
      truncateProfile 2 (fun j => inwardScalarSlowVelocity a c ℓ H j u y) =
        truncateProfile 2 (fun j => (radialProfileVelocity c ℓ u j : ℂ)) := by
    funext j
    by_cases hj : j < 2
    · simp [truncateProfile, inwardScalarSlowVelocity, hj, Nat.not_le_of_gt hj]
    · simp [truncateProfile, hj]
  simp only [inwardSlowHeatSource, htr, sub_self]
  change derivWithin (Function.const ℝ (0 : ℂ)) (Ici a) t / 2 = 0
  simp only [derivWithin_const, Pi.zero_apply, zero_div]

private theorem first_heat_source_eq_taper_mul {N Λ : ℕ} {J D : ℝ}
    (lam : ℝ × ℝ → ℝ) (q : UnitSphere) (hJ : 1 ≤ J) (hD : 1 ≤ D) (t : ℝ) (y : UnitSphere) :
    firstHeatSource N Λ lam q hJ hD t y =
      inwardPacketTaper q (first_heat_inner_pos hJ hD) (first_heat_radii_lt hJ hD) y *
        projectedIncidentSource N Λ lam q J t y := by
  rw [firstHeatSource, chartTaperedSource, inwardPacketTaper]

private theorem projected_source_eq_square_coeff {N Λ : ℕ} {J a : ℝ}
    {A : IncidentLabels N Λ} {lam : ℝ × ℝ → ℝ} (p : InitialProfile a A lam)
    (hlam : ContDiff ℝ ∞ lam) (q : UnitSphere)
    (hs : ∀ s > a, ∀ w,
      incidentHeatSource N Λ lam s w 0 =
        slowIncidentSource Finset.univ (fun _ => incidentAmplitude N Λ lam)
          (incidentVelocity N Λ) (angularDamping N Λ) s w)
    (t : Ici a) (y : UnitSphere) :
    (projectedIncidentSource N Λ lam q J t y : ℂ) =
      kappaDerivation a (kappa a ^ 2 * p.qIn ^ 2)
        ⟨(t, frameProjection q (J • (y : Space))), t.property, mem_univ _⟩ 0 / 4 := by
  let g : ℝ → Space → ℝ := projectedIncidentSource N Λ lam q J
  let w := frameProjection q (J • (y : Space))
  let line (s : ℝ) : ℝ × Space := (s, y)
  have hline : Continuous line := continuous_id.prodMk continuous_const
  have hg : ContDiff ℝ ∞ (Function.uncurry g) :=
    contDiff_projectedIncidentSource (N := N) (Λ := Λ) hlam q J
  have hG : Continuous (Function.uncurry g ∘ line) := hg.continuous.comp hline
  have htime (s : ℝ) (ht : a < s) : g s y = incidentHeatSource N Λ lam s w 0 :=
    (hs s ht w).symm
  change (g (t : ℝ) (y : Space) : ℂ) = _
  exact first_source_eq_of_incident_mean_deriv (G := fun s : ℝ => g s (y : Space))
    p w hG htime (t : ℝ) t.property

private theorem chart_source_two_eq_first {N Λ : ℕ} {J D a ℓ : ℝ}
    {A : IncidentLabels N Λ} {lam : ℝ × ℝ → ℝ} (p : InitialProfile a A lam)
    (hlam : ContDiff ℝ ∞ lam) (q : UnitSphere) (hJ : 1 ≤ J) (hD : 1 ≤ D)
    (c : ℕ → ℝ) (F : ℕ → SlowProfile a) (hF : F 0 = p.F0)
    (H : ℕ → ProfilePoint → ℂ) (hH : ∀ j, ContDiffOn ℝ ∞ (H j) (profileDomain a))
    (hs : ∀ s > a, ∀ w,
      incidentHeatSource N Λ lam s w 0 =
        slowIncidentSource Finset.univ (fun _ => incidentAmplitude N Λ lam)
          (incidentVelocity N Λ) (angularDamping N Λ) s w)
    (t : Ici a) (y : UnitSphere) :
    (inwardPacketTaper q (first_heat_inner_pos hJ hD) (first_heat_radii_lt hJ hD) y : ℂ) *
      inwardOscillatoryHeatSource A.P A.d Λ c ℓ F H hH 2
        ⟨(t, frameProjection q (J • (y : Space))), t.property, mem_univ _⟩ =
      (firstHeatSource N Λ lam q hJ hD t y : ℂ) := by
  let z : profileDomain a := ⟨(t, frameProjection q (J • (y : Space))), t.property, mem_univ _⟩
  have hsquare := inward_oscillatory_heat_source_two (ℓ := ℓ) p c F hF H hH z
  have hid := projected_source_eq_square_coeff (J := J) p hlam q hs t y
  rw [hsquare, ← hid, first_heat_source_eq_taper_mul, Complex.ofReal_mul]

private theorem packet_source_two_eq_global_first {N Λ : ℕ} {aStar J D d a ℓ : ℝ}
    {A : IncidentLabels N Λ} (P : InwardPacketData N Λ aStar J D d) (hD : 1 ≤ D)
    (p : ∀ i, InitialProfile a A (P.envelope i))
    (c : ℕ → ℝ) (F : Fin P.count → ℕ → SlowProfile a) (H : ℕ → InwardSmoothBackground a)
    (hF : ∀ i, F i 0 = (p i).F0)
    (hs : ∀ i (s : ℝ), a < s → ∀ w,
      incidentHeatSource N Λ (P.envelope i) s w 0 =
        slowIncidentSource Finset.univ (fun _ => incidentAmplitude N Λ (P.envelope i))
          (incidentVelocity N Λ) (angularDamping N Λ) s w)
    (t : Ici a) (y : UnitSphere) :
    InwardSmoothBackground.packetSource H A.P A.d Λ c ℓ F P.centers
      P.taper_pos P.taper_lt P.chart_pos P.chart_lt P.chart_inside 2 t y =
      (globalFirstHeatSource N Λ P.centers P.envelope P.radius_ge_one hD t y : ℂ) := by
  let V := fun j w => ((H j).value w : ℂ)
  let K := fun k j => inwardChartSlowPotential (P.centers k) J P.chart_pos P.chart_lt (V j)
  have hK (k : Fin P.count) (j : ℕ) : ContDiffOn ℝ ∞ (K k j) (profileDomain a) :=
    contDiffOn_inwardChartSlowPotential (P.centers k) P.chart_pos P.chart_lt P.chart_inside
      (Complex.ofRealCLM.contDiff.comp_contDiffOn (H j).smooth)
  let B := fun i => firstHeatSource N Λ (P.envelope i) (P.centers i) P.radius_ge_one hD t (y : Space)
  let T := fun i => (inwardPacketTaper (P.centers i) P.taper_pos P.taper_lt y : ℂ) *
    inwardOscillatoryHeatSource A.P A.d Λ c ℓ (F i) (K i) (hK i) 2
      ⟨(t, frameProjection (P.centers i) (J • (y : Space))), t.property, mem_univ _⟩
  change inwardSlowHeatSource a c ℓ (fun j (w : ℝ × UnitSphere) => V j (w.1, w.2)) 2 t y +
      ∑ i, T i = ((∑ i, B i : ℝ) : ℂ)
  rw [inward_slow_heat_source_two, zero_add, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact chart_source_two_eq_first (p i) (P.envelope_smooth i) (P.centers i) P.radius_ge_one
    hD c (F i) (hF i) (K i) (hK i) (hs i) t y


private theorem heatAdjusted_eq_on_slab {a J D₁ : ℝ} {f g : ℝ → Space → ℝ}
    {F U V : Space → ℝ} (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V)
    (he : ∀ t ≥ a, ∀ y : UnitSphere, f t y = g t y)
    (hUi : ∀ y : UnitSphere, U y = angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a f a y)
    (hVi : ∀ y : UnitSphere, V y = angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a g a y)
    (t : ℝ) (ht : a ≤ t) (y : UnitSphere) :
    angularHeatAdjusted J D₁ a f F U t y = angularHeatAdjusted J D₁ a g F V t y := by
  have h := angularHeatAdjusted_congr_initial_extension (f := f) (J := J) (D₁ := D₁)
    (a := a) (F := F) hU hV (fun z =>
      (hUi z).trans ((angularHeatInverse_congr_on_timeSlab he le_rfl z).trans (hVi z).symm))
  rw [h, angularHeatAdjusted, angularHeatAdjusted, angularHeatInverse_congr_on_timeSlab he ht y]

/-- On the actual positive inward packet stages, the first heat time derivative
has uniform chart jets. The bounds precede the shape and number of packets and
use the common plane-envelope and scaled correction bounds of the realization. -/
theorem exists_inwardPacketStage_first_heat_chart_jet_bound {N Λ : ℕ}
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) (B C : ℕ → ℝ)
    (hC : ∀ m, 0 ≤ C m) :
    let A := incidentLabels ((by decide : 0 < (56033280 : ℕ)).trans_le hN) hΛ
    ∃ a₀ ∈ Ico (0 : ℝ) 1, ∃ K : ℕ → ℕ → ℝ, (∀ n j, 0 ≤ K n j) ∧
      ∀ {aStar J D D₁ d a : ℝ}, a ∈ Icc a₀ 1 → 1 ≤ d → d ≤ D →
        120 * D ≤ D₁ → D₁ ≤ J →
        ∀ (P : InwardPacketData N Λ aStar J D d),
          (∀ i m y, ‖iteratedFDeriv ℝ m (P.envelope i) y‖ ≤ C m * (d⁻¹) ^ m) →
          (∀ m x, ‖iteratedFDeriv ℝ m (fun y => ((Λ : ℝ) ^ 2 * N) * P.correction y) x‖ ≤
            B m * ((d / J)⁻¹) ^ m) →
          ∀ {c M p F H}, 0 < M → InwardPacketStage (A := A) P (a := a) p c M F H D₁ →
            ∀ i n j (z : profileDomain a),
              (kappaDerivation a ((H 0).chart (P.centers i) P.chart_pos P.chart_lt
                P.chart_inside)).jetSeminorm n j z ≤ K n j := by
  intro A
  have hN₁ : 1 ≤ N := (by decide : 1 ≤ (56033280 : ℕ)).trans hN
  have hΛ₀ : 0 < Λ := zero_lt_four.trans_le hΛ
  have hΛr : (4 : ℝ) ≤ Λ := by exact_mod_cast hΛ
  have hscale : 1 ≤ (Λ : ℝ) ^ 2 * N :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ 4).trans hΛr))
      (Nat.one_le_cast.mpr hN₁)
  obtain ⟨δ, hδ, _, hdiag⟩ := exists_incident_heat_source_common_slab hN hΛ
  obtain ⟨T, hT, hsource⟩ := exists_globalFirstHeatSource_derivative_bounds hN₁ hΛ₀ C hC
  choose W hW hword using fun m => exists_bound_scaledSphereWord_of_iteratedFDeriv_const_mul B m
  obtain ⟨V, hV, hv⟩ := exists_uniform_angularHeatAdjusted_jets
  let U (n m : ℕ) := max (W (n + 2 * m)) (T (n + 2 * (m + 1)) (m + 1) 2)
  have hU (n m : ℕ) : 0 ≤ U n m := (hW _).trans (le_max_left _ _)
  let Q (n m : ℕ) := V (m + 1) 0 * U n m
  have hQ (n m : ℕ) : 0 ≤ Q n m := mul_nonneg (hV _ _) (hU _ _)
  choose K hK hchart using fun n j =>
    exists_uniform_jetSeminorm_kappaDerivation_first_heat_chart Q hQ n j
  let a₀ := max 0 (1 - δ)
  refine ⟨a₀, ⟨le_max_left _ _, max_lt zero_lt_one (sub_lt_self 1 hδ)⟩, K, hK, ?_⟩
  intro aStar J D D₁ d a ha hd hdD hDD₁ hD₁J P henv hcorr c M p F H hM hstage i n j z
  have hD : 1 ≤ D := hd.trans hdD
  have hD₁ : 1 ≤ D₁ := by linarith only [hD, hDD₁]
  have hJ : 12 * D ≤ J := by linarith only [hD, hDD₁, hD₁J]
  have ha₀ : 0 ≤ a := (le_max_left _ _).trans ha.1
  have hδa : 1 - δ ≤ a := (le_max_right _ _).trans ha.1
  let g := globalFirstHeatSource N Λ P.centers P.envelope P.radius_ge_one hD
  have hg : ContDiff ℝ ∞ (Function.uncurry g) :=
    contDiff_globalFirstHeatSource P.envelope_smooth P.radius_ge_one hD
  have henv' (i : Fin P.count) (m : ℕ) (y : ℝ × ℝ) :
      ‖iteratedFDeriv ℝ m (P.envelope i) y‖ ≤ C m :=
    (henv i m y).trans (mul_le_of_le_one_right (hC m)
      (pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans hd)) (inv_le_one_of_one_le₀ hd)))
  have hgJet := hsource P.geometry P.radius_ge_one hD P.envelope_smooth henv' a ha₀
  obtain ⟨f, _, _, hmatch, hrule, _⟩ := hstage.heat 0 hM
  have heq (t : ℝ) (ht : a ≤ t) (y : UnitSphere) : f t y = g t y := by
    apply Complex.ofReal_injective
    refine (hmatch ⟨t, ht⟩ y).trans
      (packet_source_two_eq_global_first P hD p c F H (fun k => (hstage.defect k).leading)
        (fun k s hs x => ?_) ⟨t, ht⟩ y)
    exact ((hdiag (P.envelope k) (P.envelope_smooth k) (P.envelope_range k)).1 (s, x) 0
      (hδa.trans hs.le)).1
  have hdec : HasScaledSphereSourceDecay J a 1 g := by
    intro w l
    refine ⟨T w.length 0 l, hT _ _ _, fun t ht y => ?_⟩
    simpa only [iteratedDerivWithin_zero, div_one] using
      hgJet t ht w.length 0 l 0 le_rfl w le_rfl y
  obtain ⟨Vₐ, hVₐ, hVi, _, _, _, hjet⟩ :=
    hv P.radius_ge_one hD₁ ha₀ ha.2 hg P.correction_smooth hdec
  obtain ⟨Uₐ, hUₐ, hUi, hactual⟩ := hrule
  let u := angularHeatAdjusted J D₁ a g P.correction Vₐ
  have hu (t : ℝ) (ht : a ≤ t) (y : UnitSphere) : (H 0).value (t, y) = u t y :=
    (hactual t ht y).trans (heatAdjusted_eq_on_slab hUₐ hVₐ heq hUi hVi t ht y)
  have htime (L m : ℕ) (w : List (Fin 3 × Fin 3)) (hw : w.length ≤ L)
      (t : ℝ) (ht : a ≤ t) (y : UnitSphere) :
      |scaledSphereWord J w (fun x => iteratedDerivWithin (m + 1)
        (fun s => u s x) (Ici a) t) y| ≤ Q L m := by
    have hj := hjet (m + 1) L 0 (U L m) (hU L m)
      (fun v hv x => ?_) (fun k hk v hv s hs x => ?_) w hw t ht y
    · simpa only [u, Q, Nat.add_one_ne_zero, ite_false, pow_zero, inv_one, mul_one] using hj
    · exact (hword (L + 2 * m) P.radius_ge_one hd hscale P.correction_smooth
        (fun k _ x => hcorr k x) v (by simpa only [Nat.add_sub_cancel] using hv) x).trans
          (le_max_left _ _)
    · have hv' : v.length ≤ L + 2 * (m + 1) := by
        simpa only [max_eq_right (show 1 ≤ m + 1 by omega)] using hv
      exact (hgJet s hs _ _ 2 k hk v hv' x).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr (sq_nonneg _)))
  exact hchart n j (a := fun _ : Fin P.count => a) (J := fun _ => J) (D := fun _ => D)
    P.centers (fun _ => hD) (fun _ => hJ) (fun _ => u) (fun _ => (H 0).value)
    (fun _ => (H 0).smooth) (fun _ => hu) (fun _ => htime) i z

/-- The normalized order-one input to the order-two correction. -/
@[expose] def InitialProfile.firstInwardInput {N Λ : ℕ} {a : ℝ}
    {A : IncidentLabels N Λ} {lam : ℝ × ℝ → ℝ} (p : InitialProfile a A lam) :
    ℕ → SlowProfile a :=
  Function.update (Function.update 0 0 p.F0) 1 p.F1Nonresonant

/-- The actual order-one defect stage has the canonical normalized input
used by the first resonant successor. -/
theorem InwardDefectStage.eq_firstInwardInput {N Λ : ℕ} {a ℓ : ℝ}
    {A : IncidentLabels N Λ} {lam : ℝ × ℝ → ℝ} {p : InitialProfile a A lam}
    {F H Gb : ℕ → SlowProfile a} (stage : InwardDefectStage p ℓ F H Gb 1) :
    F = p.firstInwardInput := by
  funext m
  rcases m with _ | m
  · simpa [InitialProfile.firstInwardInput] using stage.leading
  rcases m with _ | m
  · have hnormal : p.firstInwardInput 1 = p.F1Nonresonant := by simp [InitialProfile.firstInwardInput]
    rw [hnormal]
    apply SlowProfile.ext
    intro z q
    by_cases hq : latticeInwardSymbol A.P A.d Λ q = 0
    · exact (stage.top_nonresonant z q hq).trans (p.F1Nonresonant_apply_of_resonant z hq).symm
    · have h₁ := congrArg (fun v : SlowProfile a => v z q) (stage.residual_low_zero 1 le_rfl le_rfl)
      have h₀ : p.firstInwardInput 0 = p.F0 := by simp [InitialProfile.firstInwardInput]
      have h₂ := p.profileResidualCoeff_one_apply_of_nonresonant ℓ p.firstInwardInput H Gb h₀ hnormal z hq
      change profileResidualCoeff (inwardProfileOperators a A.P A.d Λ) (kappa a) (ell a ℓ)
        1 F H Gb z q = _ at h₁
      rw [p.profileResidualCoeff_one_eq ℓ F H Gb stage.leading, add_apply,
        inward_profile_principal_apply, SlowProfile.zero_apply] at h₁
      rw [p.profileResidualCoeff_one_eq ℓ p.firstInwardInput H Gb h₀, add_apply,
        inward_profile_principal_apply, hnormal] at h₂
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hq) (add_right_cancel (h₁.trans h₂.symm))
  · rw [stage.tail_zero _ (by omega)]
    simp [InitialProfile.firstInwardInput]

/-- The normalized successor used for the first-order estimate cancels the
order-two residual on every nonzero pair and uses zero initial transport data. -/
theorem InitialProfile.firstInwardInput_successor_spec {N Λ : ℕ} {a ℓ : ℝ}
    {lam : ℝ × ℝ → ℝ} (hN : 0 < N) (hΛ : 4 ≤ Λ)
    (p : InitialProfile a (incidentLabels hN hΛ) lam)
    (hlam : ContDiff ℝ ∞ lam) (hcompact : HasCompactSupport lam)
    (hquarter : ∀ (k : AngularIndex N), ∀ t ∈ Ici a, ∀ y,
      |angularTemporal N k * incidentAmplitude N Λ lam y *
        burgIntegral (angularDamping N Λ k) t| ≤ 1 / 4)
    (ha : 0 ≤ a) {c : ℕ → ℝ} (hc : c 0 = 1)
    (hrec : ∀ n : ℕ, 0 < n →
      (n : ℝ) * radialStationaryLogCoeff c n = c n - (if n = 1 then 2 else 0))
    {J B C : ℝ} (center : UnitSphere) (hB : 0 < B) (hBC : B < C) (hCJ : C < J)
    (G : ℕ → InwardSmoothBackground a) :
    let A := incidentLabels hN hΛ
    let H := fun j => (G j).chart center hB hBC hCJ
    let Gb := radialPotentialCoeff a c ℓ
    let F := p.firstInwardInput
    let R := inwardResonantKnownResidual A ℓ 2 F H Gb
    ∀ hR : RapidProfile a univ R.representative,
      let U := IncidentLabels.incidentTransportVelocity hN hΛ hlam hcompact hquarter ha hR
      let Fa := inwardAxialPotentialUpdate A.P A.d Λ 2 F H Gb
      let F' := inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ 2 Fa H Gb U
      (∀ (z : profileDomain a) (q : WaveLattice), q ≠ 0 →
        profileResidualCoeff (inwardProfileOperators a A.P A.d Λ)
          (kappa a) (ell a ℓ) 2 F' H Gb z q = 0) ∧
      ∀ (y : ℝ × ℝ) (q : WaveLattice), U ⟨(a, y), le_rfl, mem_univ _⟩ q = 0 := by
  intro A H Gb F R hR U Fa F'
  have hF₀ : F 0 = p.F0 := by simp [F, firstInwardInput]
  have hF₁ : F 1 = p.F1Nonresonant := by simp [F, firstInwardInput]
  have hH (z : profileDomain a) (q : WaveLattice) (hq : q ≠ 0) : H 0 z q = 0 :=
    inwardBackgroundProfile_apply_of_ne_zero center hB hBC hCJ (G 0).smooth z hq
  have hsym (z : profileDomain a) : LatticeConjSymmetric (R z) := by
    change LatticeConjSymmetric (inwardResonantKnownResidual A ℓ 2 F H Gb z)
    rw [inwardResonantKnownResidual_eq_inwardKnownResonantResidual]
    apply conj_symmetric_inward_known_resonant_residual A.P_pos A.d_pos ℓ c F H (by decide)
    · rw [hF₀]
      exact p.profilePrincipal_F0_eq_zero
    · intro j hj w
      interval_cases j
      · rw [hF₀]
        exact p.conj_F0 w
      · rw [hF₁]
        exact p.conj_F1Nonresonant w
    · intro j hj w
      have hj₀ : j = 0 := by omega
      subst j
      exact inwardBackgroundProfile_conjSymmetric center hB hBC hCJ (G 0).smooth w
  have hzero (j : ℕ) (hj : j < 2 - 1) (z : profileDomain a) : F j z 0 = 0 := by
    have hj₀ : j = 0 := by omega
    subst j
    rw [hF₀]
    by_contra h
    exact (p.support_F0 z h).2.1 rfl
  obtain ⟨he, _, _, _, _, hu⟩ := p.inward_resonant_step_with_defect hN hΛ hlam hcompact hquarter
    ha ℓ hc hrec F H (i := 2) (by decide) hF₀ hzero hH hR hsym
  exact ⟨fun z q hq => (he z q).trans (ite_eq_right hq), hu⟩

private theorem incident_amplitude_jet_bound {N Λ : ℕ}
    {lam : ℝ × ℝ → ℝ} (hlam : ContDiff ℝ ∞ lam) (m : ℕ) (x : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ m (incidentAmplitude N Λ lam) x‖ =
      ‖245760 / ((Λ : ℝ) ^ 2 * N)‖ * ‖iteratedFDeriv ℝ m lam x‖ := by
  have heq : incidentAmplitude N Λ lam = fun y => (245760 / ((Λ : ℝ) ^ 2 * N)) • lam y := by
    funext y
    simp only [incidentAmplitude, smul_eq_mul, div_mul_eq_mul_div]
  rw [heq, iteratedFDeriv_const_smul_apply' (hlam.contDiffAt.of_le (by simp)), norm_smul]

private theorem velocity_two_congr {a : ℝ} (D : ProfileOperators (SlowProfile a))
    (F H Gb G' : ℕ → SlowProfile a) (h : Gb 0 = G' 0) {j : ℕ} (hj : j ≤ 2) :
    profileVelocity D F H Gb j = profileVelocity D F H G' j := by
  by_cases hj' : 2 ≤ j
  · have hTwo : j = 2 := le_antisymm hj hj'
    subst j
    simp only [profileVelocity, profilePotential, Nat.reduceSub, h]
  · simp only [profileVelocity, ite_eq_right hj']

private theorem axial_update_two_congr {a : ℝ} (P d Λ : ℕ)
    (F H Gb G' : ℕ → SlowProfile a) (h : Gb 0 = G' 0) :
    inwardAxialPotentialUpdate P d Λ 2 F H Gb = inwardAxialPotentialUpdate P d Λ 2 F H G' := by
  let D := inwardProfileOperators a P d Λ
  have hV {j : ℕ} (hj : j ≤ 2) := velocity_two_congr D F H Gb G' h hj
  have ht : truncateProfile 2 (profileVelocity D F H Gb) =
      truncateProfile 2 (profileVelocity D F H G') := by
    funext j
    by_cases hj : j < 2
    · rw [truncateProfile, truncateProfile, ite_eq_left hj, ite_eq_left hj, hV hj.le]
    · simp only [truncateProfile, ite_eq_right hj]
  let V := profileVelocity D F H Gb
  let V' := profileVelocity D F H G'
  have hv₂ : V 2 = V' 2 := hV le_rfl
  have hv₁ : V 1 = V' 1 := hV (by decide)
  have hp : axialMeanPotential P d Λ 2 V (nonresonantModes P d Λ (V 2)) (F 0) =
      axialMeanPotential P d Λ 2 V' (nonresonantModes P d Λ (V' 2)) (F 0) := by
    rw [hv₂]
    apply SlowProfile.ext
    intro z q
    rw [axial_mean_potential_apply, axial_mean_potential_apply]
    by_cases hq : q ∈ meanOscillationModes
    · simp only [meanOscillation, latticeRadialPrimitive, mean_oscillation_rhs_apply_of_mem hq]
      rw [axial_mean_velocity_source_apply 2 V _ _ z hq,
        axial_mean_velocity_source_apply 2 V' _ _ z hq]
      rw [show truncateProfile 2 V = truncateProfile 2 V' from ht, hv₁]
    · rw [mean_oscillation_apply_of_notMem _ _ _ hq, mean_oscillation_apply_of_notMem _ _ _ hq]
  unfold inwardAxialPotentialUpdate
  rw [show 2 - 2 = 0 by decide]
  exact congrArg (fun u => Function.update F (2 - 1) (mask meanOscillationModesᶜ (F (2 - 1)) + u)) hp

private theorem residual_two_congr {a : ℝ} (D : ProfileOperators (SlowProfile a))
    (κ ℓ : SlowProfile a) (F H Gb G' : ℕ → SlowProfile a) (h : Gb 0 = G' 0) :
    profileResidualCoeff D κ ℓ 2 F H Gb = profileResidualCoeff D κ ℓ 2 F H G' := by
  have hV {j : ℕ} (hj : j ≤ 2) := velocity_two_congr D F H Gb G' h hj
  have hlog {j : ℕ} (hj : j ≤ 3) :
      logCoeff κ (profileVelocity D F H Gb) j = logCoeff κ (profileVelocity D F H G') j :=
    logCoeff_eq_of_agree_below κ (by simp [profileVelocity]) (by simp [profileVelocity])
      (fun k hk => hV (by omega))
  simp only [profileResidualCoeff, profilePotential, Nat.reduceSub, h,
    hlog (by decide : 2 ≤ 3), hlog (by decide : 2 + 1 ≤ 3), hV (by decide : 2 ≤ 2)]

private theorem radial_base_eq {a ℓ : ℝ} {c c' : ℕ → ℝ} (h : c 1 = c' 1) :
    radialPotentialCoeff a c ℓ 0 = radialPotentialCoeff a c' ℓ 0 := by
  apply SlowProfile.ext
  intro z q
  simp only [radialPotentialCoeff_apply, radialProfilePotentialCoeff, Nat.zero_mod,
    Nat.zero_div, zero_add, ite_true, h]

private theorem incidentTransportVelocity_congr {N Λ : ℕ} {a : ℝ} {lam : ℝ × ℝ → ℝ}
    (hN : 0 < N) (hΛ : 4 ≤ Λ) (hlam : ContDiff ℝ ∞ lam)
    (hcompact : HasCompactSupport lam)
    (hquarter : ∀ (k : AngularIndex N), ∀ t ∈ Ici a, ∀ y,
      |angularTemporal N k * incidentAmplitude N Λ lam y *
        burgIntegral (angularDamping N Λ k) t| ≤ 1 / 4)
    (ha : 0 ≤ a) {u v : SlowProfile a} (he : u = v)
    (hu : RapidProfile a univ u.representative) (hv : RapidProfile a univ v.representative) :
    IncidentLabels.incidentTransportVelocity hN hΛ hlam hcompact hquarter ha hu =
    IncidentLabels.incidentTransportVelocity hN hΛ hlam hcompact hquarter ha hv := by
  subst v
  rfl

/-- For a family of actual inward packet stages at the physical epsilon scales,
the complete normalized first correction has uniform jets from the starting
time through time two. The same family supplies the time jets of the actual
first background. The lower time threshold enforces the quarter strip for every
packet. The envelope bounds are those produced by the physical construction. -/
theorem exists_uniform_jetSeminorm_inward_first_physical {N Λ : ℕ}
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) (B C : ℕ → ℝ)
    (hC : ∀ m, 0 ≤ C m)
    {d aStar : ℝ} (hd : 1 ≤ d) (haStar : 0 < aStar) :
    let hN₀ := (by decide : 0 < (56033280 : ℕ)).trans_le hN
    let A := incidentLabels hN₀ hΛ
    let ℓ := (aStar / 16) / ((Λ : ℝ) ^ (2 : ℕ) * N)
    ∃ ε₀ > (0 : ℝ), 0 < ℓ ∧
      ∀ {ι : Type} (ε J : ι → ℝ), (∀ i, ε i ∈ Ioo 0 ε₀) →
        let D := fun i => (ε i) ^ (-1 / 256 : ℝ)
        let D₁ := fun i => (ε i) ^ (-1 / 128 : ℝ)
        let a := fun i => 1 - (ε i) ^ (1 / 8 : ℝ)
        (∀ i, d ≤ D i) → (∀ i, 120 * D i ≤ D₁ i) → (∀ i, D₁ i ≤ J i) →
        ∀ (P : ∀ i, InwardPacketData N Λ aStar (J i) (D i) d)
          (p : ∀ (i : ι) (k : Fin (P i).count), InitialProfile (a i) A ((P i).envelope k))
          (H : ∀ i, ℕ → InwardSmoothBackground (a i))
          (c : ι → ℕ → ℝ) (M : ι → ℕ) (F : ∀ i, Fin (P i).count → ℕ → SlowProfile (a i)),
          (∀ i, c i 1 = 2) → (∀ i, 0 < M i) →
          (∀ i, InwardPacketStage (P i) (p i) (c i) (M i) (F i) (H i) (D₁ i)) →
          (∀ (i : ι) (k : Fin (P i).count) (m : ℕ) (y : ℝ × ℝ), ‖iteratedFDeriv ℝ m ((P i).envelope k) y‖ ≤ C m * (d⁻¹) ^ m) →
          (∀ (i : ι) (m : ℕ) (x : Space),
            ‖iteratedFDeriv ℝ m (fun y : Space => ((Λ : ℝ) ^ (2 : ℕ) * (N : ℝ)) * (P i).correction y) x‖ ≤
              B m * ((d / J i)⁻¹) ^ m) →
          let K := fun (i : ι) (k : Fin (P i).count) (j : ℕ) => (H i j).chart ((P i).centers k) (P i).chart_pos (P i).chart_lt
            (P i).chart_inside
          let Gb := fun (i : ι) => radialPotentialCoeff (a i) (c i) ℓ
          let f := fun (i : ι) (k : Fin (P i).count) => (p i k).firstInwardInput
          let Fa := fun (i : ι) (k : Fin (P i).count) => inwardAxialPotentialUpdate A.P A.d Λ 2 (f i k) (K i k) (Gb i)
          let R := fun (i : ι) (k : Fin (P i).count) => inwardResonantKnownResidual A ℓ 2 (f i k) (K i k) (Gb i)
          ∃ ha : ∀ i, a i ∈ Icc (1 / 2 : ℝ) 1,
            ∃ hquarter : ∀ (i : ι) (k : Fin (P i).count) (r : AngularIndex N), ∀ t ∈ Ici (a i), ∀ y,
              |angularTemporal N r * incidentAmplitude N Λ ((P i).envelope k) y *
                burgIntegral (angularDamping N Λ r) t| ≤ 1 / 4,
            ∃ hR : ∀ (i : ι) (k : Fin (P i).count), RapidProfile (a i) univ (R i k).representative,
              ∀ n j : ℕ, ∃ Kfirst Kheat : ℝ, 0 < Kfirst ∧ 0 < Kheat ∧
                ∀ (i : ι) (k : Fin (P i).count) (z : profileDomain (a i)),
                  (kappaDerivation (a i) (K i k 0)).jetSeminorm n j z ≤ Kheat ∧
                  (z.val.1 ≤ 2 →
                    let U := IncidentLabels.incidentTransportVelocity hN₀ hΛ
                      ((P i).envelope_smooth k) ((P i).envelope_compact k) (hquarter i k)
                      ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (ha i).1) (hR i k)
                    (inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ 2
                      (Fa i k) (K i k) (Gb i) U 1).jetSeminorm n j z ≤ Kfirst) := by
  intro hN₀ A ℓ
  obtain ⟨aHeat, haHeat, Kheat, hKheat, hheat⟩ :=
    exists_inwardPacketStage_first_heat_chart_jet_bound hN hΛ B C hC
  obtain ⟨δ, hδ, hquarter⟩ := exists_incident_line_quarter_slab hΛ hN
  let a₀ := max (1 / 2) (max aHeat (1 - δ))
  have ha₀ : a₀ < 1 := max_lt (by norm_num) (max_lt haHeat.2 (sub_lt_self 1 hδ))
  have hΛ₀ : (0 : ℝ) < Λ := Nat.cast_pos.mpr (zero_lt_four.trans_le hΛ)
  have hℓ : 0 < ℓ := div_pos (div_pos haStar (by norm_num))
    (mul_pos (pow_pos hΛ₀ 2) (Nat.cast_pos.mpr hN₀))
  refine ⟨(1 - a₀) ^ (8 : ℕ), pow_pos (sub_pos.mpr ha₀) _, hℓ, ?_⟩
  intro ι ε J hε D D₁ a hdD hDD₁ hD₁J P p H c M F hc hM hstage henv hcorr K Gb f Fa R
  have hstart (i : ι) : a₀ ≤ a i :=
    le_first_heat_initial_time_of_le_pow ha₀ (hε i).1.le (hε i).2.le
  have ha (i : ι) : a i ∈ Icc (1 / 2 : ℝ) 1 :=
    ⟨(le_max_left _ _).trans (hstart i), sub_le_self _ (Real.rpow_nonneg (hε i).1.le _)⟩
  have hq (i : ι) (k : Fin (P i).count) (r : AngularIndex N) : ∀ t ∈ Ici (a i), ∀ y,
      |angularTemporal N r * incidentAmplitude N Λ ((P i).envelope k) y *
        burgIntegral (angularDamping N Λ r) t| ≤ 1 / 4 :=
    hquarter (a i) ((le_max_right aHeat (1 - δ)).trans
      ((le_max_right _ _).trans (hstart i))) ((P i).envelope k) ((P i).envelope_range k) r
  let I := Σ i : ι, Fin (P i).count
  let amp (m : ℕ) := ‖245760 / ((Λ : ℝ) ^ (2 : ℕ) * N)‖ * C m
  have hamp (m : ℕ) : 0 ≤ amp m := mul_nonneg (norm_nonneg _) (hC m)
  have hAmp (u : I) (m : ℕ) (y : ℝ × ℝ) :
      ‖iteratedFDeriv ℝ m (incidentAmplitude N Λ ((P u.1).envelope u.2)) y‖ ≤ amp m := by
    rw [incident_amplitude_jet_bound ((P u.1).envelope_smooth u.2)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (henv u.1 u.2 m y).trans (mul_le_of_le_one_right (hC m)
      (pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans hd)) (inv_le_one_of_one_le₀ hd)))
  have hHeat (i : ι) (k : Fin (P i).count) (n j : ℕ) (z : profileDomain (a i)) :
      (kappaDerivation (a i) (K i k 0)).jetSeminorm n j z ≤ Kheat n j :=
    hheat ⟨(le_max_left aHeat (1 - δ)).trans ((le_max_right _ _).trans (hstart i)), (ha i).2⟩
      hd (hdD i) (hDD₁ i) (hD₁J i) (P i) (henv i) (hcorr i) (hM i) (hstage i) k n j z
  have hQ := exists_uniform_jetSeminorm_incident_qIn hN₀ hΛ (fun u : I => p u.1 u.2)
    (fun u => (ha u.1).1) (fun u => (P u.1).envelope_smooth u.2) amp hamp hAmp
    (fun u => hq u.1 u.2)
  let c' : ℕ → ℝ := fun _ => 2
  let Gb' (i : ι) := radialPotentialCoeff (a i) c' ℓ
  have hGb (i : ι) : Gb' i 0 = Gb i 0 := radial_base_eq (hc i).symm
  have hFa (i : ι) (k : Fin (P i).count) :
      inwardAxialPotentialUpdate A.P A.d Λ 2 (f i k) (K i k) (Gb' i) = Fa i k :=
    axial_update_two_congr A.P A.d Λ (f i k) (K i k) _ _ (hGb i)
  have hRes (i : ι) (k : Fin (P i).count) :
      inwardResonantKnownResidual A ℓ 2 (f i k) (K i k) (Gb' i) = R i k := by
    change _ = inwardResonantKnownResidual A ℓ 2 (f i k) (K i k) (Gb i)
    simp only [inwardResonantKnownResidual, hFa i k, ← show
      inwardAxialPotentialUpdate A.P A.d Λ 2 (f i k) (K i k) (Gb i) = Fa i k from rfl]
    congr 1
    exact residual_two_congr _ _ _ _ _ _ _ (hGb i)
  obtain ⟨hR, hfirst⟩ := exists_uniform_jetSeminorm_inward_first_order hN₀ hΛ
    (fun u : I => p u.1 u.2) (fun u => f u.1 u.2) (fun u => K u.1 u.2) c' ℓ
    (fun u => ha u.1) (fun u => (P u.1).envelope_smooth u.2)
    (fun u => (P u.1).envelope_compact u.2) amp hAmp (fun u => hq u.1 u.2)
    (fun u => by simp [f, InitialProfile.firstInwardInput])
    (fun u => by simp [f, InitialProfile.firstInwardInput])
    (fun u z _ hq => inwardBackgroundProfile_apply_of_ne_zero ((P u.1).centers u.2)
      (P u.1).chart_pos (P u.1).chart_lt (P u.1).chart_inside (H u.1 0).smooth z hq)
    hQ (fun n j => ⟨Kheat n j, hKheat n j, fun u => hHeat u.1 u.2 n j⟩)
  refine ⟨ha, hq, fun i k => hRes i k ▸ hR ⟨i, k⟩, fun n j => ?_⟩
  obtain ⟨Kfirst, hKfirst, hbound⟩ := hfirst n j
  refine ⟨Kfirst + 1, Kheat n j + 1, add_pos_of_nonneg_of_pos hKfirst zero_lt_one,
    add_pos_of_nonneg_of_pos (hKheat n j) zero_lt_one, fun i k z =>
      ⟨(hHeat i k n j z).trans (le_add_of_nonneg_right zero_le_one), fun hz => ?_⟩⟩
  have hb := hbound ⟨i, k⟩ z hz
  dsimp only at hb ⊢
  simp only [inwardResonantSuccessor,
    inwardPrincipalUpdate_of_ne _ _ _ _ _ _ (by decide : 1 ≠ 2),
    ] at hb ⊢
  have heq := hFa i k
  change inwardAxialPotentialUpdate (incidentLabels hN₀ hΛ).P (incidentLabels hN₀ hΛ).d Λ 2
    (f i k) (K i k) (radialPotentialCoeff (a i) c' ℓ) = Fa i k at heq
  rw [heq] at hb
  have hU := incidentTransportVelocity_congr hN₀ hΛ ((P i).envelope_smooth k)
    ((P i).envelope_compact k) (hq i k) ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (ha i).1)
    (hRes i k) (hR ⟨i, k⟩) (hRes i k ▸ hR ⟨i, k⟩)
  rw [hU] at hb
  exact hb.trans (le_add_of_nonneg_right zero_le_one)

/-- The rounded physical realization can be selected on a single epsilon interval
with uniform first-order bounds on every chart. The heat coefficient is the one
from the realized order-two stage. The oscillatory coefficient is its normalized
order-two successor applied to the canonical order-one input. -/
theorem exists_inward_realization_first_physical {N Λ : ℕ}
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) {d : ℝ} (hd : 1 ≤ d) :
    let hN₀ : 0 < N := (by decide : 0 < (56033280 : ℕ)).trans_le hN
    let A := incidentLabels hN₀ hΛ
    ∃ (aStar ε₀ : ℝ), 0 < aStar ∧ aStar ≤ 1 ∧ 0 < ε₀ ∧
      let ℓ := (aStar / 16) / ((Λ : ℝ) ^ (2 : ℕ) * N)
      0 < ℓ ∧
      let I := Ioo (0 : ℝ) ε₀
      let a := fun (ε : I) => 1 - (ε : ℝ) ^ (1 / 8 : ℝ)
      let D := fun (ε : I) => (ε : ℝ) ^ (-1 / 256 : ℝ)
      let D₁ := fun (ε : I) => (ε : ℝ) ^ (-1 / 128 : ℝ)
      ∃ J : I → ℝ, (∀ ε, d ≤ D ε ∧ 120 * D ε ≤ D₁ ε ∧ D₁ ε ≤ J ε) ∧
        (∀ ε : I, ∃ exponent : ℕ, Odd exponent ∧ 5 < exponent ∧
          let L := (ε : ℝ) ^ (2 : ℕ) * ℓ
          |(exponent : ℝ) - (1 + 2 * L * Real.exp (1 / (ε : ℝ)))| ≤ 1 ∧
          J ε = nullSphereRadius ((2 / ((exponent : ℝ) - 1)) * L)) ∧
        ∃ (P : ∀ ε, InwardPacketData N Λ aStar (J ε) (D ε) d)
          (p : ∀ (ε : I) (k : Fin (P ε).count),
            InitialProfile (a ε) A ((P ε).envelope k))
          (c : I → ℕ → ℝ)
          (H : ∀ ε, ℕ → InwardSmoothBackground (a ε))
          (F : ∀ ε, Fin (P ε).count → ℕ → SlowProfile (a ε)),
          (∀ ε, c ε 0 = 1 ∧ c ε 1 = 2 ∧
            ∀ j : ℕ, 0 < j →
              (j : ℝ) * radialStationaryLogCoeff (c ε) j =
                c ε j - (if j = 1 then 2 else 0)) ∧
          (∀ ε, InwardPacketStage (P ε) (p ε) (c ε) 1 (F ε) (H ε) (D₁ ε)) ∧
          let K := fun (ε : I) (k : Fin (P ε).count) (j : ℕ) =>
            (H ε j).chart ((P ε).centers k) (P ε).chart_pos (P ε).chart_lt (P ε).chart_inside
          let Gb := fun (ε : I) => radialPotentialCoeff (a ε) (c ε) ℓ
          let f := fun (ε : I) (k : Fin (P ε).count) => (p ε k).firstInwardInput
          let Fa := fun (ε : I) (k : Fin (P ε).count) =>
            inwardAxialPotentialUpdate A.P A.d Λ 2 (f ε k) (K ε k) (Gb ε)
          let R := fun (ε : I) (k : Fin (P ε).count) =>
            inwardResonantKnownResidual A ℓ 2 (f ε k) (K ε k) (Gb ε)
          ∃ ha : ∀ ε, a ε ∈ Icc (1 / 2 : ℝ) 1,
            ∃ hquarter : ∀ (ε : I) (k : Fin (P ε).count) (r : AngularIndex N),
              ∀ t ∈ Ici (a ε), ∀ y,
                |angularTemporal N r * incidentAmplitude N Λ ((P ε).envelope k) y *
                  burgIntegral (angularDamping N Λ r) t| ≤ 1 / 4,
            ∃ hR : ∀ (ε : I) (k : Fin (P ε).count), RapidProfile (a ε) univ (R ε k).representative,
              ∀ n j : ℕ, ∃ Kfirst Kheat : ℝ, 0 < Kfirst ∧ 0 < Kheat ∧
                ∀ (ε : I) (k : Fin (P ε).count) (z : profileDomain (a ε)),
                  (kappaDerivation (a ε) (K ε k 0)).jetSeminorm n j z ≤ Kheat ∧
                  (z.val.1 ≤ 2 →
                    let U := IncidentLabels.incidentTransportVelocity hN₀ hΛ
                      ((P ε).envelope_smooth k) ((P ε).envelope_compact k) (hquarter ε k)
                      ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (ha ε).1) (hR ε k)
                    (inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ 2
                      (Fa ε k) (K ε k) (Gb ε) U 1).jetSeminorm n j z ≤ Kfirst) := by
  intro hN₀ A
  obtain ⟨aStar, B, C, _, haStar, haStar₁, hBC, εr, hεr, hreal⟩ :=
    exists_inward_realization hN hΛ hd
  obtain ⟨εb, hεb, hℓ, hbound⟩ :=
    exists_uniform_jetSeminorm_inward_first_physical hN hΛ B C (fun m => (hBC m).2.1) hd haStar
  let ε₀ := min εr εb
  refine ⟨aStar, ε₀, haStar, haStar₁, lt_min hεr hεb, hℓ, ?_⟩
  intro I a D D₁
  let ℓ := (aStar / 16) / ((Λ : ℝ) ^ (2 : ℕ) * N)
  have hdata (ε : I) :
      ∃ J : ℝ, (d ≤ D ε ∧ 120 * D ε ≤ D₁ ε ∧ D₁ ε ≤ J) ∧
        (∃ exponent : ℕ, Odd exponent ∧ 5 < exponent ∧
          let L := (ε : ℝ) ^ (2 : ℕ) * ℓ
          |(exponent : ℝ) - (1 + 2 * L * Real.exp (1 / (ε : ℝ)))| ≤ 1 ∧
          J = nullSphereRadius ((2 / ((exponent : ℝ) - 1)) * L)) ∧
        ∃ (P : InwardPacketData N Λ aStar J (D ε) d)
          (p : ∀ k, InitialProfile (a ε) A (P.envelope k))
          (c : ℕ → ℝ) (H : ℕ → InwardSmoothBackground (a ε))
          (F : Fin P.count → ℕ → SlowProfile (a ε)),
          (c 0 = 1 ∧ c 1 = 2 ∧ ∀ j : ℕ, 0 < j →
            (j : ℝ) * radialStationaryLogCoeff c j = c j - (if j = 1 then 2 else 0)) ∧
          InwardPacketStage P p c 1 F H (D₁ ε) ∧
          (∀ k m x, ‖iteratedFDeriv ℝ m (P.envelope k) x‖ ≤ C m * (d⁻¹) ^ m) ∧
          (∀ m x, ‖iteratedFDeriv ℝ m (fun y : Space =>
              ((Λ : ℝ) ^ (2 : ℕ) * (N : ℝ)) * P.correction y) x‖ ≤
            B m * ((d / J)⁻¹) ^ m) := by
    have hε : (ε : ℝ) ∈ Ioo 0 εr :=
      ⟨ε.property.1, ε.property.2.trans_le (min_le_left _ _)⟩
    obtain ⟨_, hdD, _, hDD₁, _, _, exponent, hodd, hfive, hnear, _, _, hD₁J,
      P, henv, hcorr, _, c, _, _, hc₀, hc₁, hc, p, hstage⟩ := hreal ε hε
    obtain ⟨F, H, hstage, _⟩ := hstage 1
    exact ⟨_, ⟨hdD, hDD₁, hD₁J⟩, ⟨exponent, hodd, hfive, hnear, rfl⟩,
      P, p, c, H, F, ⟨hc₀, hc₁, hc⟩, hstage, henv, hcorr⟩
  choose J hscales hround P p c H F hc hstage henv hcorr using hdata
  refine ⟨J, hscales, hround, P, p, c, H, F, hc, hstage, ?_⟩
  exact hbound (fun ε : I => ε.val) J
    (fun ε => ⟨ε.property.1, ε.property.2.trans_le (min_le_right _ _)⟩)
    (fun ε => (hscales ε).1) (fun ε => (hscales ε).2.1) (fun ε => (hscales ε).2.2)
    P p H c (fun _ => 1) F (fun ε => (hc ε).2.1) (fun _ => Nat.one_pos) hstage henv hcorr

end

end NLW
