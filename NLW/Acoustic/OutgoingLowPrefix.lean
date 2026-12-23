module

public import NLW.Acoustic.FinitePhysicalWeightedBootstrap
public import NLW.Acoustic.FinitePhysicalMixedTame
public import NLW.Acoustic.OutgoingFiniteBudget
public import NLW.Acoustic.FinitePhysicalCapNorms
import all NLW.Acoustic.FinitePhysicalDiskEnergy

/-! # Outgoing two-level bootstrap at low order

Low-order prefix energy estimates combining the moving-cutoff zero-word Gronwall bound, the tame
pure-spatial-word weighted energy inequality, the outgoing logarithmic forcing budget, and the
buffered-cover cap comparison from Section 4.4.
-/

public section

namespace NLW

open Filter Function MeasureTheory Metric Set
open scoped BigOperators ContDiff Matrix Topology

local notation "X" => OuterTorus × UnitSphere
local notation "μ" => outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "MixedLetter" => AcousticMixedLetter
local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ
local notation "WordL2" => L2Array (Fin 6) outerTransverseMeasure
local notation "flow" => finiteAcousticTangentialFlow

local instance outgoingLowPrefixCompactSphere : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

private theorem outgoingLowPrefix_integrable {f : X → ℝ} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem outgoingLowPrefix_dot_work_le (c : ℝ) (hc : 0 < c) (z f : Vec) :
    2 * (z ⬝ᵥ f) ≤ c * (∑ i, z i ^ 2) + (∑ i, f i ^ 2) / c := by
  rw [dotProduct, Finset.mul_sum, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h : 2 * (z i * f i) - c * z i ^ 2 ≤ f i ^ 2 / c := (le_div_iff₀ hc).2
    (by nlinarith only [sq_nonneg (c * z i - f i)])
  linarith only [h]

private theorem outgoingLowPrefix_continuous_diskDensity (A : C(X, Mat)) (u : C(X, Vec)) :
    Continuous (fun x ↦ finiteAcousticDiskDensity (A x) (u x)) := by
  unfold finiteAcousticDiskDensity
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
  fun_prop

/-- Section 4.4, (4.22) and (4.32): combines `exists_finiteAcoustic_cutoff_zeroWord_energy_bound`
with `finiteAcoustic_outgoing_low_weighted_budget` for a smooth ambient outgoing background. The
inward cutoff speed and Gronwall rate are chosen before the terminal time and the competing local
evolution. -/
theorem outgoing_zeroWord_cutoff_budget_prefix
    {ε α ℓ δ γ J : ℝ} (hε : 0 < ε) (Ω : ℝ × ℝ)
    {B : ℝ → C(X, FiniteAcousticBackground)}
    (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (y : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = F (t, (θ, y)))
    {R₀ D₀ L c U V : ℝ} (hR : 1 ≤ R₀) (hc : 0 < c) (hU : 0 ≤ U) (hV : 0 ≤ V)
    {K : Set FiniteAcousticPoint} (hK : IsCompact K)
    (hKU : K ⊆ finiteAcousticPointDomain .outgoing ε α ℓ γ)
    (hBdom : ∀ t ∈ Icc (ε ^ 2 * R₀) D₀, ∀ x,
      (B t x, (0 : Vec)) ∈ finiteAcousticPointDomain .outgoing ε α ℓ γ)
    (height : C(X, ℝ)) (hx : Letter → C(X, ℝ))
    (hflow : ∀ j s x, HasDerivAt (fun r => height (flow J j r x)) (hx j (flow J j s x)) s)
    {ρ : X → ℝ} (hρ : Continuous ρ) (hρn : ∀ x, 0 ≤ ρ x) (hρV : (∫ x, ρ x ∂μ) ≤ V)
    (hsrc : ∀ t ∈ Icc (ε ^ 2 * R₀) D₀, ∀ x,
      |(finiteAcousticPointCoefficients .outgoing ε α ℓ δ γ (B t x, 0)).2.2.2 1| ≤ U * ε ^ 2)
    (D : ℕ) (hD : 1 ≤ D) :
    ∃ speed ≥ (0 : ℝ), ∃ rate ≥ (0 : ℝ),
      ∀ {b : ℝ}, ε ^ 2 * R₀ ≤ b → b ≤ D₀ → ∀ {k : ℕ}, 1 ≤ k →
      ∀ {g : C(X, Vec)} {G : List Letter → ℝ → C(X, Vec)} {Vvel : ℝ → C(X, Vec)},
      FiniteAcousticLocalEvolution .outgoing hε.ne' α ℓ δ γ J Ω B (ε ^ 2 * R₀) b c k g G Vvel →
      (∀ t ∈ Icc (ε ^ 2 * R₀) b, ∀ x, (B t x, G [] t x) ∈ K) →
      (∀ t ∈ Icc (ε ^ 2 * R₀) b, ∀ j : Letter, ‖G [j] t‖ ≤ L) →
      ∀ {Hcut : ℝ → ℝ}, ContDiff ℝ 1 Hcut →
      (∀ t ∈ Ioo (ε ^ 2 * R₀) b, speed ≤ deriv Hcut t) → ∀ n : ℕ,
      let a := ε ^ 2 * R₀
      let C (t : ℝ) := finiteAcousticSectionCoefficientsOfPoint .outgoing hε.ne' α ℓ δ γ
        ((B t).prodMk (G [] t))
      let χ := finiteAcousticDiskCutoff n Hcut height
      let E (t : ℝ) := ∫ x, χ t x * finiteAcousticDiskDensity ((C t).1 x) (G [] t x) ∂μ
      let S (t : ℝ) := ∫ x, χ t x * ((∑ i,
        ((finiteAcousticPointCoefficients .outgoing ε α ℓ δ γ (B t x, 0)).2.2.2 i) ^ 2) / c) ∂μ
      let f₁ (t : ℝ) (x : X) :=
        (finiteAcousticPointCoefficients .outgoing ε α ℓ δ γ (B t x, 0)).2.2.2 1
      ContinuousOn E (Icc a b) ∧ ContinuousOn S (Icc a b) ∧
      (∀ t ∈ Ioo a b, HasDerivAt E (deriv E t) t ∧ deriv E t ≤ rate * E t + S t) ∧
      (∀ t ∈ Icc a b, E t ≤ Real.exp (rate * (t - a)) * (E a + ∫ s in a..t, S s)) ∧
      (∀ t ∈ Icc a b,
        (∫ s in a..t, Real.sqrt (∫ x, χ s x * (ρ x * f₁ s x ^ 2) ∂μ) / s) /
          (ε ^ 2 * R₀ ^ (1 / 8 : ℝ) * (1 + Real.log (t / a)) ^ D) ≤
          Real.sqrt V * U / R₀ ^ (1 / 8 : ℝ)) := by
  obtain ⟨hBc, Bx, hBxc, hBx⟩ := exists_finiteAcousticBackground_disk_flow_deriv J B F hF hB
  obtain ⟨speed, hspeed, rate, hrate, hboot⟩ :=
    exists_finiteAcoustic_cutoff_zeroWord_energy_bound .outgoing hε.ne' α ℓ δ γ J Ω hBc
      (ε ^ 2 * R₀) D₀ L hc hK hKU (fun j => (hBxc j).continuousOn)
      (fun t _ j s x => hBx t j s x) height hx hflow
  refine ⟨speed, hspeed, rate, hrate, ?_⟩
  intro b hab hbD k hk g G Vvel hL hp hw Hcut hHcut hReach n a C χ E S f₁
  obtain ⟨hEc, hSc, hdiff, hgron⟩ := hboot hab hbD hk hL hp hw hHcut hReach n
  refine ⟨hEc, hSc, hdiff, hgron, ?_⟩
  intro t ht
  have hsub : Icc a t ⊆ Icc a D₀ := Icc_subset_Icc_right (ht.2.trans hbD)
  have hf_cont : ContinuousOn (uncurry f₁) (Icc a t ×ˢ (univ : Set X)) := by
    have hpt : ContinuousOn (fun q : ℝ × X => (B q.1 q.2, (0 : Vec)))
        (Icc a t ×ˢ (univ : Set X)) :=
      ((continuous_eval.comp ((hBc.continuous.comp continuous_fst).prodMk continuous_snd)).prodMk
        continuous_const).continuousOn
    have hcoef := (contDiffOn_finiteAcousticPointCoefficients .outgoing hε.ne' α ℓ δ γ).continuousOn
    have hcomp := hcoef.comp hpt (fun q hq => hBdom q.1 (hsub hq.1) q.2)
    have hvec : ContinuousOn (fun q : ℝ × X =>
        (finiteAcousticPointCoefficients .outgoing ε α ℓ δ γ (B q.1 q.2, 0)).2.2.2)
        (Icc a t ×ˢ (univ : Set X)) :=
      continuous_snd.comp_continuousOn
        (continuous_snd.comp_continuousOn (continuous_snd.comp_continuousOn hcomp))
    exact (continuous_apply 1).comp_continuousOn hvec
  exact finiteAcoustic_outgoing_low_weighted_budget hε hR ht.1 hU hV
    hHcut.continuous height.continuous hρ hρn hρV n (fun s x => (B s x, (0 : Vec))) D hD
    hf_cont (fun s hs x => hsrc s (hsub hs) x)

/-- Proposition 4.6, Step 4 of the proof: specializes
`FiniteAcousticLocalEvolution.tame_mixed_word_weighted_energy` to a pure spatial word `w`, applies
Cauchy-Schwarz and Young's inequality to the signed forcing work, and produces the moving-cutoff
weighted energy inequality with tame forcing control. -/
theorem outgoing_tame_spatial_word_energy_ineq
    {ε : ℝ} {hε : ε ≠ 0} {α ℓ δ γ J : ℝ} {Ω : ℝ × ℝ}
    {B : ℝ → C(X, FiniteAcousticBackground)} {a b c : ℝ} {k : ℕ}
    {g : C(X, Vec)} {G : List Letter → ℝ → C(X, Vec)} {Vvel : ℝ → C(X, Vec)}
    (hL : FiniteAcousticLocalEvolution .outgoing hε α ℓ δ γ J Ω B a b c k g G Vvel)
    (hc : 0 < c) (hab : a < b)
    (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (y : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = F (t, (θ, y)))
    (w : List Letter) (hw : w.length + 1 ≤ k) {low : ℕ}
    (hlow : low ≤ w.length) (hcount : w.length + 1 < 2 * (low + 1))
    {H : ℝ → ℝ} (hH : ContDiff ℝ 1 H) {height : X → ℝ} (hh : Continuous height)
    {hx : Letter → X → ℝ} (hhx : ∀ j, Continuous (hx j))
    (hflow : ∀ j s x, HasDerivAt (fun r => height (flow J j r x)) (hx j (flow J j s x)) s)
    {ρ : X → ℝ} {β : Letter → X → ℝ} (hρ : Continuous ρ) (hρn : ∀ x, 0 ≤ ρ x)
    (hβ : ∀ j, Continuous (β j))
    (hρd : ∀ j s x, HasDerivAt (fun r => ρ (flow J j r x))
      (ρ (flow J j s x) * β j (flow J j s x)) s) :
    let C (t : ℝ) := finiteAcousticSectionCoefficientsOfPoint .outgoing hε α ℓ δ γ
      ((B t).prodMk (G [] t))
    let S (j : Letter) (t : ℝ) := finiteAcousticGeneratorFlux Ω (C t).2.1 j
    (∀ t ∈ Ioo a b, ∀ x, H t < height x → ∀ z : Vec,
      ∑ j, hx j x * finiteAcousticDiskDensity (S j t x) z ≤
        deriv H t * finiteAcousticDiskDensity ((C t).1 x) z) →
    ∃ (P : AcousticJet FiniteAcousticPoint) (K : Set FiniteAcousticPoint),
      IsCompact K ∧ K ⊆ finiteAcousticPointDomain .outgoing ε α ℓ γ ∧
      HasMixedJets 1 J a b k P ∧
      (∀ t ∈ Ioo a b, ∀ x, P [] t x = (B t x, G [] t x) ∧ P [] t x ∈ K) ∧
      ∀ B₀ : ℝ, 1 ≤ B₀ → ∃ D ≥ (0 : ℝ),
      ∃ (At : ℝ → C(X, Mat)) (Sx : Letter → ℝ → C(X, Mat)) (f : ℝ → C(X, Vec)),
        (∀ t ∈ Ioo a b, ∀ x, (∀ p, p.length ≤ low → ‖P p t x‖ ≤ B₀) →
          ‖f t x‖ ≤ D * (1 + ∑ p ∈ graphWordsThrough MixedLetter w.length, ‖P p t x‖)) ∧
        ∀ Mbulk : ℝ, 0 ≤ Mbulk →
          (∀ t ∈ Ioo a b, ∀ x (z : Vec),
            finiteAcousticDiskDensity (At t x) z +
              (∑ j, (finiteAcousticDiskDensity (Sx j t x) z +
                β j x * finiteAcousticDiskDensity (S j t x) z)) +
              2 * finiteAcousticDiskDensity ((C t).2.2.1 x) z ≤ Mbulk * ∑ i, z i ^ 2) →
          ∀ N t, t ∈ Ioo a b →
            let χ := finiteAcousticDiskCutoff N H height
            let E := fun s => ∫ x, χ s x * (ρ x * finiteAcousticDiskDensity ((C s).1 x) (G w s x)) ∂μ
            let Fsrc := ∫ x, χ t x * (ρ x * ((∑ i, (f t x i) ^ 2) / c)) ∂μ
            HasDerivAt E (deriv E t) t ∧ deriv E t ≤ (Mbulk / c + 1) * E t + Fsrc := by
  intro C S hspeed
  obtain ⟨P, K, hK, hKO, hP, hp, htame⟩ := hL.tame_mixed_word_weighted_energy hc F hF hB hab
    0 w (by omega) (by omega) (by omega) hH hh hhx hflow hρ hρn hβ hρd hspeed
  refine ⟨P, K, hK, hKO, hP, hp, fun B₀ hB₀ => ?_⟩
  obtain ⟨D, hD, At, Sx, f, hf, hdiff⟩ := htame B₀ hB₀
  refine ⟨D, hD, At, Sx, f, by simpa only [Nat.add_zero] using hf, ?_⟩
  intro Mbulk hMbulk hbulk N t ht
  obtain ⟨hd, hle⟩ := hdiff N t ht
  simp only [mul_zero, pow_zero, one_smul, iteratedDerivWithin_zero] at hd hle
  refine ⟨hd, hle.trans ?_⟩
  let χ := finiteAcousticDiskCutoff N H height
  have hχc : Continuous (χ t) :=
    Real.smoothTransition.continuous.comp (continuous_const.mul (hh.sub continuous_const))
  have hmass_c : Continuous (fun x => finiteAcousticDiskDensity ((C t).1 x) (G w t x)) :=
    outgoingLowPrefix_continuous_diskDensity (C t).1 (G w t)
  have hsrc_c : Continuous (fun x => (∑ i, (f t x i) ^ 2) / c) := by
    have : Continuous (fun x => ∑ i : Fin 6, (f t x i) ^ 2) := by fun_prop
    exact this.div_const c
  have hbulk_c : Continuous (fun x =>
      finiteAcousticDiskDensity (At t x) (G w t x) +
        (∑ j, (finiteAcousticDiskDensity (Sx j t x) (G w t x) +
          β j x * finiteAcousticDiskDensity (S j t x) (G w t x))) +
        2 * finiteAcousticDiskDensity ((C t).2.2.1 x) (G w t x) +
        2 * (G w t x ⬝ᵥ f t x)) := by
    have h1 := outgoingLowPrefix_continuous_diskDensity (At t) (G w t)
    have h2 : Continuous (fun x => ∑ j : Letter,
        (finiteAcousticDiskDensity (Sx j t x) (G w t x) +
          β j x * finiteAcousticDiskDensity (S j t x) (G w t x))) :=
      continuous_finsetSum _ fun j _ =>
        (outgoingLowPrefix_continuous_diskDensity (Sx j t) (G w t)).add
          ((hβ j).mul (outgoingLowPrefix_continuous_diskDensity (S j t) (G w t)))
    have h3 := (outgoingLowPrefix_continuous_diskDensity (C t).2.2.1 (G w t)).const_mul 2
    have h4 : Continuous (fun x => 2 * (G w t x ⬝ᵥ f t x)) := by
      simp only [dotProduct]
      fun_prop
    exact ((h1.add h2).add h3).add h4
  have hi_lhs : Integrable (fun x => χ t x * (ρ x *
      (finiteAcousticDiskDensity (At t x) (G w t x) +
        (∑ j, (finiteAcousticDiskDensity (Sx j t x) (G w t x) +
          β j x * finiteAcousticDiskDensity (S j t x) (G w t x))) +
        2 * finiteAcousticDiskDensity ((C t).2.2.1 x) (G w t x) +
        2 * (G w t x ⬝ᵥ f t x)))) μ :=
    outgoingLowPrefix_integrable (hχc.mul (hρ.mul hbulk_c))
  have hi_e : Integrable (fun x => χ t x * (ρ x *
      finiteAcousticDiskDensity ((C t).1 x) (G w t x))) μ :=
    outgoingLowPrefix_integrable (hχc.mul (hρ.mul hmass_c))
  have hi_s : Integrable (fun x => χ t x * (ρ x * ((∑ i, (f t x i) ^ 2) / c))) μ :=
    outgoingLowPrefix_integrable (hχc.mul (hρ.mul hsrc_c))
  rw [← integral_const_mul, ← integral_add (hi_e.const_mul (Mbulk / c + 1)) hi_s]
  apply integral_mono hi_lhs ((hi_e.const_mul (Mbulk / c + 1)).add hi_s)
  intro x
  have hχ0 : 0 ≤ χ t x := Real.smoothTransition.nonneg _
  have hm : c * (∑ i, G w t x i ^ 2) ≤ finiteAcousticDiskDensity ((C t).1 x) (G w t x) :=
    ((hL.2.2.2.2 t (Ioo_subset_Icc_self ht)).2 x).2.1 (G w t x)
  have hb := hbulk t ht x (G w t x)
  have hwk := outgoingLowPrefix_dot_work_le c hc (G w t x) (f t x)
  have hpt :
      finiteAcousticDiskDensity (At t x) (G w t x) +
        (∑ j, (finiteAcousticDiskDensity (Sx j t x) (G w t x) +
          β j x * finiteAcousticDiskDensity (S j t x) (G w t x))) +
        2 * finiteAcousticDiskDensity ((C t).2.2.1 x) (G w t x) +
        2 * (G w t x ⬝ᵥ f t x) ≤
      (Mbulk / c + 1) * finiteAcousticDiskDensity ((C t).1 x) (G w t x) +
        (∑ i, (f t x i) ^ 2) / c := by
    have hsum_le : (Mbulk + c) * (∑ i, G w t x i ^ 2) ≤
        (Mbulk / c + 1) * finiteAcousticDiskDensity ((C t).1 x) (G w t x) := by
      have heq : (Mbulk / c + 1) * (c * ∑ i, G w t x i ^ 2) =
          (Mbulk + c) * ∑ i, G w t x i ^ 2 := by
        field_simp [hc.ne']
      rw [← heq]
      exact mul_le_mul_of_nonneg_left hm (by positivity)
    linarith only [hb, hwk, hsum_le]
  calc
    χ t x * (ρ x * _) ≤ χ t x * (ρ x * ((Mbulk / c + 1) *
        finiteAcousticDiskDensity ((C t).1 x) (G w t x) + (∑ i, (f t x i) ^ 2) / c)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpt (hρn x)) hχ0
    _ = (Mbulk / c + 1) * (χ t x * (ρ x * finiteAcousticDiskDensity ((C t).1 x) (G w t x))) +
        χ t x * (ρ x * ((∑ i, (f t x i) ^ 2) / c)) := by ring

/-- Section 4.4, the prefix bound for (4.32): converts the weighted zero-time-letter initial
estimate, the forcing budget from `outgoing_low_source_div_bootstrap_le`, and a vanishing product
remainder into the exact low-order prefix inequality required by
`exists_finiteAcousticNonlinearEvolution_of_twoLevel_budget`. -/
theorem outgoing_low_prefix_inequality_of_source_budget
    {j : ℕ} {C₀ C₁ U V R₀ ε a b t : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hR : 1 ≤ R₀) (hε : 0 < ε) (ha : a = ε ^ 2 * R₀) (ht : t ∈ Ioc a b)
    {Xval rem : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a t))
    (hfle : ∀ s ∈ Icc a t, f s ≤ U * ε ^ 2)
    (hinit : Xval ≤ C₀ * (1 + Real.log R₀) +
      (∫ s in a..t, f s / s) / ε ^ 2 + rem)
    (hrem : rem ≤ outgoingBootstrapRemainder j C₁ ε R₀ t) :
    let C := max (C₀ + U) C₁
    Xval ≤ C * (1 + Real.log R₀) * outgoingBootstrapLog ε R₀ t ^ (j + 1) +
      outgoingBootstrapRemainder j C ε R₀ t := by
  intro C
  subst ha
  have hRpos := zero_lt_one.trans_le hR
  have ha_pos : 0 < ε ^ 2 * R₀ := mul_pos (sq_pos_of_pos hε) hRpos
  have hlogR : 1 ≤ 1 + Real.log R₀ := le_add_of_nonneg_right (Real.log_nonneg hR)
  have hlogt : 1 ≤ outgoingBootstrapLog ε R₀ t :=
    le_add_of_nonneg_right (Real.log_nonneg ((one_le_div ha_pos).mpr ht.1.le))
  have hpow : 1 ≤ outgoingBootstrapLog ε R₀ t ^ (j + 1) := one_le_pow₀ hlogt
  have hbud := outgoing_low_source_div_bootstrap_le hε hR ht.1.le hU hf hfle (j + 1) (Nat.succ_pos j)
  have hMpos : 0 < R₀ ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hRpos _
  have hden : 0 < ε ^ 2 * R₀ ^ (1 / 8 : ℝ) * outgoingBootstrapLog ε R₀ t ^ (j + 1) := by
    dsimp only [outgoingBootstrapLog] at hlogt ⊢
    positivity
  have hsrc_le : (∫ s in ε ^ 2 * R₀..t, f s / s) / ε ^ 2 ≤
      U * outgoingBootstrapLog ε R₀ t ^ (j + 1) := by
    have hmul := (div_le_iff₀ hden).mp hbud
    apply (div_le_iff₀ (sq_pos_of_pos hε)).mpr
    refine hmul.trans_eq ?_
    field_simp [hMpos.ne']
  have hrem_le : rem ≤ outgoingBootstrapRemainder j C ε R₀ t := by
    refine hrem.trans ?_
    unfold outgoingBootstrapRemainder
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by
      have := hlogt
      positivity)
  have hlead : C₀ * (1 + Real.log R₀) + U * outgoingBootstrapLog ε R₀ t ^ (j + 1) ≤
      C * (1 + Real.log R₀) * outgoingBootstrapLog ε R₀ t ^ (j + 1) := by
    have h1 : C₀ * (1 + Real.log R₀) ≤
        C₀ * (1 + Real.log R₀) * outgoingBootstrapLog ε R₀ t ^ (j + 1) :=
      le_mul_of_one_le_right (mul_nonneg hC₀ (zero_le_one.trans hlogR)) hpow
    have h2 : U * outgoingBootstrapLog ε R₀ t ^ (j + 1) ≤
        U * (1 + Real.log R₀) * outgoingBootstrapLog ε R₀ t ^ (j + 1) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hlogt) _) hlogR) hU
    have h3 : (C₀ + U) * (1 + Real.log R₀) * outgoingBootstrapLog ε R₀ t ^ (j + 1) ≤
        C * (1 + Real.log R₀) * outgoingBootstrapLog ε R₀ t ^ (j + 1) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hlogR))
        (pow_nonneg (zero_le_one.trans hlogt) _)
    linarith only [h1, h2, h3]
  linarith only [hinit, hsrc_le, hlead, hrem_le]

/-- Section 4.4, continuation of the outgoing solution: specializes
`global_word_sum_sq_compare_outgoing_buffered_cover` to produce the exact `hcompare` inequality
shape required by `exists_finiteAcousticNonlinearEvolution_of_twoLevel_budget`. -/
theorem outgoing_low_sqrt_word_prefix_from_buffered_cover
    {ι₁ ι₂ κ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype κ]
    {m : ℕ} {ε J K Rstart b dR c scale : ℝ}
    (hε : 0 < ε) (hJ : 0 < J) (hK : 0 ≤ K) (hRstart : 1 ≤ Rstart) (hb : b ≤ 3 / 2)
    (hdR : 0 ≤ dR) (hsmall : ε ≤ ((dR + 4 * K + 1) ^ (256 : ℕ))⁻¹) (hc : 0 < c)
    (hscale : 0 ≤ scale)
    (pole : ι₁ ⊕ ι₂ → UnitSphere)
    (hnet : ∀ y : UnitSphere, ∃ i, y ∈ ball (pole i)
      (Sum.elim (fun _ ↦ ε ^ (-(1 : ℝ) / 256) + dR) (fun _ ↦ 1 / 4) i / J))
    {w : ι₁ ⊕ ι₂ → X → ℝ} (hw : ∀ i, Continuous (w i))
    (hw0 : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i x, w i x ≤ 1)
    (hwc : ∀ i x, x.2 ∈ ball (pole i)
      ((Sum.elim (fun _ ↦ 2 * ε ^ (-(1 : ℝ) / 256)) (fun _ ↦ 4 * K + 2) i - 4 * K) / J) →
        c ≤ w i x)
    (d : List Letter → WordL2) (e : List Letter → X → ℝ)
    (he : ∀ v ∈ graphWordsThrough Letter (m - 1), Continuous (e v))
    (he0 : ∀ v ∈ graphWordsThrough Letter (m - 1), ∀ x, 0 ≤ e v x)
    (hnorm : ∀ v ∈ graphWordsThrough Letter (m - 1), ‖d v‖ ^ 2 = ∫ x, e v x ∂μ)
    (Xobs : ι₁ ⊕ ι₂ → ℝ) (Yobs : κ → ℝ)
    (hX : ∀ i, √(∑ v ∈ graphWordsThrough Letter (m - 1), ∫ x, w i x * e v x ∂μ) ≤
      scale * Xobs i)
    (hY : ∀ k, 0 ≤ Yobs k) :
    √(∑ v ∈ graphWordsThrough Letter (m - 1), ‖d v‖ ^ 2) ≤
      (√(c⁻¹) * scale) * ((∑ i, Xobs i) + ∑ k, Yobs k) := by
  have hcomp := (global_word_sum_sq_compare_outgoing_buffered_cover
    hε hJ hK hRstart hb hdR hsmall hc pole hnet hw hw0 hw1 hwc d e he he0 hnorm).2.2
  have hsumX : (∑ i, √(∑ v ∈ graphWordsThrough Letter (m - 1), ∫ x, w i x * e v x ∂μ)) ≤
      scale * ∑ i, Xobs i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hX i
  have hsumY : 0 ≤ ∑ k, Yobs k := Finset.sum_nonneg fun k _ => hY k
  calc
    √(∑ v ∈ graphWordsThrough Letter (m - 1), ‖d v‖ ^ 2)
        ≤ √(c⁻¹) * (∑ i, √(∑ v ∈ graphWordsThrough Letter (m - 1), ∫ x, w i x * e v x ∂μ)) := hcomp
    _ ≤ √(c⁻¹) * (scale * ∑ i, Xobs i) :=
      mul_le_mul_of_nonneg_left hsumX (Real.sqrt_nonneg _)
    _ = (√(c⁻¹) * scale) * (∑ i, Xobs i) := by ring
    _ ≤ (√(c⁻¹) * scale) * ((∑ i, Xobs i) + ∑ k, Yobs k) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hsumY)
        (mul_nonneg (Real.sqrt_nonneg _) hscale)

end NLW
