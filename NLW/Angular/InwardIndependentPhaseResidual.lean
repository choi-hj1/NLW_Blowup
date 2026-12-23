module

public import NLW.Angular.InwardPacketInitialGraph
public import NLW.Angular.InwardSlowEvaluatedRemainder

import all NLW.Angular.InwardCoreResidual
import all NLW.Angular.InwardPacketInitialGraph
import all NLW.Angular.InwardPhysicalFlat
import NLW.Angular.InwardExactCore
import NLW.Angular.CharacterDerivative
import NLW.Angular.InwardRadialReplacement
import NLW.Radial.ScaleLimit
import all NLW.Acoustic.PolynomialJets
import all NLW.Angular.InwardScaledTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Inward residual estimates in independent packet phases -/

public section

open Set Filter
open scoped BigOperators ContDiff Topology

namespace NLW

noncomputable section

/-- The two free angles and the slow packet coordinates `(κ, w)`. -/
abbrev InwardIndependentPoint := (ℝ × ℝ) × ProfilePoint

/-- Evaluation at two independent angles and the physical axial coordinate. The slow radius is
extended by its boundary value below the starting surface. -/
@[expose] def inwardIndependentPhasePullback (a : ℝ) (d : ℕ) (ε : ℝ) (z : InwardIndependentPoint) :
    SlowProfile a →+* ℂ :=
  layerProfileReconstruct ⟨(max a z.2.1, z.2.2), le_max_left _ _, mem_univ _⟩ d
    z.1
    ((z.2.1 - 1) / ε)

/-- A uniform bound for two angular frequencies and the axial frequency. -/
@[expose] def inwardIndependentPhaseSlope : ℝ := 3

private theorem one_le_inwardIndependentPhaseSlope : 1 ≤ inwardIndependentPhaseSlope := by
  norm_num [inwardIndependentPhaseSlope]

private def inwardRadialLinear : InwardIndependentPoint →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ _ ProfilePoint)

private def inwardLinearPhase (d : ℕ) (ε : ℝ) (q : WaveLattice) :
    InwardIndependentPoint →L[ℝ] ℝ :=
  let L := ContinuousLinearMap.fst ℝ (ℝ × ℝ) ProfilePoint
  (q.1.1 : ℝ) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp L) +
    (q.1.2 : ℝ) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp L) -
    (quadValue q.2 / (d : ℝ) * ε⁻¹) • inwardRadialLinear

private theorem norm_inwardLinearPhase_le (d : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hε₁ : ε ≤ 1) (q : WaveLattice) : ‖inwardLinearPhase d ε q‖ ≤
      (inwardIndependentPhaseSlope / ε) * latticeWeight q := by
  have hq := zero_le_one.trans (one_le_lattice_weight q)
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (div_nonneg (zero_le_one.trans one_le_inwardIndependentPhaseSlope) hε.le) hq)
  intro z
  change |(q.1.1 : ℝ) * z.1.1 + (q.1.2 : ℝ) * z.1.2 -
    (quadValue q.2 / (d : ℝ) * ε⁻¹) * z.2.1| ≤ _
  have hm := norm_lattice_char_derivative_multiplier_le d z.1 (ε⁻¹ * z.2.1) q
  simp only [latticeCharDerivativeMultiplier, Complex.norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs] at hm
  have hd : |(d : ℝ)⁻¹| ≤ 1 := by
    cases d with
    | zero => simp
    | succ d =>
      rw [abs_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos d)
  have hκ : |z.2.1| ≤ ‖z‖ := (norm_fst_le z.2).trans (norm_snd_le z)
  have hθ₁ : |z.1.1| ≤ ‖z‖ := (norm_fst_le z.1).trans (norm_fst_le z)
  have hθ₂ : |z.1.2| ≤ ‖z‖ := (norm_snd_le z.1).trans (norm_fst_le z)
  have hit : 1 ≤ ε⁻¹ := one_le_inv₀ hε |>.2 hε₁
  have hx : |ε⁻¹ * z.2.1 / (d : ℝ)| ≤ ε⁻¹ * ‖z‖ := by
    rw [div_eq_mul_inv, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hε.le)]
    exact (mul_le_of_le_one_right (by positivity) hd).trans
      (mul_le_mul_of_nonneg_left hκ (inv_nonneg.mpr hε.le))
  have ht : ‖z‖ ≤ ε⁻¹ * ‖z‖ := le_mul_of_one_le_left (norm_nonneg _) hit
  rw [mul_assoc]
  exact hm.trans (by
    calc
      _ ≤ (ε⁻¹ * ‖z‖ + ε⁻¹ * ‖z‖ + ε⁻¹ * ‖z‖) * latticeWeight q :=
        mul_le_mul_of_nonneg_right (add_le_add (add_le_add (hθ₁.trans ht) (hθ₂.trans ht)) hx) hq
      _ = _ := by unfold inwardIndependentPhaseSlope; rw [div_eq_mul_inv]; ring)

private def inwardPhaseOffset (d : ℕ) (ε : ℝ) (q : WaveLattice) : ℂ :=
  Complex.exp (((ε⁻¹ * (quadValue q.2 / (d : ℝ)) : ℝ) : ℂ) * Complex.I)

private theorem norm_inwardPhaseOffset (d : ℕ) (ε : ℝ) (q : WaveLattice) :
    ‖inwardPhaseOffset d ε q‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem inward_phase_character (d : ℕ) (ε : ℝ) (z : InwardIndependentPoint)
    (q : WaveLattice) :
    latticeChar d z.1 ((z.2.1 - 1) / ε) q =
      inwardPhaseOffset d ε q * Complex.exp (((inwardLinearPhase d ε q z : ℝ) : ℂ) *
        Complex.I) := by
  rw [inwardPhaseOffset, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
  unfold latticeChar
  congr 2
  apply congrArg Complex.ofReal
  change (q.1.1 : ℝ) * z.1.1 + (q.1.2 : ℝ) * z.1.2 -
    quadValue q.2 / (d : ℝ) * ((z.2.1 - 1) / ε) =
    ε⁻¹ * (quadValue q.2 / (d : ℝ)) +
      ((q.1.1 : ℝ) * z.1.1 + (q.1.2 : ℝ) * z.1.2 -
        (quadValue q.2 / (d : ℝ) * ε⁻¹) * z.2.1)
  ring

private theorem SlowProfile.contDiffOn_and_norm_iteratedFDerivWithin_inward_independent_half_slab
    {a ε : ℝ} (f : SlowProfile a) (d : ℕ) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    let s : Set InwardIndependentPoint := univ ×ˢ profileDomain a
    let g := fun z ↦ inwardIndependentPhasePullback a d ε z f
    ContDiffOn ℝ ∞ g s ∧ ∀ (n : ℕ) (z : InwardIndependentPoint) (hz : z ∈ s),
      ‖iteratedFDerivWithin ℝ n g s z‖ ≤
        ∑ i ∈ Finset.range (n + 1), ((n.choose i : ℝ) * (inwardIndependentPhaseSlope / ε) ^ (n - i)) *
          f.jetSeminorm i (n - i) ⟨z.2, hz.2⟩ := by
  intro s g
  let L := ContinuousLinearMap.snd ℝ (ℝ × ℝ) ProfilePoint
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ℝ (ℝ × ℝ) ProfilePoint
  have hpre : L ⁻¹' profileDomain a = s := by
    ext z
    exact ⟨fun hz ↦ ⟨mem_univ _, hz⟩, fun hz ↦ hz.2⟩
  have hu : UniqueDiffOn ℝ s := uniqueDiffOn_univ.prod (uniqueDiffOn_profile_domain a)
  let A := inwardIndependentPhaseSlope / ε
  have hA : 0 ≤ A := div_nonneg (zero_le_one.trans (one_le_inwardIndependentPhaseSlope)) hε.le
  have hlocal (z : InwardIndependentPoint) (hz : z ∈ s) :
      ContDiffWithinAt ℝ ∞ g s z ∧ ∀ n : ℕ, ‖iteratedFDerivWithin ℝ n g s z‖ ≤
        ∑ i ∈ Finset.range (n + 1), ((n.choose i : ℝ) * A ^ (n - i)) *
          f.jetSeminorm i (n - i) ⟨z.2, hz.2⟩ := by
    obtain ⟨F, hF, hrep⟩ := f.locallyRapid_representative z.2 hz.2
    let G (w : ProfilePoint) (q : WaveLattice) := inwardPhaseOffset d ε q * F w q
    have hG : RapidProfile a ∅ G :=
      hF.mul_multiplier (B := 1) (k := 0) (fun q ↦ by
        rw [norm_inwardPhaseOffset, pow_zero, mul_one])
    obtain ⟨hsm, hjet⟩ := hG.contDiffOn_and_norm_iteratedFDerivWithin_reconstruct_phase
      L (inwardLinearPhase d ε) hA hL (norm_inwardLinearPhase_le d hε hε₁) (hpre.symm ▸ hu)
    rw [hpre] at hsm hjet
    let u (w : InwardIndependentPoint) := ∑' q, G (L w) q *
      Complex.exp (((inwardLinearPhase d ε q w : ℝ) : ℂ) * Complex.I)
    have hmaps : MapsTo L s (profileDomain a) := fun _ hw ↦ hw.2
    have hnear : Tendsto L (𝓝[s] z) (𝓝[profileDomain a] z.2) :=
      L.continuous.continuousWithinAt.tendsto_nhdsWithin hmaps
    have heq : g =ᶠ[𝓝[s] z] u := by
      filter_upwards [hrep.comp_tendsto hnear, self_mem_nhdsWithin] with w hw hws
      change inwardIndependentPhasePullback a d ε w f = u w
      rw [inwardIndependentPhasePullback, layerProfileReconstruct_apply, latticeReconstruct]
      have hκ : a ≤ w.2.1 := hws.2.1
      simp only [max_eq_right hκ]
      apply tsum_congr
      intro q
      rw [← f.representative_apply ⟨w.2, hws.2⟩ q]
      change f.representative (L w) q *
        latticeChar d w.1 ((w.2.1 - 1) / ε) q = _
      have hwq : f.representative (L w) q = F (L w) q := congrFun hw q
      rw [hwq, inward_phase_character]
      dsimp only [G]
      ac_rfl
    refine ⟨(hsm z hz).congr_of_eventuallyEq_of_mem heq hz, fun n ↦ ?_⟩
    rw [heq.iteratedFDerivWithin_eq (heq.eq_of_nhdsWithin hz) n]
    refine (hjet n z hz).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    congr 1
    unfold profileJetSeminorm SlowProfile.jetSeminorm
    apply tsum_congr
    intro q
    change latticeWeight q ^ (n - i) *
        ‖iteratedFDerivWithin ℝ i (inwardPhaseOffset d ε q • fun y ↦ F y q)
          (profileDomain a) z.2‖ = _
    rw [iteratedFDerivWithin_const_smul_apply ((hF.1 q z.2 hz.2).of_le (by simp))
      (uniqueDiffOn_profile_domain a) hz.2, norm_smul, norm_inwardPhaseOffset, one_mul,
      profile_jet_eq_of_eventuallyEq hz.2 hrep i q]
  exact ⟨fun z hz ↦ (hlocal z hz).1, fun n z hz ↦ (hlocal z hz).2 n⟩

/-- In independent phase variables, each fast phase derivative costs at most
`3 / ε` and one lattice weight. The within-derivative
estimate applies on closed radial slabs, and on their uniquely differentiable
subsets, through the initial endpoint. -/
theorem SlowProfile.contDiffOn_and_norm_iteratedFDerivWithin_inward_independent_reconstruct
    {a ε : ℝ} (f : SlowProfile a) (d : ℕ) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    {s : Set InwardIndependentPoint} (hs : UniqueDiffOn ℝ s)
    (hdom : MapsTo Prod.snd s (profileDomain a)) :
    let g := fun z ↦ inwardIndependentPhasePullback a d ε z f
    ContDiffOn ℝ ∞ g s ∧ ∀ (n : ℕ) (z : InwardIndependentPoint) (hz : z ∈ s),
      ‖iteratedFDerivWithin ℝ n g s z‖ ≤
        ∑ i ∈ Finset.range (n + 1), ((n.choose i : ℝ) * (inwardIndependentPhaseSlope / ε) ^ (n - i)) *
          f.jetSeminorm i (n - i) ⟨z.2, hdom hz⟩ := by
  obtain ⟨hsm, hjet⟩ := f.contDiffOn_and_norm_iteratedFDerivWithin_inward_independent_half_slab d hε hε₁
  have hsub : s ⊆ univ ×ˢ profileDomain a := fun _ hz ↦ ⟨mem_univ _, hdom hz⟩
  refine ⟨hsm.mono hsub, fun n z hz ↦ ?_⟩
  rw [iteratedFDerivWithin_subset hsub hs (uniqueDiffOn_univ.prod (uniqueDiffOn_profile_domain a))
    (hsm.of_le (by simp)) hz]
  exact hjet n z (hsub hz)

/-- The physical pullback estimate on a closed radial slab, including both
radial endpoints. Time and the two planar spatial variables are unrestricted. -/
theorem SlowProfile.contDiffOn_and_norm_iteratedFDerivWithin_inward_independent_reconstruct_closed_slab
    {a b c ε : ℝ} (f : SlowProfile a) (d : ℕ) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hab : a ≤ b) (hbc : b < c) :
    let s : Set InwardIndependentPoint := univ ×ˢ (Icc b c ×ˢ univ)
    let g := fun z ↦ inwardIndependentPhasePullback a d ε z f
    ContDiffOn ℝ ∞ g s ∧ ∀ (n : ℕ) (z : InwardIndependentPoint) (hz : z ∈ s),
      ‖iteratedFDerivWithin ℝ n g s z‖ ≤
        ∑ i ∈ Finset.range (n + 1), ((n.choose i : ℝ) * (inwardIndependentPhaseSlope / ε) ^ (n - i)) *
          f.jetSeminorm i (n - i) ⟨z.2, hab.trans hz.2.1.1, hz.2.2⟩ :=
  f.contDiffOn_and_norm_iteratedFDerivWithin_inward_independent_reconstruct d hε hε₁
    (uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc hbc).prod uniqueDiffOn_univ))
    (fun _ hz ↦ ⟨hab.trans hz.2.1.1, hz.2.2⟩)

/-- A common upper bound for the relevant slow and lattice jets becomes a
physical jet bound at scale `1 + 3 / ε`. -/
theorem SlowProfile.norm_iteratedFDerivWithin_inward_independent_reconstruct_le
    {a ε : ℝ} (f : SlowProfile a) (d : ℕ) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    {s : Set InwardIndependentPoint} (hs : UniqueDiffOn ℝ s)
    (hdom : MapsTo Prod.snd s (profileDomain a))
    {z : InwardIndependentPoint} (hz : z ∈ s) (n : ℕ) {B : ℝ}
    (hB : ∀ i ≤ n, f.jetSeminorm i (n - i) ⟨z.2, hdom hz⟩ ≤ B) :
    ‖iteratedFDerivWithin ℝ n (fun w ↦ inwardIndependentPhasePullback a d ε w f) s z‖ ≤
      B * (1 + inwardIndependentPhaseSlope / ε) ^ n := by
  have hA : 0 ≤ inwardIndependentPhaseSlope / ε :=
    div_nonneg (zero_le_one.trans (one_le_inwardIndependentPhaseSlope)) hε.le
  refine ((f.contDiffOn_and_norm_iteratedFDerivWithin_inward_independent_reconstruct
    d hε hε₁ hs hdom).2 n z hz).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1),
        ((n.choose i : ℝ) * (inwardIndependentPhaseSlope / ε) ^ (n - i)) * B := by
      refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
        (hB i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) (by positivity)
    _ = _ := by
      rw [add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [one_pow, one_mul]
      ring

/-- The derivative scale used in the physical coefficient budgets is at least one. -/
theorem one_le_inward_independent_phase_derivative_scale {ε : ℝ} (hε : 0 < ε) :
    1 ≤ 1 + inwardIndependentPhaseSlope / ε :=
  le_add_of_nonneg_right (div_nonneg (zero_le_one.trans (one_le_inwardIndependentPhaseSlope)) hε.le)

/-- The physical derivative scale is bounded above by a fixed multiple of
`ε⁻¹` when the expansion parameter is at most one. -/
theorem inward_independent_phase_derivative_scale_le {ε : ℝ}
    (hε : 0 < ε) (hle : ε ≤ 1) :
    1 + inwardIndependentPhaseSlope / ε ≤ (1 + inwardIndependentPhaseSlope) / ε := by
  rw [add_div]
  have h : (1 : ℝ) ≤ 1 / ε := (le_div_iff₀ hε).mpr (by simpa only [one_mul] using hle)
  exact add_le_add h le_rfl

/-- On the physical domain the reconstruction uses the chart radius itself. -/
theorem inwardIndependentPhasePullback_apply_of_mem {a ε : ℝ} (d : ℕ) (z : InwardIndependentPoint)
    (hz : z.2 ∈ profileDomain a) (f : SlowProfile a) :
    inwardIndependentPhasePullback a d ε z f =
      layerProfileReconstruct ⟨z.2, hz⟩ d
        z.1 ((z.2.1 - 1) / ε) f := by
  have hκ : a ≤ z.2.1 := hz.1
  simp only [inwardIndependentPhasePullback, max_eq_right hκ]


open Set Polynomial
open scoped ComplexConjugate
open SlowProfile

namespace InwardSequenceStage

open SlowProfile Polynomial

/-- The varying-start history supplies the independent-phase complex numerator and
velocity jets needed by the flat rational-tail estimate. The coefficient
cutoffs and constants are common to all stages, charts, and closed radial slabs
of the family. -/
theorem History.exists_uniform_flat_independent_coefficient_jet_budgets_of_varying_starts
    {ι : Type*} {a J D d D₁ : ι → ℝ} {aStar : ℝ} {N Λ M : ℕ}
    {hN : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ}
    (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
    {p : ∀ u k, InitialProfile (a u) (incidentLabels hN hΛ) ((P u).envelope k)}
    {S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count)}
    (hist : ∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u) hN hΛ
      (fun _ ↦ p u) c ℓ M (S u))
    (ha : ∀ u, a u ∈ Icc (1 / 2 : ℝ) 1)
    (hD : ∀ u, 1 ≤ D u) (hJ : ∀ u, 12 * D u ≤ J u) (hD₁ : ∀ u, 1 ≤ D₁ u)
    (B : ℕ → ℝ)
    (hB : ∀ u k n y, ‖iteratedFDeriv ℝ n ((P u).envelope k) y‖ ≤ B n)
    (hfast₀ : ∀ n j b : ℕ, ∃ C ≥ (0 : ℝ), ∀ u k m, m ≤ 2 →
      ∀ l ≤ n, ∀ w ≤ j, ∀ z : profileDomain (a u),
        (1 + |z.val.1|) ^ b * ((S u 0).fast () k m).jetSeminorm l w z ≤
          C * D₁ u ^ (8 * m))
    (hslow₀ : ∀ n b : ℕ, ∃ C ≥ (0 : ℝ), ∀ u l (w : List (Fin 3 × Fin 3)),
      l + w.length ≤ n → ∀ t ≥ a u, ∀ y : UnitSphere,
        |scaledSphereWord (J u) w (fun x ↦ iteratedDerivWithin l
          (fun s ↦ ((S u 0).slow () 0).value (s, x)) (Ici (a u)) t) y| ≤
          C * D₁ u ^ 2 / (1 + t / D₁ u ^ 2) ^ b) (K : ℕ) :
    let A := incidentLabels hN hΛ
    let F (u : ι) (r : ℕ) (k : Fin (P u).count) :=
      truncateProfile (r + 3) ((S u r).fast () k)
    let H (u : ι) (r : ℕ) (k : Fin (P u).count) :=
      truncateProfile (r + 1) (fun j ↦ ((S u r).slow () j).chart ((P u).centers k)
        (P u).chart_pos (P u).chart_lt (P u).chart_inside)
    let Gb (u : ι) := radialPotentialCoeff (a u) c ℓ
    let O (u : ι) := inwardProfileOperators (a u) A.P A.d Λ
    let Q (u : ι) (r : ℕ) (k : Fin (P u).count) :=
      inwardFlatNumerator K (O u) (kappa (a u)) (ell (a u) ℓ) (F u r k) (H u r k) (Gb u)
    let V (u : ι) (r : ℕ) (k : Fin (P u).count) :=
      C (kappa (a u)) * profileVelocityPolynomial K (O u) (F u r k) (H u r k) (Gb u)
    let T (ε : ℝ) := 1 + inwardIndependentPhaseSlope / ε
    ∃ Lq Lv : ℕ,
      (∀ u r, r ≤ M → ∀ k j, Lq ≤ j → (Q u r k).coeff j = 0) ∧
      (∀ u r, r ≤ M → ∀ k j, Lv ≤ j → (V u r k).coeff j = 0) ∧
      ∀ n : ℕ, ∃ Bq ≥ (0 : ℝ), ∃ Bv ≥ (0 : ℝ),
        ∀ u r, r ≤ M → ∀ k {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ {s : Set InwardIndependentPoint},
          UniqueDiffOn ℝ s → MapsTo Prod.snd s (profileDomain (a u)) →
          let q (j : ℕ) (z : InwardIndependentPoint) :=
            inwardIndependentPhasePullback (a u) A.d ε z ((Q u r k).coeff j)
          let v (j : ℕ) (z : InwardIndependentPoint) :=
            inwardIndependentPhasePullback (a u) A.d ε z ((V u r k).coeff j)
          (∀ j, ContDiffOn ℝ ∞ (q j) s) ∧ (∀ j, ContDiffOn ℝ ∞ (v j) s) ∧
          ∀ z ∈ s, ∀ l ≤ n, ∀ j,
            let W := D₁ u ^ 8 * (1 + z.2.1)
            ‖iteratedFDerivWithin ℝ l (q j) s z‖ ≤ (Bq * T ε ^ l) * W ^ (j + 4) ∧
              ‖iteratedFDerivWithin ℝ l (v j) s z‖ ≤ (Bv * T ε ^ l) * W ^ (j + 2) := by
  intro A F H Gb O Q V T
  obtain ⟨Lq, Lv, hLq, hLv, hbudget⟩ :=
    History.exists_uniform_flat_coefficient_jet_budgets_of_varying_starts
      P hist ha hD hJ hD₁ B hB hfast₀ hslow₀ K
  refine ⟨Lq, Lv, hLq, hLv, fun n ↦ ?_⟩
  obtain ⟨Bq, hBq, Bv, hBv, hcoeff⟩ := hbudget n n
  refine ⟨Bq, hBq, Bv, hBv, ?_⟩
  intro u r hr k ε hε hε₁ s hs hdom q v
  have hq (j : ℕ) : ContDiffOn ℝ ∞ (q j) s :=
    ((Q u r k).coeff j).contDiffOn_and_norm_iteratedFDerivWithin_inward_independent_reconstruct
      A.d hε hε₁ hs hdom |>.1
  have hv (j : ℕ) : ContDiffOn ℝ ∞ (v j) s :=
    ((V u r k).coeff j).contDiffOn_and_norm_iteratedFDerivWithin_inward_independent_reconstruct
      A.d hε hε₁ hs hdom |>.1
  refine ⟨hq, hv, fun z hz l hl j ↦ ?_⟩
  let W := D₁ u ^ 8 * (1 + z.2.1)
  have hb (i : ℕ) (hi : i ≤ l) := hcoeff u r hr k j ⟨z.2, hdom hz⟩ i
    (hi.trans hl) (l - i) ((Nat.sub_le l i).trans hl)
  have hqj := ((Q u r k).coeff j).norm_iteratedFDerivWithin_inward_independent_reconstruct_le
    A.d hε hε₁ hs hdom hz l (B := Bq * W ^ (j + 4)) (fun i hi ↦ (hb i hi).1)
  have hvj := ((V u r k).coeff j).norm_iteratedFDerivWithin_inward_independent_reconstruct_le
    A.d hε hε₁ hs hdom hz l (B := Bv * W ^ (j + 2)) (fun i hi ↦ (hb i hi).2)
  exact ⟨hqj.trans_eq (mul_right_comm _ _ _), hvj.trans_eq (mul_right_comm _ _ _)⟩

end InwardSequenceStage

private theorem independent_snd_jet {a : ℝ} {s : Set InwardIndependentPoint} (hs : UniqueDiffOn ℝ s)
    (hm : MapsTo Prod.snd s (profileDomain a)) {x : InwardIndependentPoint} (hx : x ∈ s)
    {f : ProfilePoint → ℂ} (hf : ContDiffOn ℝ ∞ f (profileDomain a)) (n : ℕ) :
    ‖iteratedFDerivWithin ℝ n (fun z ↦ f z.2) s x‖ ≤
      ‖iteratedFDerivWithin ℝ n f (profileDomain a) x.2‖ := by
  let L := ContinuousLinearMap.snd ℝ (ℝ × ℝ) ProfilePoint
  let t := (univ : Set (ℝ × ℝ)) ×ˢ profileDomain a
  have ht : UniqueDiffOn ℝ t := uniqueDiffOn_univ.prod (uniqueDiffOn_profile_domain a)
  have hst : s ⊆ t := fun _ hz ↦ ⟨mem_univ _, hm hz⟩
  have ht' : t = L ⁻¹' profileDomain a := by
    ext z
    exact ⟨fun hz ↦ hz.2, fun hz ↦ ⟨mem_univ _, hz⟩⟩
  have hsm : ContDiffOn ℝ ∞ (f ∘ L) t := ht'.symm ▸ hf.comp_continuousLinearMap L
  change ‖iteratedFDerivWithin ℝ n (f ∘ L) s x‖ ≤ _
  rw [iteratedFDerivWithin_subset hst hs ht (hsm.of_le (by simp)) hx,
    ht', L.iteratedFDerivWithin_comp_right hf (uniqueDiffOn_profile_domain a)
      (ht' ▸ ht) (hm hx) (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ ContinuousLinearMap.norm_snd_le ℝ (ℝ × ℝ) ProfilePoint))

/-- The inward half-slab with both angles unrestricted. -/
@[expose] def inwardIndependentDomain (a : ℝ) : Set InwardIndependentPoint :=
  univ ×ˢ profileDomain a

private theorem uniqueDiffOn_inwardIndependentDomain (a : ℝ) :
    UniqueDiffOn ℝ (inwardIndependentDomain a) :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_profile_domain a)

private def independentTraceLinear (ε : ℝ) : InwardIndependentPoint →L[ℝ] InwardTracePoint :=
  let θ := ContinuousLinearMap.fst ℝ (ℝ × ℝ) ProfilePoint
  let r := inwardRadialLinear
  let w := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ProfilePoint)
  (r.prod (ε⁻¹ • r)).prod (w.prod θ)

private def independentTrace (ε : ℝ) (q : InwardIndependentPoint) : InwardTracePoint :=
  independentTraceLinear ε q + ((0, -ε⁻¹), 0, 0)

private theorem mapsTo_independentTrace (a ε : ℝ) :
    MapsTo (independentTrace ε) (inwardIndependentDomain a) (traceDomain a) := by
  intro q hq
  refine ⟨⟨?_, mem_univ _⟩, mem_univ _⟩
  change q.2.1 + 0 ∈ Ici a
  simpa only [add_zero] using hq.2.1

/-- Real Fourier reconstruction on the independent packet coordinates. -/
def inwardIndependentReal {a : ℝ} (d : ℕ) (ε : ℝ) (f : SlowProfile a)
    (q : InwardIndependentPoint) : ℝ :=
  realTrace d f (independentTrace ε q)

private theorem inwardIndependentReal_apply {a : ℝ} (d : ℕ) (ε : ℝ) (f : SlowProfile a)
    {q : InwardIndependentPoint} (hq : q ∈ inwardIndependentDomain a) :
    inwardIndependentReal d ε f q = (inwardIndependentPhasePullback a d ε q f).re := by
  rw [inwardIndependentPhasePullback_apply_of_mem _ _ hq.2, layerProfileReconstruct_apply]
  change (latticeReconstruct d (f.representative (q.2.1 + 0, q.2.2 + 0)) (q.1 + 0)
    (ε⁻¹ * q.2.1 + -ε⁻¹)).re = _
  have ht : ε⁻¹ * q.2.1 + -ε⁻¹ = (q.2.1 - 1) / ε := by ring
  simp only [add_zero, ht]
  exact congrArg (fun u ↦ (latticeReconstruct d u _ _).re)
    (funext (f.representative_apply ⟨q.2, hq.2⟩))

private theorem contDiffOn_inwardIndependentReal {a : ℝ} (d : ℕ) (ε : ℝ) (f : SlowProfile a) :
    ContDiffOn ℝ ∞ (inwardIndependentReal d ε f) (inwardIndependentDomain a) :=
  (contDiffOn_realTrace d f).comp ((independentTraceLinear ε).contDiff.add contDiff_const).contDiffOn
    (mapsTo_independentTrace a ε)

private theorem mul_fderivWithin_inwardIndependentReal {a ε : ℝ} (d : ℕ) (f : SlowProfile a)
    {q : InwardIndependentPoint} (hq : q ∈ inwardIndependentDomain a) (e : InwardIndependentPoint)
    (v : ProfilePoint) (u : ℝ × ℝ) (x : ℝ)
    (he : independentTraceLinear ε (ε • e) = ε • ((v.1, 0), v.2, 0) + ((0, x), 0, u)) :
    ε * fderivWithin ℝ (inwardIndependentReal d ε f) (inwardIndependentDomain a) q e =
      ε * (inwardIndependentPhasePullback a d ε q (directionalDerivation v f)).re +
        (inwardIndependentPhasePullback a d ε q (fastDirectionalDerivation d u x f)).re := by
  let T := independentTrace ε
  have hT : HasFDerivAt T (independentTraceLinear ε) q :=
    (independentTraceLinear ε).hasFDerivAt.add_const _
  have hm := mapsTo_independentTrace a ε
  have hf := (contDiffOn_realTrace d f).differentiableOn (by simp) (T q) (hm hq)
  have hc := (hf.hasFDerivWithinAt.comp q hT.hasFDerivWithinAt hm).fderivWithin
    (uniqueDiffOn_inwardIndependentDomain a q hq)
  change fderivWithin ℝ (inwardIndependentReal d ε f) (inwardIndependentDomain a) q =
    (fderivWithin ℝ (realTrace d f) (traceDomain a) (T q)).comp (independentTraceLinear ε) at hc
  rw [← smul_eq_mul, ← map_smul, hc, ContinuousLinearMap.comp_apply, he, map_add, map_smul,
    smul_eq_mul, inwardIndependentPhasePullback_apply_of_mem _ _ hq.2,
    inwardIndependentPhasePullback_apply_of_mem _ _ hq.2]
  have ht : T q = ((q.2.1, (q.2.1 - 1) / ε), q.2.2, q.1) := by
    change ((q.2.1 + 0, ε⁻¹ * q.2.1 + -ε⁻¹), q.2.2 + 0, q.1 + 0) = _
    simp only [add_zero]
    congr 2
    ring
  rw [ht]
  exact congrArg₂ (fun b c : ℝ ↦ ε * b + c)
    (fderivWithin_realTrace_slow d f ⟨q.2, hq.2⟩ _ _ v)
    (fderivWithin_realTrace_fast d f ⟨q.2, hq.2⟩ _ u _ x)

/-- Normalized time direction in the independent packet coordinates. -/
@[expose] def independentTime (P : ℕ) (ε : ℝ) : InwardIndependentPoint :=
  (ε⁻¹ • (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ)), 0)

/-- First normalized planar direction in the independent packet coordinates. -/
@[expose] def independentX (P Λ : ℕ) (ε : ℝ) : InwardIndependentPoint :=
  (ε⁻¹ • ((Λ : ℝ) / P, 0), 0, 1, 0)

/-- Second normalized planar direction in the independent packet coordinates. -/
@[expose] def independentY (P Λ : ℕ) (ε : ℝ) : InwardIndependentPoint :=
  (ε⁻¹ • (0, (Λ : ℝ) / P), 0, 0, 1)

/-- The real evaluation of a finite profile polynomial at both free angles and the physical axial phase. -/
@[expose] def inwardIndependentPolynomial {a : ℝ} (d : ℕ) (ε : ℝ) (p : (SlowProfile a)[X])
    (q : InwardIndependentPoint) : ℝ :=
  p.sum fun j f ↦ ε ^ j * inwardIndependentReal d ε f q

private theorem contDiffOn_inwardIndependentPolynomial {a : ℝ} (d : ℕ) (ε : ℝ)
    (p : (SlowProfile a)[X]) :
    ContDiffOn ℝ ∞ (inwardIndependentPolynomial d ε p) (inwardIndependentDomain a) := by
  exact ContDiffOn.sum fun j _ ↦ contDiffOn_const.mul
    (contDiffOn_inwardIndependentReal d ε (p.coeff j))

private theorem inwardIndependentPolynomial_apply {a : ℝ} (d : ℕ) (ε : ℝ)
    (p : (SlowProfile a)[X]) {q : InwardIndependentPoint} (hq : q ∈ inwardIndependentDomain a) :
    inwardIndependentPolynomial d ε p q =
      (layerPolynomialEval (inwardIndependentPhasePullback a d ε q) ε p).re := by
  simp only [inwardIndependentPolynomial, layerPolynomialEval, coe_eval₂RingHom, eval₂_eq_sum,
    Polynomial.sum, Complex.re_sum, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, inwardIndependentReal_apply d ε _ hq, mul_comm]

private theorem mul_fderivWithin_inwardIndependentPolynomial {a ε : ℝ} (d : ℕ)
    (p : (SlowProfile a)[X]) {q : InwardIndependentPoint} (hq : q ∈ inwardIndependentDomain a)
    (e : InwardIndependentPoint) (K Y : SlowProfile a →ₗ[ℚ] SlowProfile a)
    (h : ∀ f : SlowProfile a,
      ε * fderivWithin ℝ (inwardIndependentReal d ε f) (inwardIndependentDomain a) q e =
        ε * (inwardIndependentPhasePullback a d ε q (Y f)).re +
          (inwardIndependentPhasePullback a d ε q (K f)).re) :
    ε * fderivWithin ℝ (inwardIndependentPolynomial d ε p) (inwardIndependentDomain a) q e =
      inwardIndependentPolynomial d ε (profileChartDerivative K Y p) q := by
  have hu := uniqueDiffOn_inwardIndependentDomain a q hq
  have hf (j : ℕ) := (contDiffOn_inwardIndependentReal d ε (p.coeff j)).differentiableOn
    (by simp) q hq
  rw [inwardIndependentPolynomial_apply d ε _ hq, profileChartDerivative, map_add, map_mul,
    eval_profilePolyMap, eval_profilePolyMap,
    show layerPolynomialEval (inwardIndependentPhasePullback a d ε q) ε X = (ε : ℂ)
      from eval₂_X _ _]
  unfold inwardIndependentPolynomial Polynomial.sum
  rw [fderivWithin_fun_sum hu (fun j _ ↦ (hf j).const_mul (ε ^ j))]
  change ε * (ContinuousLinearMap.apply ℝ ℝ e) (∑ j ∈ p.support,
    fderivWithin ℝ (fun w ↦ ε ^ j * inwardIndependentReal d ε (p.coeff j) w)
      (inwardIndependentDomain a) q) = _
  simp only [fderivWithin_const_mul hu (hf _), map_sum, map_smul,
    ContinuousLinearMap.apply_apply, smul_eq_mul, Complex.add_re, Complex.re_sum,
    Complex.mul_re (ε : ℂ), Complex.ofReal_im, zero_mul, sub_zero, Complex.ofReal_re,
    ← Complex.ofReal_pow, Complex.mul_re, mul_zero, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_left_comm ε, h]
  ring

private theorem mul_fderivWithin_independent_time {a ε : ℝ} (P d Λ : ℕ) (hε : ε ≠ 0)
    (p : (SlowProfile a)[X]) {q : InwardIndependentPoint} (hq : q ∈ inwardIndependentDomain a) :
    ε * fderivWithin ℝ (inwardIndependentPolynomial d ε p) (inwardIndependentDomain a) q (independentTime P ε) =
      inwardIndependentPolynomial d ε (profilePolyMap (inwardProfileOperators a P d Λ).time p) q := by
  suffices h : ε * fderivWithin ℝ (inwardIndependentPolynomial d ε p)
      (inwardIndependentDomain a) q (independentTime P ε) = inwardIndependentPolynomial d ε
        (profileChartDerivative (inwardProfileOperators a P d Λ).time 0 p) q by
    have hz : profilePolyMap (0 : SlowProfile a →ₗ[ℚ] SlowProfile a) p = 0 := by
      apply AddMonoidAlgebra.ext
      apply Finsupp.ext
      intro j
      rw [coeff_profilePolyMap, LinearMap.zero_apply, coeff_zero]
    simpa only [profileChartDerivative, hz, mul_zero, add_zero] using h
  apply mul_fderivWithin_inwardIndependentPolynomial d p hq
  intro f
  rw [LinearMap.zero_apply, map_zero, Complex.zero_re, mul_zero, zero_add]
  have h' := mul_fderivWithin_inwardIndependentReal (ε := ε) d f hq (independentTime P ε) (0, 0)
      (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ)) 0 (by
        simp [independentTraceLinear, independentTime, inwardRadialLinear, Prod.smul_mk, smul_eq_mul, hε])
  have hz : directionalDerivation ((0, 0) : ProfilePoint) f = 0 := by
    ext z j
    rw [directionalDerivation_apply, show ((0, 0) : ProfilePoint) = 0 from rfl,
      map_zero, SlowProfile.zero_apply]
  simpa only [hz, map_zero, Complex.zero_re, mul_zero, zero_add, inwardProfileOperators,
      Derivation.coeFn_coe, fastTemporalDerivation, fastDirectionalDerivation_zero_axial] using h'

private theorem mul_fderivWithin_independent_radial {a ε : ℝ} (P d Λ : ℕ) (hε : ε ≠ 0)
    (p : (SlowProfile a)[X]) {q : InwardIndependentPoint} (hq : q ∈ inwardIndependentDomain a) :
    ε * fderivWithin ℝ (inwardIndependentPolynomial d ε p) (inwardIndependentDomain a) q (0, 1, 0) =
      inwardIndependentPolynomial d ε (profileChartDerivative
        (inwardProfileOperators a P d Λ).fast (inwardProfileOperators a P d Λ).slow p) q := by
  apply mul_fderivWithin_inwardIndependentPolynomial d p hq
  intro f
  exact mul_fderivWithin_inwardIndependentReal d f hq (0, 1, 0) (1, 0) 0 1 (by
    simp [independentTraceLinear, inwardRadialLinear, Prod.smul_mk, smul_eq_mul, hε])

private theorem mul_fderivWithin_independent_angle₁ {a ε : ℝ} (P d Λ : ℕ) (hε : ε ≠ 0)
    (p : (SlowProfile a)[X]) {q : InwardIndependentPoint} (hq : q ∈ inwardIndependentDomain a) :
    ε * fderivWithin ℝ (inwardIndependentPolynomial d ε p) (inwardIndependentDomain a) q (independentX P Λ ε) =
      inwardIndependentPolynomial d ε (profileChartDerivative
        (inwardProfileOperators a P d Λ).angle₁ (inwardProfileOperators a P d Λ).space₁ p) q := by
  apply mul_fderivWithin_inwardIndependentPolynomial d p hq
  intro f
  simpa only [inwardProfileOperators, Derivation.coeFn_coe, spatialDerivation₁,
    fastSpatialDerivation₁, fastDirectionalDerivation_zero_axial] using
    (mul_fderivWithin_inwardIndependentReal d f hq (independentX P Λ ε) (0, 1, 0)
      ((Λ : ℝ) / (P : ℝ), 0) 0 (by
        simp [independentTraceLinear, independentX, inwardRadialLinear,
          Prod.smul_mk, smul_eq_mul, hε]))

private theorem mul_fderivWithin_independent_angle₂ {a ε : ℝ} (P d Λ : ℕ) (hε : ε ≠ 0)
    (p : (SlowProfile a)[X]) {q : InwardIndependentPoint} (hq : q ∈ inwardIndependentDomain a) :
    ε * fderivWithin ℝ (inwardIndependentPolynomial d ε p) (inwardIndependentDomain a) q (independentY P Λ ε) =
      inwardIndependentPolynomial d ε (profileChartDerivative
        (inwardProfileOperators a P d Λ).angle₂ (inwardProfileOperators a P d Λ).space₂ p) q := by
  apply mul_fderivWithin_inwardIndependentPolynomial d p hq
  intro f
  simpa only [inwardProfileOperators, Derivation.coeFn_coe, spatialDerivation₂,
    fastSpatialDerivation₂, fastDirectionalDerivation_zero_axial] using
    (mul_fderivWithin_inwardIndependentReal d f hq (independentY P Λ ε) (0, 0, 1)
      (0, (Λ : ℝ) / (P : ℝ)) 0 (by
        simp [independentTraceLinear, independentY, inwardRadialLinear,
          Prod.smul_mk, smul_eq_mul, hε]))

/-- The untapered finite potential with logarithmic radial background. -/
@[expose] def inwardIndependentPotential {a : ℝ} (N d : ℕ) (ε : ℝ)
    (F H Gb : ℕ → SlowProfile a) (q : InwardIndependentPoint) : ℝ :=
  (1 / 2 : ℝ) * Real.log q.2.1 +
    inwardIndependentPolynomial d ε (X ^ 2 * profilePolynomial N (profilePotential F H Gb)) q

/-- The physical directional derivative taken within the inward half-slab. -/
@[expose] def inwardIndependentDeriv (a : ℝ) (v : InwardIndependentPoint)
    (G : InwardIndependentPoint → ℝ) (q : InwardIndependentPoint) : ℝ :=
  fderivWithin ℝ G (inwardIndependentDomain a) q v

/-- Planar form of the acoustic model residual with `δ = 0`. The planar differential directions act on the free angles and chart position. -/
@[expose] def inwardIndependentModelResidual (a L : ℝ) (P Λ : ℕ) (ε : ℝ) (G : InwardIndependentPoint → ℝ)
    (q : InwardIndependentPoint) : ℝ :=
  let R := fun w ↦ 2 * inwardIndependentDeriv a (0, 1, 0) G w
  inwardIndependentDeriv a (independentTime P ε) R q +
    (q.2.1 - 1 / R q) * inwardIndependentDeriv a (0, 1, 0) R q +
    (inwardIndependentDeriv a (independentX P Λ ε) (inwardIndependentDeriv a (independentX P Λ ε) G) q +
      inwardIndependentDeriv a (independentY P Λ ε) (inwardIndependentDeriv a (independentY P Λ ε) G) q) / 2 +
    2 * L

private theorem inwardIndependentDeriv_log_add {a : ℝ} (ha : 0 < a) {q : InwardIndependentPoint}
    (hq : q ∈ inwardIndependentDomain a) (v : InwardIndependentPoint) {G : InwardIndependentPoint → ℝ}
    (hG : DifferentiableWithinAt ℝ G (inwardIndependentDomain a) q) :
    inwardIndependentDeriv a v (fun q ↦ (1 / 2 : ℝ) * Real.log q.2.1 + G q) q =
      ((1 / 2 : ℝ) * q.2.1⁻¹) * v.2.1 + inwardIndependentDeriv a v G q := by
  have hκ : q.2.1 ≠ 0 := (ha.trans_le hq.2.1).ne'
  have hd := (Real.hasDerivAt_log hκ).comp_hasFDerivAt q inwardRadialLinear.hasFDerivAt
  have h := ((hd.const_mul (1 / 2 : ℝ)).hasFDerivWithinAt.add hG.hasFDerivWithinAt).fderivWithin
    (uniqueDiffOn_inwardIndependentDomain a q hq)
  exact congrArg (fun D : InwardIndependentPoint →L[ℝ] ℝ ↦ D v) h |>.trans
    (show _ = _ by
      unfold inwardIndependentDeriv
      change 1 / 2 * (q.2.1⁻¹ * v.2.1) + _ = _
      rw [mul_assoc]
      rfl)

private theorem inwardIndependentDeriv_inv_add {a : ℝ} (ha : 0 < a) {q : InwardIndependentPoint}
    (hq : q ∈ inwardIndependentDomain a) (v : InwardIndependentPoint) {G : InwardIndependentPoint → ℝ}
    (hG : DifferentiableWithinAt ℝ G (inwardIndependentDomain a) q) :
    inwardIndependentDeriv a v (fun q ↦ q.2.1⁻¹ + G q) q =
      -(q.2.1⁻¹ ^ 2) * v.2.1 + inwardIndependentDeriv a v G q := by
  have hκ : q.2.1 ≠ 0 := (ha.trans_le hq.2.1).ne'
  have hh := (hasDerivAt_inv hκ).comp_hasFDerivAt q inwardRadialLinear.hasFDerivAt
  have h := (hh.hasFDerivWithinAt.add hG.hasFDerivWithinAt).fderivWithin
    (uniqueDiffOn_inwardIndependentDomain a q hq)
  exact congrArg (fun D : InwardIndependentPoint →L[ℝ] ℝ ↦ D v) h |>.trans
    (show _ = _ by
      unfold inwardIndependentDeriv
      change -(q.2.1 ^ 2)⁻¹ * v.2.1 + _ = _
      rw [inv_pow]
      rfl)

/-- Differentiating the evaluated potential gives the physical background
velocity plus the evaluation of the shifted velocity polynomial. -/
theorem inwardIndependentVelocity_eq {a ε : ℝ} (ha : 0 < a) (hε : ε ≠ 0)
    (N P d Λ : ℕ) (F H Gb : ℕ → SlowProfile a)
    (hx : ∀ j, (inwardProfileOperators a P d Λ).fast (Gb j + H j) = 0) :
    EqOn (fun q ↦ 2 * inwardIndependentDeriv a (0, 1, 0) (inwardIndependentPotential N d ε F H Gb) q)
      (fun q ↦ q.2.1⁻¹ + inwardIndependentPolynomial d ε
        (profileVelocityPolynomial N (inwardProfileOperators a P d Λ) F H Gb) q)
      (inwardIndependentDomain a) := by
  intro q hq
  let V := X ^ 2 * profilePolynomial N (profilePotential F H Gb)
  let O := inwardProfileOperators a P d Λ
  let φ := inwardIndependentPhasePullback a d ε q
  have hV := (contDiffOn_inwardIndependentPolynomial d ε V).differentiableOn (by simp) q hq
  have h := mul_fderivWithin_independent_radial P d Λ hε V hq
  rw [inwardIndependentPolynomial_apply d ε _ hq, chart_radial_potential O F H Gb hx φ] at h
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast, div_eq_mul_inv, ← Complex.ofReal_inv,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.re_ofReal_mul] at h
  change 2 * inwardIndependentDeriv a (0, 1, 0)
    (fun w ↦ (1 / 2 : ℝ) * Real.log w.2.1 + inwardIndependentPolynomial d ε V w) q =
      q.2.1⁻¹ + inwardIndependentPolynomial d ε (profileVelocityPolynomial N O F H Gb) q
  rw [inwardIndependentDeriv_log_add ha hq _ hV,
    inwardIndependentPolynomial_apply d ε _ hq]
  apply (mul_left_cancel₀ hε)
  unfold inwardIndependentDeriv
  change ε * (2 * (1 / 2 * q.2.1⁻¹ * 1 + fderivWithin ℝ (inwardIndependentPolynomial d ε V)
    (inwardIndependentDomain a) q (0, 1, 0))) = _
  linear_combination 2 * h

private theorem sq_mul_inwardIndependentDeriv_iterate {a ε : ℝ} {q : InwardIndependentPoint}
    (hq : q ∈ inwardIndependentDomain a) (e : InwardIndependentPoint)
    {G B : InwardIndependentPoint → ℝ}
    (hB : DifferentiableWithinAt ℝ B (inwardIndependentDomain a) q)
    (h : EqOn (fun w ↦ ε * inwardIndependentDeriv a e G w) B (inwardIndependentDomain a)) :
    ε ^ 2 * inwardIndependentDeriv a e (inwardIndependentDeriv a e G) q =
      ε * inwardIndependentDeriv a e B q := by
  have he := fderivWithin_congr' (𝕜 := ℝ) h hq
  have hf : DifferentiableWithinAt ℝ (fun w ↦ ε * inwardIndependentDeriv a e G w)
      (inwardIndependentDomain a) q := hB.congr h (h hq)
  by_cases hε : ε = 0
  · simp [hε]
  have hg : DifferentiableWithinAt ℝ (inwardIndependentDeriv a e G) (inwardIndependentDomain a) q := by
    simpa only [← mul_assoc, inv_mul_cancel₀ hε, one_mul] using hf.const_mul ε⁻¹
  rw [fderivWithin_const_mul (uniqueDiffOn_inwardIndependentDomain a q hq) hg] at he
  have hh := congrArg (fun D : InwardIndependentPoint →L[ℝ] ℝ ↦ D e) he
  change ε * inwardIndependentDeriv a e (inwardIndependentDeriv a e G) q = inwardIndependentDeriv a e B q at hh
  linear_combination ε * hh

private theorem sq_mul_inwardIndependentDeriv_angle {a ε : ℝ} (ha : 0 < a)
    (N d : ℕ) (F H Gb : ℕ → SlowProfile a) (e : InwardIndependentPoint) (he : e.2.1 = 0)
    (K Y : SlowProfile a →ₗ[ℚ] SlowProfile a)
    (hd : ∀ (p : (SlowProfile a)[X]) (q : InwardIndependentPoint), q ∈ inwardIndependentDomain a →
      ε * inwardIndependentDeriv a e (inwardIndependentPolynomial d ε p) q =
        inwardIndependentPolynomial d ε (profileChartDerivative K Y p) q)
    {q : InwardIndependentPoint} (hq : q ∈ inwardIndependentDomain a) :
    let G := inwardIndependentPotential N d ε F H Gb
    let V := X ^ 2 * profilePolynomial N (profilePotential F H Gb)
    ε ^ 2 * inwardIndependentDeriv a e (inwardIndependentDeriv a e G) q =
      inwardIndependentPolynomial d ε
        (profileChartDerivative K Y (profileChartDerivative K Y V)) q := by
  intro G V
  let B := inwardIndependentPolynomial d ε (profileChartDerivative K Y V)
  have hB := (contDiffOn_inwardIndependentPolynomial d ε (profileChartDerivative K Y V))
    |>.differentiableOn (by simp) q hq
  have hh : EqOn (fun w ↦ ε * inwardIndependentDeriv a e G w) B (inwardIndependentDomain a) := by
    intro w hw
    have hV := (contDiffOn_inwardIndependentPolynomial d ε V).differentiableOn (by simp) w hw
    change ε * inwardIndependentDeriv a e
      (fun y ↦ (1 / 2 : ℝ) * Real.log y.2.1 + inwardIndependentPolynomial d ε V y) w = _
    rw [inwardIndependentDeriv_log_add ha hw e hV, he, mul_zero, zero_add]
    exact hd V w hw
  rw [sq_mul_inwardIndependentDeriv_iterate hq e hB hh]
  exact hd _ q hq

/-- With `L = ε²ℓ`, the real part of the scaled flat residual divided by
`ε²` is exactly the planar residual of the physically evaluated finite
potential. Conjugate symmetry keeps the actual velocity real in the reciprocal.
All physical derivatives are taken within the half-slab, including at its start. -/
theorem inwardScaledFlatResidual_re_div_eq_inwardIndependentModelResidual
    {a ε : ℝ} (ha : 0 < a) (hε : ε ≠ 0) (N P d Λ : ℕ) (ℓ : ℝ)
    (F H Gb : ℕ → SlowProfile a)
    (hx : ∀ j, (inwardProfileOperators a P d Λ).fast (Gb j + H j) = 0)
    (hreal : ∀ j, ∀ z : profileDomain a, LatticeConjSymmetric (profilePotential F H Gb j z))
    (q : InwardIndependentPoint) (hq : q ∈ inwardIndependentDomain a) :
    (inwardScaledFlatResidual N (inwardProfileOperators a P d Λ) (kappa a)
      (inwardProfileBackground a ha) (ell a ℓ) F H Gb
      (inwardIndependentPhasePullback a d ε q) ε).re / ε ^ 2 =
    inwardIndependentModelResidual a (ε ^ 2 * ℓ) P Λ ε (inwardIndependentPotential N d ε F H Gb) q := by
  let G := inwardIndependentPotential N d ε F H Gb
  let R := fun w ↦ 2 * inwardIndependentDeriv a (0, 1, 0) G w
  let φ := inwardIndependentPhasePullback a d ε q
  let E := layerPolynomialEval φ ε
  let O := inwardProfileOperators a P d Λ
  let r := profileVelocityPolynomial N O F H Gb
  let b := inwardProfileBackground a ha
  let U := inwardIndependentPolynomial d ε r
  let V := X ^ 2 * profilePolynomial N (profilePotential F H Gb)
  let A₁ := profileChartDerivative O.angle₁ O.space₁
  let A₂ := profileChartDerivative O.angle₂ O.space₂
  have hVelo := inwardIndependentVelocity_eq ha hε N P d Λ F H Gb hx
  have hU := (contDiffOn_inwardIndependentPolynomial d ε r).differentiableOn (by simp) q hq
  have hdir (e : InwardIndependentPoint) : inwardIndependentDeriv a e R q =
      -(q.2.1⁻¹ ^ 2) * e.2.1 + inwardIndependentDeriv a e U q := by
    unfold inwardIndependentDeriv
    rw [fderivWithin_congr' (𝕜 := ℝ) hVelo hq]
    exact inwardIndependentDeriv_inv_add ha hq e hU
  have hAngle₁ := sq_mul_inwardIndependentDeriv_angle (ε := ε) ha N d F H Gb
    (independentX P Λ ε) rfl O.angle₁ O.space₁
    (fun p _ hq' ↦ mul_fderivWithin_independent_angle₁ P d Λ hε p hq') hq
  have hAngle₂ := sq_mul_inwardIndependentDeriv_angle (ε := ε) ha N d F H Gb
    (independentY P Λ ε) rfl O.angle₂ O.space₂
    (fun p _ hq' ↦ mul_fderivWithin_independent_angle₂ P d Λ hε p hq') hq
  change ε ^ 2 * inwardIndependentDeriv a (independentX P Λ ε) (inwardIndependentDeriv a (independentX P Λ ε) G) q =
    inwardIndependentPolynomial d ε (A₁ (A₁ V)) q at hAngle₁
  change ε ^ 2 * inwardIndependentDeriv a (independentY P Λ ε) (inwardIndependentDeriv a (independentY P Λ ε) G) q =
    inwardIndependentPolynomial d ε (A₂ (A₂ V)) q at hAngle₂
  rw [inwardIndependentPolynomial_apply d ε _ hq] at hAngle₁ hAngle₂
  have htime := mul_fderivWithin_independent_time P d Λ hε r hq
  have hrad := mul_fderivWithin_independent_radial P d Λ hε r hq
  rw [inwardIndependentPolynomial_apply d ε _ hq] at htime hrad
  change ε * inwardIndependentDeriv a (independentTime P ε) U q = (E (profilePolyMap O.time r)).re at htime
  change ε * inwardIndependentDeriv a (0, 1, 0) U q =
    (E (profileChartDerivative O.fast O.slow r)).re at hrad
  have hX : E X = (ε : ℂ) := eval₂_X _ _
  have hC (f : SlowProfile a) : E (C f) = φ f := eval₂_C _ _
  have hφ : φ = layerProfileReconstruct ⟨q.2, hq.2⟩ d q.1 ((q.2.1 - 1) / ε) :=
    RingHom.ext (inwardIndependentPhasePullback_apply_of_mem _ _ hq.2)
  have hκ : φ (kappa a) = (q.2.1 : ℂ) := by
    rw [hφ]
    exact layerProfileReconstruct_zeroMode _ _ _ _ _ _
  have hℓ : φ (ell a ℓ) = (ℓ : ℂ) := by
    rw [hφ]
    exact layerProfileReconstruct_zeroMode _ _ _ _ _ _
  have hb : φ b = ((q.2.1⁻¹ : ℝ) : ℂ) := by
    rw [hφ, Complex.ofReal_inv]
    exact layerProfileReconstruct_zeroMode _ _ _ _ _ _
  have hrReal : conj (E r) = E r := by
    dsimp only [E, r, O]
    rw [hφ]
    exact conj_eval_velocity N P d Λ F H Gb hx hreal ⟨q.2, hq.2⟩ _ _
  have hR : φ b + E r = (R q : ℂ) := by
    have h := hVelo hq
    change R q = q.2.1⁻¹ + U q at h
    rw [h]
    change φ b + E r = ↑(q.2.1⁻¹ + inwardIndependentPolynomial d ε r q)
    rw [inwardIndependentPolynomial_apply d ε _ hq, hb, Complex.ofReal_add]
    exact congrArg (((q.2.1⁻¹ : ℝ) : ℂ) + ·)
      (Complex.ext rfl (by simpa only [Complex.ofReal_im] using Complex.conj_eq_iff_im.mp hrReal))
  have hTransport : (E (X * profilePolyMap O.time r)).re =
      ε ^ 2 * inwardIndependentDeriv a (independentTime P ε) R q := by
    rw [map_mul, hX, Complex.re_ofReal_mul, ← htime, hdir]
    change ε * (ε * _) = ε ^ 2 * (-(q.2.1⁻¹ ^ 2) * 0 + _)
    ring
  have hRadial : (E (X ^ 2 * (profilePolyMap O.slow r - C (b ^ 2)) +
      X * profilePolyMap O.fast r)).re = ε ^ 2 * inwardIndependentDeriv a (0, 1, 0) R q := by
    simp only [profileChartDerivative, map_add, map_mul, hX, Complex.add_re,
      Complex.re_ofReal_mul] at hrad
    simp only [map_add, map_sub, map_mul, map_pow, hC, hX, hb, ← Complex.ofReal_pow,
      Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re, hdir]
    linear_combination -ε * hrad
  have hHalf : φ (algebraMap ℚ (SlowProfile a) (1 / 2 : ℚ)) = (((1 / 2 : ℝ)) : ℂ) := by
    change (φ.comp (algebraMap ℚ (SlowProfile a))) (1 / 2 : ℚ) = _
    rw [map_div₀, map_one, map_ofNat, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat]
  apply (div_eq_iff (pow_ne_zero 2 hε)).2
  change (E (flatLinearPolynomial N O F H Gb + X ^ 4 * C (2 * ell a ℓ)) +
    (φ (kappa a) - (φ b + E r)⁻¹) *
      E (X ^ 2 * (profilePolyMap O.slow r - C (b ^ 2)) + X * profilePolyMap O.fast r)).re = _
  rw [hκ, hR, ← Complex.ofReal_inv, ← Complex.ofReal_sub]
  change (E (X * profilePolyMap O.time r +
    C (algebraMap ℚ (SlowProfile a) (1 / 2 : ℚ)) * (A₁ (A₁ V) + A₂ (A₂ V)) +
    X ^ 4 * C (2 * ell a ℓ)) +
    (↑(q.2.1 - (R q)⁻¹) : ℂ) *
      E (X ^ 2 * (profilePolyMap O.slow r - C (b ^ 2)) + X * profilePolyMap O.fast r)).re = _
  -- Keep the transport and radial polynomials intact until the real evaluations are substituted.
  rw [Complex.add_re, Complex.re_ofReal_mul, hRadial, map_add, Complex.add_re,
    map_add, Complex.add_re, hTransport]
  simp only [map_mul, map_add, map_pow, hC, hHalf, hX, hℓ, map_ofNat,
    ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_pow,
    Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re]
  change _ = (inwardIndependentDeriv a (independentTime P ε) R q + (q.2.1 - 1 / R q) *
    inwardIndependentDeriv a (0, 1, 0) R q +
    (inwardIndependentDeriv a (independentX P Λ ε) (inwardIndependentDeriv a (independentX P Λ ε) G) q +
      inwardIndependentDeriv a (independentY P Λ ε) (inwardIndependentDeriv a (independentY P Λ ε) G) q) / 2 +
    2 * (ε ^ 2 * ℓ)) * ε ^ 2
  change ε ^ 2 * _ = (E (A₁ (A₁ V))).re at hAngle₁
  change ε ^ 2 * _ = (E (A₂ (A₂ V))).re at hAngle₂
  rw [← hAngle₁, ← hAngle₂, one_div]
  ring



namespace InwardSequenceStage

variable {ι : Type*} {a J D d D₁ : ι → ℝ} {aStar : ℝ} {N Λ M : ℕ}
variable {hN : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ}
variable (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
variable {p : ∀ u k, InitialProfile (a u) (incidentLabels hN hΛ) ((P u).envelope k)}
variable {S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count)}
variable (hist : ∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u) hN hΛ
  (fun _ ↦ p u) c ℓ M (S u))
variable (ha : ∀ u, a u ∈ Icc (1 / 2 : ℝ) 1)
variable (hc : c 0 = 1)
variable (hrec : ∀ j : ℕ, 0 < j →
  (j : ℝ) * radialStationaryLogCoeff c j = c j - (if j = 1 then 2 else 0))
variable (hforcing : ∀ u k,
  let A := incidentLabels hN hΛ
  resonantModes A.P A.d Λ (firstInwardForcing A.P A.d Λ (p u k).F0 (p u k).qIn) = 0)
variable (hquarter : ∀ u k (j : AngularIndex N), ∀ t ∈ Ici (a u), ∀ y,
  |angularTemporal N j * incidentAmplitude N Λ ((P u).envelope k) y *
    burgIntegral (angularDamping N Λ j) t| ≤ 1 / 4)
variable (hD : ∀ u, 1 ≤ D u) (hJ : ∀ u, 12 * D u ≤ J u) (hD₁ : ∀ u, 1 ≤ D₁ u)
variable (H₀ : ∀ u, InwardSmoothBackground (a u))
variable (hinit : ∀ u,
  let A := incidentLabels hN hΛ
  let V := fun k (_ : ℕ) ↦ (H₀ u).chart ((P u).centers k)
    (P u).chart_pos (P u).chart_lt (P u).chart_inside
  let F := fun k ↦ (p u k).firstInwardInput
  let Gb := radialPotentialCoeff (a u) c ℓ
  let R := fun k ↦ inwardResonantKnownResidual A ℓ 2 (F k) (V k) Gb
  ∃ hR : ∀ k, RapidProfile (a u) univ (R k).representative,
    let G := fun k ↦ inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ 2
      (inwardAxialPotentialUpdate A.P A.d Λ 2 (F k) (V k) Gb) (V k) Gb
      (IncidentLabels.incidentTransportVelocity hN hΛ ((P u).envelope_smooth k)
        ((P u).envelope_compact k) (hquarter u k)
        ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (ha u).1) (hR k))
    S u 0 = initial (fun _ : Unit ↦ P u) (fun _ ↦ p u)
      (fun _ k ↦ G k 1) (fun _ k ↦ G k 2) (fun _ ↦ H₀ u))
variable (hfirst : ∀ u, SolvesInwardSphericalHeat (J u)
  (globalFirstHeatSource N Λ (P u).centers (P u).envelope (P u).radius_ge_one (hD u)) (H₀ u))
variable (hdiag : ∀ u k (t : ℝ), a u < t → ∀ w,
  incidentHeatSource N Λ ((P u).envelope k) t w 0 =
    slowIncidentSource Finset.univ (fun _ ↦ incidentAmplitude N Λ ((P u).envelope k))
      (incidentVelocity N Λ) (angularDamping N Λ) t w)
variable (B : ℕ → ℝ)
variable (hB : ∀ u k n y, ‖iteratedFDeriv ℝ n ((P u).envelope k) y‖ ≤ B n)
variable (hfast₀ : ∀ n j b s : ℕ, ∃ C ≥ (0 : ℝ), ∀ u k m, m ≤ 2 →
      ∀ l ≤ n, ∀ w ≤ j, ∀ z : profileDomain (a u),
        profileSlowWeight (tsupport ((P u).envelope k)) b s z * ((S u 0).fast () k m).jetSeminorm l w z ≤
          C * D₁ u ^ (8 * m))
variable (hslow₀ : ∀ n b : ℕ, ∃ C ≥ (0 : ℝ), ∀ u l (w : List (Fin 3 × Fin 3)),
      l + w.length ≤ n → ∀ t ≥ a u, ∀ y : UnitSphere,
        |scaledSphereWord (J u) w (fun x ↦ iteratedDerivWithin l
          (fun s ↦ ((S u 0).slow () 0).value (s, x)) (Ici (a u)) t) y| ≤
          C * D₁ u ^ 2 / (1 + t / D₁ u ^ 2) ^ b)

variable {ε α : ι → ℝ} (hℓ : 0 < ℓ)
variable (hchartScale : ∀ u, D u = ε u ^ (-(1 / 256 : ℝ)))
variable (hheatScale : ∀ u, D₁ u = ε u ^ (-(1 / 128 : ℝ)))
variable (hradius : ∀ u, J u = nullSphereRadius (α u * (ε u ^ 2 * ℓ)))

private theorem inward_uniform_finite_bounds {I : Type*} [Fintype I] [Nonempty I]
    {p : I → ℝ → ℝ → Prop}
    (hp : ∀ i, ∃ C ≥ (0 : ℝ), ∃ η > (0 : ℝ), p i C η)
    (hm : ∀ i {C C' η η'}, C ≤ C' → η' ≤ η → p i C η → p i C' η') :
    ∃ C ≥ (0 : ℝ), ∃ η > (0 : ℝ), ∀ i, p i C η := by
  classical
  choose C hC η hη hp using hp
  have hne : (Finset.univ : Finset I).Nonempty := Finset.univ_nonempty
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ ↦ hC i,
    Finset.univ.inf' hne η, (Finset.lt_inf'_iff hne).2 (fun i _ ↦ hη i), ?_⟩
  intro i
  exact hm i (Finset.single_le_sum (fun i _ ↦ hC i) (Finset.mem_univ i))
    (Finset.inf'_le _ (Finset.mem_univ i)) (hp i)

include hist hc hrec hforcing hquarter hD hJ hD₁ H₀ hinit hfirst hdiag B hB hfast₀ hslow₀
  hℓ hchartScale hheatScale hradius in
/-- The rational evaluation of the untapered flat series has small mixed jets
on the closed packet cores uniformly in both free angles. The history cancels
the low nonzero modes and the surviving spherical heat coefficients contribute
only the chart defect. The estimate includes the initial radial endpoint. -/
theorem History.exists_norm_iteratedFDerivWithin_inward_independent_flat_series_le
    (j : ℕ) (accuracy : ℝ) :
    ∀ r, inwardCoreResidualStage j accuracy ≤ r → r ≤ M → ∀ K, r + 1 < K →
      ∃ C ≥ (0 : ℝ), ∃ η > (0 : ℝ), ∀ u,
        ε u ∈ Ioo 0 η → 0 < α u →
        |1 / α u - ε u ^ 2 * ℓ * Real.exp (1 / ε u)| ≤ 1 / 2 →
        ∀ k (θ : ℝ × ℝ) (κ : Ici (a u)) (y : UnitSphere),
          (κ : ℝ) ≤ 2 * ε u ^ (-(1 / 32 : ℝ)) →
          dist y ((P u).centers k) ≤ 3 * D u / J u →
          ∀ n ≤ j,
          let A := incidentLabels hN hΛ
          let F := truncateProfile (r + 3) ((S u r).fast () k)
          let H := truncateProfile (r + 1) (fun l ↦ ((S u r).slow () l).chart
            ((P u).centers k) (P u).chart_pos (P u).chart_lt (P u).chart_inside)
          let O := inwardProfileOperators (a u) A.P A.d Λ
          let Gb := radialPotentialCoeff (a u) c ℓ
          let s : Set InwardIndependentPoint := univ ×ˢ
            (Icc (a u) (2 * ε u ^ (-(1 / 32 : ℝ))) ×ˢ univ)
          let x : InwardIndependentPoint := (θ, κ, frameProjection ((P u).centers k) (J u • (y : Space)))
          let flat := fun z ↦ inwardScaledFlatResidual K O (kappa (a u))
            (inwardProfileBackground (a u) ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (ha u).1))
            (ell (a u) ℓ) F H Gb (inwardIndependentPhasePullback (a u) A.d (ε u) z) (ε u) /
              (ε u : ℂ) ^ 2
          ContDiffOn ℝ n flat s ∧ ‖iteratedFDerivWithin ℝ n flat s x‖ ≤ C * ε u ^ accuracy := by
  classical
  intro r hr hrM K hK
  let R (n : Fin (j + 1)) := (exists_inward_rational_tail_scale_le_rpow n.val 1 accuracy).choose
  have hR (n : Fin (j + 1)) :=
    (exists_inward_rational_tail_scale_le_rpow n.val 1 accuracy).choose_spec
  change max 2 (∑ n, R n) ≤ r at hr
  let A := incidentLabels hN hΛ
  have ha₀ (u : ι) : 0 < a u := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (ha u).1
  let Hfull (u : ι) (s : ℕ) (k : Fin (P u).count) (i : ℕ) :=
    ((S u s).slow () i).chart ((P u).centers k) (P u).chart_pos (P u).chart_lt (P u).chart_inside
  let F (u : ι) (s : ℕ) (k : Fin (P u).count) := truncateProfile (s + 3) ((S u s).fast () k)
  let H (u : ι) (s : ℕ) (k : Fin (P u).count) := truncateProfile (s + 1) (Hfull u s k)
  let Gb (u : ι) := radialPotentialCoeff (a u) c ℓ
  let O (u : ι) := inwardProfileOperators (a u) A.P A.d Λ
  let bg (u : ι) := inwardProfileBackground (a u) (ha₀ u)
  let Q (u : ι) (k : Fin (P u).count) :=
    inwardFlatNumerator K (O u) (kappa (a u)) (ell (a u) ℓ) (F u r k) (H u r k) (Gb u)
  let V (u : ι) (k : Fin (P u).count) :=
    C (kappa (a u)) * profileVelocityPolynomial K (O u) (F u r k) (H u r k) (Gb u)
  let W (u : ι) (z : InwardIndependentPoint) := D₁ u ^ 8 * (1 + z.2.1)
  let T (u : ι) := 1 + inwardIndependentPhaseSlope / ε u
  let T₀ := 1 + inwardIndependentPhaseSlope
  have hT₀ : 0 ≤ T₀ := by unfold T₀ inwardIndependentPhaseSlope; positivity
  let φ (u : ι) := inwardIndependentPhasePullback (a u) A.d (ε u)
  have hfast : ∀ n j b : ℕ, ∃ C ≥ (0 : ℝ), ∀ u k m, m ≤ 2 →
      ∀ l ≤ n, ∀ w ≤ j, ∀ z : profileDomain (a u),
        (1 + |z.val.1|) ^ b * ((S u 0).fast () k m).jetSeminorm l w z ≤ C * D₁ u ^ (8 * m) := by
    intro n j b
    obtain ⟨C, hC, hf⟩ := hfast₀ n j b 0
    exact ⟨C, hC, fun u k m hm l hl w hw z ↦ by
      simpa only [profileSlowWeight, pow_zero, mul_one] using hf u k m hm l hl w hw z⟩
  obtain ⟨Lq, Lv, hLq, hLv, hjet⟩ :=
    History.exists_uniform_flat_independent_coefficient_jet_budgets_of_varying_starts
      P hist ha hD hJ hD₁ B hB hfast hslow₀ K
  obtain ⟨Bq, hBq, Bv, hBv, hjet⟩ := hjet j
  obtain ⟨ηv, hηv, hsmall⟩ := exists_inward_rational_tail_smallness Lv hBv
  obtain ⟨Cslow, hCslow, _, hslow⟩ := History.exists_uniform_weighted_jets_of_varying_starts
    P hist ha hD hJ hD₁ B hB (fun u k ↦ tsupport ((P u).envelope k)) hfast₀ hslow₀ (j + 2) 0 0 0
  let m := r + 1
  let r' := r - 2
  have hr₂ : 2 ≤ r := (le_max_left _ _).trans hr
  have hr'm : r' + 3 = m := by dsimp only [r', m]; omega
  have hmR (n : Fin (j + 1)) : R n ≤ m :=
    (Finset.single_le_sum (fun i _ ↦ Nat.zero_le (R i)) (Finset.mem_univ n)).trans
      ((le_max_right 2 _).trans (hr.trans (Nat.le_succ _)))
  let Lres (u : ι) (k : Fin (P u).count) (i : ℕ) :=
    profileResidualCoeff (O u) (kappa (a u)) (ell (a u) ℓ) i
      ((S u r).fast () k) (Hfull u r k) (Gb u)
  let Res (u : ι) (k : Fin (P u).count) := profilePolynomial m (Lres u k)
  have hstage (u : ι) (k : Fin (P u).count) :=
    (hist u).defect_stages (fun _ : Unit ↦ P u) (ha₀ u).le hc hrec
      (fun _ ↦ hforcing u) (fun _ ↦ hquarter u) (fun _ ↦ hD u) (fun _ ↦ hJ u)
      (fun _ ↦ H₀ u) (by
        obtain ⟨hR, hG⟩ := hinit u
        exact ⟨fun _ ↦ hR, hG⟩) r hrM () k
  have htrunc (u : ι) (k : Fin (P u).count) :
      profilePolynomial (m + 2) (Q u k).coeff =
        profilePolynomial (m + 2) ((1 + V u k) * (X ^ 2 * Res u k)).coeff := by
    have he := (hist u).truncate_inwardFlatNumerator_eq (fun _ : Unit ↦ P u) (ha₀ u)
      (r := r') (s := r) (K := K) (Nat.sub_le _ _) hrM (by omega) () k
    have hR' : profilePolynomial (r' + 3) (fun i ↦ profileResidualCoeff
        (O u) (kappa (a u)) (ell (a u) ℓ) i ((S u r').fast () k) (Hfull u r' k) (Gb u)) =
        Res u k := by
      unfold Res
      rw [← hr'm]
      apply Finset.sum_congr rfl
      intro i hi
      exact congrArg (monomial i) ((hist u).residual_eq_through_top (fun _ : Unit ↦ P u)
        (Nat.sub_le r 2) hrM (show i ≤ r' + 2 by have := Finset.mem_range.mp hi; omega) () k).symm
    change profilePolynomial (r' + 5) (Q u k).coeff =
      profilePolynomial (r' + 5) ((1 + V u k) * (X ^ 2 * _)).coeff at he
    rwa [hR', show r' + 5 = m + 2 by omega] at he
  obtain ⟨q, hq⟩ := exists_nat_ge (accuracy + j)
  obtain ⟨Bres, hBres, ηr, hηr, hres⟩ :=
    inward_uniform_finite_bounds (I := Fin (j + 1))
      (p := fun l C η ↦ ∀ u, ε u ∈ Ioo 0 η → 0 < α u →
        |1 / α u - ε u ^ 2 * ℓ * Real.exp (1 / ε u)| ≤ 1 / 2 →
        ∀ k (κ : Ici (a u)) (y : UnitSphere), dist y ((P u).centers k) ≤ 3 * D u / J u →
        ∀ i ≤ r, ‖iteratedFDerivWithin ℝ l.val
          (jointResidualRepresentative (P u) hN hΛ c ℓ (S u r) k i) (profileDomain (a u))
          (κ, frameProjection ((P u).centers k) (J u • (y : Space)))‖ ≤ C * ε u ^ q)
      (fun l ↦ by
        obtain ⟨C, hC, η, hη, h⟩ := History.exists_norm_joint_residual_jet_le_pow_of_varying_starts
          P hist ha hc hrec hforcing hquarter hD hJ hD₁ H₀ hinit hfirst hdiag
          hℓ hchartScale hheatScale hradius l.val q
          ⟨Cslow, hCslow, fun s hs u n hn k w hkw ↦ hslow s hs u n hn k w (by omega)⟩
        exact ⟨C, hC, η, hη, fun u he hal hrnd k κ y hy ↦
          (h u he hal hrnd r hrM k κ y hy).1⟩)
      (fun i _ _ _ _ hC hη h u he hal hrnd k κ y hy n hn ↦
        (h u ⟨he.1, he.2.trans_le hη⟩ hal hrnd k κ y hy n hn).trans
          (mul_le_mul_of_nonneg_right hC (pow_nonneg he.1.le _)))
  let slab (u : ι) : Set InwardIndependentPoint :=
    univ ×ˢ (Icc (a u) (2 * ε u ^ (-(1 / 32 : ℝ))) ×ˢ univ)
  let point (u : ι) (k : Fin (P u).count) (θ : ℝ × ℝ) (κ : Ici (a u)) (y : UnitSphere) :
      InwardIndependentPoint := (θ, κ, frameProjection ((P u).centers k) (J u • (y : Space)))
  let flat (u : ι) (k : Fin (P u).count) (z : InwardIndependentPoint) :=
    inwardScaledFlatResidual K (O u) (kappa (a u)) (bg u) (ell (a u) ℓ)
      (F u r k) (H u r k) (Gb u) (φ u z) (ε u) / (ε u : ℂ) ^ 2
  have hcomplex : ∃ C ≥ (0 : ℝ), ∃ η > (0 : ℝ), ∀ n : Fin (j + 1), ∀ u,
      ε u ∈ Ioo 0 η → 0 < α u →
      |1 / α u - ε u ^ 2 * ℓ * Real.exp (1 / ε u)| ≤ 1 / 2 →
      ∀ k θ (κ : Ici (a u)) (y : UnitSphere), (κ : ℝ) ≤ 2 * ε u ^ (-(1 / 32 : ℝ)) →
      dist y ((P u).centers k) ≤ 3 * D u / J u →
      ContDiffOn ℝ n.val (flat u k) (slab u) ∧
      ‖iteratedFDerivWithin ℝ n.val (flat u k) (slab u) (point u k θ κ y)‖ ≤
        C * ε u ^ accuracy := by
    apply inward_uniform_finite_bounds
    · intro n
      obtain ⟨Ct, hCt, htail⟩ :=
        exists_norm_iteratedFDerivWithin_inward_rational_tail_le (E := InwardIndependentPoint) n.val
      obtain ⟨Cd, hCd, hdiv⟩ := exists_norm_iteratedFDerivWithin_inward_div_le
        (E := InwardIndependentPoint) n.val
      let Cret : ℝ := (m : ℝ) ^ 2 * 2 ^ n.val * (1 + Bv)
      refine ⟨Ct * Lq * Bq * (3 ^ (m + 6) * T₀ ^ n.val) +
        Cd * (Cret * Bres) * T₀ ^ n.val, by dsimp [Cret]; positivity,
        min ηv ηr, lt_min hηv.1 hηr, ?_⟩
      intro u he hal hrnd k θ κ y hκ hy
      have he₀ := he.1
      have he₁ : ε u ≤ 1 := (he.2.trans_le (min_le_left _ _)).le.trans hηv.2
      let s := slab u
      let x := point u k θ κ y
      have hrad : (1 : ℝ) ≤ ε u ^ (-(1 / 32 : ℝ)) := by
        simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos he₀ he₁ (by norm_num : -(1 / 32 : ℝ) ≤ 0)
      have hbc : a u < 2 * ε u ^ (-(1 / 32 : ℝ)) := by
        linarith only [(ha u).2, hrad]
      have hs : UniqueDiffOn ℝ s :=
        uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc hbc).prod uniqueDiffOn_univ)
      have hm : MapsTo Prod.snd s (profileDomain (a u)) :=
        fun _ hz ↦ ⟨hz.2.1.1, hz.2.2⟩
      have hx : x ∈ s := ⟨mem_univ _, ⟨κ.property, hκ⟩, mem_univ _⟩
      have hDpow : D₁ u ^ 8 ≤ ε u ^ (-(1 / 16) : ℝ) := by
        rw [hheatScale u, ← Real.rpow_natCast, ← Real.rpow_mul he₀.le]
        norm_num
      have hκ₀ (z : InwardIndependentPoint) (hz : z ∈ s) : 0 ≤ z.2.1 :=
        (ha₀ u).le.trans (hm hz).1
      have hW (z : InwardIndependentPoint) (hz : z ∈ s) : 1 ≤ W u z :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (hD₁ u)) (by linarith only [hκ₀ z hz])
      have hsmall' (z : InwardIndependentPoint) (hz : z ∈ s) :
          ((Lv : ℝ) * Bv + 1) * (ε u * W u z ^ 3) ≤ 1 / 2 :=
        hsmall ⟨he₀, (he.2.trans_le (min_le_left _ _)).le⟩ (hD₁ u) (hκ₀ z hz)
          hDpow hz.2.1.2
      have hT : 1 ≤ T u := one_le_inward_independent_phase_derivative_scale he₀
      have hTscale : T u ≤ T₀ / ε u := inward_independent_phase_derivative_scale_le he₀ he₁
      obtain ⟨hqsm, hvsm, hcoeff⟩ := hjet u r hrM k he₀ he₁ hs hm
      let v (i : ℕ) (z : InwardIndependentPoint) := φ u z ((V u k).coeff i)
      let g (z : InwardIndependentPoint) := 1 + ∑ i ∈ Finset.Ico 1 Lv, ε u ^ i • v i z
      have hn : n.val ≤ j := Nat.le_of_lt_succ n.isLt
      have hvsm' (i : ℕ) : ContDiffOn ℝ n.val (v i) s := (hvsm i).of_le (by simp)
      have hvj (z : InwardIndependentPoint) (hz : z ∈ s) (l : ℕ) (hl : l ≤ n.val) (i : ℕ) :
          ‖iteratedFDerivWithin ℝ l (v i) s z‖ ≤ (Bv * T u ^ l) * W u z ^ (i + 2) :=
        (hcoeff z hz l (hl.trans hn) i).2
      obtain ⟨hg, hgj⟩ := core_velocity_jet hs n.val Lv v (W u)
        he₀ hBv hT hW hsmall' hvsm' hvj
      have hvzero : (V u k).coeff 0 = 0 := by simp [V, profileVelocityPolynomial]
      have hge (z : InwardIndependentPoint) : layerPolynomialEval (φ u z) (ε u) (1 + V u k) = g z :=
        eval_velocity_series (φ u z) (ε u) (V u k) Lv hvzero (hLv u r hrM k)
      have hge' (z : InwardIndependentPoint) :
          1 + φ u z (kappa (a u)) * layerPolynomialEval (φ u z) (ε u)
            (profileVelocityPolynomial K (O u) (F u r k) (H u r k) (Gb u)) = g z := by
        rw [← hge, map_add, map_one]
        simp only [V, map_mul, show layerPolynomialEval (φ u z) (ε u) (C (kappa (a u))) =
          φ u z (kappa (a u)) from eval₂_C _ _]
      -- Apply the flat remainder estimate at the current start to bound the velocity
      -- away from zero. Use its underlying rational-tail estimate below for a
      -- constant uniform in the coefficient rings of the varying starts.
      obtain ⟨_, _, hflatTail⟩ := exists_norm_iteratedFDerivWithin_inward_flat_remainder_le
        (A := SlowProfile (a u)) (E := InwardIndependentPoint) n.val
      have hglow (z : InwardIndependentPoint) (hz : z ∈ s) : (1 / 2 : ℝ) ≤ ‖g z‖ := by
        rw [← hge' z]
        exact (hflatTail hs (φ u) K (O u) (kappa (a u)) (bg u) (ell (a u) ℓ)
          (F u r k) (H u r k) (Gb u) m Lq Lv (W u)
          (kappa_mul_inward_profile_background (ha₀ u)) he₀ hBq hBv hT hW hsmall'
          (hLq u r hrM k) (hLv u r hrM k)
          (fun i _ ↦ (hqsm i).of_le (by simp)) (fun i _ ↦ hvsm' i)
          (fun z hz l hl i _ ↦ (hcoeff z hz l (hl.trans hn) i).1)
          (fun z hz l hl i _ ↦ hvj z hz l hl i) z hz).1
      have hgne (z : InwardIndependentPoint) (hz : z ∈ s) : g z ≠ 0 := by
        intro hz₀
        have h := hglow z hz
        rw [hz₀, norm_zero] at h
        norm_num at h
      let v' (i : ℕ) (z : InwardIndependentPoint) :=
        (ε u : ℂ) ^ i * φ u z ((1 + V u k).coeff i)
      let R' (i : ℕ) (z : InwardIndependentPoint) :=
        (ε u : ℂ) ^ i * φ u z ((Res u k).coeff i)
      let f (z : InwardIndependentPoint) :=
        ∑ l ∈ Finset.range m, ∑ ij ∈ Finset.antidiagonal l, v' ij.1 z * R' ij.2 z
      have hsm (p : SlowProfile (a u)) :
          ContDiffOn ℝ ∞ (fun z ↦ φ u z p) s :=
        (p.contDiffOn_and_norm_iteratedFDerivWithin_inward_independent_reconstruct A.d he₀ he₁ hs hm).1
      have hv' (i : ℕ) : ContDiffOn ℝ ∞ (v' i) s := contDiffOn_const.mul (hsm _)
      have hR' (i : ℕ) : ContDiffOn ℝ ∞ (R' i) s := contDiffOn_const.mul (hsm _)
      have hf : ContDiffOn ℝ n.val f s :=
        ContDiffOn.sum fun l _ ↦ ContDiffOn.sum fun ij _ ↦
          ((hv' ij.1).mul (hR' ij.2)).of_le (by simp)
      have hv'j (i : ℕ) (_ : i < m) (l : ℕ) (hl : l ≤ n.val) :
          ‖iteratedFDerivWithin ℝ l (v' i) s x‖ ≤ (1 + Bv) * T u ^ l := by
        by_cases hi : i = 0
        · subst i
          have hv'₀ : v' 0 = fun _ ↦ 1 := by
            funext z
            change (ε u : ℂ) ^ 0 * φ u z ((1 + V u k).coeff 0) = 1
            rw [pow_zero, one_mul, coeff_add, AddMonoidAlgebra.coeff_one_zero, hvzero, add_zero, map_one]
          rw [hv'₀]
          by_cases hl₀ : l = 0
          · subst l
            simp only [norm_iteratedFDerivWithin_zero, norm_one, pow_zero, mul_one]
            exact le_add_of_nonneg_right hBv
          · rw [iteratedFDerivWithin_const_of_ne hl₀, Pi.zero_apply, norm_zero]
            exact mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans hT) _)
        · have heq : v' i = fun z ↦ (ε u : ℂ) ^ i * v i z := by
            funext z
            simp only [v', v, coeff_add, coeff_one, ite_eq_right hi, zero_add]
          rw [heq]
          have hsmall₀ : ε u * W u x ^ 3 ≤ 1 :=
            ((le_mul_of_one_le_left (by
              exact mul_nonneg he₀.le (pow_nonneg (zero_le_one.trans (hW x hx)) _))
              (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hBv))).trans
              (hsmall' x hx)).trans (by norm_num)
          exact (core_scaled_velocity_jet hs hx ((hvsm i).of_le (by simp))
            he₀ hBv hT (hW x hx) hsmall₀ (Nat.pos_of_ne_zero hi) (hvj x hx l hl i)).trans
            (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
              (pow_nonneg (zero_le_one.trans hT) _))
      have hR'j (i : ℕ) (hi : i < m) (l : ℕ) (hl : l ≤ n.val) :
          ‖iteratedFDerivWithin ℝ l (R' i) s x‖ ≤ Bres * ε u ^ q := by
        by_cases hi₂ : i ≤ 1
        · have heq : R' i = 0 := by
            funext z
            have hz₀ : Lres u k i = 0 :=
              (hstage u k).residual_low_zero i (by omega) hi₂
            change (ε u : ℂ) ^ i * φ u z ((profilePolynomial m (Lres u k)).coeff i) = 0
            rw [coeff_profilePolynomial, ite_eq_left hi, hz₀, map_zero, mul_zero]
          rw [heq, iteratedFDerivWithin_zero, Pi.zero_apply, norm_zero]
          positivity
        · let G := jointResidualRepresentative (P u) hN hΛ c ℓ (S u r) k (i - 2)
          have hG := contDiffOn_jointResidualRepresentative (P u) hN hΛ c ℓ (S u r) k (i - 2)
          have heq : EqOn (R' i) ((ε u ^ i : ℝ) • (fun z : InwardIndependentPoint ↦ G z.2)) s := by
            intro z hz
            have hzero : ∀ q ≠ 0, Lres u k i ⟨z.2, hm hz⟩ q = 0 :=
              (hstage u k).residual_off_joint_zero i (by omega) _
            rw [show R' i z = (ε u : ℂ) ^ i * φ u z (Lres u k i) by
              simp only [R', Res, coeff_profilePolynomial, ite_eq_left hi],
              show φ u z (Lres u k i) = Lres u k i ⟨z.2, hm hz⟩ 0 by
                change inwardIndependentPhasePullback (a u) A.d (ε u) z (Lres u k i) = _
                rw [inwardIndependentPhasePullback_apply_of_mem _ z (hm hz)]
                exact core_zero_mode_reconstruct _ _ _ _ _ hzero]
            simp only [Pi.smul_apply, Complex.real_smul, Complex.ofReal_pow]
            congr 1
            unfold G jointResidualRepresentative
            dsimp only
            rw [show i - 2 + 2 = i by omega]
            exact ((Lres u k i).representative_apply ⟨z.2, hm hz⟩ 0).symm
          have hGsm : ContDiffOn ℝ l (fun z : InwardIndependentPoint ↦ G z.2) s :=
            (hG.comp contDiffOn_snd hm).of_le (by simp)
          rw [iteratedFDerivWithin_congr heq hx l,
            iteratedFDerivWithin_const_smul_apply (hGsm x hx) hs hx,
            norm_smul, Real.norm_of_nonneg (pow_nonneg he₀.le _)]
          have hjoint : ‖iteratedFDerivWithin ℝ l G (profileDomain (a u)) x.2‖ ≤
              Bres * ε u ^ q :=
            hres ⟨l, Nat.lt_succ_of_le (hl.trans hn)⟩ u
              ⟨he₀, he.2.trans_le (min_le_right _ _)⟩ hal hrnd k κ y hy (i - 2) (by omega)
          exact (mul_le_mul_of_nonneg_left ((independent_snd_jet hs hm hx hG l).trans hjoint)
            (pow_nonneg he₀.le _)).trans
              (mul_le_of_le_one_left (by positivity) (pow_le_one₀ he₀.le he₁))
      have hfj (l : ℕ) (hl : l ≤ n.val) :
          ‖iteratedFDerivWithin ℝ l f s x‖ ≤ (Cret * (Bres * ε u ^ q)) * T u ^ l := by
        have h := core_retained_jet hs hx m l v' R' (by positivity)
          (mul_nonneg hBres (pow_nonneg he₀.le _)) hT
          (fun i ↦ (hv' i).of_le (by simp)) (fun i ↦ (hR' i).of_le (by simp))
          (fun i hi k hk ↦ hv'j i hi k (hk.trans hl))
          (fun i hi k hk ↦ hR'j i hi k (hk.trans hl))
        refine h.trans ?_
        dsimp only [Cret]
        have hp : (2 : ℝ) ^ l ≤ 2 ^ n.val := pow_le_pow_right₀ (by norm_num) hl
        gcongr
      have hret := hdiv hs hx hf hg hgne (hglow x hx) (hgj x hx).1
        (show 0 ≤ Cret * (Bres * ε u ^ q) by dsimp [Cret]; positivity)
        hT hfj (hgj x hx).2
      let qi (i : ℕ) (z : InwardIndependentPoint) := φ u z ((Q u k).coeff i)
      let tail (z : InwardIndependentPoint) :=
        ((∑ i ∈ Finset.Ico (m + 2) Lq, ε u ^ i • qi i z) / g z) / (ε u : ℂ) ^ 2
      have htail' := (htail hs qi v m Lq Lv (W u) he₀ hBq hBv hT hW hsmall'
        (fun i _ ↦ (hqsm i).of_le (by simp)) (fun i _ ↦ hvsm' i)
        (fun z hz l hl i _ ↦ (hcoeff z hz l (hl.trans hn) i).1)
        (fun z hz l hl i _ ↦ hvj z hz l hl i) x hx).2
      have htailScale := hR n m (hmR n) he₀ he₁ (hD₁ u) (hκ₀ x hx) hDpow hκ
        (zero_le_one.trans hT) (show T u ≤ T₀ * ε u ^ (-(1 : ℝ)) by
          rw [Real.rpow_neg he₀.le, Real.rpow_one, ← div_eq_mul_inv]
          exact hTscale)
      have htailBound :
          ‖iteratedFDerivWithin ℝ n.val tail s x‖ ≤
            (Ct * Lq * Bq * (3 ^ (m + 6) * T₀ ^ n.val)) * ε u ^ accuracy := by
        refine htail'.trans ?_
        calc
          _ = (Ct * Lq * Bq) * (W u x ^ 6 * (ε u * W u x) ^ m * T u ^ n.val) := by ring
          _ ≤ (Ct * Lq * Bq) * (3 ^ (m + 6) * T₀ ^ n.val * ε u ^ accuracy) :=
            mul_le_mul_of_nonneg_left htailScale (by positivity)
          _ = _ := by ring
      have hretBound : ‖iteratedFDerivWithin ℝ n.val (fun z ↦ f z / g z) s x‖ ≤
          (Cd * (Cret * Bres) * T₀ ^ n.val) * ε u ^ accuracy := by
        refine hret.trans ?_
        calc
          _ = (Cd * (Cret * Bres)) * (ε u ^ q * T u ^ n.val) := by ring
          _ ≤ (Cd * (Cret * Bres)) * (T₀ ^ n.val * ε u ^ accuracy) :=
            mul_le_mul_of_nonneg_left (core_scaled_rpow he₀ he₁ hT hT₀ hTscale hn hq)
              (by dsimp [Cret]; positivity)
          _ = _ := by ring
      have htailSm : ContDiffOn ℝ n.val tail s := by
        have hsum : ContDiffOn ℝ n.val
            (fun z ↦ ∑ i ∈ Finset.Ico (m + 2) Lq, ε u ^ i • qi i z) s :=
          ContDiffOn.sum fun i _ ↦ ((hqsm i).of_le (by simp :
            (n.val : ℕ∞ω) ≤ ∞)).const_smul (ε u ^ i)
        simpa only [tail, div_eq_mul_inv, Pi.inv_apply] using (hsum.mul (hg.inv hgne)).mul
          (contDiffOn_const (c := ((ε u : ℂ) ^ 2)⁻¹))
      have hretSm : ContDiffOn ℝ n.val (fun z ↦ f z / g z) s := by
        simpa only [div_eq_mul_inv, Pi.inv_apply] using hf.mul (hg.inv hgne)
      have hsplit : EqOn (flat u k) (fun z ↦ tail z + f z / g z) s := by
        intro z hz
        have hE := inwardScaledFlatResidual_eq_div_numerator K (O u) (kappa (a u))
          (bg u) (ell (a u) ℓ) (F u r k) (H u r k) (Gb u) (φ u z) (ε u)
          (kappa_mul_inward_profile_background (ha₀ u))
          (by rw [hge']; exact hgne z hz)
        have hE' : flat u k z = (layerPolynomialEval (φ u z) (ε u) (Q u k) / g z) /
            (ε u : ℂ) ^ 2 := by
          unfold flat
          rw [hE, hge']
        have hpoly : Q u k = profilePolynomial (m + 2) (Q u k).coeff +
            ∑ i ∈ Finset.Ico (m + 2) Lq, monomial i ((Q u k).coeff i) := by
          apply AddMonoidAlgebra.ext
          apply Finsupp.ext
          intro i
          rw [coeff_add, coeff_profilePolynomial, finsetSum_coeff]
          by_cases hi : i ∈ Finset.Ico (m + 2) Lq
          · rw [Finset.sum_eq_single_of_mem i hi (fun l _ hl ↦ coeff_monomial_of_ne _ (Ne.symm hl)),
              coeff_monomial_same, ite_eq_right (not_lt.mpr (Finset.mem_Ico.mp hi).1), zero_add]
          · have hsum : (∑ l ∈ Finset.Ico (m + 2) Lq, (monomial l ((Q u k).coeff l)).coeff i) = 0 := by
              refine Finset.sum_eq_zero fun l hl ↦ coeff_monomial_of_ne _ ?_
              intro he
              exact hi (he.symm ▸ hl)
            rw [hsum, add_zero]
            split
            · rfl
            · exact hLq u r hrM k i (by
                by_contra hn
                exact hi (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
        rw [hE']
        conv_lhs => rw [hpoly, map_add, htrunc, retained_eval_core, map_sum]
        have heval : (∑ i ∈ Finset.Ico (m + 2) Lq,
            layerPolynomialEval (φ u z) (ε u) (monomial i ((Q u k).coeff i))) =
            ∑ i ∈ Finset.Ico (m + 2) Lq, ε u ^ i • qi i z := by
          apply Finset.sum_congr rfl
          intro i _
          simp only [layerPolynomialEval, coe_eval₂RingHom, eval₂_monomial, qi,
            Complex.real_smul, Complex.ofReal_pow, mul_comm]
        rw [heval]
        change (((ε u : ℂ) ^ 2 * f z + _) / g z) / (ε u : ℂ) ^ 2 =
          (_ / g z) / (ε u : ℂ) ^ 2 + f z / g z
        have hεc : (ε u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he₀.ne'
        field_simp [hεc, hgne z hz]
        ring
      refine ⟨(htailSm.add hretSm).congr hsplit, ?_⟩
      change ‖iteratedFDerivWithin ℝ n.val (flat u k) s x‖ ≤ _
      rw [iteratedFDerivWithin_congr hsplit hx n.val,
        fun_iteratedFDerivWithin_add_apply (htailSm x hx) (hretSm x hx) hs hx]
      exact (norm_add_le _ _).trans ((add_le_add htailBound hretBound).trans_eq (by ring))
    · intro n C C' η η' hC hη h u he hal hrnd k θ κ y hκ hy
      obtain ⟨hsm, hj⟩ := h u ⟨he.1, he.2.trans_le hη⟩ hal hrnd k θ κ y hκ hy
      exact ⟨hsm, hj.trans (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg he.1.le _))⟩
  obtain ⟨C, hC, η, hη, hcomplex⟩ := hcomplex
  refine ⟨C, hC, min η 1, lt_min hη zero_lt_one, ?_⟩
  intro u he hal hrnd k θ κ y hκ hy n hn
  exact hcomplex ⟨n, Nat.lt_succ_of_le hn⟩ u
    ⟨he.1, he.2.trans_le (min_le_left _ _)⟩ hal hrnd k θ κ y hκ hy

include hist hc hrec hforcing hquarter hD hJ hD₁ H₀ hinit hfirst hdiag B hB hfast₀ hslow₀
  hℓ hchartScale hheatScale hradius in
/-- At any sufficient completed stage the real finite flat model has small
mixed jets, uniformly in the free angles. The within jets include the history's
starting slice. -/
theorem History.exists_norm_iteratedFDerivWithin_inward_independent_model_residual_le
    (j : ℕ) (accuracy : ℝ) :
    ∀ r, inwardCoreResidualStage j accuracy ≤ r → r ≤ M → ∀ K, r + 1 < K →
      ∃ C ≥ (0 : ℝ), ∃ η > (0 : ℝ), ∀ u,
        ε u ∈ Ioo 0 η → 0 < α u →
        |1 / α u - ε u ^ 2 * ℓ * Real.exp (1 / ε u)| ≤ 1 / 2 →
        ∀ k (θ : ℝ × ℝ) (κ : Ici (a u)) (y : UnitSphere),
          (κ : ℝ) ≤ 2 * ε u ^ (-(1 / 32 : ℝ)) →
          dist y ((P u).centers k) ≤ 3 * D u / J u →
          ∀ n ≤ j,
          let A := incidentLabels hN hΛ
          let F := truncateProfile (r + 3) ((S u r).fast () k)
          let H := truncateProfile (r + 1) (fun l ↦ ((S u r).slow () l).chart
            ((P u).centers k) (P u).chart_pos (P u).chart_lt (P u).chart_inside)
          let G := inwardIndependentPotential K A.d (ε u) F H (radialPotentialCoeff (a u) c ℓ)
          let s : Set InwardIndependentPoint := univ ×ˢ
            (Icc (a u) (2 * ε u ^ (-(1 / 32 : ℝ))) ×ˢ univ)
          let x : InwardIndependentPoint := (θ, κ, frameProjection ((P u).centers k) (J u • (y : Space)))
          let model := inwardIndependentModelResidual (a u) (ε u ^ 2 * ℓ) A.P Λ (ε u) G
          ContDiffOn ℝ n model s ∧ ‖iteratedFDerivWithin ℝ n model s x‖ ≤ C * ε u ^ accuracy := by
  intro r hr hrM K hK
  obtain ⟨C, hC, η, hη, hb⟩ :=
    History.exists_norm_iteratedFDerivWithin_inward_independent_flat_series_le
      P hist ha hc hrec hforcing hquarter hD hJ hD₁ H₀ hinit hfirst hdiag B hB hfast₀ hslow₀
      hℓ hchartScale hheatScale hradius j accuracy r hr hrM K hK
  refine ⟨C, hC, min η 1, lt_min hη zero_lt_one, ?_⟩
  intro u he hal hrnd k θ κ y hκ hy n hn
  obtain ⟨hsm, hj⟩ := hb u ⟨he.1, he.2.trans_le (min_le_left _ _)⟩
    hal hrnd k θ κ y hκ hy n hn
  let A := incidentLabels hN hΛ
  have ha₀ : 0 < a u := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (ha u).1
  let F (i : ℕ) := truncateProfile (r + 3) ((S u r).fast () k) i
  let H (i : ℕ) := truncateProfile (r + 1) (fun l ↦ ((S u r).slow () l).chart
    ((P u).centers k) (P u).chart_pos (P u).chart_lt (P u).chart_inside) i
  let Gb := radialPotentialCoeff (a u) c ℓ
  let O := inwardProfileOperators (a u) A.P A.d Λ
  let s : Set InwardIndependentPoint :=
    univ ×ˢ (Icc (a u) (2 * ε u ^ (-(1 / 32 : ℝ))) ×ˢ univ)
  let x : InwardIndependentPoint := (θ, κ, frameProjection ((P u).centers k) (J u • (y : Space)))
  let flat (z : InwardIndependentPoint) :=
    inwardScaledFlatResidual K O (kappa (a u)) (inwardProfileBackground (a u) ha₀)
      (ell (a u) ℓ) F H Gb (inwardIndependentPhasePullback (a u) A.d (ε u) z) (ε u) /
        (ε u : ℂ) ^ 2
  have hstage :=
    (hist u).defect_stages (fun _ : Unit ↦ P u) ha₀.le hc hrec
      (fun _ ↦ hforcing u) (fun _ ↦ hquarter u) (fun _ ↦ hD u) (fun _ ↦ hJ u)
      (fun _ ↦ H₀ u) (by
        obtain ⟨hR, hG⟩ := hinit u
        exact ⟨fun _ ↦ hR, hG⟩) r hrM () k
  have hx : x ∈ s := ⟨mem_univ _, ⟨κ.property, hκ⟩, mem_univ _⟩
  have he₁ : ε u ≤ 1 := he.2.le.trans (min_le_right _ _)
  have hrad : (1 : ℝ) ≤ ε u ^ (-(1 / 32 : ℝ)) := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos he.1 he₁ (by norm_num : -(1 / 32 : ℝ) ≤ 0)
  have hbc : a u < 2 * ε u ^ (-(1 / 32 : ℝ)) := by linarith only [(ha u).2, hrad]
  have hs : UniqueDiffOn ℝ s :=
    uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc hbc).prod uniqueDiffOn_univ)
  have hHzero (i : ℕ) (z : profileDomain (a u)) (w : WaveLattice) (hw : w ≠ 0) :
      H i z w = 0 := by
    unfold H truncateProfile
    split
    · exact inwardBackgroundProfile_apply_of_ne_zero _ _ _ _ _ z hw
    · exact SlowProfile.zero_apply z w
  have hHsym (i : ℕ) (z : profileDomain (a u)) : LatticeConjSymmetric (H i z) := by
    unfold H truncateProfile
    split
    · exact inwardBackgroundProfile_conjSymmetric _ _ _ _ _ z
    · intro w
      simp only [SlowProfile.zero_apply, map_zero]
  have hFsym (i : ℕ) (z : profileDomain (a u)) : LatticeConjSymmetric (F i z) := by
    unfold F truncateProfile
    split
    · exact ((hstage).regular i).2 z
    · intro w
      simp only [SlowProfile.zero_apply, map_zero]
  have hGsym (i : ℕ) (z : profileDomain (a u)) : LatticeConjSymmetric (Gb i z) := by
    intro w
    by_cases hw : w = 0
    · subst w
      simp only [neg_zero, Gb, radialPotentialCoeff_apply, latticeDelta, ite_true, mul_one,
        Complex.conj_ofReal]
    · simp only [Gb, radialPotentialCoeff_apply, latticeDelta, ite_eq_right hw,
        ite_eq_right (neg_ne_zero.mpr hw), mul_zero, map_zero]
  have hreal (i : ℕ) (z : profileDomain (a u)) :
      LatticeConjSymmetric (profilePotential (F) (H) (Gb) i z) := by
    intro w
    simp only [profilePotential, SlowProfile.add_apply, (hFsym i z) w,
      (hGsym i z) w, (hHsym i z) w, map_add]
  have hfastZero (i : ℕ) : (O).fast (Gb i + H i) = 0 := by
    ext z w
    change fastDirectionalDerivation A.d 0 1 (Gb i + H i) z w = 0
    rw [fastDirectionalDerivation_apply]
    by_cases hw : w = 0
    · subst w
      simp [latticeCharDerivativeMultiplier, quadValue]
    · simp only [SlowProfile.add_apply, Gb, radialPotentialCoeff_apply, latticeDelta,
        ite_eq_right hw, hHzero i z w hw, mul_zero, add_zero]
  let G := inwardIndependentPotential K A.d (ε u) F H Gb
  have heq : EqOn (inwardIndependentModelResidual (a u) (ε u ^ 2 * ℓ) A.P Λ (ε u) G)
      (Complex.reCLM ∘ flat) s := by
    intro z hz
    have hz' : z ∈ inwardIndependentDomain (a u) := ⟨hz.1, hz.2.1.1, hz.2.2⟩
    change _ = (flat z).re
    unfold flat
    rw [← Complex.ofReal_pow, Complex.div_ofReal_re]
    exact (inwardScaledFlatResidual_re_div_eq_inwardIndependentModelResidual ha₀ he.1.ne'
      K A.P A.d Λ ℓ F H Gb hfastZero hreal z hz').symm
  have hsm' : ContDiffOn ℝ n flat s := hsm
  refine ⟨(Complex.reCLM.contDiff.comp_contDiffOn hsm').congr heq, ?_⟩
  change ‖iteratedFDerivWithin ℝ n
    (inwardIndependentModelResidual (a u) (ε u ^ 2 * ℓ) A.P Λ (ε u) G) s x‖ ≤ _
  rw [iteratedFDerivWithin_congr heq hx n]
  have hnorm : ‖Complex.reCLM‖ ≤ 1 :=
    Complex.reCLM.opNorm_le_bound zero_le_one (fun z ↦ by
      simpa only [Complex.reCLM_apply, Real.norm_eq_abs, one_mul] using Complex.abs_re_le_norm z)
  exact (Complex.reCLM.norm_iteratedFDerivWithin_comp_left (hsm' x hx) hs hx le_rfl).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hnorm).trans hj)

end InwardSequenceStage

local notation "Plane" => ℝ × ℝ
local notation "Phase" => Plane × Plane

private def independentToInitial : InwardIndependentPoint →L[ℝ] ℝ × Phase :=
  let θ := ContinuousLinearMap.fst ℝ Plane ProfilePoint
  let r := inwardRadialLinear
  let y := (ContinuousLinearMap.snd ℝ ℝ Plane).comp
    (ContinuousLinearMap.snd ℝ Plane ProfilePoint)
  r.prod (θ.prod y)

private theorem independentToInitial_apply (z : InwardIndependentPoint) :
    independentToInitial z = (z.2.1, (z.1, z.2.2)) := rfl

private theorem contDiffOn_inwardIndependentDeriv
    {a : ℝ} {g : InwardIndependentPoint → ℝ}
    (hg : ContDiffOn ℝ ∞ g (inwardIndependentDomain a)) (e : InwardIndependentPoint) :
    ContDiffOn ℝ ∞ (inwardIndependentDeriv a e g) (inwardIndependentDomain a) :=
  (hg.fderivWithin (uniqueDiffOn_inwardIndependentDomain a) (m := ∞) (by simp)).clm_apply
    contDiffOn_const

private theorem independentDeriv_eq_fderiv_of_eqOn
    {a : ℝ} {f : ℝ × Phase → ℝ} {g : InwardIndependentPoint → ℝ}
    {s : Set InwardIndependentPoint} (hs : UniqueDiffOn ℝ s) (hsub : s ⊆ inwardIndependentDomain a)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiffOn ℝ ∞ g (inwardIndependentDomain a))
    (he : EqOn g (f ∘ independentToInitial) s)
    (z : InwardIndependentPoint) (hz : z ∈ s) (e : InwardIndependentPoint) :
    inwardIndependentDeriv a e g z = fderiv ℝ f (independentToInitial z) (independentToInitial e) := by
  rw [inwardIndependentDeriv, ← fderivWithin_subset hsub (hs z hz)
    (hg.differentiableOn (by simp) z (hsub hz)), fderivWithin_congr he (he hz)]
  have hd := (hf.differentiable (by simp) _).hasFDerivAt.comp z independentToInitial.hasFDerivAt
  exact congrArg (fun D : InwardIndependentPoint →L[ℝ] ℝ ↦ D e)
    (hd.hasFDerivWithinAt.fderivWithin (hs z hz))

/-- A smooth phase chart representative computes the same residual as the
closed-half-slab model, including at the starting radius. -/
theorem inwardInitialFlatModelResidual_eq_independent_model_on
    {a ε ℓ : ℝ} {N Λ : ℕ} {G R : ℝ × Phase → ℝ} {g : InwardIndependentPoint → ℝ}
    (hε : ε ≠ 0) (hG : ContDiff ℝ ∞ G) (hR : ContDiff ℝ ∞ R)
    (hGR : ∀ z, R z = 2 * fderiv ℝ G z (1, 0))
    (hgs : ContDiffOn ℝ ∞ g (inwardIndependentDomain a))
    {s : Set InwardIndependentPoint} (hs : UniqueDiffOn ℝ s) (hsub : s ⊆ inwardIndependentDomain a)
    (hg : EqOn g (fun z ↦ G (z.2.1, (z.1, z.2.2))) s)
    (z : InwardIndependentPoint) (hz : z ∈ s) :
    inwardInitialFlatModelResidual ε ℓ N Λ G R (z.2.1, (z.1, z.2.2)) =
      inwardIndependentModelResidual a (ε ^ 2 * ℓ) (10 * N) Λ ε g z := by
  let P := 10 * N
  let er : InwardIndependentPoint := (0, 1, 0)
  let Rt := fun w ↦ 2 * inwardIndependentDeriv a er g w
  have hRts : ContDiffOn ℝ ∞ Rt (inwardIndependentDomain a) :=
    contDiffOn_const.mul (contDiffOn_inwardIndependentDeriv hgs er)
  have hRt : EqOn Rt (R ∘ independentToInitial) s := by
    intro w hw
    change 2 * inwardIndependentDeriv a er g w = R (independentToInitial w)
    rw [independentDeriv_eq_fderiv_of_eqOn hs hsub hG hgs hg w hw, hGR]
    rfl
  have hh (e : InwardIndependentPoint) :
      inwardIndependentDeriv a e (inwardIndependentDeriv a e g) z =
        graphSecond G (independentToInitial z) (independentToInitial e) := by
    exact independentDeriv_eq_fderiv_of_eqOn hs hsub
      (contDiff_inwardTraceDirectional hG (independentToInitial e))
      (contDiffOn_inwardIndependentDeriv hgs e) (fun w hw ↦ independentDeriv_eq_fderiv_of_eqOn hs hsub hG hgs hg w hw e) z hz e
  have hscale (v : ℝ × Phase) :
      graphSecond G (independentToInitial z) (ε⁻¹ • v) =
        (ε⁻¹) ^ 2 * graphSecond G (independentToInitial z) v := by
    unfold graphSecond
    simp only [map_smul, smul_eq_mul]
    have hv : DifferentiableAt ℝ (fun y ↦ fderiv ℝ G y v) (independentToInitial z) :=
      (contDiff_inwardTraceDirectional hG v).differentiable (by simp) _
    rw [fderiv_const_mul hv]
    change ε⁻¹ * (ε⁻¹ * (fderiv ℝ (fun y ↦ fderiv ℝ G y v) (independentToInitial z)) v) =
      ε⁻¹ ^ 2 * (fderiv ℝ (fun y ↦ fderiv ℝ G y v) (independentToInitial z)) v
    rw [pow_two, mul_assoc]
  have ht : independentToInitial (independentTime P ε) =
      ε⁻¹ • ((0, (angularTime N, 0)) : ℝ × Phase) := by
    simp [P, independentTime, independentToInitial_apply, angularTime, Nat.cast_mul]
  have hx : independentToInitial (independentX P Λ ε) =
      ε⁻¹ • ((0, (angularX N Λ, ε • (1, 0))) : ℝ × Phase) := by
    simp [P, independentX, independentToInitial_apply, angularX, Nat.cast_mul,
      Prod.smul_mk, smul_eq_mul, hε]
  have hy : independentToInitial (independentY P Λ ε) =
      ε⁻¹ • ((0, (angularY N Λ, ε • (0, 1))) : ℝ × Phase) := by
    simp [P, independentY, independentToInitial_apply, angularY, Nat.cast_mul,
      Prod.smul_mk, smul_eq_mul, hε]
  change inwardInitialFlatModelResidual ε ℓ N Λ G R (independentToInitial z) =
    inwardIndependentDeriv a (independentTime P ε) Rt z +
    (z.2.1 - 1 / Rt z) * inwardIndependentDeriv a er Rt z +
    (inwardIndependentDeriv a (independentX P Λ ε) (inwardIndependentDeriv a (independentX P Λ ε) g) z +
      inwardIndependentDeriv a (independentY P Λ ε) (inwardIndependentDeriv a (independentY P Λ ε) g) z) / 2 +
    2 * (ε ^ 2 * ℓ)
  rw [independentDeriv_eq_fderiv_of_eqOn hs hsub hR hRts hRt z hz,
    independentDeriv_eq_fderiv_of_eqOn hs hsub hR hRts hRt z hz, hRt hz, hh, hh, ht, hx, hy, hscale, hscale,
    show independentToInitial er = (1, 0) from rfl]
  unfold inwardInitialFlatModelResidual flatGraphResidual
  simp only [Function.comp_apply, map_smul, smul_eq_mul]
  change _ / ε + (z.2.1 - 1 / _) * _ + _ + _ / (2 * ε ^ 2) = _
  ring

/-- If a smooth representative agrees on the whole half-slab, its ambient
residual equals the within model throughout the half-slab. -/
theorem inwardInitialFlatModelResidual_eq_independent_model
    {a ε ℓ : ℝ} {N Λ : ℕ} {G R : ℝ × Phase → ℝ} {g : InwardIndependentPoint → ℝ}
    (hε : ε ≠ 0) (hG : ContDiff ℝ ∞ G) (hR : ContDiff ℝ ∞ R)
    (hGR : ∀ z, R z = 2 * fderiv ℝ G z (1, 0))
    (hg : EqOn g (fun z ↦ G (z.2.1, (z.1, z.2.2))) (inwardIndependentDomain a))
    (z : InwardIndependentPoint) (hz : z ∈ inwardIndependentDomain a) :
    inwardInitialFlatModelResidual ε ℓ N Λ G R (z.2.1, (z.1, z.2.2)) =
      inwardIndependentModelResidual a (ε ^ 2 * ℓ) (10 * N) Λ ε g z := by
  have hgs : ContDiffOn ℝ ∞ g (inwardIndependentDomain a) :=
    (hG.comp independentToInitial.contDiff).contDiffOn.congr hg
  exact inwardInitialFlatModelResidual_eq_independent_model_on hε hG hR hGR hgs
    (uniqueDiffOn_inwardIndependentDomain a) (Subset.rfl) hg z hz

/-- The same closed-slab residual has the physical planar normalization
after any affine packet chart is substituted at an interior radius. -/
theorem inwardIndependentModelResidual_eq_planar_of_smooth_chart
    {a ε ℓ : ℝ} {N Λ : ℕ} {G R : ℝ × Phase → ℝ} {g : InwardIndependentPoint → ℝ}
    (hε : ε ≠ 0) (hG : ContDiff ℝ ∞ G) (hR : ContDiff ℝ ∞ R)
    (hGR : ∀ z, R z = 2 * fderiv ℝ G z (1, 0))
    (hg : EqOn g (fun z ↦ G (z.2.1, (z.1, z.2.2))) (inwardIndependentDomain a))
    (b : ℝ × Phase) (L : InwardPlanarPoint →L[ℝ] ℝ × Phase)
    (hLr : L (0, 1, 0) = (1, 0))
    (hLt : L (1, 0, 0) = ε⁻¹ • ((0, (angularTime N, 0)) : ℝ × Phase))
    (hL₁ : L (0, 0, 1, 0) = ε⁻¹ • ((0, (angularX N Λ, ε • (1, 0))) : ℝ × Phase))
    (hL₂ : L (0, 0, 0, 1) = ε⁻¹ • ((0, (angularY N Λ, ε • (0, 1))) : ℝ × Phase))
    (q : InwardPlanarPoint) (hq : a < q.2.1) (hr : (b + L q).1 = q.2.1) :
    inwardIndependentModelResidual a (ε ^ 2 * ℓ) (10 * N) Λ ε g
      ((b + L q).2.1, (b + L q).1, (b + L q).2.2) =
      inwardPlanarModelResidual a (ε ^ 2 * ℓ) (fun p => G (b + L p)) q := by
  rw [← inwardInitialFlatModelResidual_eq_independent_model hε hG hR hGR hg _
    ⟨mem_univ _, hr ▸ hq.le, mem_univ _⟩]
  exact inwardInitialFlatModelResidual_eq_planar hG hR hGR b L hLr hLt hL₁ hL₂ q hq hr

/-- A cubic height restriction preserves the prescribed residual order when
the ambient jet budget reserves the loss of each positive-order height-map jet. -/
theorem norm_iteratedFDerivWithin_inwardInitialFlatModelResidual_on_height_le
    {ε c ℓ accuracy loss B D : ℝ} {N Λ n : ℕ} {G R : ℝ × Phase → ℝ} {Q : Phase → ℝ}
    {s : Set Phase} {t : Set (ℝ × Phase)} {z : Phase}
    (hε : 0 < ε)
    (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t) (hz : z ∈ s)
    (hQ : ContDiffOn ℝ ∞ Q s) (hH : ContDiffOn ℝ ∞ (inwardInitialCorrector ε c N Λ R Q) s) :
    let height := fun w ↦ (inwardInitialHeight ε c N Λ R Q w, w)
    let residual := inwardInitialFlatModelResidual ε ℓ N Λ G R
    MapsTo height s t → ContDiffOn ℝ n residual t →
    (∀ i ≤ n, ‖iteratedFDerivWithin ℝ i residual t (height z)‖ ≤ B * ε ^ (accuracy + loss * n)) →
    (∀ i, 1 ≤ i → i ≤ n →
      ‖iteratedFDerivWithin ℝ i height s z‖ ≤ (D * ε ^ (-loss)) ^ i) →
    ‖iteratedFDerivWithin ℝ n (residual ∘ height) s z‖ ≤ (n.factorial : ℝ) * B * D ^ n * ε ^ accuracy := by
  intro height residual hm hres hj hh
  have hheight : ContDiffOn ℝ n height s := by
    have h : ContDiffOn ℝ ∞ height s :=
      ((contDiffOn_const.add ((contDiffOn_const (c := ε ^ 2)).mul (hQ.add contDiffOn_const))).add
        ((contDiffOn_const (c := ε ^ 3)).mul hH)).prodMk contDiffOn_id
    exact h.of_le (by simp)
  refine (norm_iteratedFDerivWithin_comp_le hres hheight le_rfl ht hs hm hz hj hh).trans ?_
  apply le_of_eq
  rw [mul_pow, ← Real.rpow_mul_natCast hε.le]
  calc
    _ = (n.factorial : ℝ) * B * D ^ n *
        (ε ^ (accuracy + loss * ↑n) * ε ^ (-loss * ↑n)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hε, show accuracy + loss * (n : ℝ) + -loss * n = accuracy by ring]

private theorem WithinJetBound.mul_real
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {x : E} {n : ℕ}
    {A B : ℝ} {f g : E → ℝ}
    (hf : WithinJetBound s x n A f) (hg : WithinJetBound s x n B g)
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) :
    WithinJetBound s x n ((2 : ℝ) ^ n * A * B) (fun y ↦ f y * g y) := by
  have hA := (norm_nonneg _).trans (hf.2 0 (Nat.zero_le n))
  have hB := (norm_nonneg _).trans (hg.2 0 (Nat.zero_le n))
  refine ⟨hf.1.mul hg.1, fun i hi ↦ ?_⟩
  refine (norm_iteratedFDerivWithin_mul_le hf.1 hg.1 hs hx (by simp)).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * (A * B) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj' : j ≤ i := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hf.2 j (hj'.trans hi))
        (hg.2 (i - j) ((Nat.sub_le _ _).trans hi)) (norm_nonneg _) hA) (Nat.cast_nonneg _)
    _ = 2 ^ i * A * B := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) hA) hB

private theorem WithinJetBound.inv_real
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {x : E} {n : ℕ}
    {B K : ℝ} {f : E → ℝ} (hf : WithinJetBound s x n B f)
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hB : 1 ≤ B) (hK : 1 ≤ K) (hf₀ : ∀ y ∈ s, f y ≠ 0) (hfK : |(f x)⁻¹| ≤ K) :
    WithinJetBound s x n (((n.factorial : ℝ) * (n.factorial : ℝ) * K ^ (n + 1)) * B ^ n)
      (fun y ↦ (f y)⁻¹) := by
  let U : Set ℝ := ({0} : Set ℝ)ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hm : MapsTo f s U := fun y hy ↦ hf₀ y hy
  have hcont : ContDiffOn ℝ ∞ (Inv.inv : ℝ → ℝ) U := contDiffOn_inv ℝ
  refine ⟨hcont.comp hf.1 hm, fun i hi ↦ ?_⟩
  refine (norm_iteratedFDerivWithin_comp_le hcont hf.1 (by simp) hU.uniqueDiffOn hs hm hx
    (C := (n.factorial : ℝ) * K ^ (n + 1)) (D := B) ?_ ?_).trans ?_
  · intro j hji
    rw [iteratedFDerivWithin_of_isOpen _ hU (hm hx), polynomial_jets.norm_iteratedFDeriv_inv_real]
    have hj := hji.trans hi
    exact mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le hj))
      ((pow_le_pow_left₀ (abs_nonneg _) hfK _).trans
        (pow_le_pow_right₀ hK (Nat.succ_le_succ hj))) (by positivity) (by positivity)
  · intro j hj hji
    exact (hf.2 j (hji.trans hi)).trans (by
      simpa only [pow_one] using pow_le_pow_right₀ hB hj)
  · have hi' : (i.factorial : ℝ) ≤ n.factorial := Nat.cast_le.mpr (Nat.factorial_le hi)
    calc
      _ ≤ (n.factorial : ℝ) * ((n.factorial : ℝ) * K ^ (n + 1)) * B ^ n := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right hi' (by positivity))
          (pow_le_pow_right₀ hB hi) (by positivity) (by positivity)
      _ = _ := by ring

/-- Quantitative stability of the nonlinear radial drift. A lower bound on
each velocity controls its reciprocal, so every jet of the drift difference
retains the prefactor in the velocity and radial-derivative differences. -/
theorem norm_iteratedFDerivWithin_inward_radial_drift_sub_le
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {x : E} {n : ℕ}
    {B K E₀ : ℝ} {κ R S Rκ Sκ : E → ℝ}
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) (hB : 1 ≤ B) (hK : 1 ≤ K)
    (hR₀ : ∀ y ∈ s, R y ≠ 0) (hS₀ : ∀ y ∈ s, S y ≠ 0)
    (hRK : |(R x)⁻¹| ≤ K) (hSK : |(S x)⁻¹| ≤ K)
    (hκ : ContDiffOn ℝ ∞ κ s) (hR : ContDiffOn ℝ ∞ R s) (hS : ContDiffOn ℝ ∞ S s)
    (hRκ : ContDiffOn ℝ ∞ Rκ s) (hSκ : ContDiffOn ℝ ∞ Sκ s)
    (hb : ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i κ s x‖ ≤ B ∧
      ‖iteratedFDerivWithin ℝ i R s x‖ ≤ B ∧ ‖iteratedFDerivWithin ℝ i S s x‖ ≤ B ∧
      ‖iteratedFDerivWithin ℝ i Sκ s x‖ ≤ B)
    (he : ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i (fun y ↦ R y - S y) s x‖ ≤ E₀ ∧
      ‖iteratedFDerivWithin ℝ i (fun y ↦ Rκ y - Sκ y) s x‖ ≤ E₀) :
    let I := ((n.factorial : ℝ) * (n.factorial : ℝ) * K ^ (n + 1)) * B ^ n
    ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i
      (fun y ↦ (κ y - 1 / R y) * Rκ y - (κ y - 1 / S y) * Sκ y) s x‖ ≤
      ((2 : ℝ) ^ n * (B + I) + ((2 : ℝ) ^ n) ^ 3 * I ^ 2 * B) * E₀ := by
  intro I i hi
  have hR' : WithinJetBound s x n B R := ⟨hR, fun j hj ↦ (hb j hj).2.1⟩
  have hS' : WithinJetBound s x n B S := ⟨hS, fun j hj ↦ (hb j hj).2.2.1⟩
  have hRinv := hR'.inv_real hs hx hB hK hR₀ hRK
  have hSinv := hS'.inv_real hs hx hB hK hS₀ hSK
  have hκ' : WithinJetBound s x n B κ := ⟨hκ, fun j hj ↦ (hb j hj).1⟩
  have hSκ' : WithinJetBound s x n B Sκ := ⟨hSκ, fun j hj ↦ (hb j hj).2.2.2⟩
  have hδ : WithinJetBound s x n E₀ (fun y ↦ R y - S y) :=
    ⟨hR.sub hS, fun j hj ↦ (he j hj).1⟩
  have hδκ : WithinJetBound s x n E₀ (fun y ↦ Rκ y - Sκ y) :=
    ⟨hRκ.sub hSκ, fun j hj ↦ (he j hj).2⟩
  let f := fun y ↦ (κ y - (R y)⁻¹) * (Rκ y - Sκ y)
  let g := fun y ↦ (((R y - S y) * (R y)⁻¹) * (S y)⁻¹) * Sκ y
  have hf : WithinJetBound s x n (2 ^ n * (B + I) * E₀) f :=
    (hκ'.sub hRinv hs hx).mul_real hδκ hs hx
  have hg := ((hδ.mul_real hRinv hs hx).mul_real hSinv hs hx).mul_real hSκ' hs hx
  have heq : EqOn (fun y ↦ (κ y - 1 / R y) * Rκ y - (κ y - 1 / S y) * Sκ y)
      (fun y ↦ f y + g y) s := by
    intro y hy
    change (κ y - 1 / R y) * Rκ y - (κ y - 1 / S y) * Sκ y = f y + g y
    rw [inward_radial_drift_sub (hR₀ y hy) (hS₀ y hy), one_div, div_eq_mul_inv, mul_inv]
    unfold f g
    ring
  rw [iteratedFDerivWithin_congr heq hx i,
    fun_iteratedFDerivWithin_add_apply ((hf.1 x hx).of_le (by simp))
      ((hg.1 x hx).of_le (by simp)) hs hx]
  refine (norm_add_le _ _).trans ((add_le_add (hf.2 i hi) (hg.2 i hi)).trans_eq ?_)
  change (2 : ℝ) ^ n * (B + I) * E₀ + 2 ^ n * (2 ^ n * (2 ^ n * E₀ * I) * I) * B = _
  ring

/-- The exact radial replacement at a prescribed Taylor degree bounds the
velocity and its first radial derivative through every requested mixed order. -/
theorem eventually_inward_independent_radial_velocity_difference_le
    {c : ℕ → ℝ} (hc : c 0 = 1)
    (hrec : ∀ j : ℕ, 0 < j →
      (j : ℝ) * radialStationaryLogCoeff c j = c j - (if j = 1 then 2 else 0))
    {ℓ : ℝ} (hℓ : 0 < ℓ) (degree n : ℕ) (A : ℝ) (hA : A ≤ (degree : ℝ)) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let L := ε ^ 2 * ℓ
      ∀ α : ℝ, 0 < α → α < 1 / 2 → |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
      ∀ v : ℝ → ℝ, ContDiff ℝ ∞ v →
        (∀ t : ℝ, 0 < t →
          DifferentiableAt ℝ v t ∧ 0 < v t ∧ v t < 1 - α ∧ 0 < deriv v t ∧
            ((1 - (1 + 2 * α) * (v t) ^ 2) / (1 - (v t) ^ 2)) * deriv v t =
              2 * (1 - α) - 2 * v t * (Real.cosh t / Real.sinh t)) →
        (∀ t : ℝ, 0 < t → (1 - α) * radialReference t ≤ v t ∧ v t ≤ radialReference t) →
        ∀ (a : ℝ), 1 / 2 ≤ a → ∀ z : InwardIndependentPoint,
          z.2.1 ∈ Icc a (2 * radialCut ε) →
          let Δ := fun t ↦ inwardRadialPotential α L v t -
            inwardRadialTaylorPotential c ℓ ε degree t
          ∀ i ≤ n, ∀ j ∈ Finset.Icc 1 2,
            ‖iteratedFDerivWithin ℝ i (fun w : InwardIndependentPoint ↦
              2 * iteratedDeriv j Δ w.2.1) (inwardIndependentDomain a) z‖ ≤ C * ε ^ A := by
  obtain ⟨C, hC, hr⟩ := eventually_inwardRadialReplacement_le hc hrec hℓ
    (b := 1 / 2) (by norm_num : (1 / 2 : ℝ) ∈ Ioc 0 1) (n + 2) degree hA
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [hr, self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ε hr hε
  intro L α hα hαhalf hround v hv hode hcmp a ha z hz Δ i hi j hj
  have hL : 0 < L := mul_pos (pow_pos hε _) hℓ
  have hlog := abs_log_rounded_radial_scale_sub_inv_le hα hαhalf hL hround
  have hΔ : ContDiffOn ℝ ∞ Δ (Ioi 0) :=
    (contDiffOn_inwardRadialPotential hα hL hv).sub
      (fun _ ht ↦ (contDiffAt_inwardRadialTaylorPotential c ℓ ε degree ht).contDiffWithinAt)
  let f := fun t ↦ iteratedDeriv j Δ t
  have hiter (k : ℕ) : ContDiffOn ℝ ∞ (iteratedDeriv k Δ) (Ioi 0) := by
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using hΔ
    | succ k ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv_of_isOpen isOpen_Ioi (by simp)
  have hf : ContDiffOn ℝ ∞ f (Ioi 0) := hiter j
  have hsub : Ici a ⊆ Ioi (0 : ℝ) := fun t ht ↦
    (by norm_num : (0 : ℝ) < 1 / 2).trans_le (ha.trans ht)
  have hpre : inwardRadialLinear ⁻¹' Ici a = inwardIndependentDomain a := by
    ext w
    simp only [inwardIndependentDomain, profileDomain, mem_preimage, mem_prod, mem_univ,
      true_and, and_true]
    rfl
  have hu := uniqueDiffOn_inwardIndependentDomain a
  have hz' : z ∈ inwardIndependentDomain a := ⟨mem_univ _, hz.1, mem_univ _⟩
  have hnorm : ‖inwardRadialLinear‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ ℝ Plane)).trans
        (ContinuousLinearMap.norm_snd_le ℝ Plane ProfilePoint))
  have hf' : ContDiffOn ℝ ∞ (fun w : InwardIndependentPoint ↦ f w.2.1) (inwardIndependentDomain a) :=
    (hf.mono hsub).comp inwardRadialLinear.contDiff.contDiffOn (fun _ hw ↦ hw.2.1)
  rw [show (fun w : InwardIndependentPoint ↦ 2 * iteratedDeriv j Δ w.2.1) =
    (2 : ℝ) • (fun w : InwardIndependentPoint ↦ f w.2.1) from rfl,
    iteratedFDerivWithin_const_smul_apply ((hf' z hz').of_le (by simp)) hu hz',
    norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
  change ‖iteratedFDerivWithin ℝ i (f ∘ inwardRadialLinear) (inwardIndependentDomain a) z‖ ≤ _
  rw [← hpre, inwardRadialLinear.iteratedFDerivWithin_comp_right (hf.mono hsub)
    (uniqueDiffOn_Ici a) (hpre.symm ▸ hu) hz.1 (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀
    (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ hnorm))).trans ?_
  change ‖iteratedFDerivWithin ℝ i f (Ici a) z.2.1‖ ≤ _
  rw [iteratedFDerivWithin_subset hsub (uniqueDiffOn_Ici a) isOpen_Ioi.uniqueDiffOn
    (hf.of_le (by simp)) hz.1, iteratedFDerivWithin_of_isOpen _ isOpen_Ioi (hsub hz.1),
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  change |iteratedDeriv i (iteratedDeriv j Δ) z.2.1| ≤ _
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply,
    ← iteratedDeriv_eq_iterate]
  exact (hr α hα hαhalf hround hlog v hv hode hcmp z.2.1
    ⟨ha.trans hz.1, hz.2⟩ (i + j) (by have := (Finset.mem_Icc.mp hj).2; omega)).1

private theorem inwardIndependentDeriv_radial_add {a : ℝ}
    {f : InwardIndependentPoint → ℝ} {d : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (inwardIndependentDomain a))
    (hd : ContDiffOn ℝ ∞ d (Ioi 0)) (ha : 0 < a)
    (z : InwardIndependentPoint) (hz : z ∈ inwardIndependentDomain a) (e : InwardIndependentPoint) :
    inwardIndependentDeriv a e (fun w ↦ f w + d w.2.1) z =
      inwardIndependentDeriv a e f z + deriv d z.2.1 * e.2.1 := by
  have h := (hd z.2.1 (ha.trans_le hz.2.1)).contDiffAt
    (isOpen_Ioi.mem_nhds (ha.trans_le hz.2.1))
  have hD := ((h.differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt z
    inwardRadialLinear.hasFDerivAt).hasFDerivWithinAt (s := inwardIndependentDomain a)
  have hF := (hf.differentiableOn (by simp) z hz).hasFDerivWithinAt
  exact congrArg (fun D : InwardIndependentPoint →L[ℝ] ℝ ↦ D e)
    ((hF.add hD).fderivWithin (uniqueDiffOn_inwardIndependentDomain a z hz))

/-- A radial change of potential affects only the radial drift in the flat
model. This identity includes the starting slice and holds before angular
evaluation or restriction to the initial graph. -/
theorem inwardIndependentModelResidual_radial_add_sub
    {a ℓ ε : ℝ} {P Λ : ℕ} {g : InwardIndependentPoint → ℝ} {d : ℝ → ℝ}
    (ha : 0 < a) (hg : ContDiffOn ℝ ∞ g (inwardIndependentDomain a))
    (hd : ContDiffOn ℝ ∞ d (Ioi 0)) :
    let f := fun w : InwardIndependentPoint ↦ g w + d w.2.1
    let er : InwardIndependentPoint := (0, 1, 0)
    let R := fun w ↦ 2 * inwardIndependentDeriv a er f w
    let S := fun w ↦ 2 * inwardIndependentDeriv a er g w
    EqOn (fun z ↦ inwardIndependentModelResidual a ℓ P Λ ε f z -
      inwardIndependentModelResidual a ℓ P Λ ε g z)
      (fun z ↦ (z.2.1 - 1 / R z) * inwardIndependentDeriv a er R z -
        (z.2.1 - 1 / S z) * inwardIndependentDeriv a er S z) (inwardIndependentDomain a) := by
  intro f er R S z hz
  have hR : EqOn R (fun w ↦ S w + (fun t ↦ 2 * deriv d t) w.2.1)
      (inwardIndependentDomain a) := by
    intro w hw
    unfold R S f
    rw [inwardIndependentDeriv_radial_add hg hd ha w hw]
    change 2 * (_ + deriv d w.2.1 * 1) = 2 * _ + 2 * deriv d w.2.1
    ring
  have hS : ContDiffOn ℝ ∞ S (inwardIndependentDomain a) :=
    contDiffOn_const.mul ((hg.fderivWithin (uniqueDiffOn_inwardIndependentDomain a)
      (m := ∞) (by simp)).clm_apply contDiffOn_const)
  have hd' : ContDiffOn ℝ ∞ (fun t ↦ 2 * deriv d t) (Ioi 0) :=
    contDiffOn_const.mul (hd.deriv_of_isOpen isOpen_Ioi (by simp))
  have ht : inwardIndependentDeriv a (independentTime P ε) R z =
      inwardIndependentDeriv a (independentTime P ε) S z := by
    unfold inwardIndependentDeriv
    rw [fderivWithin_congr hR (hR hz)]
    change inwardIndependentDeriv a (independentTime P ε)
      (fun w ↦ S w + (fun t ↦ 2 * deriv d t) w.2.1) z = _
    rw [inwardIndependentDeriv_radial_add hS hd' ha z hz]
    change _ + (deriv _ z.2.1) * 0 = _
    rw [mul_zero, add_zero]
    rfl
  have hh (e : InwardIndependentPoint) (he : e.2.1 = 0) :
      inwardIndependentDeriv a e (inwardIndependentDeriv a e f) z =
        inwardIndependentDeriv a e (inwardIndependentDeriv a e g) z := by
    have heq : EqOn (inwardIndependentDeriv a e f) (inwardIndependentDeriv a e g)
        (inwardIndependentDomain a) := by
      intro w hw
      unfold f
      rw [inwardIndependentDeriv_radial_add hg hd ha w hw, he, mul_zero, add_zero]
    exact congrArg (fun D : InwardIndependentPoint →L[ℝ] ℝ ↦ D e)
      (fderivWithin_congr heq (heq hz))
  change (inwardIndependentDeriv a (independentTime P ε) R z +
      (z.2.1 - 1 / R z) * inwardIndependentDeriv a er R z +
      (inwardIndependentDeriv a (independentX P Λ ε) (inwardIndependentDeriv a (independentX P Λ ε) f) z +
        inwardIndependentDeriv a (independentY P Λ ε) (inwardIndependentDeriv a (independentY P Λ ε) f) z) / 2 +
      2 * ℓ) - (inwardIndependentDeriv a (independentTime P ε) S z +
      (z.2.1 - 1 / S z) * inwardIndependentDeriv a er S z +
      (inwardIndependentDeriv a (independentX P Λ ε) (inwardIndependentDeriv a (independentX P Λ ε) g) z +
        inwardIndependentDeriv a (independentY P Λ ε) (inwardIndependentDeriv a (independentY P Λ ε) g) z) / 2 +
      2 * ℓ) = _
  rw [ht, hh _ rfl, hh _ rfl]
  ring

/-- Radial changes of potential produce exact differences of velocity and
radial acceleration on the closed chart. The formulas apply to within jets
at the starting slice. -/
theorem inwardIndependentVelocity_radial_add_sub
    {a : ℝ} {g : InwardIndependentPoint → ℝ} {d : ℝ → ℝ}
    (ha : 0 < a) (hg : ContDiffOn ℝ ∞ g (inwardIndependentDomain a))
    (hd : ContDiffOn ℝ ∞ d (Ioi 0)) :
    let f := fun w : InwardIndependentPoint ↦ g w + d w.2.1
    let er : InwardIndependentPoint := (0, 1, 0)
    let R := fun w ↦ 2 * inwardIndependentDeriv a er f w
    let S := fun w ↦ 2 * inwardIndependentDeriv a er g w
    EqOn (fun z ↦ R z - S z) (fun z ↦ 2 * deriv d z.2.1) (inwardIndependentDomain a) ∧
    EqOn (fun z ↦ inwardIndependentDeriv a er R z - inwardIndependentDeriv a er S z)
      (fun z ↦ 2 * iteratedDeriv 2 d z.2.1) (inwardIndependentDomain a) := by
  intro f er R S
  have hR : EqOn R (fun w ↦ S w + (fun t ↦ 2 * deriv d t) w.2.1)
      (inwardIndependentDomain a) := by
    intro w hw
    unfold R S f
    rw [inwardIndependentDeriv_radial_add hg hd ha w hw]
    change 2 * (_ + deriv d w.2.1 * 1) = 2 * _ + 2 * deriv d w.2.1
    ring
  have hS : ContDiffOn ℝ ∞ S (inwardIndependentDomain a) :=
    contDiffOn_const.mul ((hg.fderivWithin (uniqueDiffOn_inwardIndependentDomain a)
      (m := ∞) (by simp)).clm_apply contDiffOn_const)
  have hd' : ContDiffOn ℝ ∞ (fun t ↦ 2 * deriv d t) (Ioi 0) :=
    contDiffOn_const.mul (hd.deriv_of_isOpen isOpen_Ioi (by simp))
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · change R z - S z = 2 * deriv d z.2.1
    rw [hR hz]
    ring
  · have he : inwardIndependentDeriv a er R z =
        inwardIndependentDeriv a er (fun w ↦ S w + (fun t ↦ 2 * deriv d t) w.2.1) z :=
      congrArg (fun D : InwardIndependentPoint →L[ℝ] ℝ ↦ D er)
        (fderivWithin_congr hR (hR hz))
    have hz₀ : z.2.1 ∈ Ioi (0 : ℝ) := ha.trans_le hz.2.1
    have hdiff : DifferentiableAt ℝ (deriv d) z.2.1 :=
      ((hd.deriv_of_isOpen isOpen_Ioi (m := ∞) (by simp) z.2.1 hz₀).contDiffAt
        (isOpen_Ioi.mem_nhds hz₀)).differentiableAt (by simp)
    change inwardIndependentDeriv a er R z - inwardIndependentDeriv a er S z =
      2 * iteratedDeriv 2 d z.2.1
    rw [he, inwardIndependentDeriv_radial_add hS hd' ha z hz, deriv_const_mul _ hdiff,
      show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    change _ + _ * 1 - _ = _
    ring


namespace InwardSequenceStage

variable {ι : Type*} {a J D D₁ : ι → ℝ} {aStar d : ℝ} {N Λ M : ℕ}
variable {hN : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ}
variable (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) d)
variable {p : ∀ u k, InitialProfile (a u) (incidentLabels hN hΛ) ((P u).envelope k)}
variable {S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count)}
variable (hist : ∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u) hN hΛ
  (fun _ ↦ p u) c ℓ M (S u))
variable (ha : ∀ u, a u ∈ Icc (1 / 2 : ℝ) 1)
variable (hc : c 0 = 1)
variable (hrec : ∀ j : ℕ, 0 < j →
  (j : ℝ) * radialStationaryLogCoeff c j = c j - (if j = 1 then 2 else 0))
variable (hforcing : ∀ u k,
  let A := incidentLabels hN hΛ
  resonantModes A.P A.d Λ (firstInwardForcing A.P A.d Λ (p u k).F0 (p u k).qIn) = 0)
variable (hquarter : ∀ u k (j : AngularIndex N), ∀ t ∈ Ici (a u), ∀ y,
  |angularTemporal N j * incidentAmplitude N Λ ((P u).envelope k) y *
    burgIntegral (angularDamping N Λ j) t| ≤ 1 / 4)
variable (hD : ∀ u, 1 ≤ D u) (hJ : ∀ u, 12 * D u ≤ J u) (hD₁ : ∀ u, 1 ≤ D₁ u)
variable (H₀ : ∀ u, InwardSmoothBackground (a u))
variable (hinit : ∀ u,
  let A := incidentLabels hN hΛ
  let V := fun k (_ : ℕ) ↦ (H₀ u).chart ((P u).centers k)
    (P u).chart_pos (P u).chart_lt (P u).chart_inside
  let F := fun k ↦ (p u k).firstInwardInput
  let Gb := radialPotentialCoeff (a u) c ℓ
  let R := fun k ↦ inwardResonantKnownResidual A ℓ 2 (F k) (V k) Gb
  ∃ hR : ∀ k, RapidProfile (a u) univ (R k).representative,
    let G := fun k ↦ inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ 2
      (inwardAxialPotentialUpdate A.P A.d Λ 2 (F k) (V k) Gb) (V k) Gb
      (IncidentLabels.incidentTransportVelocity hN hΛ ((P u).envelope_smooth k)
        ((P u).envelope_compact k) (hquarter u k)
        ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (ha u).1) (hR k))
    S u 0 = initial (fun _ : Unit ↦ P u) (fun _ ↦ p u)
      (fun _ k ↦ G k 1) (fun _ k ↦ G k 2) (fun _ ↦ H₀ u))
variable (hfirst : ∀ u, SolvesInwardSphericalHeat (J u)
  (globalFirstHeatSource N Λ (P u).centers (P u).envelope (P u).radius_ge_one (hD u)) (H₀ u))
variable (hdiag : ∀ u k (t : ℝ), a u < t → ∀ w,
  incidentHeatSource N Λ ((P u).envelope k) t w 0 =
    slowIncidentSource Finset.univ (fun _ ↦ incidentAmplitude N Λ ((P u).envelope k))
      (incidentVelocity N Λ) (angularDamping N Λ) t w)
variable (B : ℕ → ℝ)
variable (hB : ∀ u k n y, ‖iteratedFDeriv ℝ n ((P u).envelope k) y‖ ≤ B n)
variable (hfast₀ : ∀ n j b s : ℕ, ∃ C ≥ (0 : ℝ), ∀ u k m, m ≤ 2 →
      ∀ l ≤ n, ∀ w ≤ j, ∀ z : profileDomain (a u),
        profileSlowWeight (tsupport ((P u).envelope k)) b s z * ((S u 0).fast () k m).jetSeminorm l w z ≤
          C * D₁ u ^ (8 * m))
variable (hslow₀ : ∀ n b : ℕ, ∃ C ≥ (0 : ℝ), ∀ u l (w : List (Fin 3 × Fin 3)),
      l + w.length ≤ n → ∀ t ≥ a u, ∀ y : UnitSphere,
        |scaledSphereWord (J u) w (fun x ↦ iteratedDerivWithin l
          (fun s ↦ ((S u 0).slow () 0).value (s, x)) (Ici (a u)) t) y| ≤
          C * D₁ u ^ 2 / (1 + t / D₁ u ^ 2) ^ b)

variable {ε α : ι → ℝ} (hℓ : 0 < ℓ)
variable (hchartScale : ∀ u, D u = ε u ^ (-(1 / 256 : ℝ)))
variable (hheatScale : ∀ u, D₁ u = ε u ^ (-(1 / 128 : ℝ)))
variable (hradius : ∀ u, J u = nullSphereRadius (α u * (ε u ^ 2 * ℓ)))


include hist hc hrec hforcing hquarter hD hJ hD₁ H₀ hinit hfirst hdiag B hB hfast₀ hslow₀
  hℓ hchartScale hheatScale hradius in
/-- The planar core remainder and the evaluated spherical slow exterior
remainder use the same even stage of the given history. One small-parameter
threshold and one jet constant work in both regions. -/
theorem History.exists_inward_independent_core_and_exterior_jets_le
    {m : ℕ} (hm : 1 ≤ m) (n : ℕ) (A : ℝ) (hA : A + 1 ≤ (m : ℝ))
    (hr : inwardCoreResidualStage n A ≤ 2 * m - 2) (hrM : 2 * m - 2 ≤ M)
    (v : ι → ℝ → ℝ) (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (hα : ∀ u, 0 < α u) (hα₁ : ∀ u, α u < 1 / 2)
    (hround : ∀ u, |1 / α u - ε u ^ 2 * ℓ * Real.exp (1 / ε u)| ≤ 1 / 2)
    (hv : ∀ u, ContDiff ℝ ∞ (v u))
    (hode : ∀ u t, 0 < t →
      DifferentiableAt ℝ (v u) t ∧ 0 < v u t ∧ v u t < 1 - α u ∧ 0 < deriv (v u) t ∧
        ((1 - (1 + 2 * α u) * (v u t) ^ 2) / (1 - (v u t) ^ 2)) * deriv (v u) t =
          2 * (1 - α u) - 2 * v u t * (Real.cosh t / Real.sinh t))
    (hcmp : ∀ u t, 0 < t → (1 - α u) * radialReference t ≤ v u t ∧ v u t ≤ radialReference t) :
    let r := 2 * m - 2
    let L := incidentLabels hN hΛ
    (∀ u, SolvesInwardSphericalHeat (J u)
      (inwardStepHeatSource (P u) L c ℓ 2 ((S u r).fast ()) ((S u r).slow ())) ((S u r).slow () 0)) →
    (∀ q b : ℕ, ∃ C ≥ (0 : ℝ), ∀ u j, j ≤ r → ∀ l (w : List (Fin 3 × Fin 3)),
      l + w.length ≤ q → ∀ t ≥ a u, ∀ y : UnitSphere,
        |scaledSphereWord (J u) w (fun x ↦ iteratedDerivWithin l
          (fun k ↦ ((S u r).slow () j).value (k, x)) (Ici (a u)) t) y| ≤
          C * D₁ u ^ (8 * j + 2) / (1 + t / D₁ u ^ 2) ^ b) →
    ∃ C ≥ (0 : ℝ), ∃ η > (0 : ℝ), ∀ u, ε u < η →
      (∀ k (θ : ℝ × ℝ) (κ : Ici (a u)) (y : UnitSphere),
        (κ : ℝ) ≤ 2 * radialCut (ε u) → dist y ((P u).centers k) ≤ 3 * D u / J u →
        ∀ i ≤ n,
          let F := truncateProfile (r + 3) ((S u r).fast () k)
          let H := truncateProfile (r + 1) (fun l ↦ ((S u r).slow () l).chart
            ((P u).centers k) (P u).chart_pos (P u).chart_lt (P u).chart_inside)
          let G := inwardIndependentPotential (r + 4) L.d (ε u) F H (radialPotentialCoeff (a u) c ℓ)
          let s : Set InwardIndependentPoint := univ ×ˢ
            (Icc (a u) (2 * radialCut (ε u)) ×ˢ univ)
          let x : InwardIndependentPoint := (θ, κ, frameProjection ((P u).centers k) (J u • (y : Space)))
          ‖iteratedFDerivWithin ℝ i (inwardIndependentModelResidual (a u) (ε u ^ 2 * ℓ)
            L.P Λ (ε u) G) s x‖ ≤ C * ε u ^ A) ∧
      (∀ i ≤ n, ∀ t ∈ Icc (a u) (2 * radialCut (ε u)), ∀ y : UnitSphere,
        (∀ k, 4 * D u / J u < dist y ((P u).centers k)) →
        let Gb := inwardRadialPotential (α u) (ε u ^ 2 * ℓ) (v u)
        ‖iteratedFDerivWithin ℝ i (fun z : ℝ × Space ↦
          exteriorSlowModelRhsWithin (P u) (S u r) c ℓ r (ε u) (radialCut (ε u)) Gb
            z.1 (sphereNormalize ((J u)⁻¹ • z.2)))
          (Icc (a u) (2 * radialCut (ε u)) ×ˢ univ) (t, J u • (y : Space))‖ ≤ C * ε u ^ A) := by
  intro r L hheat hslow
  have histEven (u : ι) :
      History (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u) hN hΛ (fun _ ↦ p u) c ℓ r (S u) :=
    ⟨fun i hi ↦ (hist u).bounds i (hi.trans hrM), fun i hi ↦ (hist u).step i (hi.trans_le hrM)⟩
  obtain ⟨C₁, hC₁, η₁, hη₁, hcore⟩ :=
    History.exists_norm_iteratedFDerivWithin_inward_independent_model_residual_le
      P hist ha hc hrec hforcing hquarter hD hJ hD₁ H₀ hinit hfirst hdiag B hB hfast₀ hslow₀
      hℓ hchartScale hheatScale hradius n A r hr hrM (r + 4) (by omega)
  have hscale (u : ι) : D₁ u = ε u ^ (-1 / 128 : ℝ) := by
    rw [hheatScale u, neg_div]
  have hJe (u : ι) : 1 ≤ J u := (hD u).trans
    ((le_mul_of_one_le_left (zero_le_one.trans (hD u)) (by norm_num : (1 : ℝ) ≤ 12)).trans (hJ u))
  obtain ⟨C₂, hC₂, η₂, hη₂, hext⟩ :=
    exists_exteriorSlowModelRhsWithin_mixedJet_le hc hrec hℓ hm n A hA
      P hN hΛ p S v ha hJe hε hε₁ hα hα₁ hround hv hode hcmp
      (fun u ↦ by rw [← hscale u]; exact histEven u) hheat
      (by simpa only [← hscale] using hslow)
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, min η₁ η₂, lt_min hη₁ hη₂, fun u hu ↦ ⟨?_, ?_⟩⟩
  · intro k θ κ y hκ hy i hi
    have hcut : radialCut (ε u) = ε u ^ (-(1 / 32 : ℝ)) := by rw [radialCut, neg_div]
    rw [hcut] at hκ ⊢
    exact (hcore u ⟨hε u, hu.trans_le (min_le_left _ _)⟩ (hα u) (hround u) k θ κ y hκ hy i hi).2.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₂) (Real.rpow_nonneg (hε u).le _))
  · intro i hi t ht y hy
    exact (hext u (hu.trans_le (min_le_right _ _)) i hi t ht y hy).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁) (Real.rpow_nonneg (hε u).le _))

end InwardSequenceStage

/-- Stability of the mixed flat residual jets under exact radial replacement.
The retained Taylor depth reserves the given polynomial velocity jet loss.
The reciprocal bounds are used on the same chart and radial slice. -/
theorem eventually_inward_independent_model_radial_replacement_le
    {c : ℕ → ℝ} (hc : c 0 = 1)
    (hrec : ∀ j : ℕ, 0 < j →
      (j : ℝ) * radialStationaryLogCoeff c j = c j - (if j = 1 then 2 else 0))
    {ℓ : ℝ} (hℓ : 0 < ℓ) (degree n : ℕ) (A loss B K : ℝ) (hB : 1 ≤ B) (hK : 1 ≤ K)
    (hloss : 0 ≤ loss) (hA : A + loss * (2 * n + 1 : ℕ) ≤ (degree : ℝ)) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let L := ε ^ 2 * ℓ
      ∀ α : ℝ, 0 < α → α < 1 / 2 → |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
      ∀ v : ℝ → ℝ, ContDiff ℝ ∞ v →
        (∀ t : ℝ, 0 < t →
          DifferentiableAt ℝ v t ∧ 0 < v t ∧ v t < 1 - α ∧ 0 < deriv v t ∧
            ((1 - (1 + 2 * α) * (v t) ^ 2) / (1 - (v t) ^ 2)) * deriv v t =
              2 * (1 - α) - 2 * v t * (Real.cosh t / Real.sinh t)) →
        (∀ t : ℝ, 0 < t → (1 - α) * radialReference t ≤ v t ∧ v t ≤ radialReference t) →
        ∀ (a : ℝ), 1 / 2 ≤ a → ∀ (g : InwardIndependentPoint → ℝ),
          ContDiffOn ℝ ∞ g (inwardIndependentDomain a) →
          ∀ (s : Set InwardIndependentPoint), UniqueDiffOn ℝ s → s ⊆ inwardIndependentDomain a →
          ∀ z ∈ s, z.2.1 ≤ 2 * radialCut ε →
          let Δ := fun t ↦ inwardRadialPotential α L v t - inwardRadialTaylorPotential c ℓ ε degree t
          let f := fun w : InwardIndependentPoint ↦ g w + Δ w.2.1
          let er : InwardIndependentPoint := (0, 1, 0)
          let R := fun w ↦ 2 * inwardIndependentDeriv a er f w
          let S := fun w ↦ 2 * inwardIndependentDeriv a er g w
          let Sκ := inwardIndependentDeriv a er S
          (∀ w ∈ s, R w ≠ 0 ∧ S w ≠ 0) → |(R z)⁻¹| ≤ K → |(S z)⁻¹| ≤ K →
          (∀ i ≤ n, ‖iteratedFDerivWithin ℝ i (fun w : InwardIndependentPoint ↦ w.2.1) s z‖ ≤ B * ε ^ (-loss) ∧
            ‖iteratedFDerivWithin ℝ i R s z‖ ≤ B * ε ^ (-loss) ∧
            ‖iteratedFDerivWithin ℝ i S s z‖ ≤ B * ε ^ (-loss) ∧
            ‖iteratedFDerivWithin ℝ i Sκ s z‖ ≤ B * ε ^ (-loss)) →
          ∀ (P Λ i : ℕ), i ≤ n → ‖iteratedFDerivWithin ℝ i
            (fun w ↦ inwardIndependentModelResidual a L P Λ ε f w -
              inwardIndependentModelResidual a L P Λ ε g w) s z‖ ≤ C * ε ^ A := by
  let j := 2 * n + 1
  obtain ⟨C, hC, hrad⟩ := eventually_inward_independent_radial_velocity_difference_le hc hrec hℓ
    degree n (A + loss * j) hA
  let J := (n.factorial : ℝ) * (n.factorial : ℝ) * K ^ (n + 1)
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  let M := (2 : ℝ) ^ n * (1 + J) + ((2 : ℝ) ^ n) ^ 3 * J ^ 2
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  refine ⟨M * C * B ^ j, by positivity, ?_⟩
  have hεsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ≤ 1 := nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one)
  filter_upwards [hrad, hεsmall, self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)]
    with ε hrad hε₁ hε
  intro L α hα hα₁ hround v hv hode hcmp a ha g hg s hs hsub z hz hz₂ Δ f er R S Sκ hpos hRinv hSinv hb P Λ i hi
  have ha₀ : 0 < a := (by norm_num : (0 : ℝ) < 1 / 2).trans_le ha
  have hL : 0 < L := mul_pos (pow_pos hε _) hℓ
  have hΔ : ContDiffOn ℝ ∞ Δ (Ioi 0) :=
    (contDiffOn_inwardRadialPotential hα hL hv).sub
      (fun _ ht ↦ (contDiffAt_inwardRadialTaylorPotential c ℓ ε degree ht).contDiffWithinAt)
  have hm : MapsTo inwardRadialLinear (inwardIndependentDomain a) (Ioi 0) :=
    fun _ hw ↦ ha₀.trans_le hw.2.1
  have hf : ContDiffOn ℝ ∞ f (inwardIndependentDomain a) :=
    hg.add (hΔ.comp inwardRadialLinear.contDiff.contDiffOn hm)
  have hR : ContDiffOn ℝ ∞ R (inwardIndependentDomain a) :=
    contDiffOn_const.mul (contDiffOn_inwardIndependentDeriv hf er)
  have hS : ContDiffOn ℝ ∞ S (inwardIndependentDomain a) :=
    contDiffOn_const.mul (contDiffOn_inwardIndependentDeriv hg er)
  let T := B * ε ^ (-loss)
  have hT : 1 ≤ T := one_le_mul_of_one_le_of_one_le hB
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε₁ (neg_nonpos.mpr hloss))
  have hdiff := inwardIndependentVelocity_radial_add_sub ha₀ hg hΔ
  have he (k : ℕ) (hk : k ≤ n) (l : ℕ) (hl : l ∈ Finset.Icc 1 2) :
      ‖iteratedFDerivWithin ℝ k (fun w : InwardIndependentPoint ↦
        2 * iteratedDeriv l Δ w.2.1) s z‖ ≤ C * ε ^ (A + loss * j) := by
    have hsmooth (b : ℕ) : ContDiffOn ℝ ∞ (iteratedDeriv b Δ) (Ioi 0) := by
      induction b with
      | zero => simpa only [iteratedDeriv_zero] using hΔ
      | succ b ih =>
        rw [iteratedDeriv_succ]
        exact ih.deriv_of_isOpen isOpen_Ioi (by simp)
    have hsm : ContDiffOn ℝ ∞
        (fun w : InwardIndependentPoint ↦ 2 * iteratedDeriv l Δ w.2.1) (inwardIndependentDomain a) :=
      contDiffOn_const.mul ((hsmooth l).comp inwardRadialLinear.contDiff.contDiffOn hm)
    rw [iteratedFDerivWithin_subset hsub hs (uniqueDiffOn_inwardIndependentDomain a)
      (hsm.of_le (by simp)) hz]
    exact hrad α hα hα₁ hround v hv hode hcmp a ha z ⟨(hsub hz).2.1, hz₂⟩ k hk l hl
  have hb' (k : ℕ) (hk : k ≤ n) :
      ‖iteratedFDerivWithin ℝ k (fun w ↦ R w - S w) s z‖ ≤ C * ε ^ (A + loss * j) ∧
      ‖iteratedFDerivWithin ℝ k (fun w ↦ inwardIndependentDeriv a er R w - Sκ w) s z‖ ≤
        C * ε ^ (A + loss * j) := by
    constructor
    · rw [iteratedFDerivWithin_congr (hdiff.1.mono hsub) hz k, ← iteratedDeriv_one]
      exact he k hk 1 (by decide)
    · rw [iteratedFDerivWithin_congr (hdiff.2.mono hsub) hz k]
      exact he k hk 2 (by decide)
  have hM' : ((2 : ℝ) ^ n * (T + J * T ^ n) +
      ((2 : ℝ) ^ n) ^ 3 * (J * T ^ n) ^ 2 * T) ≤ M * T ^ j := by
    have hj₁ : 1 ≤ j := by dsimp only [j]; omega
    have hjn : n ≤ j := by dsimp only [j]; omega
    calc
      _ ≤ (2 : ℝ) ^ n * (T ^ j + J * T ^ j) + ((2 : ℝ) ^ n) ^ 3 * (J * T ^ n) ^ 2 * T :=
        add_le_add (mul_le_mul_of_nonneg_left
          (add_le_add (by simpa only [pow_one] using pow_le_pow_right₀ hT hj₁)
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT hjn) hJ))
          (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)) le_rfl
      _ = M * T ^ j := by
        dsimp only [M, j]
        rw [mul_pow, pow_add, pow_one, pow_mul]
        ring
  have hE : 0 ≤ C * ε ^ (A + loss * j) := mul_nonneg hC (Real.rpow_nonneg hε.le _)
  have h := norm_iteratedFDerivWithin_inward_radial_drift_sub_le hs hz hT hK
    (fun w hw ↦ (hpos w hw).1) (fun w hw ↦ (hpos w hw).2) hRinv hSinv
    inwardRadialLinear.contDiff.contDiffOn (hR.mono hsub) (hS.mono hsub)
    ((contDiffOn_inwardIndependentDeriv hR er).mono hsub)
    ((contDiffOn_inwardIndependentDeriv hS er).mono hsub) hb hb' i hi
  have hEq := inwardIndependentModelResidual_radial_add_sub (ℓ := L) (ε := ε) (P := P) (Λ := Λ)
    ha₀ hg hΔ
  rw [iteratedFDerivWithin_congr (hEq.mono hsub) hz i]
  refine h.trans ((mul_le_mul_of_nonneg_right hM' hE).trans_eq ?_)
  dsimp only [T]
  rw [mul_pow, ← Real.rpow_mul_natCast hε.le]
  calc
    _ = M * C * B ^ j * (ε ^ ((-loss) * j) * ε ^ (A + loss * j)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hε, show -loss * (j : ℝ) + (A + loss * j) = A by ring]

private def independentInitialEquiv : InwardIndependentPoint ≃ₗᵢ[ℝ] ℝ × Phase where
  toFun := fun z ↦ (z.2.1, (z.1, z.2.2))
  invFun := fun z ↦ (z.2.1, (z.1, z.2.2))
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl
  map_add' := fun _ _ ↦ rfl
  map_smul' := fun _ _ ↦ rfl
  norm_map' := fun _ ↦ max_left_comm _ _ _

/-- Reordering the independent chart coordinates preserves every mixed
residual jet of a smooth representative, including within jets at the start. -/
theorem norm_iteratedFDerivWithin_inwardInitialFlatModelResidual_eq_independent_model
    {a ε ℓ : ℝ} {N Λ : ℕ} {G R : ℝ × Phase → ℝ} {g : InwardIndependentPoint → ℝ}
    (hε : ε ≠ 0) (hG : ContDiff ℝ ∞ G) (hR : ContDiff ℝ ∞ R)
    (hGR : ∀ z, R z = 2 * fderiv ℝ G z (1, 0))
    (hgs : ContDiffOn ℝ ∞ g (inwardIndependentDomain a))
    {s : Set InwardIndependentPoint} (hs : UniqueDiffOn ℝ s) (hsub : s ⊆ inwardIndependentDomain a)
    (hg : EqOn g (fun z ↦ G (z.2.1, (z.1, z.2.2))) s)
    {z : InwardIndependentPoint} (hz : z ∈ s) (n : ℕ) :
    ‖iteratedFDerivWithin ℝ n (inwardInitialFlatModelResidual ε ℓ N Λ G R)
      {w | (w.2.1, (w.1, w.2.2)) ∈ s} (z.2.1, (z.1, z.2.2))‖ =
      ‖iteratedFDerivWithin ℝ n
        (inwardIndependentModelResidual a (ε ^ 2 * ℓ) (10 * N) Λ ε g) s z‖ := by
  let e := independentInitialEquiv
  let F := inwardIndependentModelResidual a (ε ^ 2 * ℓ) (10 * N) Λ ε g
  change ‖iteratedFDerivWithin ℝ n _ (e.symm ⁻¹' s) (e z)‖ =
    ‖iteratedFDerivWithin ℝ n F s z‖
  have hz' : e.symm (e z) ∈ s := by simpa only [e.symm_apply_apply] using hz
  have heq : EqOn (inwardInitialFlatModelResidual ε ℓ N Λ G R) (F ∘ e.symm) (e.symm ⁻¹' s) :=
    fun w hw ↦ inwardInitialFlatModelResidual_eq_independent_model_on hε hG hR hGR hgs
      hs hsub hg (e.symm w) hw
  rw [iteratedFDerivWithin_congr heq hz' n,
    e.symm.norm_iteratedFDerivWithin_comp_right F hs hz' n, e.symm_apply_apply]

/-- At even truncation degree, the radial part of the finite independent
potential is exactly the normalized radial Taylor potential. -/
theorem inwardIndependentPotential_radialTaylor_eq
    {a : ℝ} {c : ℕ → ℝ} (hc : c 0 = 1) (ℓ ε : ℝ) (m d : ℕ)
    (F H : ℕ → SlowProfile a) (z : InwardIndependentPoint) (hz : z ∈ inwardIndependentDomain a) :
    inwardIndependentPotential (2 * m) d ε F H (radialPotentialCoeff a c ℓ) z =
      inwardRadialTaylorPotential c ℓ ε m z.2.1 +
        inwardIndependentPolynomial d ε
          (X ^ 2 * profilePolynomial (2 * m) (fun i ↦ H i + F i)) z := by
  let φ := inwardIndependentPhasePullback a d ε z
  rw [inwardIndependentPotential, inwardIndependentPolynomial_apply d ε _ hz,
    inwardIndependentPolynomial_apply d ε _ hz,
    inwardRadialTaylorPotential_eq_even_history_truncation hc ℓ ε m ⟨z.2, hz.2⟩]
  have hpoly : profilePolynomial (2 * m) (profilePotential F H (radialPotentialCoeff a c ℓ)) =
      profilePolynomial (2 * m) (radialPotentialCoeff a c ℓ) +
        profilePolynomial (2 * m) (fun i ↦ H i + F i) := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro i
    simp only [coeff_profilePolynomial, coeff_add, profilePotential, ← ite_add_zero, add_assoc]
  have hX : layerPolynomialEval φ ε X = (ε : ℂ) := eval₂_X _ _
  have hrad (i : ℕ) : φ (radialPotentialCoeff a c ℓ i) =
      (radialProfilePotentialCoeff c ℓ i z.2.1 : ℂ) := by
    rw [show φ (radialPotentialCoeff a c ℓ i) =
      layerProfileReconstruct ⟨z.2, hz.2⟩ d z.1 ((z.2.1 - 1) / ε)
        (radialPotentialCoeff a c ℓ i) from inwardIndependentPhasePullback_apply_of_mem _ _ hz.2 _]
    rw [core_zero_mode_reconstruct _ _ _ _ _ (fun q hq ↦ by
      rw [radialPotentialCoeff_apply, latticeDelta, ite_eq_right hq, mul_zero]),
      radialPotentialCoeff_apply, latticeDelta, ite_eq_left rfl, mul_one]
  change (1 / 2 : ℝ) * Real.log z.2.1 + (layerPolynomialEval φ ε _).re = _
  rw [hpoly, mul_add, map_add, Complex.add_re, map_mul, map_pow, hX,
    eval_profilePolynomial_core, Finset.mul_sum, Complex.re_sum]
  have he : (∑ x ∈ Finset.range (2 * m), ((ε : ℂ) ^ 2 *
      ((ε : ℂ) ^ x * φ (radialPotentialCoeff a c ℓ x))).re) =
      ∑ x ∈ Finset.range (2 * m), ε ^ (x + 2) * radialProfilePotentialCoeff c ℓ x z.2.1 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hrad, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, Complex.ofReal_re, pow_add]
    ring
  rw [he]
  ring

namespace InwardSequenceStage

variable {ι : Type*} {a J D d D₁ : ι → ℝ} {aStar : ℝ} {N Λ M : ℕ}
variable {hN : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ}
variable (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
variable {p : ∀ u k, InitialProfile (a u) (incidentLabels hN hΛ) ((P u).envelope k)}
variable {S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count)}
variable (hist : ∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u) hN hΛ
  (fun _ ↦ p u) c ℓ M (S u))
variable (ha : ∀ u, a u ∈ Icc (1 / 2 : ℝ) 1)
variable (hc : c 0 = 1)
variable (hrec : ∀ j : ℕ, 0 < j →
  (j : ℝ) * radialStationaryLogCoeff c j = c j - (if j = 1 then 2 else 0))
variable (hforcing : ∀ u k,
  let A := incidentLabels hN hΛ
  resonantModes A.P A.d Λ (firstInwardForcing A.P A.d Λ (p u k).F0 (p u k).qIn) = 0)
variable (hquarter : ∀ u k (j : AngularIndex N), ∀ t ∈ Ici (a u), ∀ y,
  |angularTemporal N j * incidentAmplitude N Λ ((P u).envelope k) y *
    burgIntegral (angularDamping N Λ j) t| ≤ 1 / 4)
variable (hD : ∀ u, 1 ≤ D u) (hJ : ∀ u, 12 * D u ≤ J u) (hD₁ : ∀ u, 1 ≤ D₁ u)
variable (H₀ : ∀ u, InwardSmoothBackground (a u))
variable (hinit : ∀ u,
  let A := incidentLabels hN hΛ
  let V := fun k (_ : ℕ) ↦ (H₀ u).chart ((P u).centers k)
    (P u).chart_pos (P u).chart_lt (P u).chart_inside
  let F := fun k ↦ (p u k).firstInwardInput
  let Gb := radialPotentialCoeff (a u) c ℓ
  let R := fun k ↦ inwardResonantKnownResidual A ℓ 2 (F k) (V k) Gb
  ∃ hR : ∀ k, RapidProfile (a u) univ (R k).representative,
    let G := fun k ↦ inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ 2
      (inwardAxialPotentialUpdate A.P A.d Λ 2 (F k) (V k) Gb) (V k) Gb
      (IncidentLabels.incidentTransportVelocity hN hΛ ((P u).envelope_smooth k)
        ((P u).envelope_compact k) (hquarter u k)
        ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (ha u).1) (hR k))
    S u 0 = initial (fun _ : Unit ↦ P u) (fun _ ↦ p u)
      (fun _ k ↦ G k 1) (fun _ k ↦ G k 2) (fun _ ↦ H₀ u))
variable (hfirst : ∀ u, SolvesInwardSphericalHeat (J u)
  (globalFirstHeatSource N Λ (P u).centers (P u).envelope (P u).radius_ge_one (hD u)) (H₀ u))
variable (hdiag : ∀ u k (t : ℝ), a u < t → ∀ w,
  incidentHeatSource N Λ ((P u).envelope k) t w 0 =
    slowIncidentSource Finset.univ (fun _ ↦ incidentAmplitude N Λ ((P u).envelope k))
      (incidentVelocity N Λ) (angularDamping N Λ) t w)
variable (B : ℕ → ℝ)
variable (hB : ∀ u k n y, ‖iteratedFDeriv ℝ n ((P u).envelope k) y‖ ≤ B n)
variable (hfast₀ : ∀ n j b s : ℕ, ∃ C ≥ (0 : ℝ), ∀ u k m, m ≤ 2 →
      ∀ l ≤ n, ∀ w ≤ j, ∀ z : profileDomain (a u),
        profileSlowWeight (tsupport ((P u).envelope k)) b s z * ((S u 0).fast () k m).jetSeminorm l w z ≤
          C * D₁ u ^ (8 * m))
variable (hslow₀ : ∀ n b : ℕ, ∃ C ≥ (0 : ℝ), ∀ u l (w : List (Fin 3 × Fin 3)),
      l + w.length ≤ n → ∀ t ≥ a u, ∀ y : UnitSphere,
        |scaledSphereWord (J u) w (fun x ↦ iteratedDerivWithin l
          (fun s ↦ ((S u 0).slow () 0).value (s, x)) (Ici (a u)) t) y| ≤
          C * D₁ u ^ 2 / (1 + t / D₁ u ^ 2) ^ b)

variable {ε α : ι → ℝ} (hℓ : 0 < ℓ)
variable (hchartScale : ∀ u, D u = ε u ^ (-(1 / 256 : ℝ)))
variable (hheatScale : ∀ u, D₁ u = ε u ^ (-(1 / 128 : ℝ)))
variable (hradius : ∀ u, J u = nullSphereRadius (α u * (ε u ^ 2 * ℓ)))

include hist hc hrec hforcing hquarter hD hJ hD₁ H₀ hinit hfirst hdiag B hB hfast₀ hslow₀
  hℓ hchartScale hheatScale hradius in
/-- Smooth representatives of the exact untapered packet chart have the
arbitrary-power flat residual bound on the near-one core, provided the chart
velocity has the reciprocal and polynomial jet budgets. Both free angles and
the starting radius are included. The radial comparison uses the same Taylor
depth as the finite core polynomial. -/
theorem History.exists_norm_iteratedFDerivWithin_inwardInitialFlatModelResidual_le
    {m : ℕ} (hm : 1 ≤ m) (n : ℕ) (A loss B₀ K₀ : ℝ) (hB₀ : 1 ≤ B₀) (hK₀ : 1 ≤ K₀)
    (hloss : 0 ≤ loss) (hdepth : A + loss * (2 * n + 1 : ℕ) ≤ ((m + 1 : ℕ) : ℝ))
    (hr : inwardCoreResidualStage n A ≤ 2 * m - 2) (hrM : 2 * m - 2 ≤ M)
    (v : ι → ℝ → ℝ) (hε : ∀ u, 0 < ε u)
    (hα : ∀ u, 0 < α u) (hα₁ : ∀ u, α u < 1 / 2)
    (hround : ∀ u, |1 / α u - ε u ^ 2 * ℓ * Real.exp (1 / ε u)| ≤ 1 / 2)
    (hv : ∀ u, ContDiff ℝ ∞ (v u))
    (hode : ∀ u t, 0 < t →
      DifferentiableAt ℝ (v u) t ∧ 0 < v u t ∧ v u t < 1 - α u ∧ 0 < deriv (v u) t ∧
        ((1 - (1 + 2 * α u) * (v u t) ^ 2) / (1 - (v u t) ^ 2)) * deriv (v u) t =
          2 * (1 - α u) - 2 * v u t * (Real.cosh t / Real.sinh t))
    (hcmp : ∀ u t, 0 < t → (1 - α u) * radialReference t ≤ v u t ∧ v u t ≤ radialReference t) :
    ∃ C ≥ (0 : ℝ), ∃ η > (0 : ℝ), ∀ u, ε u < η →
      ∀ k (θ : Plane) (κ : Ici (a u)) (y : UnitSphere), (κ : ℝ) ≤ 2 →
        dist y ((P u).centers k) ≤ 3 * D u / J u →
        ∀ {s : Set InwardIndependentPoint}, UniqueDiffOn ℝ s →
        s ⊆ univ ×ˢ (Icc (a u) 2 ×ˢ univ) →
        let z : InwardIndependentPoint := (θ, κ, frameProjection ((P u).centers k) (J u • (y : Space)))
        z ∈ s →
        ∀ {G R : ℝ × Phase → ℝ}, ContDiff ℝ ∞ G → ContDiff ℝ ∞ R →
          (∀ w, R w = 2 * fderiv ℝ G w (1, 0)) →
          let r := 2 * m - 2
          let D' := incidentLabels hN hΛ
          let F := truncateProfile (r + 3) ((S u r).fast () k)
          let H := truncateProfile (r + 1) (fun l ↦ ((S u r).slow () l).chart
            ((P u).centers k) (P u).chart_pos (P u).chart_lt (P u).chart_inside)
          let C₀ := inwardIndependentPolynomial D'.d (ε u)
            (X ^ 2 * profilePolynomial (2 * (m + 1)) (fun j ↦ H j + F j))
          let Gb := inwardRadialPotential (α u) (ε u ^ 2 * ℓ) (v u)
          let Gt := inwardIndependentPotential (2 * (m + 1)) D'.d (ε u) F H (radialPotentialCoeff (a u) c ℓ)
          let Δ := fun t ↦ Gb t - inwardRadialTaylorPotential c ℓ (ε u) (m + 1) t
          let g := fun w : InwardIndependentPoint ↦ Gt w + Δ w.2.1
          let er : InwardIndependentPoint := (0, 1, 0)
          let R₀ := fun w ↦ 2 * inwardIndependentDeriv (a u) er g w
          let R₁ := fun w ↦ 2 * inwardIndependentDeriv (a u) er Gt w
          let R₁κ := inwardIndependentDeriv (a u) er R₁
          EqOn (fun w : InwardIndependentPoint ↦ Gb w.2.1 + C₀ w)
            (fun w ↦ G (w.2.1, (w.1, w.2.2))) s →
          (∀ w ∈ s, K₀⁻¹ ≤ R₀ w ∧ K₀⁻¹ ≤ R₁ w) →
          (∀ i ≤ n, ‖iteratedFDerivWithin ℝ i (fun w : InwardIndependentPoint ↦ w.2.1) s z‖ ≤
              B₀ * ε u ^ (-loss) ∧
            ‖iteratedFDerivWithin ℝ i R₀ s z‖ ≤ B₀ * ε u ^ (-loss) ∧
            ‖iteratedFDerivWithin ℝ i R₁ s z‖ ≤ B₀ * ε u ^ (-loss) ∧
            ‖iteratedFDerivWithin ℝ i R₁κ s z‖ ≤ B₀ * ε u ^ (-loss)) →
          ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i (inwardInitialFlatModelResidual (ε u) ℓ N Λ G R)
            {w | (w.2.1, (w.1, w.2.2)) ∈ s} (z.2.1, (z.1, z.2.2))‖ ≤ C * ε u ^ A := by
  let r := 2 * m - 2
  obtain ⟨C₁, hC₁, η₁, hη₁, hcore⟩ :=
    History.exists_norm_iteratedFDerivWithin_inward_independent_model_residual_le
      P hist ha hc hrec hforcing hquarter hD hJ hD₁ H₀ hinit hfirst hdiag B hB hfast₀ hslow₀
      hℓ hchartScale hheatScale hradius n A r hr hrM (2 * (m + 1)) (by dsimp only [r]; omega)
  obtain ⟨C₂, hC₂, hrad⟩ := eventually_inward_independent_model_radial_replacement_le hc hrec hℓ
    (m + 1) n A loss B₀ K₀ hB₀ hK₀ hloss hdepth
  obtain ⟨η₂, hη₂, hrad⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hrad
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, min η₁ (min η₂ 1), lt_min hη₁ (lt_min hη₂ zero_lt_one), ?_⟩
  intro u hu k θ κ y hκ hy s hs hsub₀ z hz G R hG hR hGR r' D' F H C₀ Gb Gt Δ g er R₀ R₁ R₁κ hchart
    hmargin hb i hi
  have hKpos : 0 < K₀ := zero_lt_one.trans_le hK₀
  have hKinv : 0 < K₀⁻¹ := inv_pos.mpr hKpos
  have hvel (w : InwardIndependentPoint) (hw : w ∈ s) : R₀ w ≠ 0 ∧ R₁ w ≠ 0 :=
    ⟨(hKinv.trans_le (hmargin w hw).1).ne', (hKinv.trans_le (hmargin w hw).2).ne'⟩
  have hRinv : |(R₀ z)⁻¹| ≤ K₀ := by
    rw [abs_of_pos (inv_pos.mpr (hKinv.trans_le (hmargin z hz).1))]
    exact inv_le_of_inv_le₀ hKpos (hmargin z hz).1
  have hSinv : |(R₁ z)⁻¹| ≤ K₀ := by
    rw [abs_of_pos (inv_pos.mpr (hKinv.trans_le (hmargin z hz).2))]
    exact inv_le_of_inv_le₀ hKpos (hmargin z hz).2
  have hε₁ : ε u ≤ 1 :=
    hu.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hcut : 1 ≤ ε u ^ (-(1 / 32 : ℝ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hε u) hε₁ (by norm_num)
  have hκ' : (κ : ℝ) ≤ 2 * ε u ^ (-(1 / 32 : ℝ)) := by linarith only [hκ, hcut]
  have hsrad : s ⊆ inwardIndependentDomain (a u) :=
    fun _ hw ↦ ⟨(hsub₀ hw).1, (hsub₀ hw).2.1.1, (hsub₀ hw).2.2⟩
  have hslarge : s ⊆ univ ×ˢ (Icc (a u) (2 * ε u ^ (-(1 / 32 : ℝ))) ×ˢ univ) := by
    intro w hw
    have hw' := hsub₀ hw
    refine ⟨hw'.1, ⟨hw'.2.1.1, ?_⟩, hw'.2.2⟩
    exact hw'.2.1.2.trans (by linarith only [hcut])
  have hlarge : UniqueDiffOn ℝ
      ((univ : Set Plane) ×ˢ (Icc (a u) (2 * ε u ^ (-(1 / 32 : ℝ))) ×ˢ (univ : Set Plane))) :=
    uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc (by linarith only [(ha u).2, hcut])).prod uniqueDiffOn_univ)
  have ha₀ : 0 < a u := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (ha u).1
  have hL : 0 < ε u ^ 2 * ℓ := mul_pos (sq_pos_of_pos (hε u)) hℓ
  have hmapped : MapsTo inwardRadialLinear (inwardIndependentDomain (a u)) (Ioi 0) :=
    fun _ hw ↦ ha₀.trans_le hw.2.1
  have hGt : ContDiffOn ℝ ∞ Gt (inwardIndependentDomain (a u)) := by
    unfold Gt inwardIndependentPotential
    refine (contDiffOn_const.mul (Real.contDiffOn_log.comp inwardRadialLinear.contDiff.contDiffOn ?_)).add
      (contDiffOn_inwardIndependentPolynomial _ _ _)
    exact fun _ hw ↦ (ha₀.trans_le hw.2.1).ne'
  have hΔ : ContDiffOn ℝ ∞ Δ (Ioi 0) :=
    (contDiffOn_inwardRadialPotential (hα u) hL (hv u)).sub
      (fun _ ht ↦ (contDiffAt_inwardRadialTaylorPotential c ℓ (ε u) (m + 1) ht).contDiffWithinAt)
  have hg : ContDiffOn ℝ ∞ g (inwardIndependentDomain (a u)) :=
    hGt.add (hΔ.comp inwardRadialLinear.contDiff.contDiffOn hmapped)
  have hGe : EqOn g (fun w ↦ G (w.2.1, (w.1, w.2.2))) s := by
    intro w hw
    have he := inwardIndependentPotential_radialTaylor_eq hc ℓ (ε u) (m + 1) D'.d F H w (hsrad hw)
    change Gt w = inwardRadialTaylorPotential c ℓ (ε u) (m + 1) w.2.1 + C₀ w at he
    have h := hchart hw
    change Gb w.2.1 + C₀ w = G (w.2.1, w.1, w.2.2) at h
    change Gt w + Δ w.2.1 = G (w.2.1, w.1, w.2.2)
    rw [he, ← h]
    unfold Δ
    ring
  have hP : D'.P = 10 * N := rfl
  have hbase := hcore u ⟨hε u, hu.trans_le (min_le_left _ _)⟩ (hα u) (hround u) k θ κ y hκ' hy i hi
  have hbase' : ‖iteratedFDerivWithin ℝ i
      (inwardIndependentModelResidual (a u) (ε u ^ 2 * ℓ) D'.P Λ (ε u) Gt) s z‖ ≤ C₁ * ε u ^ A := by
    rw [iteratedFDerivWithin_subset hslarge hs hlarge hbase.1 hz]
    exact hbase.2
  have hrad' := hrad ⟨hε u, hu.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
    (α u) (hα u) (hα₁ u) (hround u) (v u) (hv u) (hode u) (hcmp u)
    (a u) (ha u).1 Gt hGt s hs hsrad z hz (by
      simpa only [radialCut, neg_div] using hκ') hvel hRinv hSinv hb D'.P Λ i hi
  let model := fun f ↦ inwardIndependentModelResidual (a u) (ε u ^ 2 * ℓ) D'.P Λ (ε u) f
  have hR₀ : ContDiffOn ℝ ∞ R₀ (inwardIndependentDomain (a u)) :=
    contDiffOn_const.mul (contDiffOn_inwardIndependentDeriv hg er)
  have hmodel : ContDiffOn ℝ ∞ (model g) s := by
    have hdg (e : InwardIndependentPoint) := contDiffOn_inwardIndependentDeriv hg e
    have hR₀' := hR₀.mono hsrad
    have hinv : ContDiffOn ℝ ∞ (fun w ↦ (R₀ w)⁻¹) s := hR₀'.inv (fun w hw ↦ (hvel w hw).1)
    have hρ : ContDiffOn ℝ ∞ (fun w : InwardIndependentPoint ↦ w.2.1) s :=
      inwardRadialLinear.contDiff.contDiffOn
    unfold model inwardIndependentModelResidual
    simp only [one_div]
    exact ((((contDiffOn_inwardIndependentDeriv hR₀ _).mono hsrad).add
      ((hρ.sub hinv).mul ((contDiffOn_inwardIndependentDeriv hR₀ er).mono hsrad))).add
        ((((contDiffOn_inwardIndependentDeriv (hdg _) _).mono hsrad).add
          ((contDiffOn_inwardIndependentDeriv (hdg _) _).mono hsrad)).div_const _)).add contDiffOn_const
  have hmodel₀ : ContDiffOn ℝ i (model Gt) s := hbase.1.mono hslarge
  rw [norm_iteratedFDerivWithin_inwardInitialFlatModelResidual_eq_independent_model
    (hε u).ne' hG hR hGR hg hs hsrad hGe hz i]
  rw [← hP]
  have hsum : EqOn (model g) (fun w ↦ (model g w - model Gt w) + model Gt w) s :=
    fun w _ ↦ (sub_add_cancel _ _).symm
  rw [iteratedFDerivWithin_congr hsum hz i, fun_iteratedFDerivWithin_add_apply
    (((hmodel.of_le (by simp)).sub hmodel₀) z hz) (hmodel₀ z hz) hs hz]
  exact (norm_add_le _ _).trans ((add_le_add hrad' hbase').trans_eq (by ring))

end InwardSequenceStage

private theorem inwardIndependentPolynomial_truncated_eval
    {a ε : ℝ} (d K M : ℕ) (hMK : M ≤ K) (f : ℕ → SlowProfile a)
    (z : InwardIndependentPoint) (hz : z ∈ inwardIndependentDomain a) :
    inwardIndependentPolynomial d ε (X ^ 2 * profilePolynomial K (truncateProfile M f)) z =
      ∑ j ∈ Finset.range M, ε ^ (j + 2) *
        (inwardIndependentPhasePullback a d ε z (f j)).re := by
  let φ := inwardIndependentPhasePullback a d ε z
  rw [inwardIndependentPolynomial_apply d ε _ hz, map_mul, map_pow, eval_profilePolynomial_core,
    show layerPolynomialEval φ ε X = (ε : ℂ) from eval₂_X _ _, Finset.mul_sum, Complex.re_sum]
  symm
  refine (Finset.sum_congr rfl (fun j hj ↦ ?_)).trans
    (Finset.sum_subset (Finset.range_mono hMK) (fun j hj hjM ↦ ?_))
  · have hj' := Finset.mem_range.mp hj
    rw [truncateProfile, ite_eq_left hj', ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, pow_add]
    ring
  · rw [truncateProfile, ite_eq_right (Finset.mem_range.not.mp hjM), map_zero, mul_zero, mul_zero,
      Complex.zero_re]

namespace InwardSequenceStage

/-- The blended smooth representative agrees on the untapered packet core
with the exact radial potential plus the same finite profile polynomial used
in the independent residual estimate. -/
theorem inwardPacketInitialPotential_eq_independent_core
    {a aStar J D d ε K : ℝ} {N Λ r j : ℕ} {Gb GbExt : ℝ → ℝ}
    (P : InwardPacketData N Λ aStar J D d) (A : IncidentLabels N Λ)
    (S : InwardSequenceStage a (fun _ : Unit ↦ P.count)) (hrj : r + 3 ≤ j)
    (hD : 0 < D) (hK : 0 < K)
    {V : Plane × ℝ × Space → ℝ}
    (hV : EqOn V (fun w ↦ S.physicalPotential P A r ε K Gb (w.2.1, J • w.2.2, w.1))
      (univ ×ˢ (Ici a ×ˢ univ)))
    (k : Fin P.count) (y : UnitSphere) (hy : dist y (P.centers k) ≤ 3 * D / J)
    (t : Ici a) (ht : (t : ℝ) ≤ K / 4) (θ : Plane) :
    let w := frameProjection (P.centers k) (J • (y : Space))
    let z : InwardIndependentPoint := (θ, t, w)
    let F := truncateProfile (r + 3) (S.fast () k)
    let H := truncateProfile (r + 1) (fun l ↦ (S.slow () l).chart
      (P.centers k) P.chart_pos P.chart_lt P.chart_inside)
    inwardPacketInitialPotential (P.centers k) J D ((Λ : ℝ) / (A.P : ℝ) / ε) GbExt V (t, (θ, w)) =
      Gb t + inwardIndependentPolynomial A.d ε (X ^ 2 * profilePolynomial j (fun l ↦ H l + F l)) z := by
  intro w z F H
  have hJ : 0 < J := zero_lt_one.trans_le P.radius_ge_one
  have hdisk : dist y (P.centers k) ≤ 4 * D / J :=
    hy.trans (div_le_div_of_nonneg_right (by linarith only [hD]) hJ.le)
  have hframe : frameChart (P.centers k) J w = J • (y : Space) :=
    frameChart_frameProjection_of_mem_inward_taper P k y hdisk
  have hy' : dist (J • (y : Space)) (J • (P.centers k : Space)) ≤ 3 * D := by
    change dist (sphereDilation hJ y) (sphereDilation hJ (P.centers k)) ≤ 3 * D
    rw [dist_sphereDilation, mul_comm J]
    exact (le_div_iff₀ hJ).mp hy
  have hw : frameChartPlanarNorm w ≤ 3 * D := by
    have h := frameChart_planarNorm_le_chord (P.centers k) J w
    rw [hframe, ← dist_eq_norm] at h
    exact h.trans hy'
  let φ := θ - ((Λ : ℝ) / (A.P : ℝ) / ε) • w
  have hz : z ∈ inwardIndependentDomain a := ⟨mem_univ _, t.property, mem_univ _⟩
  change GbExt t + inwardSpatialTaper D w *
    (V (φ, t, J⁻¹ • frameChart (P.centers k) J w) - GbExt t) = _
  rw [inwardSpatialTaper_eq_one hD hw, one_mul, add_sub_cancel, hframe, inv_smul_smul₀ hJ.ne',
    hV (show (φ, (t : ℝ), (y : Space)) ∈ univ ×ˢ (Ici a ×ˢ univ)
      from ⟨mem_univ _, t.property, mem_univ _⟩)]
  change S.physicalPotential P A r ε K Gb (↑t, J • (y : Space), φ) = _
  rw [S.physicalPotential_smul P A r ε K Gb _ y φ, inwardTaperedGraph]
  have hcut : (t : ℝ) / K ≤ 1 / 4 := (div_le_iff₀ hK).2 (by linarith only [ht])
  rw [show (↑t, (y : Space), φ).1 = (t : ℝ) from rfl, inwardRadialCutoff_eq_one hcut, one_mul]
  rw [S.sphereCorrection_eq_add_chartFast P A r ε k _ (by exact hy)]
  congr 1
  have hsum : profilePolynomial j (fun l ↦ H l + F l) =
      profilePolynomial j H + profilePolynomial j F := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro l
    simp only [coeff_profilePolynomial, coeff_add, ← ite_add_zero]
  rw [hsum, mul_add, show inwardIndependentPolynomial A.d ε
    (X ^ 2 * profilePolynomial j H + X ^ 2 * profilePolynomial j F) z =
      inwardIndependentPolynomial A.d ε (X ^ 2 * profilePolynomial j H) z +
      inwardIndependentPolynomial A.d ε (X ^ 2 * profilePolynomial j F) z by
      simp only [inwardIndependentPolynomial_apply A.d ε _ hz, map_add, Complex.add_re]]
  unfold F H
  rw [inwardIndependentPolynomial_truncated_eval _ _ _ (by omega) _ _ hz,
    inwardIndependentPolynomial_truncated_eval _ _ _ hrj _ _ hz, sphereSlow, sphereChartFast]
  have heval (f : SlowProfile a) :
      (inwardIndependentPhasePullback a A.d ε z f).re =
      (latticeReconstruct A.d (f ⟨z.2, hz.2⟩) θ ((z.2.1 - 1) / ε)).re := by
    rw [inwardIndependentPhasePullback_apply_of_mem _ _ hz.2, layerProfileReconstruct_apply]
  congr 1
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    congr 1
    symm
    let ζ : profileDomain a := ⟨(t, w), t.property, mem_univ _⟩
    have he :
        (inwardIndependentPhasePullback a A.d ε z ((S.slow () l).chart
          (P.centers k) P.chart_pos P.chart_lt P.chart_inside)).re =
          (layerProfileReconstruct ζ A.d θ ((↑t - 1) / ε) ((S.slow () l).chart
            (P.centers k) P.chart_pos P.chart_lt P.chart_inside)).re :=
      congrArg Complex.re (inwardIndependentPhasePullback_apply_of_mem A.d z ζ.property _)
    change _ = (S.slow () l).value (t, (y : Space))
    rw [he, InwardSmoothBackground.chart,
      core_zero_mode_reconstruct _ _ _ _ _ (fun q hq ↦
        inwardBackgroundProfile_apply_of_ne_zero _ _ _ _ _ ζ hq),
      inwardBackgroundProfile_apply_zero_on_core _ _ _ _ _ ζ
        (show frameChartPlanarNorm w ≤ 5 * D from hw.trans (by linarith only [hD])),
      hframe, inv_smul_smul₀ hJ.ne', Complex.ofReal_re]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    congr 1
    symm
    rw [heval]
    change (latticeReconstruct A.d ((S.fast () k l) ⟨z.2, hz.2⟩)
      θ ((z.2.1 - 1) / ε)).re =
      (latticeReconstruct A.d ((S.fast () k l).representative (↑t, w))
        (φ + ((Λ : ℝ) / (A.P : ℝ) / ε) • w) ((↑t - 1) / ε)).re
    rw [show φ + ((Λ : ℝ) / (A.P : ℝ) / ε) • w = θ from sub_add_cancel _ _]
    exact congrArg (fun f ↦ (latticeReconstruct A.d f θ ((↑t - 1) / ε)).re)
      (funext ((S.fast () k l).representative_apply ⟨z.2, hz.2⟩)).symm

end InwardSequenceStage

/-- Bounds for the actual cubic height coefficient suffice to compose the
residual with the height. A polynomial coefficient loss is reserved once per
differentiation, and uniformly bounded coefficients need zero loss. -/
theorem norm_iteratedFDerivWithin_inwardInitialFlatModelResidual_on_height_of_coefficient_jets
    {ε c ℓ accuracy loss B D : ℝ} {N Λ n : ℕ} {G R : ℝ × Phase → ℝ} {Q : Phase → ℝ}
    {s : Set Phase} {t : Set (ℝ × Phase)} {z : Phase}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hD : 1 ≤ D) (hloss : 0 ≤ loss)
    (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t) (hz : z ∈ s)
    (hQ : ContDiffOn ℝ ∞ Q s) (hH : ContDiffOn ℝ ∞ (inwardInitialCorrector ε c N Λ R Q) s) :
    let A := fun p ↦ Q p + c + ε * inwardInitialCorrector ε c N Λ R Q p
    let height := fun w ↦ (inwardInitialHeight ε c N Λ R Q w, w)
    let residual := inwardInitialFlatModelResidual ε ℓ N Λ G R
    MapsTo height s t → ContDiffOn ℝ n residual t →
    (∀ i ≤ n, ‖iteratedFDerivWithin ℝ i residual t (height z)‖ ≤ B * ε ^ (accuracy + loss * n)) →
    (∀ i ≤ n, ‖iteratedFDerivWithin ℝ i A s z‖ ≤ D * ε ^ (-loss)) →
    ‖iteratedFDerivWithin ℝ n (residual ∘ height) s z‖ ≤
      (n.factorial : ℝ) * B * D ^ n * ε ^ accuracy := by
  intro A height residual hm hres hj hAj
  apply norm_iteratedFDerivWithin_inwardInitialFlatModelResidual_on_height_le
    hε hs ht hz hQ hH hm hres hj
  intro i hi hin
  have hA : ContDiffOn ℝ ∞ A s := (hQ.add contDiffOn_const).add (contDiffOn_const.mul hH)
  have hA' : ContDiffOn ℝ ∞ (fun w ↦ 1 + ε ^ 2 * A w) s :=
    contDiffOn_const.add (contDiffOn_const.mul hA)
  have hheight : height = fun w ↦ (1 + ε ^ 2 * A w, id w) := by
    funext w
    dsimp only [height, A, id, inwardInitialHeight]
    congr 1
    ring
  have hD' : 1 ≤ D * ε ^ (-loss) := one_le_mul_of_one_le_of_one_le hD
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε₁ (neg_nonpos.mpr hloss))
  refine le_trans ?_ (by simpa only [pow_one] using pow_le_pow_right₀ hD' hi)
  change ‖iteratedFDerivWithin ℝ i height s z‖ ≤ _
  rw [hheight, iteratedFDerivWithin_prodMk (hA' z hz) (contDiffOn_id z hz) hs hz (by simp),
    ContinuousMultilinearMap.opNorm_prod, max_le_iff]
  constructor
  · rw [fun_iteratedFDerivWithin_add_apply contDiffWithinAt_const
      (((contDiffOn_const (c := ε ^ 2)).mul hA z hz).of_le (by simp)) hs hz,
      iteratedFDerivWithin_const_of_ne (show i ≠ 0 by omega), Pi.zero_apply, zero_add]
    change ‖iteratedFDerivWithin ℝ i ((ε ^ 2 : ℝ) • A) s z‖ ≤ _
    rw [iteratedFDerivWithin_const_smul_apply ((hA z hz).of_le (by simp)) hs hz,
      norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (hAj i hin) (sq_nonneg _)).trans
      (mul_le_of_le_one_left (zero_le_one.trans hD') (pow_le_one₀ hε.le hε₁))
  · rw [iteratedFDerivWithin_eq_iteratedFDeriv hs (contDiff_id.contDiffAt) hz]
    exact (packet_norm_iteratedFDeriv_id_le i hi z).trans hD'

end

end NLW
