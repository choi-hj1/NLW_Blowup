module

public import NLW.Angular.InwardVaryResidual
public import NLW.Angular.ProfileSeminorm

import NLW.Angular.InwardVaryTrace
import NLW.Angular.CharacterDerivative
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Physical phase pullback of inward coefficient jets -/

public section

open Set Filter
open scoped BigOperators ContDiff Topology

namespace NLW

noncomputable section

/-- Physical time and the planar slow chart coordinates `(κ, w)`. -/
abbrev InwardPhasePoint := ℝ × ProfilePoint

/-- Evaluation at the physical phase and axial coordinate. The slow radius is
extended by its boundary value below the starting surface. -/
@[expose] def inwardPhasePullback (a : ℝ) (P d Λ : ℕ) (ε : ℝ) (z : InwardPhasePoint) :
    SlowProfile a →+* ℂ :=
  layerProfileReconstruct ⟨(max a z.2.1, z.2.2), le_max_left _ _, mem_univ _⟩ d
    (ε⁻¹ • (z.1 • (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ)) +
      ((Λ : ℝ) / P) • z.2.2))
    ((z.2.1 - 1) / ε)

/-- A dimensionless bound for the angular and axial phase slopes. -/
@[expose] def inwardPhaseSlope (P Λ : ℕ) : ℝ :=
  1 + |1 / (P : ℝ)| + |Real.sqrt 2 / (P : ℝ)| + 2 * |(Λ : ℝ) / P|

private theorem one_le_inwardPhaseSlope (P Λ : ℕ) : 1 ≤ inwardPhaseSlope P Λ := by
  unfold inwardPhaseSlope
  exact le_add_of_nonneg_right (by positivity) |>.trans'
    (le_add_of_nonneg_right (by positivity) |>.trans' (le_add_of_nonneg_right (abs_nonneg _)))

private def inwardAngularLinear (P Λ : ℕ) : InwardPhasePoint →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ProfilePoint).smulRight (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ)) +
    ((Λ : ℝ) / P) • ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ ProfilePoint))

private def inwardRadialLinear : InwardPhasePoint →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ ProfilePoint)

private def inwardLinearPhase (P d Λ : ℕ) (ε : ℝ) (q : WaveLattice) :
    InwardPhasePoint →L[ℝ] ℝ :=
  ε⁻¹ • ((q.1.1 : ℝ) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (inwardAngularLinear P Λ)) +
    (q.1.2 : ℝ) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (inwardAngularLinear P Λ)) -
    (quadValue q.2 / (d : ℝ)) • inwardRadialLinear)

private theorem norm_inwardLinearPhase_le (P d Λ : ℕ) {ε : ℝ} (hε : 0 < ε)
    (q : WaveLattice) : ‖inwardLinearPhase P d Λ ε q‖ ≤
      (inwardPhaseSlope P Λ / ε) * latticeWeight q := by
  have hC := zero_le_one.trans (one_le_inwardPhaseSlope P Λ)
  have hq := zero_le_one.trans (one_le_lattice_weight q)
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (div_nonneg hC hε.le) hq)
  intro z
  let θ := inwardAngularLinear P Λ z
  change |ε⁻¹ * ((q.1.1 : ℝ) * θ.1 + (q.1.2 : ℝ) * θ.2 -
    (quadValue q.2 / (d : ℝ)) * z.2.1)| ≤ _
  have hm := norm_lattice_char_derivative_multiplier_le d θ z.2.1 q
  simp only [latticeCharDerivativeMultiplier, Complex.norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs] at hm
  have hd : |(d : ℝ)⁻¹| ≤ 1 := by
    cases d with
    | zero => simp
    | succ d =>
      rw [abs_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos d)
  have ht : |z.1| ≤ ‖z‖ := norm_fst_le z
  have hk : |z.2.1| ≤ ‖z‖ := (norm_fst_le z.2).trans (norm_snd_le z)
  have hw₁ : |z.2.2.1| ≤ ‖z‖ :=
    (norm_fst_le z.2.2).trans ((norm_snd_le z.2).trans (norm_snd_le z))
  have hw₂ : |z.2.2.2| ≤ ‖z‖ :=
    (norm_snd_le z.2.2).trans ((norm_snd_le z.2).trans (norm_snd_le z))
  have hx : |z.2.1 / (d : ℝ)| ≤ ‖z‖ := by
    rw [div_eq_mul_inv, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hd).trans hk
  have hangle (b w : ℝ) (hw : |w| ≤ ‖z‖) :
      |z.1 * b + ((Λ : ℝ) / P) * w| ≤ (|b| + |(Λ : ℝ) / P|) * ‖z‖ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, mul_comm |z.1|, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left ht (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hw (abs_nonneg _))
  have hθ₁ : |θ.1| ≤ (|1 / (P : ℝ)| + |(Λ : ℝ) / P|) * ‖z‖ :=
    hangle _ _ hw₁
  have hθ₂ : |θ.2| ≤ (|Real.sqrt 2 / (P : ℝ)| + |(Λ : ℝ) / P|) * ‖z‖ :=
    hangle _ _ hw₂
  have hs : |θ.1| + |θ.2| + |z.2.1 / (d : ℝ)| ≤ inwardPhaseSlope P Λ * ‖z‖ :=
    (add_le_add (add_le_add hθ₁ hθ₂) hx).trans_eq (by unfold inwardPhaseSlope; ring)
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hε.le)]
  exact (mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_right hs hq))
    (inv_nonneg.mpr hε.le)).trans_eq (by rw [div_eq_mul_inv]; ring)

private def inwardPhaseOffset (d : ℕ) (ε : ℝ) (q : WaveLattice) : ℂ :=
  Complex.exp (((ε⁻¹ * (quadValue q.2 / (d : ℝ)) : ℝ) : ℂ) * Complex.I)

private theorem norm_inwardPhaseOffset (d : ℕ) (ε : ℝ) (q : WaveLattice) :
    ‖inwardPhaseOffset d ε q‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem inward_phase_character (P d Λ : ℕ) (ε : ℝ) (z : InwardPhasePoint)
    (q : WaveLattice) :
    latticeChar d (ε⁻¹ • (inwardAngularLinear P Λ z)) ((z.2.1 - 1) / ε) q =
      inwardPhaseOffset d ε q * Complex.exp (((inwardLinearPhase P d Λ ε q z : ℝ) : ℂ) *
        Complex.I) := by
  rw [inwardPhaseOffset, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
  unfold latticeChar
  congr 2
  apply congrArg Complex.ofReal
  change (q.1.1 : ℝ) * (ε⁻¹ * (inwardAngularLinear P Λ z).1) +
      (q.1.2 : ℝ) * (ε⁻¹ * (inwardAngularLinear P Λ z).2) -
      (quadValue q.2 / (d : ℝ)) * ((z.2.1 - 1) / ε) =
    ε⁻¹ * (quadValue q.2 / (d : ℝ)) + ε⁻¹ *
      ((q.1.1 : ℝ) * (inwardAngularLinear P Λ z).1 +
        (q.1.2 : ℝ) * (inwardAngularLinear P Λ z).2 -
        (quadValue q.2 / (d : ℝ)) * z.2.1)
  rw [div_eq_mul_inv (z.2.1 - 1)]
  ring

private theorem SlowProfile.contDiffOn_and_norm_iteratedFDerivWithin_inward_half_slab
    {a ε : ℝ} (f : SlowProfile a) (P d Λ : ℕ) (hε : 0 < ε) :
    let s : Set InwardPhasePoint := univ ×ˢ profileDomain a
    let g := fun z ↦ inwardPhasePullback a P d Λ ε z f
    ContDiffOn ℝ ∞ g s ∧ ∀ (n : ℕ) (z : InwardPhasePoint) (hz : z ∈ s),
      ‖iteratedFDerivWithin ℝ n g s z‖ ≤
        ∑ i ∈ Finset.range (n + 1), ((n.choose i : ℝ) * (inwardPhaseSlope P Λ / ε) ^ (n - i)) *
          f.jetSeminorm i (n - i) ⟨z.2, hz.2⟩ := by
  intro s g
  let L := ContinuousLinearMap.snd ℝ ℝ ProfilePoint
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ℝ ℝ ProfilePoint
  have hpre : L ⁻¹' profileDomain a = s := by
    ext z
    exact ⟨fun hz ↦ ⟨mem_univ _, hz⟩, fun hz ↦ hz.2⟩
  have hu : UniqueDiffOn ℝ s := uniqueDiffOn_univ.prod (uniqueDiffOn_profile_domain a)
  let A := inwardPhaseSlope P Λ / ε
  have hA : 0 ≤ A := div_nonneg (zero_le_one.trans (one_le_inwardPhaseSlope P Λ)) hε.le
  have hlocal (z : InwardPhasePoint) (hz : z ∈ s) :
      ContDiffWithinAt ℝ ∞ g s z ∧ ∀ n : ℕ, ‖iteratedFDerivWithin ℝ n g s z‖ ≤
        ∑ i ∈ Finset.range (n + 1), ((n.choose i : ℝ) * A ^ (n - i)) *
          f.jetSeminorm i (n - i) ⟨z.2, hz.2⟩ := by
    obtain ⟨F, hF, hrep⟩ := f.locallyRapid_representative z.2 hz.2
    let G (w : ProfilePoint) (q : WaveLattice) := inwardPhaseOffset d ε q * F w q
    have hG : RapidProfile a ∅ G :=
      hF.mul_multiplier (B := 1) (k := 0) (fun q ↦ by
        rw [norm_inwardPhaseOffset, pow_zero, mul_one])
    obtain ⟨hsm, hjet⟩ := hG.contDiffOn_and_norm_iteratedFDerivWithin_reconstruct_phase
      L (inwardLinearPhase P d Λ ε) hA hL (norm_inwardLinearPhase_le P d Λ hε) (hpre.symm ▸ hu)
    rw [hpre] at hsm hjet
    let u (w : InwardPhasePoint) := ∑' q, G (L w) q *
      Complex.exp (((inwardLinearPhase P d Λ ε q w : ℝ) : ℂ) * Complex.I)
    have hmaps : MapsTo L s (profileDomain a) := fun _ hw ↦ hw.2
    have hnear : Tendsto L (𝓝[s] z) (𝓝[profileDomain a] z.2) :=
      L.continuous.continuousWithinAt.tendsto_nhdsWithin hmaps
    have heq : g =ᶠ[𝓝[s] z] u := by
      filter_upwards [hrep.comp_tendsto hnear, self_mem_nhdsWithin] with w hw hws
      change inwardPhasePullback a P d Λ ε w f = u w
      rw [inwardPhasePullback, layerProfileReconstruct_apply, latticeReconstruct]
      have hκ : a ≤ w.2.1 := hws.2.1
      simp only [max_eq_right hκ]
      apply tsum_congr
      intro q
      rw [← f.representative_apply ⟨w.2, hws.2⟩ q]
      change f.representative (L w) q *
        latticeChar d (ε⁻¹ • inwardAngularLinear P Λ w) ((w.2.1 - 1) / ε) q = _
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

/-- In physical chart variables, each fast phase derivative costs at most
`inwardPhaseSlope P Λ / ε` and one lattice weight. The within-derivative
estimate applies on closed radial slabs, and on their uniquely differentiable
subsets, through the initial endpoint. -/
theorem SlowProfile.contDiffOn_and_norm_iteratedFDerivWithin_inward_reconstruct
    {a ε : ℝ} (f : SlowProfile a) (P d Λ : ℕ) (hε : 0 < ε)
    {s : Set InwardPhasePoint} (hs : UniqueDiffOn ℝ s)
    (hdom : MapsTo Prod.snd s (profileDomain a)) :
    let g := fun z ↦ inwardPhasePullback a P d Λ ε z f
    ContDiffOn ℝ ∞ g s ∧ ∀ (n : ℕ) (z : InwardPhasePoint) (hz : z ∈ s),
      ‖iteratedFDerivWithin ℝ n g s z‖ ≤
        ∑ i ∈ Finset.range (n + 1), ((n.choose i : ℝ) * (inwardPhaseSlope P Λ / ε) ^ (n - i)) *
          f.jetSeminorm i (n - i) ⟨z.2, hdom hz⟩ := by
  obtain ⟨hsm, hjet⟩ := f.contDiffOn_and_norm_iteratedFDerivWithin_inward_half_slab P d Λ hε
  have hsub : s ⊆ univ ×ˢ profileDomain a := fun _ hz ↦ ⟨mem_univ _, hdom hz⟩
  refine ⟨hsm.mono hsub, fun n z hz ↦ ?_⟩
  rw [iteratedFDerivWithin_subset hsub hs (uniqueDiffOn_univ.prod (uniqueDiffOn_profile_domain a))
    (hsm.of_le (by simp)) hz]
  exact hjet n z (hsub hz)

/-- The physical pullback estimate on a closed radial slab, including both
radial endpoints. Time and the two planar spatial variables are unrestricted. -/
theorem SlowProfile.contDiffOn_and_norm_iteratedFDerivWithin_inward_reconstruct_closed_slab
    {a b c ε : ℝ} (f : SlowProfile a) (P d Λ : ℕ) (hε : 0 < ε)
    (hab : a ≤ b) (hbc : b < c) :
    let s : Set InwardPhasePoint := univ ×ˢ (Icc b c ×ˢ univ)
    let g := fun z ↦ inwardPhasePullback a P d Λ ε z f
    ContDiffOn ℝ ∞ g s ∧ ∀ (n : ℕ) (z : InwardPhasePoint) (hz : z ∈ s),
      ‖iteratedFDerivWithin ℝ n g s z‖ ≤
        ∑ i ∈ Finset.range (n + 1), ((n.choose i : ℝ) * (inwardPhaseSlope P Λ / ε) ^ (n - i)) *
          f.jetSeminorm i (n - i) ⟨z.2, hab.trans hz.2.1.1, hz.2.2⟩ :=
  f.contDiffOn_and_norm_iteratedFDerivWithin_inward_reconstruct P d Λ hε
    (uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc hbc).prod uniqueDiffOn_univ))
    (fun _ hz ↦ ⟨hab.trans hz.2.1.1, hz.2.2⟩)

/-- A common upper bound for the relevant slow and lattice jets becomes a
physical jet bound at scale `1 + inwardPhaseSlope P Λ / ε`. -/
theorem SlowProfile.norm_iteratedFDerivWithin_inward_reconstruct_le
    {a ε : ℝ} (f : SlowProfile a) (P d Λ : ℕ) (hε : 0 < ε)
    {s : Set InwardPhasePoint} (hs : UniqueDiffOn ℝ s)
    (hdom : MapsTo Prod.snd s (profileDomain a))
    {z : InwardPhasePoint} (hz : z ∈ s) (n : ℕ) {B : ℝ}
    (hB : ∀ i ≤ n, f.jetSeminorm i (n - i) ⟨z.2, hdom hz⟩ ≤ B) :
    ‖iteratedFDerivWithin ℝ n (fun w ↦ inwardPhasePullback a P d Λ ε w f) s z‖ ≤
      B * (1 + inwardPhaseSlope P Λ / ε) ^ n := by
  have hA : 0 ≤ inwardPhaseSlope P Λ / ε :=
    div_nonneg (zero_le_one.trans (one_le_inwardPhaseSlope P Λ)) hε.le
  refine ((f.contDiffOn_and_norm_iteratedFDerivWithin_inward_reconstruct
    P d Λ hε hs hdom).2 n z hz).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1),
        ((n.choose i : ℝ) * (inwardPhaseSlope P Λ / ε) ^ (n - i)) * B := by
      refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
        (hB i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) (by positivity)
    _ = _ := by
      rw [add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [one_pow, one_mul]
      ring

/-- The derivative scale used in the physical coefficient budgets is at least one. -/
theorem one_le_inward_phase_derivative_scale (P Λ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    1 ≤ 1 + inwardPhaseSlope P Λ / ε :=
  le_add_of_nonneg_right (div_nonneg (zero_le_one.trans (one_le_inwardPhaseSlope P Λ)) hε.le)

/-- The physical derivative scale is bounded above by a fixed multiple of
`ε⁻¹` when the expansion parameter is at most one. -/
theorem inward_phase_derivative_scale_le (P Λ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hle : ε ≤ 1) :
    1 + inwardPhaseSlope P Λ / ε ≤ (1 + inwardPhaseSlope P Λ) / ε := by
  rw [add_div]
  have h : (1 : ℝ) ≤ 1 / ε := (le_div_iff₀ hε).mpr (by simpa only [one_mul] using hle)
  exact add_le_add h le_rfl

/-- On the physical domain the reconstruction uses the chart radius itself. -/
theorem inwardPhasePullback_apply_of_mem {a ε : ℝ} (P d Λ : ℕ) (z : InwardPhasePoint)
    (hz : z.2 ∈ profileDomain a) (f : SlowProfile a) :
    inwardPhasePullback a P d Λ ε z f =
      layerProfileReconstruct ⟨z.2, hz⟩ d
        (ε⁻¹ • (z.1 • (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ)) +
          ((Λ : ℝ) / P) • z.2.2)) ((z.2.1 - 1) / ε) f := by
  have hκ : a ≤ z.2.1 := hz.1
  simp only [inwardPhasePullback, max_eq_right hκ]

namespace InwardSequenceStage

open SlowProfile Polynomial

/-- The varying-start history supplies the physical complex numerator and
velocity jets needed by the flat rational-tail estimate. The coefficient
cutoffs and constants are common to all stages, charts, and physical slabs
of the family. -/
theorem History.exists_uniform_flat_physical_coefficient_jet_budgets_of_varying_starts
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
    let T (ε : ℝ) := 1 + inwardPhaseSlope A.P Λ / ε
    ∃ Lq Lv : ℕ,
      (∀ u r, r ≤ M → ∀ k j, Lq ≤ j → (Q u r k).coeff j = 0) ∧
      (∀ u r, r ≤ M → ∀ k j, Lv ≤ j → (V u r k).coeff j = 0) ∧
      ∀ n : ℕ, ∃ Bq ≥ (0 : ℝ), ∃ Bv ≥ (0 : ℝ),
        ∀ u r, r ≤ M → ∀ k {ε : ℝ}, 0 < ε → ∀ {s : Set InwardPhasePoint},
          UniqueDiffOn ℝ s → MapsTo Prod.snd s (profileDomain (a u)) →
          let q (j : ℕ) (z : InwardPhasePoint) :=
            inwardPhasePullback (a u) A.P A.d Λ ε z ((Q u r k).coeff j)
          let v (j : ℕ) (z : InwardPhasePoint) :=
            inwardPhasePullback (a u) A.P A.d Λ ε z ((V u r k).coeff j)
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
  intro u r hr k ε hε s hs hdom q v
  have hq (j : ℕ) : ContDiffOn ℝ ∞ (q j) s :=
    ((Q u r k).coeff j).contDiffOn_and_norm_iteratedFDerivWithin_inward_reconstruct
      A.P A.d Λ hε hs hdom |>.1
  have hv (j : ℕ) : ContDiffOn ℝ ∞ (v j) s :=
    ((V u r k).coeff j).contDiffOn_and_norm_iteratedFDerivWithin_inward_reconstruct
      A.P A.d Λ hε hs hdom |>.1
  refine ⟨hq, hv, fun z hz l hl j ↦ ?_⟩
  let W := D₁ u ^ 8 * (1 + z.2.1)
  have hb (i : ℕ) (hi : i ≤ l) := hcoeff u r hr k j ⟨z.2, hdom hz⟩ i
    (hi.trans hl) (l - i) ((Nat.sub_le l i).trans hl)
  have hqj := ((Q u r k).coeff j).norm_iteratedFDerivWithin_inward_reconstruct_le
    A.P A.d Λ hε hs hdom hz l (B := Bq * W ^ (j + 4)) (fun i hi ↦ (hb i hi).1)
  have hvj := ((V u r k).coeff j).norm_iteratedFDerivWithin_inward_reconstruct_le
    A.P A.d Λ hε hs hdom hz l (B := Bv * W ^ (j + 2)) (fun i hi ↦ (hb i hi).2)
  exact ⟨hqj.trans_eq (mul_right_comm _ _ _), hvj.trans_eq (mul_right_comm _ _ _)⟩

end InwardSequenceStage

end

end NLW
