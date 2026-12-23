module

public import NLW.Acoustic.GraphOuterRayIdentification
public import NLW.Acoustic.GraphJoinPathGeometry
public import NLW.Acoustic.GraphSignedNullTrace
import NLW.Radial.Tail
import NLW.Scalar.SmoothRamp
import NLW.Angular.PolarCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Packet and cutoff estimates for joined graph rays

The packet window is chosen before the complete ray and its starting time.
The resulting exclusion uses the outer Hamilton equations on a forward
segment and the magnitude cap from signed physical null excursions.

For the path geometry, this file gives the closed center set, center jumps
with a Cartesian axis cosine, absolute continuity off the center, and the
coordinate value bounds. The derivative results are transfer estimates:
the packet and far-region estimates control the outer cosine, and the
weighted core motion controls the overlap cutoff. The overlap cosine needs
an inverse-scale regional margin before the cutoff loss is subtracted.
These do not identify the round momentum equations of the glued ray or
supply its core and outer jet estimates.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace Topology

namespace NLW

local notation "Ray" => TorusRayPhase Space
local notation "Angles" => ℝ × ℝ

/-- In the strict outer region the glued slice has the outer chart germ.
The overlap theorem supplies the germ at the interface. -/
theorem graphTrialGluedBase_slice_eventuallyEq_outer_of_nullRadius_lt
    {α L K ε a : ℝ} {x : Space} (hα : 0 < α) (hL : 0 < L)
    (rate θ : Angles) {gb : Space → ℝ} {fb : Angles × Space → ℝ}
    {Gc : Angles × ℝ × Space → ℝ} (hx : graphNullRadius α L x < K) :
    graphTrialBallSlowSlice rate θ (graphTrialGluedBase α L K ε gb fb Gc)
      =ᶠ[𝓝 (a, x)] outerSimilarityGraph α L
        (fun q : ℝ × ℝ × Space ↦ Gc (q.1 • rate + θ, q.2)) := by
  change (1 - ‖x‖) / (α * L * (1 + ‖x‖)) < K at hx
  have hnum := (div_lt_iff₀ (by positivity : 0 < α * L * (1 + ‖x‖))).1 hx
  have hr : interiorSimilarityRadius α L K < ‖x‖ := by
    change (1 - α * L * K) / (1 + α * L * K) < ‖x‖
    have hp : 0 < (1 + ‖x‖) * (1 + α * L * K) := by linarith only [hnum]
    have hd : 0 < 1 + α * L * K := pos_of_mul_pos_right hp (by positivity)
    exact (div_lt_iff₀ hd).2 (by linarith only [hnum])
  rw [graphTrialGluedBase_slice]
  exact seed_similarity_graph_eventuallyEq_outer hr

/-- The class (i) magnitude and sign requirements give the inputs of the
physical null-excursion comparison on every separated component. -/
theorem single_band_admissible_path_null_excursion_inputs
    {S : Set Ray} {k : Ray → ℝ} {Z : Ray → ℝ →ᵃ[ℝ] Ray}
    {Cp M : ℝ} {y : ℝ → Ray} {v : ℝ → ℝ}
    (hy : single_band_admissible_path S k Cp 1 Z y v)
    (hsign : rayFixedSignAbove (k ∘ y) v M) :
    BddAbove (range (k ∘ y)) ∧
      ∀ s, M < k (y s) → ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        ∀ᵐ u ∂volume.restrict (connectedComponentIn {u | M < k (y u)} s),
          HasDerivAt y (Z (y u) σ) u := by
  obtain ⟨_, hmag, _, _, hderiv, _⟩ := hy
  refine ⟨⟨Cp, ?_⟩, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact (hmag t).2
  · intro s _
    let I := connectedComponentIn {u | M < k (y u)} s
    have hfixed := hsign I isPreconnected_connectedComponentIn
      (fun t ht ↦ connectedComponentIn_subset _ _ ht)
    have hrestrict : ∀ᵐ t ∂volume.restrict I, HasDerivAt y (Z (y t) (v t)) t :=
      ae_restrict_of_ae hderiv
    rcases hfixed with hplus | hminus
    · refine ⟨1, Or.inl rfl, ?_⟩
      filter_upwards [hrestrict, hplus] with t ht hv
      simpa only [hv] using ht
    · refine ⟨-1, Or.inr rfl, ?_⟩
      filter_upwards [hrestrict, hminus] with t ht hv
      simpa only [hv] using ht

/-- The physical excursion estimate gives a slab cap for every class (i)
path. The cap is independent of the magnitude bound `Cp` for the path. -/
theorem graph_classI_packet_magnitude_le
    {F : ℝ × (TorusPhase × Space) → ℝ} {Ω : Angles}
    {δ R gap w₀ w₁ margin α L A K Bclock D M : ℝ}
    {χ : Space → ℝ} {S : Set Ray}
    (hF : ContDiff ℝ ((2 : ℕ∞ω) + 1) F)
    (hF₀ : ContDiff ℝ ∞ (fun p : TorusPhase × Space ↦ F (0, p)))
    (hχ : ContDiff ℝ ∞ χ)
    (hgap : 0 < gap) (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (hm : 0 < margin)
    (hcutoff : ∀ x ∈ Metric.ball (0 : Space) R, χ x = 1)
    (hS : ∀ z ∈ S, z.1 ∈ torusPhaseSet ∧ z.2.1 ∈ Metric.ball (0 : Space) R ∧ z.2.2 ≠ 0)
    (hgeom : ∀ p ∈ torusPhaseSet, ∀ x ∈ Metric.ball (0 : Space) R,
      let d := graphHighPhaseJet F δ Ω (0, p, x)
      let g := gradient (fun x ↦ F (0, p, x)) x
      ‖g‖ + gap ≤ 1 - ⟪g, x⟫_ℝ ∧
        w₀ ≤ 1 + d (1, 0) ∧ 1 + d (1, 0) ≤ w₁ ∧
        margin ≤ graphHighJetPrincipal d x 0 0)
    (hα : 0 < α) (hα₈ : α ≤ 1 / 8) (hL : 0 < L) (hlam : α * L < 1)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hBclock : 0 ≤ Bclock) (hD : 1 ≤ D)
    (hM : 0 < M) (hA : 2 ≤ A) (hK : 1 + A < K) (hsmall : α * L * K < 1)
    (geo : GraphNullExcursionGeometry F Ω R α L K Bclock D) :
    let k := graphHamiltonianK (fun p : TorusPhase × Space ↦
      graphHighJetMetric margin χ (graphHighPhaseJet F δ Ω (0, p)) p.2)
    let m := graphHamiltonianM (fun p : TorusPhase × Space ↦
      graphHighJetDrift margin χ (graphHighPhaseJet F δ Ω (0, p)) p.2)
    ∀ {Cp : ℝ} {y : ℝ → Ray} {v : ℝ → ℝ},
      single_band_admissible_path S k Cp 1 (torusRayVelocity k m Ω δ) y v →
      rayFixedSignAbove (k ∘ y) v M →
      (∀ u, -(1 / 8) ≤ graphNullRadius α L (y u).2.1) →
      ∀ s, graphNullRadius α L (y s).2.1 ≤ A →
        k (y s) ≤ (12 * D ^ 2 * Real.exp (2 * Bclock + 1)) * M := by
  intro k m Cp y v hy hsign hwall
  obtain ⟨hbd, hfixed⟩ := single_band_admissible_path_null_excursion_inputs hy hsign
  exact graph_torus_ray_magnitude_le_of_null_excursion hF hF₀ hχ hgap hw₀ hw₁ hm
    hcutoff hS hgeom hα hα₈ hL hlam hδ hδ₁ hBclock hD hM hA hK hsmall geo
    y (fun u ↦ hy.1 (mem_univ u)) hy.2.2.2.1 hwall hbd hfixed

/-- The uniform packet estimate for Lemma 7.5. A single duration works for all translated outer
segments with the stated coefficient bounds and excursion cap. The starting cosine can be tested at
any time for which such a segment is available. -/
theorem eventually_frozen_packet_cosine_gt
    {ι : Type*} {c q B D M Bclock c₁ c₅ Cnear Cgrowth A Λ J d cA δ n₀ : ℝ}
    (hc : 0 < c) (hq : 0 < q) (hB : 1 ≤ B) (hD : 1 ≤ D) (hM : 0 < M)
    (hc₁ : 0 < c₁) (hc₅ : 0 < c₅) (hc₅₁ : c₅ ≤ 1)
    (hd : 0 < d) (hcA : 0 < cA) (hΛ : 0 < Λ) (hJ : 0 < J)
    (hδ : |δ| ≤ 1) (hA : 2 < A) (hn₀ : n₀ ≤ 1 / 2)
    (hsize : Cnear * (2 * c₁) ^ 2 ≤ 3 * c₅ ^ 2 / 4)
    (center : ι → Metric.sphere (0 : Space) J)
    (hcenters : ∀ ⦃i j⦄, i ≠ j → d ≤ J * packetRoundAngle (center i) (center j)) :
    let kMax := (12 * D ^ 2 * Real.exp (2 * Bclock + 1)) * M
    (B ^ 3 / (2 * Λ) + (B ^ 2 + 3 * B) * B / J) *
        (4 * d * B * kMax / c₁ * kMax) ≤ c₁ / 200 →
    kMax ^ 2 < Cgrowth * (1 + A) * c₁ ^ 2 →
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let α := Real.exp (-c / ε ^ q)
      ∃ T > 0, ∀ (jet : ℝ → PacketRayJet Space) (τ κ v k : ℝ → ℝ)
          (η : ℝ → Space) (y : ℝ → Metric.sphere (0 : Space) J),
        κ 0 ≤ 2 →
        (jet 0).C ≤ Cnear →
        ContinuousOn κ (Icc 0 T) →
        AbsolutelyContinuousOnInterval τ 0 T →
        AbsolutelyContinuousOnInterval η 0 T →
        (∀ s ∈ Icc 0 T, κ s ≤ A →
          let j := jet s
          |v s| ≤ 2 ∧ j.b ≤ 3 / 2 ∧ |j.b - 1| ≤ B * α ∧
            1 / B ≤ j.C ∧ j.C ≤ B ∧ ‖j.U‖ ≤ B ∧
            ‖j.Cy‖ ≤ B / Λ ∧ ‖j.byy‖ ≤ B * α ∧ ‖j.Uy‖ ≤ B ∧
            |j.br| ≤ B ∧ ‖j.Ur‖ ≤ B / α) →
        (∀ s ∈ Icc 0 T, κ s ≤ A →
          Cgrowth * (1 + max (κ s) 0) ≤ (jet s).C) →
        (∀ s ∈ Icc 0 T, κ s ≤ A →
          (∀ i, d / 4 ≤ J * packetRoundAngle (y s) (center i)) →
          (jet s).Cr ≤ -(cA * ε ^ 2 / α)) →
        (∀ s ∈ Icc 0 T, (jet s).magnitude α (τ s, η s) = k s) →
        (∀ s ∈ Icc 0 T, 1 ≤ k s) →
        (∀ s ∈ Icc 0 T, κ s ≤ A → k s ≤ kMax) →
        (∀ᵐ s ∂volume.restrict (Icc 0 T), κ s ≤ A →
          let j := jet s
          let p := (τ s, η s)
          ∃ (dy dη : Space) (dτ : ℝ),
            HasDerivAt (fun t ↦ (y t : Space)) dy s ∧
            HasDerivAt τ dτ s ∧ HasDerivAt η dη s ∧
            (∀ w : Space, ⟪dy, w⟫_ℝ =
              fderiv ℝ (rayFiberHamiltonian α j.b j.C (v s) j.U) p
                (0, (√α)⁻¹ • w)) ∧
            (∀ (r : ℝ) (w : Space),
              dτ * r + √α * ⟪dη + (⟪dy, η s⟫_ℝ / J ^ 2) • (y s : Space), w⟫_ℝ =
                -deriv (j.baseHamiltonian α (v s) p r w) 0 +
                δ * v s * (τ s * r + √α * ⟪η s, w⟫_ℝ))) →
        AbsolutelyContinuousOnInterval (fun t ↦ (y t : Space)) 0 T →
        n₀ < |(jet 0).cosine α (τ 0, η 0)| := by
  intro kMax hangular hAforce
  have hkMax : 0 < kMax := by
    dsimp only [kMax]
    positivity
  have hw := eventually_frozen_packet_window (Z := 2 * (1 + B ^ 2))
    (speedMax := B ^ 2 + 3 * B) hc hq (zero_lt_one.trans_le hB) hkMax hc₁ hd hcA hangular
  filter_upwards [hw, eventually_mem_nhdsWithin] with ε hwindow hε
  intro α
  obtain ⟨T, hT, hlength, hangle, hdrift, hforce, hchange⟩ := hwindow
  have hεpos : 0 < ε := hε
  have hα : 0 < α := Real.exp_pos _
  have hα₁ : α ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (Real.rpow_nonneg hεpos.le q))
  refine ⟨T, hT, ?_⟩
  intro jet τ κ v k η y hκ₀ hCnear hκ hτ hη hcoeff hgrowth houtside hmag hpositive hcap
    hHamilton hposition
  have hzero : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hstart : c₅ ≤ (jet 0).magnitude α (τ 0, η 0) := by
    rw [hmag 0 hzero]
    exact hc₅₁.trans (hpositive 0 hzero)
  exact packet_ray_cosine_gt_of_round_excursion_cap jet τ κ v η y center
    hα hα₁ hΛ hJ hB hδ hc₁ hc₅ hD hM hcA hd hT.le hA hn₀ hκ₀ hCnear hsize
    hκ hτ hη hcenters hcoeff hgrowth hAforce houtside k hmag hpositive hcap hstart
    hHamilton hposition hlength hangle hdrift hforce hchange

/-- The complete-ray exclusion removes the packet slab from the outer
small-cosine derivative test. -/
theorem ae_graph_outer_cosine_deriv_lower_of_packet_exclusion
    {U : Set ℝ} {κ ρ k : ℝ → ℝ} {α c D n₀ : ℝ} (hn₀ : 0 ≤ n₀)
    (hpacket : ∀ t ∈ U, κ t ≤ 2 → n₀ < |ρ t / k t|)
    (hfar : ∀ᵐ t ∂volume, t ∈ U → 2 < κ t → |ρ t / k t| ≤ n₀ →
      0 < k t ∧ HasDerivAt ρ (deriv ρ t) t ∧ HasDerivAt k (deriv k t) t ∧
        c / α ≤ deriv ρ t / k t ∧ |deriv k t / k t| ≤ D / α) :
    ∀ᵐ t ∂volume, t ∈ U → |ρ t / k t| ≤ n₀ →
      (c - n₀ * D) / α ≤ deriv (fun s ↦ ρ s / k s) t := by
  filter_upwards [hfar] with t ht hu hn
  have hκ : 2 < κ t := lt_of_not_ge fun h ↦ hn.not_gt (hpacket t hu h)
  obtain ⟨hk, hρ, hd, hlower, hlog⟩ := ht hu hκ hn
  exact graph_outer_cosine_deriv_lower hk hρ hd hlower hlog hn hn₀

/-- On the overlap, retain an inverse-scale slope margin before paying for
cutoff differentiation. A scale-independent slope margin would not suffice
for a cosine mismatch that is small but not small relative to `α`. -/
theorem graph_band_patched_cosine_deriv_ge_on_overlap
    {y : ℝ → Ray} {nc no : Ray → ℝ} {t a b α Cχ Δ γ n₀ : ℝ}
    (hα : 0 < α) (hCχ : 0 ≤ Cχ) (hΔ : 0 ≤ Δ)
    (hbudget : Cχ * Δ ≤ γ / 2)
    (hw : DifferentiableAt ℝ (graphBandCoreWeight a b ∘ y) t)
    (hcut : |deriv (graphBandCoreWeight a b ∘ y) t| ≤ Cχ / α)
    (hc : DifferentiableAt ℝ (nc ∘ y) t) (ho : DifferentiableAt ℝ (no ∘ y) t)
    (hclose : |nc (y t) - no (y t)| ≤ Δ)
    (hcore : |nc (y t)| ≤ n₀ + Δ → γ / α ≤ deriv (nc ∘ y) t)
    (houter : |no (y t)| ≤ n₀ + Δ → γ / α ≤ deriv (no ∘ y) t)
    (hsmall : |graphBandPatch a b nc no (y t)| ≤ n₀) :
    (γ / 2) / α ≤ deriv (graphBandPatch a b nc no ∘ y) t := by
  let w := graphBandCoreWeight a b ∘ y
  let c := nc ∘ y
  let o := no ∘ y
  let N := graphBandPatch a b nc no ∘ y
  have hwt : w t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hwt' : 0 ≤ 1 - w t := sub_nonneg.mpr hwt.2
  have htN : |N t| ≤ n₀ := hsmall
  have hec : c t - N t = (1 - w t) * (c t - o t) := by
    change c t - (o t + w t * (c t - o t)) = _
    ring
  have heo : o t - N t = -(w t * (c t - o t)) := by
    change o t - (o t + w t * (c t - o t)) = _
    ring
  have hbound (x : ℝ) (hx : |x - N t| ≤ Δ) : |x| ≤ n₀ + Δ := by
    calc
      |x| = |(x - N t) + N t| := by rw [sub_add_cancel]
      _ ≤ |x - N t| + |N t| := abs_add_le _ _
      _ ≤ Δ + n₀ := add_le_add hx htN
      _ = _ := add_comm _ _
  have hdc := hcore (hbound (c t) (by
    rw [hec, abs_mul, abs_of_nonneg hwt']
    exact (mul_le_mul_of_nonneg_left hclose hwt').trans
      (mul_le_of_le_one_left hΔ (sub_le_self _ hwt.1))))
  have hdo := houter (hbound (o t) (by
    rw [heo, abs_neg, abs_mul, abs_of_nonneg hwt.1]
    exact (mul_le_mul_of_nonneg_left hclose hwt.1).trans (mul_le_of_le_one_left hΔ hwt.2)))
  have hweighted := add_le_add (mul_le_mul_of_nonneg_left hdo hwt')
    (mul_le_mul_of_nonneg_left hdc hwt.1)
  have herror : |deriv w t * (c t - o t)| ≤ (γ / 2) / α := by
    rw [abs_mul]
    calc
      _ ≤ Cχ / α * Δ := mul_le_mul hcut hclose (abs_nonneg _) (div_nonneg hCχ hα.le)
      _ = (Cχ * Δ) / α := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hbudget hα.le
  have hd : HasDerivAt N
      (deriv o t + (deriv w t * (c t - o t) + w t * (deriv c t - deriv o t))) t := by
    have h₁ : HasDerivAt w (deriv w t) t := hw.hasDerivAt
    have h₂ : HasDerivAt c (deriv c t) t := hc.hasDerivAt
    have h₃ : HasDerivAt o (deriv o t) t := ho.hasDerivAt
    exact h₃.fun_add (h₁.fun_mul (h₂.fun_sub h₃))
  change (γ / 2) / α ≤ deriv N t
  rw [hd.deriv]
  have he := (abs_le.mp herror).1
  have heq : (γ / 2) / α + (γ / 2) / α = γ / α := by ring
  linarith only [hweighted, he, heq]

/-- The Cartesian width of the overlap of the two charts in Section 7.5, between the null radii `K`
and `11 * K / 10`, has a quantitative lower bound. -/
theorem frozen_ray_overlap_width_ge {α L K : ℝ}
    (hα : 0 < α) (hL : 0 < L) (hK : 0 < K)
    (hsmall : (11 / 10 : ℝ) * (α * L * K) ≤ 1) :
    α * L * K / 20 ≤
      interiorSimilarityRadius α L K - interiorSimilarityRadius α L (11 * K / 10) := by
  let x := α * L * K
  have hx : 0 < x := by dsimp only [x]; positivity
  change (11 / 10 : ℝ) * x ≤ 1 at hsmall
  have hx₁ : x ≤ 1 := by linarith only [hsmall]
  have hp : 0 < 1 + x := by positivity
  have hq : 0 < 1 + (11 / 10 : ℝ) * x := by positivity
  have hwidth : interiorSimilarityRadius α L K -
      interiorSimilarityRadius α L (11 * K / 10) =
      (x / 5) / ((1 + x) * (1 + (11 / 10 : ℝ) * x)) := by
    have he : α * L * (11 * K / 10) = (11 / 10 : ℝ) * x := by
      dsimp only [x]
      ring
    unfold interiorSimilarityRadius
    rw [he]
    change (1 - x) / (1 + x) - (1 - (11 / 10 : ℝ) * x) / (1 + (11 / 10 : ℝ) * x) = _
    field_simp [hp.ne', hq.ne']; ring
  rw [hwidth]
  apply (le_div_iff₀ (mul_pos hp hq)).2
  change x / 20 * ((1 + x) * (1 + (11 / 10 : ℝ) * x)) ≤ x / 5
  have hden : (1 + x) * (1 + (11 / 10 : ℝ) * x) ≤ 2 * 2 :=
    mul_le_mul (by linarith only [hx₁]) (by linarith only [hsmall]) hq.le (by norm_num)
  exact (mul_le_mul_of_nonneg_left hden (by positivity : 0 ≤ x / 20)).trans_eq (by ring)

/-- A radial velocity bound at the overlap scale gives the inverse-scale
cutoff derivative bound, with a constant independent of the ray. -/
theorem exists_frozen_ray_cutoff_deriv_bound {V : ℝ} (hV : 0 ≤ V) :
    ∃ Cχ : ℝ, 0 ≤ Cχ ∧
      ∀ {α L K : ℝ} {y : ℝ → Ray} {t u : ℝ},
        0 < α → 0 < L → 0 < K → (11 / 10 : ℝ) * (α * L * K) ≤ 1 →
        HasDerivAt (fun s ↦ ‖(y s).2.1‖) u t →
        |u| ≤ V * (L * K) →
        let a := interiorSimilarityRadius α L (11 * K / 10)
        let b := interiorSimilarityRadius α L K
        DifferentiableAt ℝ (graphBandCoreWeight a b ∘ y) t ∧
          |deriv (graphBandCoreWeight a b ∘ y) t| ≤ Cχ / α := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_deriv_smoothTransition_le
  refine ⟨C * (20 * V), by positivity, ?_⟩
  intro α L K y t u hα hL hK hsmall hr hu a b
  have hwidth : α * L * K / 20 ≤ b - a := frozen_ray_overlap_width_ge hα hL hK hsmall
  have hba : 0 < b - a := (by positivity : 0 < α * L * K / 20).trans_le hwidth
  let z := fun s ↦ (b - ‖(y s).2.1‖) / (b - a)
  have hz : HasDerivAt z (-u / (b - a)) t := by
    simpa only [z, zero_sub] using ((hasDerivAt_const t b).fun_sub hr).div_const (b - a)
  have hs : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
  have hd : HasDerivAt (graphBandCoreWeight a b ∘ y)
      (deriv Real.smoothTransition (z t) * (-u / (b - a))) t :=
    (hs (z t)).hasDerivAt.comp t hz
  refine ⟨hd.differentiableAt, ?_⟩
  have hratio : |u| / (b - a) ≤ 20 * V / α := by
    apply (div_le_iff₀ hba).2
    have he : (20 * V / α) * (α * L * K / 20) = V * (L * K) := by
      field_simp [hα.ne']
    rw [← he] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left hwidth (by positivity))
  rw [hd.deriv, abs_mul, abs_div, abs_neg, abs_of_pos hba]
  exact (mul_le_mul (hbound (z t)) hratio (div_nonneg (abs_nonneg _) hba.le) hC).trans_eq
    (by ring)

private theorem hasDerivAt_graphBandHyperbolicRadius_comp
    {y : ℝ → Ray} {t u : ℝ}
    (hr : HasDerivAt (fun s ↦ ‖(y s).2.1‖) u t) (ht : ‖(y t).2.1‖ < 1) :
    HasDerivAt (graphBandHyperbolicRadius ∘ y) (u / (1 - ‖(y t).2.1‖ ^ 2)) t := by
  let r := fun s ↦ ‖(y s).2.1‖
  have hp : 0 < 1 + r t := by dsimp only [r]; positivity
  have hm : 0 < 1 - r t := sub_pos.mpr ht
  have htop := (hr.const_add 1).log hp.ne'
  have hbot : HasDerivAt (fun s ↦ Real.log (1 - r s)) (-u / (1 - r t)) t := by
    simpa only [zero_sub] using (((hasDerivAt_const t (1 : ℝ)).fun_sub hr).log hm.ne')
  have hd := (htop.fun_sub hbot).div_const 2
  have he : 1 - r t ^ 2 = (1 + r t) * (1 - r t) := by ring
  have hder : (u / (1 + r t) - -u / (1 - r t)) / 2 = u / (1 - r t ^ 2) := by
    rw [he]
    field_simp [hp.ne', hm.ne']; ring
  rw [← hder]
  apply hd.congr_of_eventuallyEq
  filter_upwards [hr.continuousAt.eventually (Iio_mem_nhds ht)] with s hs
  have hp' : 0 < 1 + r s := by dsimp only [r]; positivity
  change (Real.log ((1 + r s) / (1 - r s))) / 2 = _
  rw [Real.log_div hp'.ne' (sub_pos.mpr hs).ne']

private theorem one_sub_sq_le_of_overlap_radius {α L K r : ℝ}
    (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) (hr : 0 ≤ r) (hr₁ : r < 1)
    (ha : interiorSimilarityRadius α L (11 * K / 10) ≤ r) :
    1 - r ^ 2 ≤ 5 * (α * L * K) := by
  let x := α * L * (11 * K / 10)
  have hx : 0 < x := by dsimp only [x]; positivity
  change (1 - x) / (1 + x) ≤ r at ha
  have hd : 0 < 1 + x := by positivity
  have he : (1 - r) * (1 + x) ≤ 2 * x := by
    linarith only [(div_le_iff₀ hd).mp ha]
  have hf : 1 - r ≤ 2 * x :=
    (le_mul_of_one_le_right (sub_nonneg.mpr hr₁.le) (by linarith only [hx])).trans he
  calc
    1 - r ^ 2 = (1 - r) * (1 + r) := by ring
    _ ≤ (2 * x) * 2 := mul_le_mul hf (by linarith only [hr₁]) (by linarith only [hr]) (by positivity)
    _ ≤ 5 * (α * L * K) := by
      have h : 0 ≤ α * L * K := by positivity
      dsimp only [x]
      linarith only [h]

/-- In step 4 of the proof of Lemma 7.6, bounded core radial motion and a lower bound on the core
radial weight give the cutoff budget on the actual Cartesian overlap of every admissible ray.
-/
theorem eventually_graphBandCoreWeight_deriv_le_of_core_motion
    {c q L K w Q : ℝ} (hc : 0 < c) (hq : 0 < q)
    (hL : 0 < L) (hK : 0 < K) (hw : 0 < w) (hQ : 0 ≤ Q) :
    ∃ Cχ : ℝ, 0 ≤ Cχ ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let α := Real.exp (-c / ε ^ q)
      let a := interiorSimilarityRadius α L (11 * K / 10)
      let b := interiorSimilarityRadius α L K
      ∀ {S : Set Ray} {k : Ray → ℝ} {Z : Ray → ℝ →ᵃ[ℝ] Ray}
          {Cp : ℝ} {y : ℝ → Ray} {v W : ℝ → ℝ},
        single_band_admissible_path S k Cp 1 Z y v →
        (∀ᵐ t ∂volume, ‖(y t).2.1‖ ∈ Icc a b →
          w * α ≤ W t ∧ |W t * deriv (graphBandHyperbolicRadius ∘ y) t| ≤ Q) →
        ∀ᵐ t ∂volume, ‖(y t).2.1‖ ∈ Icc a b →
          DifferentiableAt ℝ (graphBandCoreWeight a b ∘ y) t ∧
            |deriv (graphBandCoreWeight a b ∘ y) t| ≤ Cχ / α := by
  obtain ⟨Cχ, hCχ, hcut⟩ := exists_frozen_ray_cutoff_deriv_bound
    (V := 5 * Q / w) (by positivity)
  refine ⟨Cχ, hCχ, ?_⟩
  have hsmall := eventually_inv_pow_mul_exp_neg_div_rpow_le_pow 0 0
    (2 * ((11 / 10 : ℝ) * (L * K))) hc hq
  filter_upwards [hsmall] with ε hs
  intro α a b S k Z Cp y v W hy hmotion
  have hα : 0 < α := Real.exp_pos _
  have hs' : (11 / 10 : ℝ) * (α * L * K) < 1 := by
    simp only [pow_zero, mul_one, abs_of_nonneg (by positivity :
      0 ≤ 2 * ((11 / 10 : ℝ) * (L * K)))] at hs
    change 2 * (11 / 10 * (L * K)) * α ≤ 1 at hs
    linarith only [hs]
  have ha : 0 < a :=
    div_pos (sub_pos.mpr (by convert hs' using 1; ring)) (by positivity)
  have hb : b < 1 := by
    change (1 - α * L * K) / (1 + α * L * K) < 1
    rw [div_lt_iff₀ (by positivity : 0 < 1 + α * L * K), one_mul]
    have h : 0 < α * L * K := by positivity
    linarith only [h]
  filter_upwards [hy.2.2.2.2.1, hmotion] with t hd hm ht
  have hzero : (y t).2.1 ≠ 0 := norm_pos_iff.mp (ha.trans_le ht.1)
  have hr := (hasFDerivAt_norm_eq_innerSL_sphereNormalize hzero).comp_hasDerivAt t hd.snd.fst
  have hr₁ := ht.2.trans_lt hb
  have hξ := hasDerivAt_graphBandHyperbolicRadius_comp hr hr₁
  obtain ⟨hW, hweighted⟩ := hm ht
  have hWpos : 0 < W t := (mul_pos hw hα).trans_le hW
  have hden : 0 < 1 - ‖(y t).2.1‖ ^ 2 := by
    rw [show 1 - ‖(y t).2.1‖ ^ 2 = (1 + ‖(y t).2.1‖) * (1 - ‖(y t).2.1‖) by ring]
    exact mul_pos (by positivity) (sub_pos.mpr hr₁)
  rw [hξ.deriv, abs_mul, abs_of_pos hWpos, abs_div, abs_of_pos hden] at hweighted
  have hscaled := (mul_le_mul_of_nonneg_right hW (div_nonneg (abs_nonneg _) hden.le)).trans hweighted
  have hnum : _ / (1 - ‖(y t).2.1‖ ^ 2) ≤ Q / (w * α) :=
    (le_div_iff₀ (mul_pos hw hα)).2 (by simpa only [mul_comm] using hscaled)
  have hu := (div_le_iff₀ hden).mp hnum
  have hineq := one_sub_sq_le_of_overlap_radius hα hL hK (norm_nonneg _) hr₁ ht.1
  apply hcut hα hL hK hs'.le hr
  calc
    _ ≤ (Q / (w * α)) * (1 - ‖(y t).2.1‖ ^ 2) := hu
    _ ≤ (Q / (w * α)) * (5 * (α * L * K)) :=
      mul_le_mul_of_nonneg_left hineq (by positivity)
    _ = (5 * Q / w) * (L * K) := by field_simp [hw.ne', hα.ne']

private theorem continuous_of_complete_graph_ray_ac {y : ℝ → Ray}
    (hy : ∀ s t, AbsolutelyContinuousOnInterval y s t) : Continuous y := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hl : t - 1 < t := sub_lt_self _ zero_lt_one
  have hr : t < t + 1 := lt_add_of_pos_right _ zero_lt_one
  have h := (hy (t - 1) (t + 1)).continuousOn
  rw [uIcc_of_le (hl.trans hr).le] at h
  exact h.continuousAt (Icc_mem_nhds hl hr)

/-- The center jumps in Lemma 7.6 for an admissible path of the graph Hamiltonians. Only agreement
with the Cartesian cosine in an open axis neighborhood is used. -/
theorem graph_classI_center_jumps
    {F : ℝ × (TorusPhase × Space) → ℝ} {Ω : Angles} {δ margin : ℝ}
    {χ : Space → ℝ} (hF : ContDiff ℝ ((2 : ℕ∞ω) + 1) F)
    (hχ : ContDiff ℝ 2 χ) (hχ₀ : χ 0 = 1) (hm : 0 < margin)
    (hcenter : ∀ p ∈ torusPhaseSet,
      let d := graphHighPhaseJet F δ Ω (0, p, 0)
      0 < 1 + d (1, 0) ∧ margin ≤ graphHighJetPrincipal d 0 0 0) :
    let k := graphHamiltonianK (fun p : TorusPhase × Space ↦
      graphHighJetMetric margin χ (graphHighPhaseJet F δ Ω (0, p)) p.2)
    let m := graphHamiltonianM (fun p : TorusPhase × Space ↦
      graphHighJetDrift margin χ (graphHighPhaseJet F δ Ω (0, p)) p.2)
    ∃ nAxis > 0, ∀ {S : Set Ray} {Cp a b n₀ : ℝ} {y : ℝ → Ray} {v : ℝ → ℝ}
        {nc no : Ray → ℝ},
      (∀ z ∈ S, z.1 ∈ torusPhaseSet ∧ z.2.2 ≠ 0) →
      single_band_admissible_path S k Cp 1 (torusRayVelocity k m Ω δ) y v →
      0 < a → a < b → 0 < n₀ → n₀ ≤ nAxis →
      (∀ q : Ray, q.2.1 ≠ 0 → ‖q.2.1‖ < a → nc q = graphBandCartesianCosine q) →
      let N := graphBandPatch a b nc no ∘ y
      ∀ z, (y z).2.1 = 0 →
        (∃ l < z, ∀ t ∈ Ioo l z, N t ≤ -n₀) ∧
        (∃ r > z, ∀ t ∈ Ioo z r, n₀ ≤ N t) := by
  intro k m
  obtain ⟨A, speed, e, nAxis, hA, hs, hnAxis, he, hmem, hvel⟩ :=
    graph_high_phase_exists_axis_cone hF hχ hχ₀ hm hcenter
  refine ⟨nAxis, hnAxis, ?_⟩
  intro S Cp a b n₀ y v nc no hS hy ha hab hn₀ hn hnc N
  have hyac := hy.2.2.2.1
  have hyc := continuous_of_complete_graph_ray_ac hyac
  let x : ℝ → Space := fun t ↦ (y t).2.1
  have hU : IsOpen (y ⁻¹' A ∩ (fun t ↦ ‖x t‖) ⁻¹' Iio a) :=
    (hA.preimage hyc).inter (isOpen_Iio.preimage hyc.snd.fst.norm)
  let V := y ⁻¹' A ∩ (fun t ↦ ‖x t‖) ⁻¹' Iio a
  have hzV (z : ℝ) (hz : x z = 0) : z ∈ V := by
    obtain ⟨hp, hξ⟩ := hS (y z) (hy.1 (mem_univ z))
    refine ⟨hmem _ hp hz hξ, ?_⟩
    change ‖x z‖ < a
    rwa [hz, norm_zero]
  have hcone : n₀ * (1 + e) < 1 - e := by
    by_cases h : 0 ≤ 1 + e
    · exact (mul_le_mul_of_nonneg_right hn h).trans_lt he
    · have he' : 0 < 1 - e := by linarith only [lt_of_not_ge h]
      exact (mul_nonpos_of_nonneg_of_nonpos hn₀.le (le_of_not_ge h)).trans_lt he'
  have hproj : LipschitzWith (1 * 1) (fun z : Ray ↦ z.2.1) :=
    LipschitzWith.prod_fst.comp LipschitzWith.prod_snd
  have hxac (s t : ℝ) : AbsolutelyContinuousOnInterval x s t :=
    hproj.comp_absolutelyContinuousOnInterval (hyac s t)
  apply (graph_ray_axis_jumps (x := x) (u := graphBandAxisDirection ∘ y) (U := V)
    (dx := fun t ↦ (torusRayVelocity k m Ω δ (y t) (v t)).2.1)
    (n := N) (speed := fun _ ↦ speed) (m := speed)
    hxac hyc.snd.fst hU hzV
    (fun z hz ↦ (hvel _ (hzV z hz).1).1.comp hyc.continuousAt)
    (fun t ht ↦ (hvel _ ht.1).2.1) ?_ hs hn₀ hcone ?_).2
  · intro t ht hxt
    change graphBandPatch a b nc no (y t) = _
    rw [graph_band_patch_eq_inner hab (le_of_lt ht.2), hnc _ hxt ht.2]
    rfl
  · filter_upwards [hy.2.2.2.2.1, hy.2.2.2.2.2] with t hd hv ht
    exact ⟨hd.snd.fst, le_rfl, (hvel _ ht.1).2.2 _ hv⟩

private theorem graph_glued_coordinate_ac_of_contDiffAt
    {y : ℝ → Ray} {P : Ray → ℝ} {a b : ℝ}
    (hy : AbsolutelyContinuousOnInterval y a b)
    (hP : ∀ t ∈ uIcc a b, ContDiffAt ℝ 1 P (y t)) :
    AbsolutelyContinuousOnInterval (P ∘ y) a b := by
  have hloc : LocallyLipschitzOn (y '' uIcc a b) P := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨L, U, hU, hL⟩ := (hP t ht).exists_lipschitzOnWith
    exact ⟨L, U, mem_nhdsWithin_of_mem_nhds hU, hL⟩
  obtain ⟨L, hL⟩ := hloc.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc.image_of_continuousOn hy.continuousOn)
  exact hL.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hy

/-- The closed center set, center-free absolute continuity, and value bounds
for the patched coordinates. The cosine requires chart regularity only at
the points of the ray where the corresponding branch can be active. -/
theorem graph_band_patched_coordinate_regular_fields
    {y : ℝ → Ray} {f : TorusPhase × Space → ℝ} {nc no : Ray → ℝ}
    {vb : ℝ → ℝ} {a b H c x₀ F₀ R : ℝ}
    (hy : ∀ s t, AbsolutelyContinuousOnInterval y s t)
    (hbase : ∀ t, (y t).1 ∈ torusPhaseSet ∧ (y t).2.1 ∈ Metric.closedBall (0 : Space) R)
    (hf : ContDiff ℝ 1 f) (hvb : Continuous vb) (hc : 0 < c)
    (hab : a < b) (hb : b < 1) (hH : 0 ≤ H)
    (hnc : ∀ t, (y t).2.1 ≠ 0 → ‖(y t).2.1‖ ≤ b → ContDiffAt ℝ 1 nc (y t))
    (hno : ∀ t, (y t).2.1 ≠ 0 → a ≤ ‖(y t).2.1‖ → ContDiffAt ℝ 1 no (y t)) :
    let centers := {t | (y t).2.1 = 0}
    let n := graphBandPatch a b nc no ∘ y
    let escape := graphBandPatch a b graphBandHyperbolicRadius (fun _ ↦ H) ∘ y
    let P := graphBandPatch a b (graphRayCorePrimitive vb c x₀ F₀ ∘ graphBandHyperbolicRadius)
      (graphBandOuterPrimitive f) ∘ y
    IsClosed centers ∧
      (∀ s t, s ≤ t → Icc s t ⊆ centersᶜ →
        AbsolutelyContinuousOnInterval n s t ∧ AbsolutelyContinuousOnInterval escape s t ∧
          AbsolutelyContinuousOnInterval P s t) ∧
      ∃ BP, ∀ t ∉ centers, 0 ≤ escape t ∧ |P t| ≤ BP := by
  intro centers n escape P
  have hyc := continuous_of_complete_graph_ray_ac hy
  have he := graph_band_patched_escape_regular hab hb hH
  obtain ⟨BP, hBP⟩ := exists_abs_graph_band_patched_primitive_le hf hvb hc hab hb R
  refine ⟨isClosed_eq hyc.snd.fst continuous_const, ?_, ⟨BP, ?_⟩⟩
  · intro s t hst hs
    have hoff (u : ℝ) (hu : u ∈ uIcc s t) : (y u).2.1 ≠ 0 :=
      hs (uIcc_of_le hst ▸ hu)
    refine ⟨graph_glued_coordinate_ac_of_contDiffAt (hy s t) (fun u hu ↦ ?_),
      graph_band_coordinate_ac_off_axis (hy s t) hoff he.1,
      graph_band_coordinate_ac_off_axis (hy s t) hoff (fun _ hq ↦
        contDiffAt_graph_band_patched_primitive hf hvb hc hab hb hq)⟩
    exact contDiffAt_graph_band_patch hab (hoff u hu) (hnc u (hoff u hu)) (hno u (hoff u hu))
  · intro t _
    exact ⟨he.2 (y t), hBP (y t) (hbase t).1 (hbase t).2⟩

end NLW
