module

public import NLW.Scalar.PacketLargeMomentum
public import NLW.Scalar.RayCoreOrientation
public import NLW.Scalar.RayPrimitivePatch
import NLW.Scalar.AxisCrossing
public import NLW.Scalar.GlueOrientation
import NLW.Acoustic.GraphNullExcursionCap
import NLW.Scalar.OrientedGrowth
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Signed time along complete positive-frequency graph rays

The packet argument is applied on a forward segment of the complete trajectory.
The core and outer coordinates are joined only along the trajectory, including
the signed jumps at crossings of the Cartesian axis.
-/

public section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace RealInnerProductSpace

namespace NLW

/-- The core primitive is normalized at an overlap point. The continuous
cutoff kills the integrand below half the speed threshold and equals one
above the threshold. Its denominator stays positive even at the center. -/
@[expose] noncomputable def graphRayCorePrimitive
    (vb : ℝ → ℝ) (c x₀ F₀ : ℝ) (x : ℝ) : ℝ :=
  F₀ + ∫ y in x₀..x,
    min 1 (max 0 (2 * vb y / c - 1)) * ((1 - vb y ^ 2) / max (c / 2) (vb y))

private theorem continuous_graphRayCoreIntegrand {vb : ℝ → ℝ} (hvb : Continuous vb)
    {c : ℝ} (hc : 0 < c) :
    Continuous (fun y ↦
      min 1 (max 0 (2 * vb y / c - 1)) * ((1 - vb y ^ 2) / max (c / 2) (vb y))) := by
  exact (continuous_const.min (continuous_const.max
    (((hvb.const_mul 2).div_const c).sub continuous_const))).mul
      ((continuous_const.sub (hvb.pow 2)).div (continuous_const.max hvb)
        (fun y ↦ ne_of_gt ((half_pos hc).trans_le (le_max_left _ _))))

/-- The primitive agrees with the reference value at the matching point. -/
theorem graph_ray_core_primitive_at_match (vb : ℝ → ℝ) (c x₀ F₀ : ℝ) :
    graphRayCorePrimitive vb c x₀ F₀ x₀ = F₀ := by
  simp only [graphRayCorePrimitive, intervalIntegral.integral_same, add_zero]

/-- Above the threshold the matched primitive has derivative `W_b / v_b`. -/
theorem hasDerivAt_graph_ray_core_primitive {vb : ℝ → ℝ} {c x₀ F₀ x : ℝ}
    (hvb : Continuous vb) (hc : 0 < c) (hx : c ≤ vb x) :
    HasDerivAt (graphRayCorePrimitive vb c x₀ F₀) ((1 - vb x ^ 2) / vb x) x := by
  have h := continuous_graphRayCoreIntegrand hvb hc
  have hd := intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable x₀ x)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
  have hhalf : c / 2 ≤ vb x := (by linarith only [hc] : c / 2 ≤ c).trans hx
  have hcut : 1 ≤ 2 * vb x / c - 1 := by
    have hmul := (le_div_iff₀ hc).2 (show 2 * c ≤ 2 * vb x by linarith only [hx])
    linarith only [hmul]
  rw [min_eq_left (hcut.trans (le_max_right _ _)), max_eq_right hhalf, one_mul] at hd
  exact hd.const_add F₀

/-- At and below half the speed threshold, the matched primitive has zero
derivative. -/
theorem hasDerivAt_graph_ray_core_primitive_of_le_half
    {vb : ℝ → ℝ} {c x₀ F₀ x : ℝ}
    (hvb : Continuous vb) (hc : 0 < c) (hx : vb x ≤ c / 2) :
    HasDerivAt (graphRayCorePrimitive vb c x₀ F₀) 0 x := by
  have h := continuous_graphRayCoreIntegrand hvb hc
  have hd := intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable x₀ x)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
  have hdiv : 2 * vb x / c ≤ 1 :=
    (div_le_iff₀ hc).2 (by linarith only [hx])
  rw [max_eq_left (sub_nonpos.mpr hdiv), min_eq_right zero_le_one, zero_mul] at hd
  exact hd.const_add F₀

/-- The cutoff primitive is continuously differentiable across both speed
thresholds, and hence bounded on every closed bounded radial interval. -/
theorem contDiff_graph_ray_core_primitive {vb : ℝ → ℝ} {c : ℝ}
    (hvb : Continuous vb) (hc : 0 < c) (x₀ F₀ : ℝ) :
    ContDiff ℝ 1 (graphRayCorePrimitive vb c x₀ F₀) := by
  have h := continuous_graphRayCoreIntegrand hvb hc
  have hd (x : ℝ) := (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable x₀ x)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).const_add F₀
  apply contDiff_one_iff_deriv.2
  refine ⟨fun x ↦ (hd x).differentiableAt, ?_⟩
  rw [show deriv (graphRayCorePrimitive vb c x₀ F₀) = _ from funext fun x ↦ (hd x).deriv]
  exact h

/-- Compactness of a closed radial interval bounds the matched primitive
uniformly on that interval. -/
theorem exists_abs_graph_ray_core_primitive_le_on_Icc {vb : ℝ → ℝ} {c : ℝ}
    (hvb : Continuous vb) (hc : 0 < c) (x₀ F₀ a b : ℝ) :
    ∃ B, ∀ x ∈ Icc a b, |graphRayCorePrimitive vb c x₀ F₀ x| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := a) (b := b)).bddAbove_image
    ((contDiff_graph_ray_core_primitive hvb hc x₀ F₀).continuous.abs.continuousOn)
  exact ⟨B, fun x hx ↦ hB ⟨x, hx, rfl⟩⟩

/-- Matching the core primitive to `2 (ξ - g_b)` at one point bounds its
mismatch with the graph coordinate `r` throughout the overlap. -/
theorem abs_graph_ray_core_primitive_sub_outer_le
    {vb G : ℝ → ℝ} {c a b x₀ x r B α e₀ : ℝ}
    (hvb : Continuous vb) (hc : 0 < c) (hc' : c ≤ 1 / 2)
    (hx₀ : x₀ ∈ Icc a b) (hx : x ∈ Icc a b)
    (hG : ∀ y ∈ Icc a b, HasDerivWithinAt G (2 * (1 - vb y)) (Icc a b) y)
    (hpos : ∀ y ∈ Icc a b, 1 / 2 ≤ vb y)
    (hclose : ∀ y ∈ Icc a b, |1 - vb y| ≤ B * α)
    (hr : |G x - r| ≤ 2 * e₀) :
    |graphRayCorePrimitive vb c x₀ (G x₀) x - r| ≤
      (2 * B ^ 2 * (b - a) + 2) * (α ^ 2 + e₀) :=
  abs_core_primitive_sub_outer_le hx₀ (graph_ray_core_primitive_at_match ..)
    (fun y hy ↦ (hasDerivAt_graph_ray_core_primitive hvb hc (hc'.trans (hpos y hy))).hasDerivWithinAt)
    hG hpos hclose hx hr

/-- The core radial motion equation gives the core primitive's rate error.
The only division in the error bound is by the positive speed threshold. -/
theorem abs_deriv_graph_ray_core_primitive_add_control_sub_le
    {vb ξ : ℝ → ℝ} {c x₀ F₀ t d v n E : ℝ}
    (hvb : Continuous vb) (hc : 0 < c) (hx : c ≤ vb (ξ t))
    (hξ : HasDerivAt ξ d t)
    (hmotion : |(1 - vb (ξ t) ^ 2) * d - (n - v * vb (ξ t))| ≤ E) :
    |deriv (fun s ↦ graphRayCorePrimitive vb c x₀ F₀ (ξ s)) t + v - n / vb (ξ t)| ≤ E / c := by
  have hp := hc.trans_le hx
  have hd : HasDerivAt (fun s ↦ graphRayCorePrimitive vb c x₀ F₀ (ξ s))
      (((1 - vb (ξ t) ^ 2) / vb (ξ t)) * d) t :=
    (hasDerivAt_graph_ray_core_primitive hvb hc hx).comp t hξ
  rw [hd.deriv]
  have heq : ((1 - vb (ξ t) ^ 2) / vb (ξ t)) * d + v - n / vb (ξ t) =
      ((1 - vb (ξ t) ^ 2) * d - (n - v * vb (ξ t))) / vb (ξ t) := by
    field_simp [hp.ne']
    ring
  rw [heq, abs_div, abs_of_pos hp]
  exact (div_le_div_of_nonneg_right hmotion hp.le).trans
    (div_le_div_of_nonneg_left ((abs_nonneg _).trans hmotion) hc hx)


section Packet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] {ι : Type*}

/-- The outer chart of a forward segment translated to start at parameter
zero. The field `hcap` is the magnitude estimate from the physical null
excursion argument. All packet separation and size conditions are measured
in the round metric of the chart. -/
structure GraphPositiveRayPacketSegment
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}
    (α δ n₀ : ℝ) (κ v k : ℝ → ℝ) (nStart : ℝ) where
  Λ : ℝ
  J : ℝ
  B : ℝ
  Cnear : ℝ
  Cgrowth : ℝ
  c₁ : ℝ
  c₅ : ℝ
  A : ℝ
  ε : ℝ
  cA : ℝ
  d : ℝ
  T : ℝ
  Bclock : ℝ
  D : ℝ
  M : ℝ
  jet : ℝ → PacketRayJet E
  τ : ℝ → ℝ
  η : ℝ → E
  y : ℝ → Metric.sphere (0 : E) J
  center : ι → Metric.sphere (0 : E) J
  hα₁ : α ≤ 1
  hΛ : 0 < Λ
  hJ : 0 < J
  hB : 1 ≤ B
  hδ : |δ| ≤ 1
  hc₁ : 0 < c₁
  hc₅ : 0 < c₅
  hD : 1 ≤ D
  hM : 0 < M
  hcA : 0 < cA
  hd : 0 < d
  hT : 0 ≤ T
  hA : 2 < A
  hn₀ : n₀ ≤ 1 / 2
  hCnear : (jet 0).C ≤ Cnear
  hsize : Cnear * (2 * c₁) ^ 2 ≤ 3 * c₅ ^ 2 / 4
  hκ : ContinuousOn κ (Icc 0 T)
  hτ : AbsolutelyContinuousOnInterval τ 0 T
  hη : AbsolutelyContinuousOnInterval η 0 T
  hcenters : ∀ ⦃i j⦄, i ≠ j → d ≤ J * packetRoundAngle (center i) (center j)
  hcoeff : ∀ s ∈ Icc 0 T, κ s ≤ A →
      let j := jet s
      |v s| ≤ 2 ∧ j.b ≤ 3 / 2 ∧ |j.b - 1| ≤ B * α ∧
        1 / B ≤ j.C ∧ j.C ≤ B ∧ ‖j.U‖ ≤ B ∧
        ‖j.Cy‖ ≤ B / Λ ∧ ‖j.byy‖ ≤ B * α ∧ ‖j.Uy‖ ≤ B ∧
        |j.br| ≤ B ∧ ‖j.Ur‖ ≤ B / α
  hCgrowth : ∀ s ∈ Icc 0 T, κ s ≤ A →
      Cgrowth * (1 + max (κ s) 0) ≤ (jet s).C
  hAforce : ((12 * D ^ 2 * Real.exp (2 * Bclock + 1)) * M) ^ 2 < Cgrowth * (1 + A) * c₁ ^ 2
  houtside : ∀ s ∈ Icc 0 T, κ s ≤ A →
      (∀ i, d / 4 ≤ J * packetRoundAngle (y s) (center i)) → (jet s).Cr ≤ -(cA * ε ^ 2 / α)
  hmag : ∀ s ∈ Icc 0 T, (jet s).magnitude α (τ s, η s) = k s
  hcap : ∀ s ∈ Icc 0 T, κ s ≤ A →
      k s ≤ (12 * D ^ 2 * Real.exp (2 * Bclock + 1)) * M
  hc₅₁ : c₅ ≤ 1
  hHamilton : ∀ᵐ s ∂volume.restrict (Icc 0 T), κ s ≤ A →
      let j := jet s
      let p := (τ s, η s)
      ∃ (dy dη : E) (dτ : ℝ),
        HasDerivAt (fun t ↦ (y t : E)) dy s ∧
        HasDerivAt τ dτ s ∧ HasDerivAt η dη s ∧
        (∀ w : E, ⟪dy, w⟫_ℝ =
          fderiv ℝ (rayFiberHamiltonian α j.b j.C (v s) j.U) p (0, (√α)⁻¹ • w)) ∧
        (∀ (r : ℝ) (w : E),
          dτ * r + √α * ⟪dη + (⟪dy, η s⟫_ℝ / J ^ 2) • (y s : E), w⟫_ℝ =
            -deriv (j.baseHamiltonian α (v s) p r w) 0 +
            δ * v s * (τ s * r + √α * ⟪η s, w⟫_ℝ))
  hposition : AbsolutelyContinuousOnInterval (fun t ↦ (y t : E)) 0 T
  cosine_eq : (jet 0).cosine α (τ 0, η 0) = nStart
  hscales :
    let kMax := (12 * D ^ 2 * Real.exp (2 * Bclock + 1)) * M
    let Z := 2 * (1 + B ^ 2)
    let speedMax := B ^ 2 + 3 * B
    let errorBound := (3 * (B * Z + B ^ 2) + 2 * Z) * kMax
    let angularBound := (B ^ 3 / (2 * Λ) + (3 * (B * Z + B ^ 2) + 2 * B) * √α +
        speedMax * B / J) * kMax / √α
    2 * d ≤ c₁ / (2 * B * kMax * √α) * T ∧
    angularBound * T ≤ c₁ / 100 ∧
    3 * B ≤ c₁ / (100 * B * kMax * √α) ∧
    errorBound * √α ≤ cA * ε ^ 2 * c₁ ^ 2 / (4 * kMax) ∧
    80 * kMax * speedMax * (Z * kMax) * √α < cA * ε ^ 2 * c₁ ^ 2 * d

/-- The packet cosine bound on a translated forward segment of a complete
positive-frequency ray. The band floor supplies the initial momentum
condition and the excursion cap supplies the quantitative upper bound. -/
theorem graph_positive_ray_packet_cosine_gt
    {α δ n₀ nStart : ℝ} {κ v k : ℝ → ℝ}
    (s : GraphPositiveRayPacketSegment (E := E) (ι := ι) α δ n₀ κ v k nStart)
    (hα : 0 < α) (hκ₀ : κ 0 ≤ 2) (hpositive : ∀ t, 1 ≤ k t) :
    n₀ < |nStart| := by
  have hstart : s.c₅ ≤ (s.jet 0).magnitude α (s.τ 0, s.η 0) := by
    rw [s.hmag 0 ⟨le_rfl, s.hT⟩]
    exact s.hc₅₁.trans (hpositive 0)
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := s.hscales
  rw [← s.cosine_eq]
  exact packet_ray_cosine_gt_of_round_excursion_cap s.jet s.τ κ v s.η s.y s.center
    hα s.hα₁ s.hΛ s.hJ s.hB s.hδ s.hc₁ s.hc₅ s.hD s.hM s.hcA s.hd s.hT s.hA
    s.hn₀ hκ₀ s.hCnear s.hsize s.hκ s.hτ s.hη s.hcenters s.hcoeff s.hCgrowth
    s.hAforce s.houtside k s.hmag (fun t _ ↦ hpositive t) s.hcap hstart s.hHamilton
    s.hposition h₁ h₂ h₃ h₄ h₅

end Packet

/-- A lower bound on the growth of the radial component, together with a
logarithmic magnitude bound, gives the outer cosine slope away from packets. -/
theorem graph_outer_cosine_deriv_lower {ρ k : ℝ → ℝ} {t dρ dk α c D n₀ : ℝ}
    (hk : 0 < k t) (hρ : HasDerivAt ρ dρ t) (hd : HasDerivAt k dk t)
    (hρlo : c / α ≤ dρ / k t) (hdk : |dk / k t| ≤ D / α)
    (hn : |ρ t / k t| ≤ n₀) (hn₀ : 0 ≤ n₀) :
    (c - n₀ * D) / α ≤ deriv (fun s ↦ ρ s / k s) t := by
  have hmul := mul_le_mul hn hdk (abs_nonneg _) hn₀
  rw [← abs_mul] at hmul
  have hnd : HasDerivAt (fun s ↦ ρ s / k s) ((dρ * k t - ρ t * dk) / k t ^ 2) t :=
    hρ.div hd hk.ne'
  rw [hnd.deriv]
  have heq : (dρ * k t - ρ t * dk) / k t ^ 2 =
      dρ / k t - (ρ t / k t) * (dk / k t) := by
    field_simp [hk.ne']
  rw [heq, sub_div, mul_div_assoc]
  linarith only [hρlo, (le_abs_self _).trans hmul]

/-- The center is a closed set of parameter times. A Cartesian cone about
the continuous unit covector direction gives the two signs of the
interpolated cosine at every passage through the center. -/
theorem graph_ray_axis_jumps
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x u dx : ℝ → E} {n speed : ℝ → ℝ} {U : Set ℝ} {m η n₀ : ℝ}
    (hx : ∀ a b, AbsolutelyContinuousOnInterval x a b) (hxc : Continuous x)
    (hU : IsOpen U) (hcenter : ∀ z, x z = 0 → z ∈ U)
    (hu : ∀ z, x z = 0 → ContinuousAt u z)
    (hunit : ∀ t ∈ U, ‖u t‖ = 1)
    (hcos : ∀ t ∈ U, x t ≠ 0 → n t = ⟪u t, x t⟫_ℝ / ‖x t‖)
    (hm : 0 < m) (hn : 0 < n₀) (hcone : n₀ * (1 + η) < 1 - η)
    (hvel : ∀ᵐ t, t ∈ U → HasDerivAt x (dx t) t ∧
      m ≤ speed t ∧ ‖dx t - speed t • u t‖ ≤ η * speed t) :
    IsClosed {t | x t = 0} ∧
    (∀ z, x z = 0 → (∃ l < z, ∀ t ∈ Ioo l z, n t ≤ -n₀) ∧
      (∃ r > z, ∀ t ∈ Ioo z r, n₀ ≤ n t)) := by
  refine ⟨isClosed_eq hxc continuous_const, ?_⟩
  intro z hz
  obtain ⟨a, b, _, hN, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds (hU.mem_nhds (hcenter z hz))
  have hi := mem_interior_iff_mem_nhds.2 hN
  rw [interior_Icc] at hi
  obtain ⟨l, hl, r, hr, hleft, hright⟩ := ray_axis_crossing hi.1 hi.2 (hx a b) hz
    (hu z hz).continuousWithinAt (fun t ht ↦ hunit t (hsub ht)) hm hn hcone
    (hvel.mono fun t ht htI ↦ ht (hsub htI))
  refine ⟨⟨max l a, max_lt hl hi.1, ?_⟩, ⟨min r b, lt_min hr hi.2, ?_⟩⟩
  · intro t ht
    obtain ⟨hoff, hs⟩ := hleft t ⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩
    rw [hcos t (hsub ⟨(le_max_right _ _).trans ht.1.le, (ht.2.trans hi.2).le⟩) hoff]
    exact hs
  · intro t ht
    obtain ⟨hoff, hs⟩ := hright t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
    rw [hcos t (hsub ⟨(hi.1.trans ht.1).le, ht.2.le.trans (min_le_right _ _)⟩) hoff]
    exact hs

/-- Core momentum error bounds give a uniform lower slope in the expanded
orientation band needed on the chart overlap. -/
theorem ae_graph_ray_core_cosine_slope
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : Set ℝ} {p a v vb dvb ep : ℝ → ℝ} {l el : ℝ → E}
    {δ η n₀ C₀ : ℝ}
    (hη : η ≤ 1 / 8) (hn₀ : 4 * n₀ ≤ 1) (hwidth : 20 * C₀ * n₀ ≤ 1)
    (hcore : ∀ᵐ t, t ∈ U →
      let k := rayCoreK (p t) (l t)
      let n := rayCoreCosine (p t) (l t)
      0 < k ∧
      HasDerivAt p (v t * dvb t * p t + a t * (‖l t‖ ^ 2 / k) + δ * v t * p t + ep t) t ∧
      HasDerivAt l ((-a t * (n - v t * vb t) + δ * v t) • l t + el t) t ∧
      |ep t| ≤ η * k * a t ∧ ‖el t‖ ≤ η * k * a t ∧
      1 / 4 ≤ a t ∧ 0 ≤ dvb t ∧ dvb t ≤ 4 * a t ∧ |v t| ≤ C₀ ∧ |vb t| ≤ 1) :
    ∀ᵐ t, t ∈ U → |rayCoreCosine (p t) (l t)| ≤ 2 * n₀ →
      1 / 32 ≤ deriv (fun s ↦ rayCoreCosine (p s) (l s)) t := by
  filter_upwards [hcore] with t ht hU hn
  obtain ⟨hk, hp, hl, hep, hel, ha, hdvb, hmax, hv, hvb⟩ := ht hU
  obtain ⟨hscale, hslope⟩ := deriv_rayCoreCosine_ge_of_add_errors hk hp hl hep hel hη ha
    hdvb hmax hv hvb hn hn₀ hwidth
  exact hscale.trans hslope


/-- The core radial motion equation gives uniform signed escape from the
low-speed region. The weight is at most one, so the estimate also holds
for the hyperbolic radius itself. -/
theorem graph_ray_low_core_escape {vb v n d E c C₀ n₀ : ℝ}
    (hvb : vb ∈ Icc (0 : ℝ) c) (hv : |v| ≤ C₀)
    (hW : 0 < 1 - vb ^ 2)
    (hmotion : |(1 - vb ^ 2) * d - (n - v * vb)| ≤ E)
    (hbudget : C₀ * c + E ≤ n₀ / 2) (hn₀ : 0 < n₀) :
    (n₀ ≤ n → n₀ / 2 ≤ d) ∧ (n ≤ -n₀ → d ≤ -(n₀ / 2)) := by
  have hprod : |v * vb| ≤ C₀ * c := by
    rw [abs_mul, abs_of_nonneg hvb.1]
    exact mul_le_mul hv hvb.2 hvb.1 ((abs_nonneg _).trans hv)
  have hW₁ : 1 - vb ^ 2 ≤ 1 := sub_le_self _ (sq_nonneg _)
  have hupper : (1 - vb ^ 2) * (n₀ / 2) ≤ n₀ / 2 :=
    mul_le_of_le_one_left (half_pos hn₀).le hW₁
  have hlow : -(n₀ / 2) ≤ (1 - vb ^ 2) * (-(n₀ / 2)) := by linarith only [hupper]
  obtain ⟨hneg, hpos⟩ := abs_le.mp hmotion
  obtain ⟨hvneg, hvpos⟩ := abs_le.mp hprod
  constructor
  · intro hn
    apply (mul_le_mul_iff_right₀ hW).mp
    linarith only [hn, hneg, hvpos, hbudget, hupper]
  · intro hn
    apply (mul_le_mul_iff_right₀ hW).mp
    linarith only [hn, hpos, hvneg, hbudget, hlow]

private theorem ray_glue_eq_primitive_patch (χ f g : ℝ → ℝ) :
    rayGlue χ f g = rayPrimitivePatch χ g f := by
  funext t
  rw [rayGlue_eq_weighted, rayPrimitivePatch, add_comm]

private theorem ray_core_primitive_ac
    {vb ξ : ℝ → ℝ} {c x₀ F₀ a b : ℝ}
    (hvb : Continuous vb) (hc : 0 < c) (hξ : AbsolutelyContinuousOnInterval ξ a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ graphRayCorePrimitive vb c x₀ F₀ (ξ t)) a b := by
  have hf := contDiff_graph_ray_core_primitive hvb hc x₀ F₀
  have hloc : LocallyLipschitzOn (ξ '' uIcc a b) (graphRayCorePrimitive vb c x₀ F₀) := by
    intro x _
    obtain ⟨L, W, hW, hL⟩ := hf.contDiffAt.exists_lipschitzOnWith (x := x)
    exact ⟨L, W, mem_nhdsWithin_of_mem_nhds hW, hL⟩
  obtain ⟨L, hL⟩ := hloc.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc.image_of_continuousOn hξ.continuousOn)
  exact hL.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hξ

/-- Patch the time derivatives of the core primitive and the outer
coordinate. In the overlap this is the primitive patch slope estimate
with time as the ambient variable and tangent vector one. -/
theorem graph_ray_primitive_patch_overlap_slope
    {χ F r nc n vb : ℝ → ℝ} {t v n₀ Cχ Cm B α e₀ Ecore Eouter : ℝ}
    (h₀ : 0 < n₀)
    (hbudget : rayPrimitivePatchError Cχ Cm B α e₀ Ecore Eouter ≤ n₀ / 2)
    (hχ : DifferentiableAt ℝ χ t) (hF : DifferentiableAt ℝ F t)
    (hr : DifferentiableAt ℝ r t) (hχrange : χ t ∈ Icc (0 : ℝ) 1)
    (hvb : 1 / 2 ≤ vb t) (hclose : |1 - vb t| ≤ B * α) (hnc : |nc t| ≤ 1)
    (hcore : |deriv F t + v - nc t / vb t| ≤ Ecore)
    (houter : |deriv r t + v - n t| ≤ Eouter)
    (hcut : |deriv χ t| ≤ Cχ / α)
    (hmatch : |F t - r t| ≤ Cm * (α ^ 2 + e₀)) :
    (n₀ ≤ rayGlue χ n nc t → n₀ / 2 ≤ deriv (rayGlue χ r F) t + v) ∧
    (rayGlue χ n nc t ≤ -n₀ → deriv (rayGlue χ r F) t + v ≤ -(n₀ / 2)) := by
  let L := fun s : ℝ ↦ v * (s - t)
  have hL : HasDerivAt L v t := by
    have hd : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := (hasDerivAt_id' t).sub_const t
    have hmul : HasDerivAt L (v * 1) t := hd.const_mul v
    rwa [mul_one] at hmul
  have hLt : L t = 0 := by simp only [L, sub_self, mul_zero]
  have hF' : HasDerivAt (fun s ↦ F s + L s) (deriv F t + v) t := hF.hasDerivAt.add hL
  have hr' : HasDerivAt (fun s ↦ r s + L s) (deriv r t + v) t := hr.hasDerivAt.add hL
  have shift : rayPrimitivePatch χ (fun s ↦ F s + L s) (fun s ↦ r s + L s) =
      fun s ↦ rayGlue χ r F s + L s := by
    funext s
    rw [ray_glue_eq_primitive_patch, rayPrimitivePatch, rayPrimitivePatch]
    ring
  have hdiffPatch : DifferentiableAt ℝ (rayGlue χ r F) t :=
    (hr.add (hχ.mul (hF.sub hr)) : DifferentiableAt ℝ
      (fun s ↦ r s + χ s * (F s - r s)) t)
  have hpatch : deriv (fun s ↦ rayGlue χ r F s + L s) t = deriv (rayGlue χ r F) t + v :=
    (hdiffPatch.hasDerivAt.add hL).deriv
  have h := rayPrimitivePatch_oriented_slope
    (K := ({t} : Set ℝ)) (Z := fun _ _ ↦ (1 : ℝ))
    (χ := χ) (F := fun s ↦ F s + L s) (r := fun s ↦ r s + L s)
    (nc := nc) (n := n) (vb := vb)
    (escape := fun _ ↦ 1) (c₄ := 0) (C₀ := 0) h₀ hbudget
    (fun _ hq ↦ (mem_singleton_iff.mp hq).symm ▸ hχ)
    (fun _ hq ↦ (mem_singleton_iff.mp hq).symm ▸ hF'.differentiableAt)
    (fun _ hq ↦ (mem_singleton_iff.mp hq).symm ▸ hr'.differentiableAt)
    (fun _ hq ↦ (mem_singleton_iff.mp hq).symm ▸ hχrange)
    (fun _ hq _ ↦ (mem_singleton_iff.mp hq).symm ▸ hvb)
    (fun _ hq ↦ (mem_singleton_iff.mp hq).symm ▸ hclose)
    (fun _ hq ↦ (mem_singleton_iff.mp hq).symm ▸ hnc)
    (by
      intro q hq w hw _
      have hq' := mem_singleton_iff.mp hq
      subst q
      have hw' := abs_eq_zero.mp (le_antisymm hw (abs_nonneg _))
      simpa only [hw', fderiv_apply_one_eq_deriv, hF'.deriv, add_zero] using hcore)
    (by
      intro q hq w hw
      have hq' := mem_singleton_iff.mp hq
      subst q
      have hw' := abs_eq_zero.mp (le_antisymm hw (abs_nonneg _))
      simpa only [hw', fderiv_apply_one_eq_deriv, hr'.deriv, add_zero] using houter)
    (fun _ hq _ _ ↦ by
      have hq' := mem_singleton_iff.mp hq
      subst_vars
      simpa only [fderiv_apply_one_eq_deriv] using hcut)
    (by
      intro q hq
      have hq' := mem_singleton_iff.mp hq
      subst q
      simpa only [hLt, add_zero] using hmatch)
  have hresult := (h t (mem_singleton t) 0 (by rw [abs_zero]) zero_lt_one).2
  rw [shift, fderiv_apply_one_eq_deriv, hpatch, add_zero] at hresult
  simpa only [ray_glue_eq_primitive_patch] using hresult


/-- Signed-time growth from the regional estimates of a complete
positive-frequency ray. The outer small-cosine exclusion is imposed only
on the given trajectory by applying the packet argument to the translated
forward segment with the excursion cap. The core speed threshold is expressed
as a threshold in the hyperbolic radius. -/
theorem graph_positive_ray_oriented_control_liminf
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [FiniteDimensional ℝ H]
    {centers U V W : Set ℝ} {x u dx l el : ℝ → H}
    {κ χ n nc ξ r v vb G speed ρ k p A dvb ep : ℝ → ℝ}
    {n₀ γ Δ Cχ α c x₀ x₄ a b Xlo Xhi Br B e₀ E Eouter C₀
      m η δ ηcore cOuter DOuter : ℝ}
    (h₀ : 0 < n₀) (hα : 0 < α) (hCχ : 0 ≤ Cχ) (hΔ : 0 ≤ Δ)
    (hγ : Cχ / α * Δ < γ)
    (hcenters : centers = {t | x t = 0}) (hU : IsOpen U) (hV : IsOpen V)
    (hx : ∀ a b, AbsolutelyContinuousOnInterval x a b) (hxc : Continuous x)
    (hW : IsOpen W) (haxisCenter : ∀ z, x z = 0 → z ∈ W)
    (hu : ∀ z, x z = 0 → ContinuousAt u z)
    (hunit : ∀ t ∈ W, ‖u t‖ = 1)
    (haxisCos : ∀ t ∈ W, x t ≠ 0 → t ∉ U ∧ nc t = ⟪u t, x t⟫_ℝ / ‖x t‖)
    (hm : 0 < m) (hcone : n₀ * (1 + η) < 1 - η)
    (hvel : ∀ᵐ t, t ∈ W → HasDerivAt x (dx t) t ∧
      m ≤ speed t ∧ ‖dx t - speed t • u t‖ ≤ η * speed t)
    (hcover : centersᶜ ⊆ U ∪ V)
    (hχ : ∀ x y, x ≤ y → Icc x y ⊆ centersᶜ → AbsolutelyContinuousOnInterval χ x y)
    (hn : ∀ x y, x ≤ y → Icc x y ⊆ U → AbsolutelyContinuousOnInterval n x y)
    (hnc : ∀ x y, x ≤ y → Icc x y ⊆ V → AbsolutelyContinuousOnInterval nc x y)
    (hξ : ∀ x y, x ≤ y → Icc x y ⊆ centersᶜ → AbsolutelyContinuousOnInterval ξ x y)
    (hr : ∀ x y, x ≤ y → Icc x y ⊆ U → AbsolutelyContinuousOnInterval r x y)
    (hUV : V ⊆ centersᶜ)
    (hzero : ∀ t ∉ centers, t ∉ V → χ =ᶠ[𝓝 t] (fun _ ↦ 0))
    (hone : ∀ t ∉ centers, t ∉ U → χ =ᶠ[𝓝 t] (fun _ ↦ 1))
    (hrange : ∀ t ∉ centers, χ t ∈ Icc 0 1)
    (hcut : ∀ᵐ t, t ∉ centers → t ∈ U ∩ V →
      HasDerivAt χ (deriv χ t) t ∧ |deriv χ t| ≤ Cχ / α)
    (hcosClose : ∀ᵐ t, t ∉ centers → t ∈ U ∩ V → χ t ∈ Ioo 0 1 → |nc t - n t| ≤ Δ)
    (hpositive : ∀ t, 1 ≤ k t)
    (hpacket : ∀ t ∈ U, κ t ≤ 2 →
      Nonempty (GraphPositiveRayPacketSegment (E := H) (ι := ι) α δ (n₀ + Δ)
        (fun s ↦ κ (t + s)) (fun s ↦ v (t + s)) (fun s ↦ k (t + s)) (n t)))
    (hnEq : ∀ t ∈ U, n t = ρ t / k t)
    (hOuterSlope : ∀ᵐ t, t ∈ U → 2 < κ t →
      0 < k t ∧ HasDerivAt ρ (deriv ρ t) t ∧ HasDerivAt k (deriv k t) t ∧
      cOuter / α ≤ deriv ρ t / k t ∧ |deriv k t / k t| ≤ DOuter / α)
    (hOuterMargin : γ ≤ (cOuter - (n₀ + Δ) * DOuter) / α)
    (hncEq : ∀ t ∈ V, nc t = rayCoreCosine (p t) (l t))
    (hcoreWidth : n₀ + Δ ≤ 2 * n₀) (hcoreMargin : γ ≤ 1 / 32)
    (hηcore : ηcore ≤ 1 / 8) (hn₀core : 4 * n₀ ≤ 1)
    (hwidth : 20 * C₀ * n₀ ≤ 1)
    (hcore : ∀ᵐ t, t ∈ V →
      let kc := rayCoreK (p t) (l t)
      let vb' := vb (ξ t)
      0 < kc ∧
      HasDerivAt p (v t * dvb t * p t + A t * (‖l t‖ ^ 2 / kc) + δ * v t * p t + ep t) t ∧
      HasDerivAt l ((-A t * (rayCoreCosine (p t) (l t) - v t * vb') + δ * v t) • l t + el t) t ∧
      |ep t| ≤ ηcore * kc * A t ∧ ‖el t‖ ≤ ηcore * kc * A t ∧
      1 / 4 ≤ A t ∧ 0 ≤ dvb t ∧ dvb t ≤ 4 * A t ∧ |v t| ≤ C₀ ∧ |vb'| ≤ 1)
    (hvb : Continuous vb) (hc : 0 < c) (hc' : c ≤ 1 / 2)
    (hξlo : ∀ t ∉ centers, Xlo ≤ ξ t) (hξhi : ∀ t ∈ V, ξ t ≤ Xhi)
    (hrBound : ∀ t ∈ U, |r t| ≤ Br)
    (hLow : ∀ t ∉ centers, ξ t ≤ x₄ →
      t ∉ U ∧ vb (ξ t) ∈ Icc 0 c ∧ 0 < 1 - vb (ξ t) ^ 2)
    (hHigh : ∀ t ∈ V, x₄ < ξ t → vb (ξ t) ∈ Icc c 1)
    (hcosCore : ∀ t ∈ V, |nc t| ≤ 1)
    (hMotion : ∀ᵐ t, t ∈ V → HasDerivAt ξ (deriv ξ t) t ∧
      |(1 - vb (ξ t) ^ 2) * deriv ξ t - (nc t - v t * vb (ξ t))| ≤ E)
    (hOuter : ∀ᵐ t, t ∈ U → HasDerivAt r (deriv r t) t ∧
      |deriv r t + v t - n t| ≤ Eouter)
    (hx₀ : x₀ ∈ Icc a b)
    (hG : ∀ y ∈ Icc a b, HasDerivWithinAt G (2 * (1 - vb y)) (Icc a b) y)
    (hvbOverlap : ∀ y ∈ Icc a b, 1 / 2 ≤ vb y)
    (hvbClose : ∀ y ∈ Icc a b, |1 - vb y| ≤ B * α)
    (hOverlap : ∀ t ∈ U ∩ V, ξ t ∈ Icc a b ∧ |G (ξ t) - r t| ≤ 2 * e₀)
    (hbudgetLow : C₀ * c + E ≤ n₀ / 2)
    (hbudgetCore : E / c ≤ n₀ / 2) (hbudgetOuter : Eouter ≤ n₀ / 2)
    (hbudgetPatch : rayPrimitivePatchError Cχ (2 * B ^ 2 * (b - a) + 2)
      B α e₀ (E / c) Eouter ≤ n₀ / 2)
    (hv : AEMeasurable v volume) (hvBound : ∀ᵐ t, |v t| ≤ C₀) :
    ((∃ z, ∀ t ≥ z, t ∉ centers ∧ n₀ ≤ rayGlue χ n nc t) ∧
      n₀ / 2 ≤ liminf (fun T ↦ (∫ t in 0..T, v t) / T) atTop) ∨
    ((∃ z, ∀ t ≤ z, t ∉ centers ∧ rayGlue χ n nc t ≤ -n₀) ∧
      n₀ / 2 ≤ liminf (fun T ↦ (∫ t in 0..(-T), v t) / T) atTop) := by
  let F := fun t ↦ graphRayCorePrimitive vb c x₀ (G x₀) (ξ t)
  let P := rayGlue χ r F
  let N := rayGlue χ n nc
  have hOff {t : ℝ} (ht : x t ≠ 0) : t ∉ centers := by rwa [hcenters]
  have hAxis (t : ℝ) (htW : t ∈ W) (ht : x t ≠ 0) :
      N t = ⟪u t, x t⟫_ℝ / ‖x t‖ := by
    obtain ⟨htU, hcos⟩ := haxisCos t htW ht
    exact (rayGlue_eq_right (hone t (hOff ht) htU).eq_of_nhds).trans hcos
  obtain ⟨hclosed', hJumps⟩ :=
    graph_ray_axis_jumps hx hxc hW haxisCenter hu hunit hAxis hm h₀ hcone hvel
  have hclosed : IsClosed centers := hcenters.symm ▸ hclosed'
  have hcenter (t : ℝ) (ht : t ∈ centers) :=
    hJumps t (by rwa [hcenters] at ht)
  have houterSlope : ∀ᵐ t, t ∈ U → 2 < κ t →
      |n t| ≤ n₀ + Δ → γ ≤ deriv n t := by
    filter_upwards [hOuterSlope] with t ht htU htκ htBand
    obtain ⟨hk, hρ, hd, hρlo, hdk⟩ := ht htU htκ
    have heq : n =ᶠ[𝓝 t] (fun s ↦ ρ s / k s) :=
      Filter.Eventually.mono (hU.mem_nhds htU) fun s hs ↦ hnEq s hs
    rw [heq.deriv_eq]
    exact hOuterMargin.trans (graph_outer_cosine_deriv_lower hk hρ hd hρlo hdk
      (by rwa [← hnEq t htU]) (add_nonneg h₀.le hΔ))
  have hcoreSlope : ∀ᵐ t, t ∈ V → |nc t| ≤ n₀ + Δ → γ ≤ deriv nc t := by
    filter_upwards [ae_graph_ray_core_cosine_slope hηcore hn₀core hwidth hcore]
      with t ht htV htBand
    have heq : nc =ᶠ[𝓝 t] (fun s ↦ rayCoreCosine (p s) (l s)) :=
      Filter.Eventually.mono (hV.mem_nhds htV) fun s hs ↦ hncEq s hs
    rw [heq.deriv_eq]
    exact hcoreMargin.trans (ht htV (by rw [← hncEq t htV]; exact htBand.trans hcoreWidth))
  have hnAC : ∀ x y, x ≤ y → Icc x y ⊆ centersᶜ → AbsolutelyContinuousOnInterval N x y :=
    fun _ _ ↦ rayGlue_absolutelyContinuousOnInterval hclosed.isOpen_compl hU hV
      hcover hχ hn hnc hzero hone
  have hFac : ∀ x y, x ≤ y → Icc x y ⊆ V → AbsolutelyContinuousOnInterval F x y :=
    fun x y hxy hsub ↦ ray_core_primitive_ac hvb hc (hξ x y hxy (hsub.trans hUV))
  have hPac : ∀ x y, x ≤ y → Icc x y ⊆ centersᶜ → AbsolutelyContinuousOnInterval P x y :=
    fun _ _ ↦ rayGlue_absolutelyContinuousOnInterval hclosed.isOpen_compl hU hV
      hcover hχ hr hFac hzero hone
  have hnSlope : ∀ᵐ t, t ∉ centers → |N t| ≤ n₀ → γ - Cχ / α * Δ ≤ deriv N t := by
    apply ae_le_deriv_rayGlue_in_band hclosed.isOpen_compl hU hV
      hcover hχ hn hnc hzero hone hrange hCχ hα hΔ
    · exact hcut.mono fun _ ht hoff huv _ ↦ (ht hoff huv).2
    · exact hcosClose
    · filter_upwards [houterSlope] with t ht _ hu hband
      apply ht hu _ hband
      by_contra! hp
      obtain ⟨seg⟩ := hpacket t hu hp
      exact (not_lt_of_ge hband) (graph_positive_ray_packet_cosine_gt seg hα
        (show κ (t + 0) ≤ 2 by rwa [add_zero]) (fun s ↦ hpositive (t + s)))
    · exact hcoreSlope.mono fun _ ht _ htV ↦ ht htV
  obtain ⟨BF, hBF⟩ := exists_abs_graph_ray_core_primitive_le_on_Icc hvb hc x₀ (G x₀) Xlo Xhi
  have hPbound (t : ℝ) (ht : t ∉ centers) : |P t| ≤ max Br BF := by
    apply abs_rayGlue_le_of_active (hrange t ht)
    · intro hχt
      have htU : t ∈ U := by
        by_contra h
        exact hχt (hone t ht h).eq_of_nhds
      exact (hrBound t htU).trans (le_max_left ..)
    · intro hχt
      have htV : t ∈ V := by
        by_contra h
        exact hχt (hzero t ht h).eq_of_nhds
      exact (hBF (ξ t) ⟨hξlo t ht, hξhi t htV⟩).trans (le_max_right ..)
  have hEsc : ∀ᵐ t, t ∉ centers → ξ t ≤ x₄ →
      (n₀ ≤ N t → n₀ / 2 ≤ deriv ξ t) ∧ (N t ≤ -n₀ → deriv ξ t ≤ -(n₀ / 2)) := by
    filter_upwards [hMotion, hvBound] with t hm hvt ht htlow
    obtain ⟨htU, hvb₀, hW⟩ := hLow t ht htlow
    have htV := (hcover ht).resolve_left htU
    have hNeq : N t = nc t := rayGlue_eq_right (hone t ht htU).eq_of_nhds
    rw [hNeq]
    exact graph_ray_low_core_escape hvb₀ hvt hW (hm htV).2 hbudgetLow h₀
  have hRate : ∀ᵐ t, t ∉ centers → x₄ < ξ t →
      (n₀ ≤ N t → n₀ / 2 ≤ deriv P t + v t) ∧
      (N t ≤ -n₀ → deriv P t + v t ≤ -(n₀ / 2)) := by
    filter_upwards [hMotion, hOuter, hcut] with t hm ho hχd ht hhi
    by_cases htU : t ∈ U
    · by_cases htV : t ∈ V
      · obtain ⟨hdχ, hχb⟩ := hχd ht ⟨htU, htV⟩
        obtain ⟨hdr, hro⟩ := ho htU
        obtain ⟨hdξ, hmo⟩ := hm htV
        obtain ⟨hξt, hrt⟩ := hOverlap t ⟨htU, htV⟩
        have hdF : DifferentiableAt ℝ F t :=
          ((hasDerivAt_graph_ray_core_primitive (x₀ := x₀) (F₀ := G x₀)
            hvb hc (hHigh t htV hhi).1).comp t hdξ).differentiableAt
        exact graph_ray_primitive_patch_overlap_slope (vb := fun s ↦ vb (ξ s))
          h₀ hbudgetPatch hdχ.differentiableAt
          hdF hdr.differentiableAt (hrange t ht) (hvbOverlap (ξ t) hξt) (hvbClose (ξ t) hξt)
          (hcosCore t htV)
          (abs_deriv_graph_ray_core_primitive_add_control_sub_le (x₀ := x₀) (F₀ := G x₀)
            hvb hc (hHigh t htV hhi).1 hdξ hmo) hro hχb
          (abs_graph_ray_core_primitive_sub_outer_le hvb hc hc' hx₀ hξt hG hvbOverlap hvbClose hrt)
      · have hz := hzero t ht htV
        have hPeq : P =ᶠ[𝓝 t] r := hz.mono fun _ hs ↦ rayGlue_eq_left hs
        have hNeq : N t = n t := rayGlue_eq_left hz.eq_of_nhds
        obtain ⟨hlo, hhi⟩ := abs_le.mp ((ho htU).2.trans hbudgetOuter)
        rw [hPeq.deriv_eq, hNeq]
        exact ⟨fun hn ↦ by linarith only [hn, hlo], fun hn ↦ by linarith only [hn, hhi]⟩
    · have htV := (hcover ht).resolve_left htU
      have hz := hone t ht htU
      have hPeq : P =ᶠ[𝓝 t] F := hz.mono fun _ hs ↦ rayGlue_eq_right hs
      have hNeq : N t = nc t := rayGlue_eq_right hz.eq_of_nhds
      obtain ⟨hvb₁, hvb₂⟩ := hHigh t htV hhi
      obtain ⟨hlo, hhi⟩ := abs_le.mp ((abs_deriv_graph_ray_core_primitive_add_control_sub_le
        (x₀ := x₀) (F₀ := G x₀) hvb hc hvb₁ (hm htV).1 (hm htV).2).trans hbudgetCore)
      rw [hPeq.deriv_eq, hNeq]
      have hp := hc.trans_le hvb₁
      refine ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩
      · have hdiv : n₀ ≤ nc t / vb (ξ t) :=
          (le_div_iff₀ hp).mpr ((mul_le_of_le_one_right h₀.le hvb₂).trans hn)
        change n₀ / 2 ≤ deriv F t + v t
        linarith only [hdiv, hlo]
      · have hdiv : nc t / vb (ξ t) ≤ -n₀ :=
          (div_le_iff₀ hp).mpr (hn.trans (by
            have := mul_le_of_le_one_right h₀.le hvb₂
            linarith only [this]))
        change deriv F t + v t ≤ -(n₀ / 2)
        linarith only [hdiv, hhi]
  exact oriented_control_liminf_of_center_jumps h₀ (sub_pos.mpr hγ) hclosed hnAC hnSlope
    (fun z hz ↦ (hcenter z hz).1) (fun z hz ↦ (hcenter z hz).2) hξ hξlo
    (hEsc.mono fun _ h hoff hn he ↦ (h hoff he).1 hn)
    (hEsc.mono fun _ h hoff hn he ↦ (h hoff he).2 hn)
    hPac hPac (fun t ht _ _ ↦ hPbound t ht) (fun t ht _ _ ↦ hPbound t ht)
    (hRate.mono fun _ h hoff hn he ↦ (h hoff he).1 hn)
    (hRate.mono fun _ h hoff hn he ↦ (h hoff he).2 hn) hv hvBound

end NLW
