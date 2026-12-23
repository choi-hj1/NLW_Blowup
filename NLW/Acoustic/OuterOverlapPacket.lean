module

public import NLW.Acoustic.OuterOverlapChart
public import NLW.Acoustic.OuterChartRefActual
public import NLW.Acoustic.OuterChartRefPacket
public import NLW.Acoustic.OuterChartDataLayerUniform
import NLW.Acoustic.OuterChartBootMatched
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The chart solution about a packet as a piece of the comparison

Section 4.4, Proposition 4.6, and Section 6.3. Consider an exact outgoing solution on the chart
about a packet which starts from the transition layer, extended to a function on the whole chart and
read on the section. For `ε² R₀ ≤ s ≤ 3 / 2` it satisfies the bounds of one piece of the comparison
at the points of its graphs with slow distance less than `2 D` to the center of the packet, where
`D` is the scale of the packets, under the hypotheses of `exists_outerOverlap_packet`.
-/

public section

open Filter Set
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "MixedLetter" => AcousticMixedLetter

/-- The flat residual at a point depends on the function near the point only. -/
theorem outerOverlap_flatResidual_congr {F : OuterFrame} {ε L : ℝ} {g G : OuterChartPoint → ℝ} {x : OuterChartPoint}
    (h : g =ᶠ[𝓝 x] G) : OuterProfile.flatResidual F ε L g x = OuterProfile.flatResidual F ε L G x := by
  have h₁ : OuterProfile.radialVelocity g =ᶠ[𝓝 x] OuterProfile.radialVelocity G :=
    h.fderiv.mono fun z hz ↦ congrArg (fun T : OuterChartPoint →L[ℝ] ℝ ↦ 2 * T (1, 0)) hz
  have h₂ (V : OuterChartPoint) : graphSecond g x V = graphSecond G x V := by
    unfold graphSecond
    have h₃ : (fun z ↦ fderiv ℝ g z V) =ᶠ[𝓝 x] fun z ↦ fderiv ℝ G z V :=
      h.fderiv.mono fun z hz ↦ congrArg (fun T : OuterChartPoint →L[ℝ] ℝ ↦ T V) hz
    rw [h₃.fderiv_eq]
  unfold OuterProfile.flatResidual flatGraphResidual
  rw [h₁.fderiv_eq, h₁.self_of_nhds, h₂, h₂]

/-- The scaled spatial derivatives of the height of all profiles with the constant `K` have one bound. -/
private theorem exists_slope_bound (N Λ m : ℕ) (K : ℝ) : ∃ A ≥ (0 : ℝ), ∀ {ε : ℝ} {O : OuterProfile}, 0 < ε → ε ≤ 1 →
    OuterChartProfileLE m K ε (ε ^ 2) O (outerChartActualFrame N Λ) → ∀ v, ∀ ζ ∈ outerChartGraphRegion (ε ^ 2),
      |outerDir ((outerChartActualFrame N Λ).Y ε v) O.Q ζ| ≤ A := by
  let Fam := {x : ℝ × OuterProfile // (0 < x.1 ∧ x.1 ≤ 1) ∧
    OuterChartProfileLE m K x.1 (x.1 ^ 2) x.2 (outerChartActualFrame N Λ)}
  have hb := OuterChartProfileLE.bounds (P := Fam) (fun x ↦ x.2.2) fun x ↦ x.2.1
  obtain ⟨B, hB⟩ := hb.frame
  choose A hA₀ hA using fun v : Fin 2 ↦ (hb.Q.dir (V := fun x : Fam ↦ (outerChartActualFrame N Λ).Y x.1.1 v)
    (C := B) fun x j ↦ (hB x j).2 v).bound
  refine ⟨A 0 + A 1, add_nonneg (hA₀ 0) (hA₀ 1), fun {ε O} hε hε₁ h v ζ hζ ↦ ?_⟩
  have h₁ := hA v ⟨(ε, O), ⟨hε, hε₁⟩, h⟩ ζ hζ
  have h₂ : A v ≤ A 0 + A 1 := by
    fin_cases v
    · exact le_add_of_nonneg_right (hA₀ 1)
    · exact le_add_of_nonneg_left (hA₀ 0)
  exact h₁.trans h₂

/-- The slow coordinates of a direction with slow distance less than `2 R` to the center. -/
private theorem radius_lt {R : ℝ} (hR : 0 < R) {z : ℝ × ℝ} (hz : z.1 ^ 2 + z.2 ^ 2 < (2 * R) ^ 2) :
    bootRadius 0 z < 1 + 2 * R := by
  unfold bootRadius
  refine (Real.sqrt_lt' (by positivity)).mpr ?_
  rw [sub_zero]
  change 1 + (z.1 ^ 2 + z.2 ^ 2) < _
  linarith only [hz, hR]

/-- The scale `D` of the packets is at least `K` for `ε ≤ K ^ (-256)`, and it is at most `ε⁻¹`. -/
theorem SeedTaperHistory.outerOverlap_scale {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
    {H : SeedTaperHistory hN hΛ aStar d r} (u : H.Index) {K : ℝ} (hK : 0 < K) (hu : u.eps ≤ (K ^ 256)⁻¹) :
    K ≤ u.packetScale ∧ u.packetScale ≤ u.eps⁻¹ := by
  have hε := u.eps_pos
  have hD : 1 ≤ u.packetScale := le_trans (by norm_num) (H.scales u).twenty_le
  have h₁ : u.packetScale ^ 256 = u.eps⁻¹ := by
    rw [SeedTaperIndex.packetScale, ← Real.rpow_natCast, ← Real.rpow_mul hε.le, ← Real.rpow_neg_one]
    norm_num
  constructor
  · refine le_of_pow_le_pow_left₀ (by norm_num : 256 ≠ 0) (by linarith only [hD]) ?_
    rw [h₁]
    exact (le_inv_comm₀ hε (pow_pos hK _)).mp hu
  · rw [← h₁]
    exact le_self_pow₀ hD (by norm_num)

/-- Section 4.4, Proposition 4.6, and Section 6.3, for the chart solutions about the packets of the
actual histories. The order of the constants: the orders `M`, `m` and the constant `K` of the
solutions; the lower bound `Rm` for `R₀ = n + 2`; the constant `C₁` of the chart bounds; the
exponent `q` of the polynomial bounds and the accuracy `A`; then `Nj` and `ε₀`. They do not depend
on the history.

Let `ε < ε₀` and `J ≥ ε ^ (-Nj)`, and let the height be smooth and periodic and, over the sphere for
`ε² R₀ < t < 3 / 2`, the graph height with some correction `e`. Let `G` be an exact solution from the
transition layer `D` on the chart about the packet `l`, in the sense of `OuterChartLayerSolution`, with
initial radius `5 D / 2 - 2` and a reach constant between `0` and `K`. Let `g` be a function on the
chart which for radius coordinates at most `1 + 2 D` is equal to `G` near the graphs and satisfies
`OuterChartRefSolution` with `C₁`, `M` and `q`. In `5 D / 2` and `2 D` the letter `D` is the scale of the
packets. Then the following holds for `ε² R₀ ≤ t ≤ 3 / 2` and all directions with slow distance less than
`2 D` to the center of the packet. The function `g` read on the section satisfies `OuterOverlapSide`
with `Λ = 9 C₁ / 2` and residual at most `ε ^ A`, and the graphs satisfy `OuterOverlapGraph` with it. Its
words through order `M + 2` on the graphs are at most `ε ^ (-(q + 1))`. Its value and its velocity on the
graphs are those of `G`. -/
theorem exists_outerOverlap_packet {N Λ : ℕ} (hNl : 2457600 ≤ N) {hΛ : 4 ≤ Λ} (M m : ℕ) (K : ℝ) : ∃ Rm ≥ (1 : ℝ),
    ∀ n, Rm ≤ outerChartStart n → ∀ {C₁ : ℝ}, 0 ≤ C₁ → ∀ q A : ℕ, ∃ Nj : ℕ, ∃ ε₀ > (0 : ℝ),
      ∀ {hN : 0 < N} {aStar d : ℝ} {r : ℕ} {H : SeedTaperHistory hN hΛ aStar d r} {T : SeedTaperTraces H.family.atlas}
        {J₀ : ℕ} (D : OuterChartLayer T J₀ n) (u : H.Index) (l : Fin (H.packet u).count), u.eps < ε₀ →
      ∀ {ℓ J η C Q : ℝ} {O : OuterProfile} {Gout G : OuterChartPoint → ℝ} {w₀ g₀ : InwardTraceParameters → ℝ}
        {W : Set OuterChartPoint} {w : OuterChartPoint → ℝ} {p : Fin 2 → OuterChartPoint → ℝ} {g : OuterChartPoint → ℝ}
        {Hs : Angles × Space → ℝ} (hη : 0 < η) {e height : Phys → ℝ}, u.eps * J = u.radius → (u.eps ^ Nj)⁻¹ ≤ J →
      SeedTaperHistory.OuterExactQuietLink T u Hs → ContDiff ℝ ∞ height → AcousticPhysicalPeriodic height →
      (∀ t ∈ Ioo (u.eps ^ 2 * outerChartStart n) (3 / 2), ∀ (θ : Angles) (y : UnitSphere),
        height (t, (θ, (y : Space))) = outerExactGraphHeight u.eps T.shift
          (outerGlobalPrimitive (H.packet u) u.eps η hη) Hs e (t, (θ, (y : Space)))) →
      0 ≤ C → C ≤ K → OuterChartLayerSolution N Λ (outerChartPacketEnvelope H.family) ℓ m D ⟨u, .inl l⟩
        (15 / 4 * u.packetScale) K C Q (5 / 2 * u.packetScale - 2) 0 O Gout G w₀ g₀ W w p →
      (∀ ζ : OuterChartPoint, ζ.1 ∈ Icc (u.eps ^ 2 * outerChartStart n) (3 / 2) →
        bootRadius 0 ζ.2.1 ≤ 1 + 2 * u.packetScale → g =ᶠ[𝓝 (O.graphPoint u.eps ζ)] G ∧
          OuterChartRefSolution u.eps C₁ (2 / 3 * ζ.1) M q O (outerChartActualFrame N Λ) g w p ζ) →
      ∀ t ∈ Icc (u.eps ^ 2 * outerChartStart n) (3 / 2), ∀ (θ : Angles) (y : UnitSphere),
        u.radius * ‖(y : Space) - (H.packet u).centers l‖ < 2 * u.packetScale →
        OuterOverlapSide (u.eps * J) (u.eps ^ 2 * ℓ) (u.eps⁻¹ • outerGlobalClock N) (9 / 2 * C₁) (u.eps ^ A) height
            (fun z ↦ g (outerChartRefMap u.eps (u.eps * J) (outerChartRefFrame ((H.packet u).centers l))
              (outerChartActualFrame N Λ) z)) (t, (θ, (y : Space))) ∧
          OuterOverlapGraph (u.eps * J) (u.eps⁻¹ • outerGlobalClock N) height
            (fun z ↦ g (outerChartRefMap u.eps (u.eps * J) (outerChartRefFrame ((H.packet u).centers l))
              (outerChartActualFrame N Λ) z)) (t, (θ, (y : Space))) ∧
          (∀ v : List MixedLetter, v.length ≤ M + 2 → ‖dampingAmbientWord J
            (fun z ↦ g (outerChartRefMap u.eps (u.eps * J) (outerChartRefFrame ((H.packet u).centers l))
              (outerChartActualFrame N Λ) z)) v (outerExactLift height (t, (θ, (y : Space))))‖ ≤
                (u.eps ^ (q + 1))⁻¹) ∧
          g (outerChartRefMap u.eps (u.eps * J) (outerChartRefFrame ((H.packet u).centers l))
            (outerChartActualFrame N Λ) (outerExactLift height (t, (θ, (y : Space))))) =
              G (O.graphPoint u.eps (outerChartRefMap u.eps (u.eps * J)
                (outerChartRefFrame ((H.packet u).centers l)) (outerChartActualFrame N Λ) (t, (θ, (y : Space))))) ∧
          outerExactModelRate (u.eps * J) height
            (fun z ↦ g (outerChartRefMap u.eps (u.eps * J) (outerChartRefFrame ((H.packet u).centers l))
              (outerChartActualFrame N Λ) z)) (t, (θ, (y : Space))) =
              OuterProfile.radialVelocity G (O.graphPoint u.eps (outerChartRefMap u.eps (u.eps * J)
                (outerChartRefFrame ((H.packet u).centers l)) (outerChartActualFrame N Λ) (t, (θ, (y : Space))))) := by
  obtain ⟨A₁, hA₁, hslope⟩ := exists_slope_bound N Λ m K
  refine ⟨48 * A₁ ^ 2 + 1, le_add_of_nonneg_left (by positivity), fun n hn {C₁} hC₁ q A ↦ ?_⟩
  obtain ⟨Nc, ε₁, hε₁, hmain⟩ := exists_outerOverlap_chart M q A hC₁
  have hR₂ := two_le_outerChartStart n
  have hR₀ : 0 < outerChartStart n := by linarith only [hR₂]
  let K' := 8 * |K| + 7
  have hK' : 0 < K' := by positivity
  refine ⟨Nc + 3, min (min ε₁ (1 / (8 * (A₁ + 1)))) (min (min (K' ^ 256)⁻¹ (1 / (2 * outerChartStart n))) (1 / 2)),
    by positivity, ?_⟩
  intro hN aStar d r H T J₀ D u l hu ℓ J η C Q O Gout G w₀ g₀ W w p g Hs hη e height hJ hJN hHs hh hhp hheight hC hCK
    hsol hg t ht θ y hy
  have hu₁ := hu.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hu₂ := hu.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hu₃ := hu.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hu₄ := hu.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hu₅ := hu.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hε := u.eps_pos
  have hεle := (H.scales u).eps_le_one
  have hr : 1 ≤ u.radius := (H.packet u).radius_ge_one
  obtain ⟨hD, hD'⟩ := SeedTaperHistory.outerOverlap_scale u hK' hu₃.le
  have hD₀ : 0 < u.packetScale := hK'.trans_le hD
  have hJ₁ : 1 ≤ J := by
    have h₁ : 0 < J := by
      by_contra! h
      have := mul_nonpos_of_nonneg_of_nonpos hε.le h
      linarith only [this, hJ, hr]
    have h₂ : u.eps * J ≤ J := mul_le_of_le_one_left h₁.le hεle
    linarith only [h₂, hJ, hr]
  let c := (H.packet u).centers l
  let F := outerChartActualFrame N Λ
  let Ψ := outerChartRefMap u.eps (u.eps * J) (outerChartRefFrame c) F
  let ζ : OuterChartPoint := Ψ (t, (θ, (y : Space)))
  -- The slow coordinates.
  have hpos : ζ.2.1 = frameProjection c ((u.eps * J) • (y : Space)) := by
    change (outerChartRefMap u.eps (u.eps * J) (outerChartRefFrame c) F (t, (θ, (y : Space)))).2.1 = _
    rw [outerChartRefMap_packet]
  have hsq : ζ.2.1.1 ^ 2 + ζ.2.1.2 ^ 2 < (2 * u.packetScale) ^ 2 := by
    rw [hpos]
    refine (outerChartRef_planarNorm_le (u.eps * J) c y).trans_lt ?_
    rw [hJ]
    exact pow_lt_pow_left₀ hy (mul_nonneg (by linarith only [hr]) (norm_nonneg _)) two_ne_zero
  have hrad : bootRadius 0 ζ.2.1 < 1 + 2 * u.packetScale := radius_lt hD₀ hsq
  have hεR : u.eps * outerChartStart n ≤ 1 / 2 := by
    have := (lt_div_iff₀ (by positivity)).mp hu₄
    linarith only [this]
  have hs₀ : u.eps ^ 2 * outerChartStart n ≤ 1 / 2 := by
    calc _ = u.eps * (u.eps * outerChartStart n) := by ring
      _ ≤ 1 * (1 / 2) := mul_le_mul hεle hεR (by positivity) zero_le_one
      _ = _ := one_mul _
  have hε2 : 0 < u.eps ^ 2 := pow_pos hε 2
  have hε2R : u.eps ^ 2 * 2 ≤ u.eps ^ 2 * outerChartStart n := mul_le_mul_of_nonneg_left hR₂ hε2.le
  have hregion : ζ ∈ outerChartGraphRegion (u.eps ^ 2) :=
    ⟨lt_of_lt_of_le (by linarith only [hε2, hε2R]) ht.1, lt_of_le_of_lt ht.2 (by norm_num)⟩
  have hdisk {t' : ℝ} (ht' : t' ∈ Icc (u.eps ^ 2 * outerChartStart n) (3 / 2)) {z : ℝ × ℝ}
      (hz : bootRadius 0 z < 1 + 2 * u.packetScale) :
      z ∈ slowDisk C u.eps (outerChartStart n) (5 / 2 * u.packetScale - 2) 0 t' := by
    have h₃ := outgoingReach_le hC hε (by linarith only [hR₂] : 1 ≤ outerChartStart n) ht'.1 ht'.2
    change bootRadius 0 _ < 5 / 2 * u.packetScale - 2 - outgoingReach C u.eps (outerChartStart n) t'
    have h₄ : C ≤ |K| := hCK.trans (le_abs_self K)
    have h₅ : 8 * |K| + 7 ≤ u.packetScale := hD
    linarith only [hz, h₃, h₄, h₅]
  obtain ⟨hgG, href⟩ := hg ζ ht hrad.le
  have hvel : O.speed F u.eps ζ + w ζ ≤ 3 / 2 := by
    have h₁ : O.speed F u.eps ζ ≤ 5 / 4 := hsol.profile.speed_le ζ hregion
    have h₂ := (abs_le.mp (hsol.small t ht ζ.2 (hdisk ht hrad))).2
    have h₃ : w ζ ≤ 1 / 4 := h₂
    linarith only [h₁, h₃]
  -- Times near `t` in the open interval.
  have hab : u.eps ^ 2 * outerChartStart n < 3 / 2 := by linarith only [hs₀]
  have hfreq : ∃ᶠ τ in 𝓝 t, τ ∈ Ioo (u.eps ^ 2 * outerChartStart n) (3 / 2) := by
    rw [← mem_closure_iff_frequently, closure_Ioo hab.ne]
    exact ht
  have hflat : ∃ᶠ τ in 𝓝 t, OuterChartRefGraph u.eps J (outerChartRefFrame c) F O height τ y ∧
      ∀ᶠ ζ' in 𝓝 ((τ, ζ.2) : OuterChartPoint),
        OuterProfile.flatResidual F u.eps (u.eps ^ 2 * ℓ) g (O.graphPoint u.eps ζ') = 0 := by
    refine hfreq.mono fun τ hτ ↦ ⟨?_, ?_⟩
    · have h₁ := H.outerChartRef_graph hNl hHs l (O := O) hJ (b := 15 / 4 * u.packetScale) (by linarith only [hD₀])
        hsol.height hη e (t := τ) (y := y) ⟨by linarith only [hε2, hε2R, hτ.1], hτ.2⟩ (by linarith only [hy, hD₀])
      have h₂ : ∀ᶠ p : ℝ × UnitSphere in 𝓝 (τ, y), p.1 ∈ Ioo (u.eps ^ 2 * outerChartStart n) (3 / 2) :=
        continuous_fst.continuousAt.eventually (Ioo_mem_nhds hτ.1 hτ.2)
      filter_upwards [h₁, h₂] with p hp hp' θ
      exact (hheight p.1 hp' θ p.2).trans (hp θ)
    · have h₁ : ∀ᶠ ζ' : OuterChartPoint in 𝓝 (τ, ζ.2), ζ'.1 ∈ Ioo (u.eps ^ 2 * outerChartStart n) (3 / 2) :=
        continuous_fst.continuousAt.eventually (Ioo_mem_nhds hτ.1 hτ.2)
      have h₂ : ∀ᶠ ζ' : OuterChartPoint in 𝓝 (τ, ζ.2), bootRadius 0 ζ'.2.1 < 1 + 2 * u.packetScale :=
        ((continuous_bootRadius 0).comp continuous_snd.fst).continuousAt (x := ((τ, ζ.2) : OuterChartPoint))
          |>.eventually (gt_mem_nhds hrad)
      filter_upwards [h₁, h₂] with ζ' h₁ h₂
      have h₃ := (hg ζ' (Ioo_subset_Icc_self h₁) h₂.le).1
      have h₄ := hsol.exact.exact.flat ζ' ⟨h₁, hdisk (Ioo_subset_Icc_self h₁) h₂⟩
      rw [outerOverlap_flatResidual_congr h₃]
      exact h₄
  have hAε : A₁ * u.eps ≤ 1 / 8 := by
    have := (lt_div_iff₀ (by positivity)).mp hu₂
    linarith only [this, hε]
  have hcoord (v : Fin 2) : |⟪outerChartRefFrame c v, (y : Space)⟫_ℝ| ≤ u.eps ^ Nc := by
    have h₁ : |(u.eps * J) * ⟪outerChartRefFrame c v, (y : Space)⟫_ℝ| ≤ 2 * u.packetScale := by
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      refine le_trans ?_ hsq.le
      fin_cases v
      · exact le_add_of_nonneg_right (sq_nonneg _)
      · exact le_add_of_nonneg_left (sq_nonneg _)
    have hJ₀ : 0 < J := zero_lt_one.trans_le hJ₁
    rw [abs_mul, abs_of_pos (mul_pos hε hJ₀)] at h₁
    set X := |⟪outerChartRefFrame c v, (y : Space)⟫_ℝ|
    have h₂ : (u.eps ^ (Nc + 3))⁻¹ * X ≤ J * X := mul_le_mul_of_nonneg_right hJN (abs_nonneg _)
    rw [inv_mul_le_iff₀ (pow_pos hε _)] at h₂
    have h₃ : u.eps * (J * X) ≤ 2 * u.eps⁻¹ := by linarith only [h₁, hD', mul_assoc u.eps J X]
    have h₄ : u.eps ^ 2 * (J * X) ≤ 2 := by
      have := mul_le_mul_of_nonneg_left h₃ hε.le
      calc _ = u.eps * (u.eps * (J * X)) := by ring
        _ ≤ u.eps * (2 * u.eps⁻¹) := this
        _ = 2 := by field_simp
    calc X ≤ u.eps ^ (Nc + 3) * (J * X) := h₂
      _ = u.eps ^ Nc * (u.eps * (u.eps ^ 2 * (J * X))) := by ring
      _ ≤ u.eps ^ Nc * (u.eps * 2) := by gcongr
      _ ≤ u.eps ^ Nc * 1 := mul_le_mul_of_nonneg_left (by linarith only [hu₅]) (pow_nonneg hε.le _)
      _ = _ := mul_one _
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hmain hu₁ (outerChartRef_setting_packet hε hεle hJ₁ N Λ c) hh hhp (le_trans (inv_anti₀ (pow_pos hε _)
    (pow_le_pow_of_le_one hε.le hεle (Nat.le_add_right Nc 3))) hJN) hcoord (D := A₁) (by
      refine le_trans ?_ ht.1
      have h₁ : 48 * A₁ ^ 2 ≤ outerChartStart n := by linarith only [hn]
      calc _ = u.eps ^ 2 * (48 * A₁ ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h₁ hε2.le) hAε href hvel
    (fun v ↦ hslope hε hεle hsol.profile v ζ hregion) hflat
  refine ⟨h₁, h₂, h₃, h₄.trans hgG.self_of_nhds, h₅.trans ?_⟩
  exact congrArg (fun T : OuterChartPoint →L[ℝ] ℝ ↦ 2 * T (1, 0)) hgG.fderiv_eq

end NLW
