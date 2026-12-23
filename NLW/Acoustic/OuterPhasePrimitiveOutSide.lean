module

public import NLW.Acoustic.OuterPhasePrimitiveOutgoing
public import NLW.Acoustic.OuterPhaseExpandOutRegion
import all NLW.Acoustic.OuterPhasePrimitiveInward
import all NLW.Acoustic.OuterPhaseExpandOutgoingTerm
import NLW.Angular.OutgoingRoot
import NLW.Acoustic.OuterPhasePrimitiveCut
import NLW.Acoustic.OuterPhasePrimitiveDefect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The outgoing side of (2.11) for the actual histories

Theorem 2. On `-1/4 ≤ κ ≤ 1` the profile is assumed to be near every point a function `g(κ)`, `ε²`
times the primitives of the outgoing waves of the packet charts and an error with small first two
derivatives. In the paper `g` is `(κ - 1) / 2` on the outgoing charts and contains the layer in the
transition, where its second derivative is one-sided. Under these assumptions the description
`OuterPhaseOutgoingAt` holds with any prescribed `η_*`.
-/

public section

noncomputable section

open Filter Function Set Metric
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space
local notation "Seed" => Angles × ℝ × Space

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- The profile of an outgoing wave with its cutoff has bounded first two derivatives, together with
the bounds of its phase, for `-1/2 ≤ κ ≤ 1`. -/
private theorem exists_outgoing_bound (hN' : 2457600 ≤ N) : ∃ K ≥ (0 : ℝ), ∀ (u : H.Index)
    (x : H.OuterPhaseInwardIndex u) (θ : Angles), ∀ κ ∈ Icc (-(1 / 2) : ℝ) 1, ∀ n : UnitSphere,
      ContDiffAt ℝ 2 (outerPhaseExpandOut N Λ ((H.packet u).envelope x.1) ((H.packet u).centers x.1) x.2)
        (κ, u.radius • (n : Space), outerPhaseExpandOutPhase N Λ u.radius u.eps ((H.packet u).centers x.1) θ
          x.2 (0, κ, (n : Space))) ∧
      ContDiffAt ℝ 2 (H.outerPhaseExpandCut u x.1) (u.radius • (n : Space)) ∧
      ContDiffAt ℝ 2 (H.outerPhaseOutgoingProfile u x)
        (κ, u.radius • (n : Space), outerPhaseExpandOutPhase N Λ u.radius u.eps ((H.packet u).centers x.1) θ
          x.2 (0, κ, (n : Space))) ∧
      OuterPhaseTermBound u.radius u.eps K
        (outerPhaseExpandTerm u.radius (H.outerPhaseOutgoingProfile u x))
          (outerPhaseExpandOutPhase N Λ u.radius u.eps ((H.packet u).centers x.1) θ x.2)
            (0, κ, (n : Space)) := by
  have hΛ₁ : 1 ≤ Λ := (by norm_num : 1 ≤ 4).trans hΛ
  obtain ⟨b, hb, hspace⟩ := exists_outerPhaseExpandCut_two
  obtain ⟨B, -, hB⟩ := H.envelope_bound
  obtain ⟨δ, hδ, K₁, hK₁, h⟩ := exists_outerPhaseExpandOutgoing_two hN' hΛ₁ B
  obtain ⟨K₂, hK₂, hterm⟩ := exists_outerPhaseExpandOut_termBound hN' hΛ₁ B
  have hb₀ : 0 ≤ b := zero_le_one.trans hb
  have hfour {x : ℝ} (hx : 0 ≤ x) : x ≤ x * 4 := by linarith only [hx]
  refine ⟨max (4 * (b * 4 * (K₁ * 4))) K₂, le_max_of_le_right hK₂, fun u x θ κ hκ n ↦ ?_⟩
  set lam := (H.packet u).envelope x.1
  set c := (H.packet u).centers x.1
  have hJ : 1 ≤ u.radius := (H.packet u).radius_ge_one
  have ht := hterm lam ((H.packet u).envelope_smooth x.1) ((H.packet u).envelope_range x.1) (hB u x.1) hJ
    u.eps_pos.ne' c θ x.2 κ hκ (n : Space)
  set z := outerPhaseExpandOutPhase N Λ u.radius u.eps c θ x.2 (0, κ, (n : Space))
  let P := ℝ × Space × ℝ
  let p : P := (κ, u.radius • (n : Space), z)
  -- The uncut profile.
  let L : P →L[ℝ] ℝ × (ℝ × ℝ) × ℝ := (ContinuousLinearMap.fst ℝ ℝ (Space × ℝ)).prod
    (((frameProjectionCLM c).comp ((ContinuousLinearMap.fst ℝ Space ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ _))).prod
        ((ContinuousLinearMap.snd ℝ Space ℝ).comp (ContinuousLinearMap.snd ℝ ℝ _)))
  have hL (w : P) : ‖L w‖ ≤ ‖w‖ := by
    change ‖(w.1, frameProjectionCLM c w.2.1, w.2.2)‖ ≤ _
    refine max_le (norm_fst_le w) (max_le ?_ ((norm_snd_le w.2).trans (norm_snd_le w)))
    exact ((frameProjectionCLM c).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (norm_frameProjectionCLM_le_one c)).trans ((norm_fst_le w.2).trans (norm_snd_le w)))
  obtain ⟨v₁, h₁⟩ := h lam ((H.packet u).envelope_smooth x.1) ((H.packet u).envelope_range x.1) (hB u x.1)
    x.2 κ ⟨by linarith only [hκ.1], hκ.2.trans (by linarith only [hδ])⟩
      (frameProjection c (u.radius • (n : Space))) z
  have h₂ : OuterPhaseExpandTwo (K₁ * 4) (outerPhaseExpandOut N Λ lam c x.2) p :=
    OuterPhaseExpandTwo.comp_clm (F := outgoingAngularPrimitive N Λ lam x.2) L hL h₁
  -- The cutoff.
  let L₂ : P →L[ℝ] Space := (ContinuousLinearMap.fst ℝ Space ℝ).comp (ContinuousLinearMap.snd ℝ ℝ _)
  obtain ⟨w₁, w₂⟩ := hspace N Λ hN hΛ aStar d r H u x.1 (u.radius • (n : Space))
  have h₃ : OuterPhaseExpandTwo (b * 4) (fun q : P ↦ H.outerPhaseExpandCut u x.1 q.2.1) p :=
    OuterPhaseExpandTwo.comp_clm (F := H.outerPhaseExpandCut u x.1) L₂
      (fun w ↦ (norm_fst_le w.2).trans (norm_snd_le w)) w₂
  have h₄ : OuterPhaseExpandTwo (4 * (b * 4 * (K₁ * 4))) (H.outerPhaseOutgoingProfile u x) p :=
    h₃.mul h₂ (w₁.trans (hb.trans (hfour hb₀))) (v₁.trans (hfour hK₁))
  refine ⟨h₂.regular, w₂.regular, h₄.regular, ?_⟩
  exact outerPhaseTermBound_of_phase hJ h₄ ht.phase ht.phase_first ht.phase_second

/-- The outgoing waves at a point with `-1/2 ≤ κ ≤ 1`: the waves of `outerPhaseActiveSet` contain
all active ones, with a constant `K` which depends on the history but not on `ε`, on the point or on
the angles, and with the numerical constant `491520³` and `δ = 1`. -/
theorem exists_outerPhaseOutgoing_active (hN' : 2457600 ≤ N) : ∃ K ≥ (0 : ℝ),
    ∀ (u : H.Index) (θ : Angles), ∀ κ ∈ Icc (-(1 / 2) : ℝ) 1, ∀ n : UnitSphere,
      OuterPhaseActiveWaves u.radius u.eps K outerPhaseExpandConst Λ N 1
        (u.eps⁻¹ • seedTaperRates N) (fun x : H.OuterPhaseInwardIndex u ↦ angularTemporal N x.2)
          (fun x κ ↦ -outgoingAngularRoot N Λ x.2 κ) (H.outerPhaseOutgoingProfile u)
            (H.outerPhaseOutgoingPhase u) θ κ n (H.outerPhaseActiveSet u n) := by
  classical
  have hN₁ : 1 ≤ N := hN
  have hΛ₁ : 1 ≤ Λ := (by norm_num : 1 ≤ 4).trans hΛ
  have hΛ₀ : (0 : ℝ) < Λ := by exact_mod_cast (by norm_num : 0 < 4).trans_le hΛ
  have hN₀ : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  obtain ⟨K, hK, hbound⟩ := H.exists_outgoing_bound hN'
  obtain ⟨b, hb, hspace⟩ := exists_outerPhaseExpandCut_two
  refine ⟨max K (25 * (Λ : ℝ) ^ 4), le_max_of_le_left hK, fun u θ κ hκ n ↦ ?_⟩
  have he := u.eps_pos
  have hJ₀ : u.radius ≠ 0 := (zero_lt_one.trans_le (H.packet u).radius_ge_one).ne'
  have hfreq (x : H.OuterPhaseInwardIndex u) (Φ : Profile × ℝ → ℝ) :
      (outerPhaseWaveAt u.radius u.eps Φ (rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ
        (H.outerPhaseOutgoingPhase u x)) (0, κ, (n : Space))).slope = angularTemporal N x.2 ∧
      (outerPhaseWaveAt u.radius u.eps Φ (rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ
        (H.outerPhaseOutgoingPhase u x)) (0, κ, (n : Space))).radial = -outgoingAngularRoot N Λ x.2 κ := by
    rw [H.outerPhaseOutgoingPhase_slice hN₁ u x θ]
    have h₁ := (outerPhaseExpandOutPhase_deriv (N := N) (Λ := Λ) (J := u.radius) (ε := u.eps)
      (c := (H.packet u).centers x.1) (i := x.2) hN₁ hΛ₁ he.ne' hJ₀ hκ.2 θ (n : Space)).2.1
    have h₃ : frameProjection ((H.packet u).centers x.1) 0 = 0 := by
      rw [← frameProjectionCLM_apply, map_zero]
    constructor
    · have h₂ := h₁ 1 0 0
      rw [smul_zero, h₃] at h₂
      refine h₂.trans ?_
      simp
    · have h₂ := h₁ 0 1 0
      rw [smul_zero, h₃] at h₂
      refine h₂.trans ?_
      simp
  have hbd (x : H.OuterPhaseInwardIndex u) : OuterPhaseTermBound u.radius u.eps (max K (25 * (Λ : ℝ) ^ 4))
      (outerPhaseExpandTerm u.radius (H.outerPhaseOutgoingProfile u x))
        (rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (H.outerPhaseOutgoingPhase u x))
          (0, κ, (n : Space)) := by
    rw [H.outerPhaseOutgoingPhase_slice hN₁ u x θ]
    have h := (hbound u x θ κ hκ n).2.2.2
    have hle {y : ℝ} (hy : 0 ≤ y) : K * y ≤ max K (25 * (Λ : ℝ) ^ 4) * y :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hy
    exact ⟨h.profile, h.phase, h.first.trans (le_max_left _ _),
      fun t s v ↦ (h.slow t s v).trans (hle (by positivity)),
      fun t s v ↦ (h.mixed t s v).trans (hle (by positivity)),
      fun t s t' s' v v' ↦ (h.slow_second t s t' s' v v').trans (hle (by positivity)),
      fun t s v ↦ (h.phase_first t s v).trans (hle (by positivity)),
      fun t s t' s' v v' ↦ (h.phase_second t s t' s' v v').trans (hle (by positivity))⟩
  have hphase (x : H.OuterPhaseInwardIndex u) :
      ContDiffAt ℝ 1 (H.outerPhaseOutgoingPhase u x) (θ, κ, (n : Space)) := by
    have h₁ := (bend_deriv (N := N) (Λ := Λ) (ε := u.eps) (i := x.2) hN₁ hκ.2).1
    have h₂ : ContDiffAt ℝ 1 (fun z : Seed ↦ outerPhaseExpandBend N Λ u.eps x.2 z.2.1)
        (θ, κ, (n : Space)) :=
      ContDiffAt.comp (θ, κ, (n : Space)) (f := fun z : Seed ↦ z.2.1) (h₁.of_le (by norm_num))
        contDiffAt_snd.fst
    exact ((H.contDiff_phase u x).of_le (by simp)).contDiffAt.add h₂
  have hprofile (x : H.OuterPhaseInwardIndex u) : ContDiffAt ℝ 2 (H.outerPhaseOutgoingProfile u x)
      (κ, u.radius • (n : Space), H.outerPhaseOutgoingPhase u x (θ, κ, (n : Space))) := by
    have h₁ : H.outerPhaseOutgoingPhase u x (θ, κ, (n : Space)) =
        outerPhaseExpandOutPhase N Λ u.radius u.eps ((H.packet u).centers x.1) θ x.2 (0, κ, (n : Space)) := by
      rw [← congrFun (H.outerPhaseOutgoingPhase_slice hN₁ u x θ) (0, κ, (n : Space))]
      change _ = H.outerPhaseOutgoingPhase u x ((0 : ℝ) • (u.eps⁻¹ • seedTaperRates N) + θ, κ, (n : Space))
      rw [zero_smul, zero_add]
    rw [h₁]
    exact (hbound u x θ κ hκ n).2.2.1
  refine
    { profile := fun x _ ↦ hprofile x
      phase := fun x _ ↦ hphase x
      bound := fun x _ ↦ hbd x
      waves := ?_
      slope := fun x _ ↦ (hfreq x _).1
      radial := fun x _ ↦ (hfreq x _).2
      frequency := fun x _ ↦ ?_
      slope_lower := fun x _ ↦ ?_
      inactive := fun x hx ↦ ?_ }
  · rcases H.outerPhaseActiveSet_cases u n with ⟨k, hk, hs⟩ | ⟨-, hs⟩
    · rw [hs]
      refine waveSize_chart k (fun i ↦ rfl) (OuterPhaseWaveSize.of_cut
        (outerPhaseExpandOut_waveSize (c := (H.packet u).centers k) hN' hΛ₁ ((H.packet u).envelope_smooth k)
          ((H.packet u).envelope_range k) hJ₀ he.ne' hκ θ (n : Space))
        (a := fun _ ↦ H.outerPhaseExpandCut u k (u.radius • (n : Space)))
        (fun i _ ↦ (hspace N Λ hN hΛ aStar d r H u k _).1) fun i _ ↦ ?_)
      have h₁ := hbound u (k, i) θ κ hκ n
      have h₂ := outerPhaseWaveAt_cut (J := u.radius) (ε := u.eps) (p := (0, κ, (n : Space)))
        (ϑ := outerPhaseExpandOutPhase N Λ u.radius u.eps ((H.packet u).centers k) θ i) h₁.1 h₁.2.1
      rw [H.outerPhaseOutgoingPhase_slice hN₁ u (k, i) θ]
      exact h₂
    · rw [hs]
      have hempty {P : H.OuterPhaseInwardIndex u → Prop} : ∀ x ∈ (∅ : Finset _), P x :=
        fun x hx ↦ absurd hx (Finset.notMem_empty x)
      refine ⟨?_, hempty, hempty, hempty, hempty, hempty⟩
      rw [Finset.card_empty, Nat.cast_zero]
      positivity
  · have hn : angularTemporal N x.2 ≠ 0 :=
      (zero_lt_one.trans_le (angular_temporal_bounds hN₁ x.2).1).ne'
    have hD : 0 < outgoingDiscriminant (angularTemporal N x.2)
        (planarNormSq (angularWaveVector N Λ x.2)) κ := by
      refine zero_lt_one.trans_le (one_le_outgoing_discriminant ?_ hκ.2)
      unfold planarNormSq
      positivity
    refine ⟨(contDiffAt_outgoing_root hn hD).neg, ?_⟩
    have h₁ : deriv (fun κ ↦ -outgoingAngularRoot N Λ x.2 κ) κ =
        -(outgoingAngularRoot N Λ x.2 κ ^ 2 / (angularTemporal N x.2 -
          2 * (κ - 1) * outgoingAngularRoot N Λ x.2 κ)) := (hasDerivAt_outgoing_root hn hD).neg.deriv
    rw [h₁, abs_neg]
    exact (root_le (i := x.2) hN₁ hΛ₁ hκ.2).2.2.trans (le_max_right _ _)
  · have h₁ := (angular_temporal_bounds hN₁ x.2).1
    rw [abs_of_pos (zero_lt_one.trans_le h₁)]
    exact le_trans (by unfold outerPhaseExpandConst; norm_num) h₁
  · have h₁ : 4 * u.packetScale / u.radius < dist (n : Space) ((H.packet u).centers x.1 : Space) :=
      not_le.mp fun h ↦ hx ((H.mem_outerPhaseActiveSet u n x).mpr h)
    filter_upwards [H.cut_eventually_zero u x.1 κ h₁] with q hq z
    change H.outerPhaseExpandCut u x.1 q.2 * _ = 0
    rw [hq, zero_mul]

/-- The outgoing side of (2.11): the description `OuterPhaseOutgoingAt` on `-1/4 ≤ κ ≤ 1`. For every
`0 < η_* ≤ 1 / 2`, every `c ≥ 491520³` and all small `ε`, depending on the history and on `η_*`,
`c`, it holds for a profile `Gc` which on the orbit of the clock through `θ` is near the point the
sum of a function `g(κ)`, of `ε²` times the primitives of the outgoing waves with their cutoffs and
of a profile `E`. With `τ = η_* / (1000 c²)` it is assumed that `|2 g' - 1| ≤ τ`, `|g''| ≤ 1` and `1
+ 2 κ g'' ≥ -τ`, and that `E` has the description without waves with an error `η ≤ τ`. In the
transition `g` contains the layer, and `2 g''` is then at least `-1` up to a small number. The
history has `N ≥ 2457600`. -/
theorem exists_outerPhaseOutgoingAt (hN' : 2457600 ≤ N) {c : ℝ} (hc' : outerPhaseExpandConst ≤ c) :
    ∃ K ≥ (0 : ℝ), ∀ ηs > (0 : ℝ), ηs ≤ 1 / 2 → ∃ δ₀ > (0 : ℝ),
    ∀ u : H.Index, u.eps < δ₀ → ∀ (Gc : Seed → ℝ) (θ : Angles), ∀ κ ∈ Icc (-(1 / 4 : ℝ)) 1, ∀ (n : UnitSphere)
      (g : ℝ → ℝ) (E : Profile → ℝ) (η : ℝ) (w : ℕ → OuterPhaseWave), ContDiffAt ℝ 2 g κ →
        |2 * deriv g κ - 1| ≤ ηs / (1000 * c ^ 2) → |deriv (deriv g) κ| ≤ 1 →
        -(ηs / (1000 * c ^ 2)) ≤ 1 + 2 * κ * deriv (deriv g) κ →
        0 ≤ η → η ≤ ηs / (1000 * c ^ 2) → OuterPhaseLeading u.radius u.eps η 0 0 ∅ w E κ n →
        (rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ Gc =ᶠ[𝓝 (0, κ, (n : Space))] fun q ↦ g q.2.1 +
          ∑ x ∈ H.outerPhaseActiveSet u n, u.eps ^ 2 * outerPhaseProfile
            (outerPhaseExpandTerm u.radius (H.outerPhaseOutgoingProfile u x))
              (rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (H.outerPhaseOutgoingPhase u x)) q + E q) →
        ∃ (s : Finset (H.OuterPhaseInwardIndex u)) (δ g₁ g₂ g₀ η' η₁ η₂ : ℝ), 0 ≤ η' ∧ 0 ≤ η₂ ∧
          OuterPhaseOutgoingAt u.radius u.eps K c Λ N ηs (u.eps⁻¹ • seedTaperRates N)
            (fun x : H.OuterPhaseInwardIndex u ↦ angularTemporal N x.2)
            (fun x κ ↦ -outgoingAngularRoot N Λ x.2 κ) (H.outerPhaseOutgoingProfile u)
              (H.outerPhaseOutgoingPhase u) Gc θ κ n s δ g₁ g₂ g₀ η' η₁ η₂ := by
  classical
  obtain ⟨K, hK, hact⟩ := H.exists_outerPhaseOutgoing_active hN'
  refine ⟨K, hK, fun ηs hηs hηs' ↦ ?_⟩
  have hc₁ : 1 ≤ c := le_trans (by unfold outerPhaseExpandConst; norm_num) hc'
  have hc₀ : 0 < c := one_pos.trans_le hc₁
  have hc₂ : 1 ≤ c ^ 2 := one_le_pow₀ hc₁
  have hΛ₀ : (0 : ℝ) < Λ := by exact_mod_cast (by norm_num : 0 < 4).trans_le hΛ
  have hN₀ : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set τ := ηs / (1000 * c ^ 2) with hτdef
  have hτ : 0 < τ := by positivity
  have hcτ : c ^ 2 * τ = ηs / 1000 := by
    rw [hτdef]
    field_simp
  have hτ₁ : τ ≤ 1 / 2000 := by
    have h := le_mul_of_one_le_left hτ.le hc₂
    linarith only [h, hcτ, hηs']
  let A : ℝ := 8 * N * (c ^ 3 * (Λ : ℝ) ^ 4 * 2 * ((1 + 2 * K) * K))
  let A' : ℝ := 4 * N * (4 * (K + K ^ 2))
  have hA : 0 ≤ A := by positivity
  have hA' : 0 ≤ A' := by positivity
  refine ⟨min 1 (min (ηs / (4 * (A + 1))) (τ / (A' + 1))), by positivity, ?_⟩
  intro u hu Gc θ κ hκ n g E η w hg h₁ h₂ h₃ hη hητ hE hG
  have he := u.eps_pos
  have he₁ : u.eps ≤ 1 := (hu.trans_le (min_le_left _ _)).le
  have hJ : 1 ≤ u.radius := (H.packet u).radius_ge_one
  have e₁ : A * u.eps ≤ ηs / 4 := by
    have h := (hu.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
    rw [le_div_iff₀ (by positivity)] at h
    linarith only [h, he]
  have e₂ : A' * u.eps ≤ τ := by
    have h := (hu.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
    rw [le_div_iff₀ (by positivity)] at h
    linarith only [h, he]
  have hactive := hact u θ κ ⟨by linarith only [hκ.1], hκ.2⟩ n
  set s := H.outerPhaseActiveSet u n
  have hE' := leading_empty hE fun x ↦ outerPhaseWaveAt u.radius u.eps
    (outerPhaseExpandTerm u.radius (H.outerPhaseOutgoingProfile u x))
      (rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (H.outerPhaseOutgoingPhase u x)) (0, κ, (n : Space))
  have hlead := outerPhaseLeading_of_expansion hJ he he₁ hK hg hactive.bound hE' hG
  set η' := (s.card : ℝ) * (4 * u.eps * (K + K ^ 2)) + η with hη'def
  have hη'₀ : 0 ≤ η' := by positivity
  have hη' : η' ≤ 2 * τ := by
    have h := mul_le_mul_of_nonneg_right hactive.waves.card
      (show 0 ≤ 4 * u.eps * (K + K ^ 2) by positivity)
    have h' : 4 * (N : ℝ) * (4 * u.eps * (K + K ^ 2)) = A' * u.eps := by
      simp only [A']
      ring
    linarith only [h, h', e₂, hητ, hη'def]
  refine ⟨s, 1, deriv g κ, deriv (deriv g) κ, 1, η', 5 * τ, τ, hη'₀, hτ.le,
    hactive.mono_const (by unfold outerPhaseExpandConst; norm_num) hc' hΛ₀ hN₀ zero_le_one, hlead,
    zero_le_one, one_le_two, ?_, h₃, h₂, by linarith only [hτ₁], ?_⟩
  · have h₄ := hlead.radial_first
    set G₁ := fderiv ℝ (rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ Gc) (0, κ, (n : Space)) (0, 1, 0)
    change |2 * G₁ - 1| ≤ _
    have h₅ : 2 * G₁ - 1 = (2 * deriv g κ - 1) + 2 * (G₁ - deriv g κ) := by ring
    rw [h₅]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_two]
    linarith only [h₁, h₄, hη']
  · have h₄ : 8 * u.eps * N * (c ^ 3 * (Λ : ℝ) ^ 4 * 2 * ((1 + 2 * K) * K)) = A * u.eps := by
      simp only [A]
      ring
    rw [h₄]
    have h₅ : 8 * (5 * τ) * (1 + 8 * c ^ 2 + η') ≤ 40 * τ * (10 * c ^ 2) := by
      have h₆ : 1 + 8 * c ^ 2 + η' ≤ 10 * c ^ 2 := by linarith only [hη', hτ₁, hc₂]
      have h₇ := mul_le_mul_of_nonneg_left h₆ (show 0 ≤ 40 * τ by positivity)
      linarith only [h₇]
    have h₆ : τ ≤ c ^ 2 * τ := le_mul_of_one_le_left hτ.le hc₂
    linarith only [e₁, h₅, h₆, hη', hcτ, hηs]

end SeedTaperHistory

end NLW
