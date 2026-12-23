module

public import NLW.Acoustic.OuterPhasePrimitiveSides
public import NLW.Acoustic.OuterPhaseExpandConst
public import NLW.Acoustic.OuterPhaseExpandTapered
import NLW.Acoustic.OuterPhasePrimitiveFine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The inward waves of a history as a family

Proposition 3.9 and Theorem 2(P5). The incident waves of all packet charts of a history, with their
radial and spatial cutoffs, form one finite family. Near a point of the sphere only the waves of one
chart are active, since the balls of radius `4 D / J`, `D = d₁`, about the packet centers are
disjoint. The primitive of the family is `outerPhaseInwardPrimitive`. Its terms `-ε κ² (λᵢ / nᵢ)
qᵢ^in` with the cutoffs, and its vanishing for `κ ≥ κ_+ / 2`, are proved in
`OuterPhasePrimitiveSeedSide`.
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

/-- The indices of all inward waves: the packet chart and the direction. -/
abbrev OuterPhaseInwardIndex (u : H.Index) : Type := Fin (H.packet u).count × AngularIndex N

/-- The profile of an inward wave, the potential with its cutoffs. -/
@[expose] def outerPhaseInwardProfile (u : H.Index) (x : H.OuterPhaseInwardIndex u) :
    ℝ × Space × ℝ → ℝ :=
  outerPhaseExpandPacket N Λ ((H.packet u).envelope x.1) (radialCut u.eps) (H.outerPhaseExpandCut u x.1)
    ((H.packet u).centers x.1) x.2

/-- The phase of an inward wave as a function of the time angles, of `κ` and of the direction. -/
@[expose] def outerPhaseInwardPhase (u : H.Index) (x : H.OuterPhaseInwardIndex u) (z : Seed) : ℝ :=
  outerPhaseExpandLinear N Λ u.radius u.eps ((H.packet u).centers x.1) x.2 (0, z.2) +
    outerPhaseExpandConstant N Λ u.eps z.1 x.2

/-- The function `-ε κ² Σ (sᵢ / nᵢ) qᵢ^in` of the history. -/
@[expose] def outerPhaseInwardPrimitive (u : H.Index) : Seed → ℝ :=
  outerPhasePrimitiveSum u.radius u.eps (fun κ ↦ κ ^ 2)
    (fun x : H.OuterPhaseInwardIndex u ↦ angularTemporal N x.2) (fun x _ ↦ -angularRadial N Λ x.2)
      (H.outerPhaseInwardProfile u) (H.outerPhaseInwardPhase u)

/-- The phase on the orbit of the clock. -/
theorem outerPhaseInwardPhase_slice (hN' : 1 ≤ N) (u : H.Index) (x : H.OuterPhaseInwardIndex u)
    (θ : Angles) : rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (H.outerPhaseInwardPhase u x) =
      fun q ↦ outerPhaseExpandLinear N Λ u.radius u.eps ((H.packet u).centers x.1) x.2 q +
        outerPhaseExpandConstant N Λ u.eps θ x.2 := by
  funext q
  have h₁ := outerPhaseExpandLinear_add_constant (N := N) (Λ := Λ) (J := u.radius) (ε := u.eps)
    (c := (H.packet u).centers x.1) (i := x.2) hN' (q.1 • (u.eps⁻¹ • angularTime N) + θ) (0, q.2)
  have h₂ := outerPhaseExpandLinear_add_constant (N := N) (Λ := Λ) (J := u.radius) (ε := u.eps)
    (c := (H.packet u).centers x.1) (i := x.2) hN' θ q
  rw [h₂, seedTaperRates_eq_angularTime]
  refine h₁.trans ?_
  simp only [zero_smul, zero_add]

/-- The phases change by multiples of `2 π` over the periods of the time angles. -/
theorem outerPhaseInwardPhase_periodic (u : H.Index) (x : H.OuterPhaseInwardIndex u) (θ : Angles) (κ : ℝ)
    (y : Space) :
    (∃ k : ℤ, H.outerPhaseInwardPhase u x (θ + (2 * Real.pi, 0), κ, y) =
      H.outerPhaseInwardPhase u x (θ, κ, y) + k * (2 * Real.pi)) ∧
    ∃ k : ℤ, H.outerPhaseInwardPhase u x (θ + (0, 2 * Real.pi), κ, y) =
      H.outerPhaseInwardPhase u x (θ, κ, y) + k * (2 * Real.pi) := by
  refine ⟨⟨(angularLabel N x.2).1, ?_⟩, ⟨(angularLabel N x.2).2, ?_⟩⟩ <;>
  · simp only [outerPhaseInwardPhase, outerPhaseExpandConstant, angularPhase, Prod.fst_add, Prod.snd_add]
    ring

private theorem contDiff_phase (u : H.Index) (x : H.OuterPhaseInwardIndex u) :
    ContDiff ℝ ∞ (H.outerPhaseInwardPhase u x) := by
  have h₁ : ContDiff ℝ ∞ (fun z : Seed ↦ ((0, z.2) : Profile)) := contDiff_const.prodMk contDiff_snd
  have h₂ : ContDiff ℝ ∞ (fun z : Seed ↦ outerPhaseExpandConstant N Λ u.eps z.1 x.2) := by
    unfold outerPhaseExpandConstant angularPhase
    fun_prop
  exact ((outerPhaseExpandLinear N Λ u.radius u.eps ((H.packet u).centers x.1) x.2).contDiff.comp
    h₁).add h₂

/-- The spatial cutoff of a chart vanishes near a point at distance more than `4 D / J` from its
center. -/
private theorem cut_eventually_zero (u : H.Index) (k : Fin (H.packet u).count) {n : UnitSphere} (κ : ℝ)
    (hn : 4 * u.packetScale / u.radius < dist (n : Space) ((H.packet u).centers k : Space)) :
    ∀ᶠ q : ℝ × Space in 𝓝 (κ, u.radius • (n : Space)), H.outerPhaseExpandCut u k q.2 = 0 := by
  have hJ : u.radius ≠ 0 := (zero_lt_one.trans_le (H.packet u).radius_ge_one).ne'
  have hc : ContinuousAt (fun q : ℝ × Space ↦ ‖u.radius⁻¹ • q.2 - ((H.packet u).centers k : Space)‖)
      (κ, u.radius • (n : Space)) := by fun_prop
  have h₁ : 4 * u.packetScale / u.radius <
      ‖u.radius⁻¹ • (u.radius • (n : Space)) - ((H.packet u).centers k : Space)‖ := by
    rwa [inv_smul_smul₀ hJ, ← dist_eq_norm]
  filter_upwards [hc.eventually (lt_mem_nhds h₁)] with q hq
  exact radialCutoff_eq_zero _ _ hq.le

/-- At most one packet center is within `4 D / J` of a point. -/
private theorem center_unique (u : H.Index) {n : UnitSphere} {k k' : Fin (H.packet u).count} (hk : k ≠ k')
    (hn : dist (n : Space) ((H.packet u).centers k : Space) ≤ 4 * u.packetScale / u.radius) :
    4 * u.packetScale / u.radius < dist (n : Space) ((H.packet u).centers k' : Space) := by
  have h₁ : 20 * (u.packetScale / u.radius) ≤ dist ((H.packet u).centers k) ((H.packet u).centers k') :=
    (H.packet u).geometry.outer_separated hk
  have hD : 0 < u.packetScale / u.radius := by
    have h₂ := (H.packet u).taper_pos
    rw [mul_div_assoc] at h₂
    linarith only [h₂]
  have h₂ : dist ((H.packet u).centers k : Space) ((H.packet u).centers k' : Space) ≤
      dist (n : Space) ((H.packet u).centers k : Space) + dist (n : Space) ((H.packet u).centers k' : Space) := by
    rw [dist_comm (n : Space) ((H.packet u).centers k : Space)]
    exact dist_triangle _ _ _
  rw [Subtype.dist_eq] at h₁
  rw [mul_div_assoc] at hn ⊢
  linarith only [h₁, h₂, hn, hD]

/-- A description without waves holds for any index set and any waves. -/
private theorem leading_empty {α β : Type*} {J ε η g₁ g₂ κ : ℝ} {G : Profile → ℝ} {n : UnitSphere}
    {w : α → OuterPhaseWave} (h : OuterPhaseLeading J ε η g₁ g₂ ∅ w G κ n) (w' : β → OuterPhaseWave) :
    OuterPhaseLeading J ε η g₁ g₂ ∅ w' G κ n := by
  refine ⟨h.regular, h.radial_first, fun t v hv ↦ ?_, fun t r t' r' v hv ↦ ?_, fun Y e hY he ↦ ?_⟩
  · simpa only [Finset.sum_empty] using h.slow_first t v hv
  · simpa only [Finset.sum_empty] using h.second t r t' r' v hv
  · simpa only [Finset.sum_empty] using h.hessian Y e hY he

/-- The sizes of the waves of one chart as those of the corresponding part of the family. -/
private theorem waveSize_chart {α β : Type*} [Fintype β] [DecidableEq α] [DecidableEq β] {c Λ' M δ : ℝ}
    {w : β → OuterPhaseWave} {w' : α × β → OuterPhaseWave} (k : α) (hw : ∀ i, w' (k, i) = w i)
    (h : OuterPhaseWaveSize c Λ' M δ Finset.univ w) :
    OuterPhaseWaveSize c Λ' M δ (({k} : Finset α) ×ˢ (Finset.univ : Finset β)) w' := by
  have hmem {P : OuterPhaseWave → Prop} (hP : ∀ i, P (w i)) :
      ∀ x ∈ ({k} : Finset α) ×ˢ (Finset.univ : Finset β), P (w' x) := by
    rintro ⟨k', i⟩ hx
    obtain rfl : k' = k := Finset.mem_singleton.mp (Finset.mem_product.mp hx).1
    rw [hw]
    exact hP i
  refine ⟨?_, hmem (P := fun w ↦ |w.slope| ≤ c) fun i ↦ h.slope i (Finset.mem_univ i),
    hmem (P := fun w ↦ |w.radial| ≤ c * Λ' ^ 2) fun i ↦ h.radial i (Finset.mem_univ i),
    hmem (P := fun w ↦ ‖w.space‖ ≤ c * Λ') fun i ↦ h.space i (Finset.mem_univ i),
    hmem (P := fun w ↦ max |w.first| |w.second| ≤ c * δ / (Λ' ^ (7 / 2 : ℝ) * M))
      fun i ↦ h.amplitude i (Finset.mem_univ i),
    hmem (P := fun w ↦ |w.radial| * max |w.first| |w.second| ≤ c * δ / (Λ' ^ 2 * M))
      fun i ↦ h.velocity i (Finset.mem_univ i)⟩
  rw [Finset.card_product, Finset.card_singleton, one_mul]
  exact h.card

/-- The two frequencies of an inward wave. -/
private theorem wave_frequencies (hN' : 1 ≤ N) (u : H.Index) (x : H.OuterPhaseInwardIndex u) (θ : Angles)
    (Φ : Profile × ℝ → ℝ) (p : Profile) :
    (outerPhaseWaveAt u.radius u.eps Φ (rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ
      (H.outerPhaseInwardPhase u x)) p).slope = angularTemporal N x.2 ∧
    (outerPhaseWaveAt u.radius u.eps Φ (rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ
      (H.outerPhaseInwardPhase u x)) p).radial = -angularRadial N Λ x.2 := by
  have hJ : u.radius ≠ 0 := (zero_lt_one.trans_le (H.packet u).radius_ge_one).ne'
  rw [H.outerPhaseInwardPhase_slice hN' u x θ]
  set L := outerPhaseExpandLinear N Λ u.radius u.eps ((H.packet u).centers x.1) x.2 with hL
  have h₁ : fderiv ℝ (fun q ↦ L q + outerPhaseExpandConstant N Λ u.eps θ x.2) p = L :=
    (L.hasFDerivAt.add_const _).fderiv
  have h₂ (t r : ℝ) := outerPhaseExpandLinear_scaled (N := N) (Λ := Λ) (c := (H.packet u).centers x.1)
    (i := x.2) u.eps_pos.ne' hJ t r 0
  have h₃ : frameProjection ((H.packet u).centers x.1) 0 = 0 := by
    rw [← frameProjectionCLM_apply, map_zero]
  constructor
  · change u.eps * fderiv ℝ (fun q ↦ L q + _) p (1, 0, 0) = _
    have h₄ := h₂ 1 0
    rw [smul_zero, h₃] at h₄
    rw [h₁, hL, h₄]
    simp
  · change u.eps * fderiv ℝ (fun q ↦ L q + _) p (0, 1, 0) = _
    have h₄ := h₂ 0 1
    rw [smul_zero, h₃] at h₄
    rw [h₁, hL, h₄]
    simp

/-- The waves of the charts whose ball of radius `4 D / J` contains the point. -/
@[expose] def outerPhaseActiveSet (u : H.Index) (n : UnitSphere) : Finset (H.OuterPhaseInwardIndex u) := by
  classical
  exact Finset.univ.filter fun x ↦
    dist (n : Space) ((H.packet u).centers x.1 : Space) ≤ 4 * u.packetScale / u.radius

theorem mem_outerPhaseActiveSet (u : H.Index) (n : UnitSphere) (x : H.OuterPhaseInwardIndex u) :
    x ∈ H.outerPhaseActiveSet u n ↔
      dist (n : Space) ((H.packet u).centers x.1 : Space) ≤ 4 * u.packetScale / u.radius := by
  classical
  simp [outerPhaseActiveSet]

/-- The active waves are those of one chart, or there are none. -/
theorem outerPhaseActiveSet_cases (u : H.Index) (n : UnitSphere) :
    (∃ k, dist (n : Space) ((H.packet u).centers k : Space) ≤ 4 * u.packetScale / u.radius ∧
      H.outerPhaseActiveSet u n = ({k} : Finset _) ×ˢ (Finset.univ : Finset (AngularIndex N))) ∨
    ((∀ k, 4 * u.packetScale / u.radius < dist (n : Space) ((H.packet u).centers k : Space)) ∧
      H.outerPhaseActiveSet u n = ∅) := by
  classical
  by_cases hk : ∃ k, dist (n : Space) ((H.packet u).centers k : Space) ≤ 4 * u.packetScale / u.radius
  · obtain ⟨k, hk⟩ := hk
    refine Or.inl ⟨k, hk, ?_⟩
    ext ⟨k', i⟩
    rw [H.mem_outerPhaseActiveSet, Finset.mem_product, Finset.mem_singleton]
    refine ⟨fun h ↦ ⟨?_, Finset.mem_univ i⟩, fun h ↦ ?_⟩
    · by_contra hne
      exact absurd h (not_le.mpr (H.center_unique u (fun h ↦ hne h.symm) hk))
    · obtain rfl : k' = k := h.1
      exact hk
  · refine Or.inr ⟨fun k ↦ not_le.mp fun h ↦ hk ⟨k, h⟩, ?_⟩
    ext x
    rw [H.mem_outerPhaseActiveSet]
    exact ⟨fun h ↦ absurd ⟨x.1, h⟩ hk, fun h ↦ absurd h (Finset.notMem_empty x)⟩

/-- There are at most `4 N` waves in the active set. -/
theorem card_outerPhaseActiveSet_le (u : H.Index) (n : UnitSphere) :
    ((H.outerPhaseActiveSet u n).card : ℝ) ≤ 4 * N := by
  rcases H.outerPhaseActiveSet_cases u n with ⟨k, -, hs⟩ | ⟨-, hs⟩
  · have h : (H.outerPhaseActiveSet u n).card ≤ 4 * N := by
      rw [hs, Finset.card_product, Finset.card_singleton, one_mul, Finset.card_univ, Fintype.card_sum,
        Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      omega
    exact_mod_cast h
  · rw [hs, Finset.card_empty, Nat.cast_zero]
    positivity

/-- Near a point with `κ > 1 - ε^(1/8)` the tapered inward potential is the radial potential, the
leading waves of the active set and a remainder. The remainder has the description without waves
with the error `C ε^(1/2)`, and its derivative in `κ` is at most `C ε^(3/2)`. The constant depends
on the history only. -/
theorem exists_outerPhaseInward_expansion (hN' : 56033280 ≤ N) : ∃ C ≥ (0 : ℝ),
    ∀ (u : H.Index) (θ : Angles) (κ : ℝ), u.start < κ → ∀ n : UnitSphere, ∃ E : Profile → ℝ,
      OuterPhaseLeading u.radius u.eps (C * u.eps ^ (1 / 2 : ℝ)) 0 0 ∅
          (fun _ : ℕ ↦ (⟨0, 0, 0, 0, 0⟩ : OuterPhaseWave)) E κ n ∧
        |fderiv ℝ E (0, κ, (n : Space)) (0, 1, 0)| ≤ C * u.eps ^ (3 / 2 : ℝ) ∧
        rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (H.tapered u) =ᶠ[𝓝 (0, κ, (n : Space))]
          fun q ↦ H.radialPotential u q.2.1 + ∑ x ∈ H.outerPhaseActiveSet u n,
            u.eps ^ 2 * outerPhaseProfile
              (outerPhaseExpandTerm u.radius (H.outerPhaseInwardProfile u x))
                (rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (H.outerPhaseInwardPhase u x)) q + E q := by
  have hN₁ : 1 ≤ N := hN
  obtain ⟨C₁, hC₁, hslow⟩ := H.exists_outerPhaseExpandSlowPart_leading (ι := ℕ)
  obtain ⟨C₂, hC₂, hfast⟩ := H.exists_outerPhaseExpandFastPart_leading (ι := ℕ)
  obtain ⟨C₃, hC₃, hslow'⟩ := H.exists_outerPhaseSlowPart_radial_le
  obtain ⟨C₄, hC₄, hfast'⟩ := H.exists_outerPhaseFastPart_radial_le
  refine ⟨C₁ + C₂ + (C₃ + C₄), by positivity, fun u θ κ hκ n ↦ ?_⟩
  have he := u.eps_pos
  have hpow : 0 ≤ u.eps ^ (1 / 2 : ℝ) := Real.rpow_nonneg he.le _
  have hpow' : 0 ≤ u.eps ^ (3 / 2 : ℝ) := Real.rpow_nonneg he.le _
  let w₀ : ℕ → OuterPhaseWave := fun _ ↦ ⟨0, 0, 0, 0, 0⟩
  obtain ⟨d₁, b₁⟩ := hslow' u κ hκ n
  rcases H.outerPhaseActiveSet_cases u n with ⟨k, hk, hs⟩ | ⟨hk, hs⟩
  · obtain ⟨d₂, b₂⟩ := hfast' u κ hκ n k θ
    refine ⟨fun q ↦ H.outerPhaseExpandSlowPart u q + H.outerPhaseExpandFastPart u k θ q, ?_, ?_, ?_⟩
    · have hE := (hslow u κ hκ n w₀).add (hfast u κ hκ n k θ w₀)
      rw [add_zero] at hE
      refine hE.mono he.le ?_
      have := mul_nonneg (add_nonneg hC₃ hC₄) hpow
      linarith only [this]
    · rw [fderiv_fun_add d₁ d₂, add_apply]
      refine (abs_add_le _ _).trans ((add_le_add b₁ b₂).trans ?_)
      have := mul_nonneg (add_nonneg hC₁ hC₂) hpow'
      linarith only [this]
    · rw [hs]
      refine (H.tapered_slice_eventuallyEq hN' u θ hκ k hk).trans (Eventually.of_forall fun q ↦ ?_)
      simp only [Finset.sum_product, Finset.sum_singleton]
      refine congrArg₂ (· + ·) (congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)) rfl
      rw [H.outerPhaseInwardPhase_slice hN₁ u (k, i) θ]
      rfl
  · refine ⟨H.outerPhaseExpandSlowPart u, ?_, ?_, ?_⟩
    · refine (hslow u κ hκ n w₀).mono he.le (mul_le_mul_of_nonneg_right ?_ hpow)
      linarith only [hC₂, hC₃, hC₄]
    · refine b₁.trans (mul_le_mul_of_nonneg_right ?_ hpow')
      linarith only [hC₁, hC₂, hC₄]
    · rw [hs]
      refine (H.tapered_slice_eventuallyEq_slow u θ hk).trans (Eventually.of_forall fun q ↦ ?_)
      simp only [Finset.sum_empty, add_zero]

/-- The inward waves at a point with `κ > 1 - ε^(1/8)`: the active set contains all active waves,
with a constant `K₂` that depends on the history but not on `ε`, on the point or on the angles. The
number `δ` bounds the exponentials of the waves which are seen at the point. -/
theorem exists_outerPhaseInward_active : ∃ K₂ ≥ (0 : ℝ),
    ∀ (u : H.Index) (θ : Angles) (κ : ℝ), u.start < κ → ∀ n : UnitSphere,
      (∀ x ∈ H.outerPhaseActiveSet u n, OuterPhaseTermBound u.radius u.eps K₂
        (outerPhaseExpandTerm u.radius (H.outerPhaseInwardProfile u x))
          (rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (H.outerPhaseInwardPhase u x))
            (0, κ, (n : Space))) ∧
        ∀ δ ≥ (0 : ℝ), H.OuterPhaseExpandSeen u κ δ n →
          OuterPhaseActiveWaves u.radius u.eps K₂ outerPhaseExpandConst Λ N δ
            (u.eps⁻¹ • seedTaperRates N) (fun x : H.OuterPhaseInwardIndex u ↦ angularTemporal N x.2)
              (fun x _ ↦ -angularRadial N Λ x.2) (H.outerPhaseInwardProfile u)
                (H.outerPhaseInwardPhase u) θ κ n (H.outerPhaseActiveSet u n) := by
  classical
  have hN₁ : 1 ≤ N := hN
  have hΛ₁ : 1 ≤ Λ := (by norm_num : 1 ≤ 4).trans hΛ
  obtain ⟨b, hb, hspace⟩ := exists_outerPhaseExpandCut_two
  obtain ⟨B, -, hB⟩ := H.envelope_bound
  obtain ⟨K₁, hK₁, htwo⟩ := exists_outerPhaseExpandPacket_two N Λ hN₁ hΛ B (zero_le_one.trans hb)
  let K₂ := max K₁ (9 * (Λ : ℝ) ^ 2)
  have hK₂ : 0 ≤ K₂ := hK₁.trans (le_max_left _ _)
  refine ⟨K₂, hK₂, fun u θ κ hκ n ↦ ?_⟩
  have he := u.eps_pos
  have he₁ := (H.scales u).eps_le_one
  have hJ : 1 ≤ u.radius := (H.packet u).radius_ge_one
  have hJ₀ : u.radius ≠ 0 := (zero_lt_one.trans_le hJ).ne'
  have hK : 1 ≤ radialCut u.eps := Real.one_le_rpow_of_pos_of_le_one_of_nonpos he he₁ (by norm_num)
  have ha : 0 ≤ u.start := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (H.start_mem u).1
  have hT (x : H.OuterPhaseInwardIndex u) (Y : Space) (z : ℝ) := htwo ((H.packet u).envelope x.1) u.start
    (radialCut u.eps) (H.outerPhaseExpandCut u x.1) ((H.packet u).centers x.1)
      ((H.packet u).envelope_smooth x.1) ((H.packet u).envelope_range x.1) (hB u x.1) ha (H.quarter u x.1) hK
        (fun Y ↦ ⟨(hspace N Λ hN hΛ aStar d r H u x.1 Y).1.trans hb,
          (hspace N Λ hN hΛ aStar d r H u x.1 Y).2⟩) x.2 κ hκ.le Y z
  have hbound (x : H.OuterPhaseInwardIndex u) : OuterPhaseTermBound u.radius u.eps K₂
      (outerPhaseExpandTerm u.radius (H.outerPhaseInwardProfile u x))
        (rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (H.outerPhaseInwardPhase u x))
          (0, κ, (n : Space)) := by
    rw [H.outerPhaseInwardPhase_slice hN₁ u x θ]
    exact outerPhaseTermBound_of_two hJ (hT x _ _) fun t s v ↦
      abs_outerPhaseExpandLinear_scaled_le hN₁ hΛ₁ he.ne' hJ₀ t s v
  refine ⟨fun x _ ↦ hbound x, fun δ hδ hseen ↦ ?_⟩
  refine
    { profile := fun x _ ↦ (hT x _ _).regular
      phase := fun x _ ↦ ((H.contDiff_phase u x).of_le (by simp)).contDiffAt
      bound := fun x _ ↦ hbound x
      waves := ?_
      slope := fun x _ ↦ (H.wave_frequencies hN₁ u x θ _ _).1
      radial := fun x _ ↦ (H.wave_frequencies hN₁ u x θ _ _).2
      frequency := fun x _ ↦ ⟨contDiffAt_const, by rw [deriv_const, abs_zero]; exact hK₂⟩
      slope_lower := fun x _ ↦ ?_
      inactive := fun x hx ↦ ?_ }
  · rcases H.outerPhaseActiveSet_cases u n with ⟨k, hk, hs⟩ | ⟨-, hs⟩
    · rw [hs]
      have hreg (i : AngularIndex N) : ContDiffAt ℝ 2 (outerPhaseExpandPacket N Λ ((H.packet u).envelope k)
          (radialCut u.eps) (H.outerPhaseExpandCut u k) ((H.packet u).centers k) i)
            (κ, u.radius • (n : Space), outerPhaseExpandLinear N Λ u.radius u.eps ((H.packet u).centers k) i
              (0, κ, (n : Space)) + outerPhaseExpandConstant N Λ u.eps θ i) := (hT (k, i) _ _).regular
      have hsize := (outerPhaseExpandPacket_waveSize (n := n) hN₁ hΛ₁ ((H.packet u).envelope_range k)
        (H.quarter u k) hκ.le hJ₀ he.ne' (hspace N Λ hN hΛ aStar d r H u k _).1
          (outerPhaseExpandConstant N Λ u.eps θ) hreg hδ (hseen k hk)).outerPhaseExpand_mono
              le_outerPhaseExpandConst (by positivity) (Nat.cast_pos.mpr hN) hδ
      refine waveSize_chart k (fun i ↦ ?_) hsize
      rw [H.outerPhaseInwardPhase_slice hN₁ u (k, i) θ]
      rfl
    · rw [hs]
      have hempty {P : H.OuterPhaseInwardIndex u → Prop} : ∀ x ∈ (∅ : Finset _), P x :=
        fun x hx ↦ absurd hx (Finset.notMem_empty x)
      refine ⟨?_, hempty, hempty, hempty, hempty, hempty⟩
      rw [Finset.card_empty, Nat.cast_zero]
      positivity
  · have h₁ := (angular_temporal_bounds hN₁ x.2).1
    rw [abs_of_pos (zero_lt_one.trans_le h₁)]
    exact le_trans (by unfold outerPhaseExpandConst; norm_num) h₁
  · have h₁ : 4 * u.packetScale / u.radius < dist (n : Space) ((H.packet u).centers x.1 : Space) :=
      not_le.mp fun h ↦ hx ((H.mem_outerPhaseActiveSet u n x).mpr h)
    filter_upwards [H.cut_eventually_zero u x.1 κ h₁] with q hq z
    change inwardRadialCutoff (q.1 / radialCut u.eps) * H.outerPhaseExpandCut u x.1 q.2 * _ = 0
    rw [hq, mul_zero, zero_mul]

end SeedTaperHistory

end NLW
