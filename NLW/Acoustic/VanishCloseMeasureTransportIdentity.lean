module

public import NLW.Acoustic.VanishCloseMeasureTransportLimits

import all NLW.Scalar.WeylPolynomialTests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The transport identity of the limit measures for tests on phase space

(8.13). For a fixed test the finite scale goes to its limit first, for smooth coefficients close to
the limiting ones; then the smooth coefficients converge. This gives the identity with the symbols
of the limiting coefficients for every smooth test, and by approximation in `C¹` for every test of
class `C¹`.

* `measureTransport_identity_smooth`: smooth tests.
* `measureTransport_identity`: tests of class `C¹`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "PS" => ℝ × WeylPhaseAmbient × Space
local notation "WS" => WeylPhaseAmbient × Space
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

variable {outer : ℝ} {L : GraphJoinPlateauLimitSymbols (outer + 1)}

/-- Values and gradients of smooth coefficients at the phases of the torus. -/
theorem AssembleApprox.values {r : ℝ} {P : Fin 3 → WS → ℝ} {g : Fin 3 → Fin 3 → WS → ℝ} {x₀ r₀ : ℝ}
    (h : AssembleApprox L r P g x₀) (hL : VanishCloseMeasureTransportSymbols L r₀) {p : WeylPhaseAmbient}
    (hp : p ∈ weylPhaseTorus) (y : Space) :
    (∀ i, |P i (p, y) - measureTransportDrift L i (p, y)| ≤ x₀) ∧
    (∀ i k, |assembleGrad (P i) k (p, y) - assembleGrad (measureTransportDrift L i) k (p, y)| ≤ x₀) ∧
    (∀ i j, |g i j (p, y) - measureTransportMetric L i j (p, y)| ≤ x₀) ∧
    ∀ i j k, |assembleGrad (g i j) k (p, y) - assembleGrad (measureTransportMetric L i j) k (p, y)| ≤ x₀ := by
  have key {f f' : WS → ℝ} (hf : ContDiff ℝ ∞ f) (hf' : ContDiff ℝ 8 f')
      (hc : ∀ m ≤ 8, ‖iteratedFDeriv ℝ m (fun y ↦ f (p, y) - f' (p, y)) y‖ ≤ x₀) :
      |f (p, y) - f' (p, y)| ≤ x₀ ∧ ∀ k, |assembleGrad f k (p, y) - assembleGrad f' k (p, y)| ≤ x₀ := by
    have h₀ := hc 0 (by norm_num)
    have h₁ := hc 1 (by norm_num)
    rw [norm_iteratedFDeriv_zero] at h₀
    rw [norm_iteratedFDeriv_one] at h₁
    refine ⟨h₀, fun k ↦ ?_⟩
    have hs {f : WS → ℝ} (hf : DifferentiableAt ℝ f (p, y)) : HasFDerivAt (fun y ↦ f (p, y))
        ((fderiv ℝ f (p, y)).comp (ContinuousLinearMap.inr ℝ WeylPhaseAmbient Space)) y :=
      hf.hasFDerivAt.comp y ((hasFDerivAt_const p y).prodMk (hasFDerivAt_id y))
    have hd := ((hs (hf.differentiable (by simp) (p, y))).sub
      (hs (hf'.differentiable (by norm_num) (p, y)))).fderiv
    have hn := (fderiv ℝ (fun y ↦ f (p, y) - f' (p, y)) y).le_opNorm (EuclideanSpace.single k 1)
    have he : ‖(EuclideanSpace.single k (1 : ℝ) : Space)‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 k
    rw [he, mul_one] at hn
    have hn' := hn.trans h₁
    have hd' : fderiv ℝ (fun y ↦ f (p, y) - f' (p, y)) y = _ := hd
    rw [hd'] at hn'
    exact hn'
  refine ⟨fun i ↦ (key (h.drift_smooth i).smooth (hL.drift i) fun m hm ↦ h.drift_close p hp i m hm y).1,
    fun i ↦ (key (h.drift_smooth i).smooth (hL.drift i) fun m hm ↦ h.drift_close p hp i m hm y).2,
    fun i j ↦ (key (h.metric_smooth i j).smooth (hL.metric i j) fun m hm ↦ h.metric_close p hp i j m hm y).1,
    fun i j ↦ (key (h.metric_smooth i j).smooth (hL.metric i j) fun m hm ↦ h.metric_close p hp i j m hm y).2⟩

section Support

variable {G : PS × Space → ℝ} {x : PS × Space}

/-- Off the support of a test the test and its derivative vanish. -/
theorem eq_zero_of_notMem_tsupport (hx : x ∉ tsupport G) : G x = 0 ∧ fderiv ℝ G x = 0 :=
  ⟨image_eq_zero_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport fun h ↦
    hx (tsupport_fderiv_subset ℝ h)⟩

/-- The symbols of the limiting coefficients vanish off the support of the test. -/
theorem measureTransportSymbols_zero (δ c : ℝ) (hx : x ∉ tsupport G) :
    measureTransportFirst L δ c G x = 0 ∧ measureTransportSecond L G x = 0 := by
  obtain ⟨h₀, h₁⟩ := eq_zero_of_notMem_tsupport hx
  unfold measureTransportFirst measureTransportSecond
  rw [h₀, h₁, zero_apply, zero_apply, mul_zero, add_zero]
  exact ⟨rfl, rfl⟩

/-- The symbols of smooth coefficients vanish off the support of the test. -/
theorem assembleSymbols_zero (δ c : ℝ) (Ω : ℝ × ℝ) (P : Fin 3 → WS → ℝ) (g : Fin 3 → Fin 3 → WS → ℝ)
    (hx : x ∉ tsupport G) :
    assembleTimeSymbol δ Ω G x + assembleDriftSymbol P G x + (δ - 2 * c) * G x = 0 ∧
      assembleMetricSymbol g G x = 0 := by
  obtain ⟨h₀, h₁⟩ := eq_zero_of_notMem_tsupport hx
  simp only [assembleTimeSymbol, assembleDriftSymbol, assembleMetricSymbol, assembleProduct, assembleZeta,
    assemblePos, assembleCov, h₀, h₁, zero_apply, mul_zero, Finset.sum_const_zero, sub_zero, add_zero,
    and_self]

theorem tsupport_subset_of_zero {F : PS × Space → ℝ} (h : ∀ x, x ∉ tsupport G → F x = 0) :
    tsupport F ⊆ tsupport G :=
  closure_minimal (fun x hx ↦ by
    by_contra hn
    exact hx (h x hn)) (isClosed_tsupport G)

variable {r : ℝ} (hL : VanishCloseMeasureTransportSymbols L r) (hG : ContDiff ℝ 1 G) (hc : HasCompactSupport G)

include hL hG

theorem continuous_measureTransportFirst (δ c : ℝ) : Continuous (measureTransportFirst L δ c G) :=
  ((hG.continuous_fderiv one_ne_zero).clm_apply (continuous_measureTransportField hL δ)).add
    (continuous_const.mul hG.continuous)

theorem continuous_measureTransportSecond : Continuous (measureTransportSecond L G) :=
  (hG.continuous_fderiv one_ne_zero).clm_apply (continuous_measureTransportHamilton hL)

include hc

/-- The symbols of a test of class `C¹` with compact support are bounded. -/
theorem exists_measureTransport_bound (δ c : ℝ) : ∃ M : ℝ, ∀ x,
    |measureTransportFirst L δ c G x| ≤ M ∧ |measureTransportSecond L G x| ≤ M := by
  obtain ⟨M₁, h₁⟩ := (HasCompactSupport.of_support_subset_isCompact hc.isCompact (fun x hx ↦ by
    by_contra hn
    exact hx (measureTransportSymbols_zero (L := L) δ c hn).1)).exists_bound_of_continuous
      (continuous_measureTransportFirst hL hG δ c)
  obtain ⟨M₂, h₂⟩ := (HasCompactSupport.of_support_subset_isCompact hc.isCompact (fun x hx ↦ by
    by_contra hn
    exact hx (measureTransportSymbols_zero (L := L) δ c hn).2)).exists_bound_of_continuous
      (continuous_measureTransportSecond hL hG)
  exact ⟨max M₁ M₂, fun x ↦ ⟨(h₁ x).trans (le_max_left _ _), (h₂ x).trans (le_max_right _ _)⟩⟩

end Support

section Law

variable {r r' β δ c : ℝ} {ho : 0 < outer} {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {H : ℕ → ℝ → ℝ} {θ : ℕ → ℝ → WeylPhaseAmbient} {v : ℕ → CT → ℂ} {D : ℕ → Fin 3 → CT → ℝ}
  {ν₀ νP νM : Measure (Carrier outer)} [IsFiniteMeasure ν₀] [IsFiniteMeasure νP] [IsFiniteMeasure νM]
  (hL : VanishCloseMeasureTransportSymbols L r) (hr : r + 1 ≤ r') (hβ : 0 < β) (hB : Continuous B)
  (hlim : VanishCloseMeasureTransportLimits ho B β H θ (fun n ↦ assembleDisplacement (H n) (v n))
    (fun n ↦ scalarSpatialFourier (scalarTransport (D n) (v n))) ν₀ νP νM)
  (hbal : VanishCloseAssembleBalances L r' δ c H θ v D)

/-- The two sides of (8.13) for a test on phase space. -/
@[expose] def measureTransportDefect (L : GraphJoinPlateauLimitSymbols (outer + 1)) (δ c : ℝ)
    (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (ν₀ νP νM : Measure (Carrier outer))
    (G : PS × Space → ℝ) : ℝ :=
  -(measureTransportIntegral B 1 (measureTransportFirst L δ c G) νP -
      measureTransportIntegral B 1 (measureTransportFirst L δ c G) νM) +
    2 * Real.pi * measureTransportIntegral B 2 (measureTransportSecond L G) ν₀

private theorem abs_defect_sub_le {a a' b b' d d' ε₁ ε₂ ε₃ : ℝ} (h₁ : |a - a'| ≤ ε₁) (h₂ : |b - b'| ≤ ε₂)
    (h₃ : |d - d'| ≤ ε₃) : |(-(a - b) + 2 * Real.pi * d) - (-(a' - b') + 2 * Real.pi * d')| ≤
      ε₁ + ε₂ + 2 * Real.pi * ε₃ := by
  have he : (-(a - b) + 2 * Real.pi * d) - (-(a' - b') + 2 * Real.pi * d') =
      -(a - a') + (b - b') + 2 * Real.pi * (d - d') := by ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ h₂)) ?_)
  · rwa [abs_neg]
  · rw [abs_mul, abs_of_pos Real.two_pi_pos]
    exact mul_le_mul_of_nonneg_left h₃ Real.two_pi_pos.le

include hL hr hβ hB hlim hbal

/-- (8.13): the identity for smooth tests, with the symbols of the limiting coefficients. -/
theorem measureTransport_identity_smooth {G : PS × Space → ℝ} (hG : AssembleTest G)
    (hGr : tsupport G ⊆ measureTransportRegion ho β) :
    measureTransportDefect L δ c B ν₀ νP νM G = 0 := by
  obtain ⟨C, hC, hbal⟩ := hbal hG
  have hG₁ : ContDiff ℝ 1 G := hG.smooth.of_le (by simp)
  obtain ⟨M, hM⟩ := (hG.compact.fderiv ℝ).exists_bound_of_continuous (hG₁.continuous_fderiv one_ne_zero)
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨ρ, hρ⟩ := hG.compact.isCompact.isBounded.subset_closedBall (0 : PS × Space)
  let ρ' := max ρ 0
  have hρ' : 0 ≤ ρ' := le_max_right _ _
  have hζ (x : PS × Space) (hx : x ∈ tsupport G) : ‖x.1.2.2‖ ≤ ρ' :=
    ((norm_snd_le x.1.2).trans ((norm_snd_le x.1).trans ((norm_fst_le x).trans
      (mem_closedBall_zero_iff.mp (hρ hx))))).trans (le_max_left _ _)
  have hlow {x : PS × Space} (hx : ‖x.1.2.2‖ ≤ β) : x ∉ tsupport G := fun h ↦ (hGr h).1.not_ge hx
  obtain ⟨M', hM'⟩ := exists_measureTransport_bound hL hG₁ hG.compact δ c
  let e₁ := M * (3 + 9 * ρ')
  let e₂ := M * (9 * ρ' + 14 * ρ' ^ 2)
  have he₁ : 0 ≤ e₁ := by positivity
  have he₂ : 0 ≤ e₂ := by positivity
  let A := C + (e₁ / (2 * Real.pi * β) ^ 1 * νP.real univ + e₁ / (2 * Real.pi * β) ^ 1 * νM.real univ +
    2 * Real.pi * (e₂ / (2 * Real.pi * β) ^ 2 * ν₀.real univ))
  -- the estimate for one accuracy
  have key {x₀ : ℝ} (hx₀ : 0 < x₀) (hx₁ : x₀ ≤ 1) :
      |measureTransportDefect L δ c B ν₀ νP νM G| ≤ A * x₀ := by
    obtain ⟨P, g, happ⟩ := hL.exists_assembleApprox hr hx₀
    let F₁ (x : PS × Space) : ℝ :=
      assembleTimeSymbol δ L.Ω G x + assembleDriftSymbol P G x + (δ - 2 * c) * G x
    let F₂ := assembleMetricSymbol g G
    have hF₁ : AssembleTest F₁ :=
      ((hG.timeSymbol δ L.Ω).add (hG.driftSymbol happ.drift_smooth)).add (hG.const_mul _)
    have hF₂ : AssembleTest F₂ := hG.metricSymbol happ.metric_smooth
    have z₁ {x : PS × Space} (hx : x ∉ tsupport G) : F₁ x = 0 := (assembleSymbols_zero δ c L.Ω P g hx).1
    have z₂ {x : PS × Space} (hx : x ∉ tsupport G) : F₂ x = 0 := (assembleSymbols_zero δ c L.Ω P g hx).2
    have s₁ : tsupport F₁ ⊆ measureTransportRegion ho β := (tsupport_subset_of_zero fun x hx ↦ z₁ hx).trans hGr
    have s₂ : tsupport F₂ ⊆ measureTransportRegion ho β := (tsupport_subset_of_zero fun x hx ↦ z₂ hx).trans hGr
    let J := -(measureTransportIntegral B 1 F₁ νP - measureTransportIntegral B 1 F₁ νM) +
      2 * Real.pi * measureTransportIntegral B 2 F₂ ν₀
    -- the limit of the finite-scale sum
    have hJ : |J| ≤ C * x₀ := by
      have h := (hlim.current hF₁ s₁).add ((hlim.position hF₂ s₂).const_mul (2 * Real.pi))
      refine le_of_tendsto (h.congr' ?_).abs (hbal hx₀ hx₁ happ)
      filter_upwards [hlim.integrable hF₁ s₁, hlim.integrable hF₂ s₂] with n i₁ i₂
      rw [← integral_const_mul, ← integral_add i₁.1 (i₂.2.const_mul _)]
      rfl
    -- the smooth coefficients against the limiting ones
    obtain ⟨M₁, h₁⟩ := hF₁.compact.exists_bound_of_continuous hF₁.smooth.continuous
    obtain ⟨M₂, h₂⟩ := hF₂.compact.exists_bound_of_continuous hF₂.smooth.continuous
    let N := max M' (max M₁ M₂)
    have hp (x : Carrier outer) : x.val.1 ∈ weylPhaseTorus := x.property.1
    have c₁ (x : Carrier outer) : |measureTransportFirst L δ c G (measureTransportPoint B x.val) -
        F₁ (measureTransportPoint B x.val)| ≤ e₁ * x₀ := by
      let z := measureTransportPoint B x.val
      by_cases hz : z ∈ tsupport G
      · obtain ⟨v₁, v₂, -, -⟩ := happ.values hL (hp x) x.val.2.1
        have h := abs_driftSymbol_sub_le (G := G) (x := z) hx₀.le (hM z) (hζ z hz)
          (P := measureTransportDrift L) (P' := P) (fun i ↦ by rw [abs_sub_comm]; exact v₁ i)
          (fun i k ↦ by rw [abs_sub_comm]; exact v₂ i k)
        rw [measureTransportFirst_eq]
        have he : assembleTimeSymbol δ L.Ω G z + assembleDriftSymbol (measureTransportDrift L) G z +
            (δ - 2 * c) * G z - F₁ z =
              assembleDriftSymbol (measureTransportDrift L) G z - assembleDriftSymbol P G z := by
          simp only [F₁]
          ring
        change |_ - F₁ z| ≤ _
        rw [he]
        exact h.trans_eq (by simp only [e₁]; ring)
      · change |measureTransportFirst L δ c G z - F₁ z| ≤ _
        rw [(measureTransportSymbols_zero (L := L) δ c hz).1, z₁ hz, sub_zero, abs_zero]
        positivity
    have c₂ (x : Carrier outer) : |measureTransportSecond L G (measureTransportPoint B x.val) -
        F₂ (measureTransportPoint B x.val)| ≤ e₂ * x₀ := by
      let z := measureTransportPoint B x.val
      by_cases hz : z ∈ tsupport G
      · obtain ⟨-, -, v₁, v₂⟩ := happ.values hL (hp x) x.val.2.1
        have h := abs_metricSymbol_sub_le (G := G) (x := z) hx₀.le (hM z) (hζ z hz)
          (g := measureTransportMetric L) (g' := g) (fun i j ↦ by rw [abs_sub_comm]; exact v₁ i j)
          (fun i j k ↦ by rw [abs_sub_comm]; exact v₂ i j k)
        rw [measureTransportSecond_eq]
        exact h.trans_eq (by simp only [e₂]; ring)
      · change |measureTransportSecond L G z - F₂ z| ≤ _
        rw [(measureTransportSymbols_zero (L := L) δ c hz).2, z₂ hz, sub_zero, abs_zero]
        positivity
    have d₁ (ν : Measure (Carrier outer)) [IsFiniteMeasure ν] := abs_faceIntegral_sub_le hB hβ 1 (ν := ν)
      (continuous_measureTransportFirst hL hG₁ δ c) hF₁.smooth.continuous
      (fun x hx ↦ (measureTransportSymbols_zero (L := L) δ c (hlow hx)).1) (fun x hx ↦ z₁ (hlow hx)) (M := N)
      (fun x ↦ (hM' x).1.trans (le_max_left _ _))
      (fun x ↦ (h₁ x).trans ((le_max_left _ _).trans (le_max_right _ _))) (by positivity) c₁
    have d₂ := abs_faceIntegral_sub_le hB hβ 2 (ν := ν₀)
      (continuous_measureTransportSecond hL hG₁) hF₂.smooth.continuous
      (fun x hx ↦ (measureTransportSymbols_zero (L := L) δ c (hlow hx)).2) (fun x hx ↦ z₂ (hlow hx)) (M := N)
      (fun x ↦ (hM' x).2.trans (le_max_left _ _))
      (fun x ↦ (h₂ x).trans ((le_max_right _ _).trans (le_max_right _ _))) (by positivity) c₂
    have h := abs_defect_sub_le (d₁ νP) (d₁ νM) d₂
    have h' := abs_sub_abs_le_abs_sub (measureTransportDefect L δ c B ν₀ νP νM G) J
    have hAe : A * x₀ = C * x₀ + (e₁ * x₀ / (2 * Real.pi * β) ^ 1 * νP.real univ +
        e₁ * x₀ / (2 * Real.pi * β) ^ 1 * νM.real univ +
          2 * Real.pi * (e₂ * x₀ / (2 * Real.pi * β) ^ 2 * ν₀.real univ)) := by
      simp only [A]
      ring
    rw [hAe]
    change |measureTransportDefect L δ c B ν₀ νP νM G - J| ≤ _ at h
    linarith only [h, h', hJ]
  -- the accuracy tends to zero
  have hA : 0 ≤ A := by positivity
  refine abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _))
  let x₀ := min 1 (ε / (A + 1))
  have hx₀ : 0 < x₀ := lt_min one_pos (by positivity)
  refine (key hx₀ (min_le_left _ _)).trans ?_
  rw [zero_add]
  calc A * x₀ ≤ (A + 1) * (ε / (A + 1)) :=
        mul_le_mul (le_add_of_nonneg_right zero_le_one) (min_le_right _ _) hx₀.le (by positivity)
    _ = ε := mul_div_cancel₀ _ (by positivity)

/-- (8.13): the identity for tests of class `C¹` with compact support, with the symbols of the
limiting coefficients. -/
theorem measureTransport_identity {G : PS × Space → ℝ} (hG : ContDiff ℝ 1 G) (hc : HasCompactSupport G)
    (hGr : tsupport G ⊆ measureTransportRegion ho β) :
    measureTransportDefect L δ c B ν₀ νP νM G = 0 := by
  obtain ⟨ρ, hρ₀, hρ⟩ := hc.isCompact.isBounded.subset_ball_lt 0 (0 : PS × Space)
  let U := measureTransportRegion ho β ∩ ball (0 : PS × Space) ρ
  have hU : IsOpen U := (isOpen_measureTransportRegion ho β).inter isOpen_ball
  obtain ⟨C, hC, hsym⟩ := exists_measureTransport_symbol_bound hL δ c
    (isCompact_closedBall (0 : PS × Space) ρ)
  let A := C / (2 * Real.pi * β) ^ 1 * νP.real univ + C / (2 * Real.pi * β) ^ 1 * νM.real univ +
    2 * Real.pi * (C / (2 * Real.pi * β) ^ 2 * ν₀.real univ)
  have hA : 0 ≤ A := by positivity
  obtain ⟨M, hM⟩ := exists_measureTransport_bound hL hG hc δ c
  have hlow {G : PS × Space → ℝ} (h : tsupport G ⊆ measureTransportRegion ho β) {x : PS × Space}
      (hx : ‖x.1.2.2‖ ≤ β) : x ∉ tsupport G := fun h' ↦ (h h').1.not_ge hx
  have key {ε : ℝ} (hε : 0 < ε) : |measureTransportDefect L δ c B ν₀ νP νM G| ≤ A * ε := by
    obtain ⟨G', hs, hc', hsub, happ⟩ := exists_measureTransport_smoothing hG hc hU
      (subset_inter hGr hρ) hε
    have hG' : ContDiff ℝ 1 G' := hs.of_le (by simp)
    have hGr' : tsupport G' ⊆ measureTransportRegion ho β := hsub.trans inter_subset_left
    have ht : AssembleTest G' := ⟨⟨hs, hc'⟩, fun x hx ↦ norm_pos_iff.mp (hβ.trans (hGr' hx).1)⟩
    have h₀ := measureTransport_identity_smooth hL hr hβ hB hlim hbal ht hGr'
    obtain ⟨M', hM'⟩ := exists_measureTransport_bound hL hG' hc' δ c
    have hclose (x : PS × Space) :
        |measureTransportFirst L δ c G x - measureTransportFirst L δ c G' x| ≤ C * ε ∧
          |measureTransportSecond L G x - measureTransportSecond L G' x| ≤ C * ε := by
      by_cases hx : x ∈ closedBall (0 : PS × Space) ρ
      · obtain ⟨h₁, h₂⟩ := hsym G G' ε x hx (happ x).1 (happ x).2
        exact ⟨by rwa [abs_sub_comm], by rwa [abs_sub_comm]⟩
      · have e₁ := measureTransportSymbols_zero (L := L) (G := G) δ c fun h ↦
          hx (ball_subset_closedBall (hρ h))
        have e₂ := measureTransportSymbols_zero (L := L) (G := G') δ c fun h ↦
          hx (ball_subset_closedBall (hsub h).2)
        rw [e₁.1, e₁.2, e₂.1, e₂.2, sub_zero, abs_zero]
        exact ⟨by positivity, by positivity⟩
    have d₁ (ν : Measure (Carrier outer)) [IsFiniteMeasure ν] := abs_faceIntegral_sub_le hB hβ 1 (ν := ν)
      (continuous_measureTransportFirst hL hG δ c) (continuous_measureTransportFirst hL hG' δ c)
      (fun x hx ↦ (measureTransportSymbols_zero (L := L) δ c (hlow hGr hx)).1)
      (fun x hx ↦ (measureTransportSymbols_zero (L := L) δ c (hlow hGr' hx)).1) (M := max M M')
      (fun x ↦ (hM x).1.trans (le_max_left _ _)) (fun x ↦ (hM' x).1.trans (le_max_right _ _))
      (by positivity) fun x ↦ (hclose (measureTransportPoint B x.val)).1
    have d₂ := abs_faceIntegral_sub_le hB hβ 2 (ν := ν₀)
      (continuous_measureTransportSecond hL hG) (continuous_measureTransportSecond hL hG')
      (fun x hx ↦ (measureTransportSymbols_zero (L := L) δ c (hlow hGr hx)).2)
      (fun x hx ↦ (measureTransportSymbols_zero (L := L) δ c (hlow hGr' hx)).2) (M := max M M')
      (fun x ↦ (hM x).2.trans (le_max_left _ _)) (fun x ↦ (hM' x).2.trans (le_max_right _ _))
      (by positivity) fun x ↦ (hclose (measureTransportPoint B x.val)).2
    have h := abs_defect_sub_le (d₁ νP) (d₁ νM) d₂
    change |measureTransportDefect L δ c B ν₀ νP νM G - measureTransportDefect L δ c B ν₀ νP νM G'| ≤ _ at h
    rw [h₀, sub_zero] at h
    exact h.trans_eq (by simp only [A]; ring)
  refine abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _))
  refine (key (ε := ε / (A + 1)) (by positivity)).trans ?_
  rw [zero_add]
  calc A * (ε / (A + 1)) ≤ (A + 1) * (ε / (A + 1)) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
    _ = ε := mul_div_cancel₀ _ (by positivity)

end Law

end NLW
