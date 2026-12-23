module

public import NLW.Acoustic.OuterSlowGlue
import NLW.Acoustic.OuterSlowCore
import NLW.Acoustic.OuterSlowDelay
import NLW.Acoustic.OuterSlowLongReference
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Lemma 4.7 on the region between the packets

Lemma 4.7 (Section 4.5). For a set `O` of centers the traces `Ri`, `Gi` are given near all disks
about the points of `O` and satisfy (4.34) there. The result is one solution of the slow leading
equation on `ε² R₀ ≤ s ≤ 3 / 2 + ε²` and on the `r`-neighborhood of `O`, with finite joint
regularity up to both ends and the estimates of the lemma. The interval extends beyond the end `3 /
2` of the slab, since the actual graphs reach it only up to a power of `ε`. The size of `O` does not
enter, so `O` may be the whole complement of the packets on the sphere of exponentially large radius
`J`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Word" => List (Fin 3 × Fin 3)

/-- The arc radius of the disks on which the slow solutions are constructed,
for a solution on the `r`-neighborhood. -/
@[expose] noncomputable def outerSlowCap (r : ℝ) : ℝ := 2 * (r + 5 / 2)

/-- The area and curvature conditions on the disks hold for all large radii of
the sphere. -/
theorem exists_outerSlow_radius (R : ℝ) : ∃ J₀ : ℝ, ∀ J ≥ J₀, 4 ≤ J ∧ R + 2 ≤ J / 2 ∧
    (Real.pi / 2) ^ 3 / 24 * (R + 1) ^ 3 ≤ J ^ 2 / 2 := by
  refine ⟨max 4 (max (2 * (R + 2)) (2 * ((Real.pi / 2) ^ 3 / 24 * (R + 1) ^ 3))), fun J hJ => ?_⟩
  have h₁ : 4 ≤ J := (le_max_left _ _).trans hJ
  have h₂ : 2 * (R + 2) ≤ J := ((le_max_left _ _).trans (le_max_right _ _)).trans hJ
  have h₃ : 2 * ((Real.pi / 2) ^ 3 / 24 * (R + 1) ^ 3) ≤ J :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hJ
  have h₄ : J ≤ J ^ 2 := le_self_pow₀ (by linarith only [h₁]) two_ne_zero
  exact ⟨h₁, by linarith only [h₂], by linarith only [h₃, h₄]⟩

/-- The delayed reference satisfies the hypotheses of the disk theorem for `c₀ - 1` and `R₀ - 1`. -/
private theorem delayed_reference {ε Γ c₀ R₀ B : ℝ} {r : ℝ → ℝ} (hε : 0 < ε) (hΓ : 0 < Γ)
    (hR₀ : 2 ≤ R₀) (hB : 0 ≤ B)
    (href : ∀ t ∈ Icc (ε ^ 2 * R₀) (3 / 2 + ε ^ 2),
      3 / 4 ≤ r t ∧ deriv r t = ε ^ 2 * Γ / outgoingSlowA ε c₀ t (r t) ∧
        |r t - 1| + |outgoingSlowA ε c₀ t (r t) - t| ≤
          ε ^ 2 * (4 * B + 9 * Γ + 6 * Γ * Real.log (t / (ε ^ 2 * R₀)))) :
    ∀ t ∈ Icc (ε ^ 2 * (R₀ - 1)) (3 / 2),
      3 / 4 ≤ r (t + ε ^ 2) ∧
      deriv (fun t ↦ r (t + ε ^ 2)) t =
        ε ^ 2 * Γ / outgoingSlowA ε (c₀ - 1) t (r (t + ε ^ 2)) ∧
      |r (t + ε ^ 2) - 1| + |outgoingSlowA ε (c₀ - 1) t (r (t + ε ^ 2)) - t| ≤
        (4 * B + 15 * Γ + 1) * ε ^ 2 * (1 + Real.log (R₀ - 1) +
          Real.log (t / (ε ^ 2 * (R₀ - 1)))) := by
  intro t ht
  have hε₂ : 0 < ε ^ 2 := pow_pos hε 2
  have hR₁ : 1 ≤ R₀ - 1 := by linarith only [hR₀]
  have hR : 0 < R₀ := by linarith only [hR₀]
  have ha : 0 < ε ^ 2 * (R₀ - 1) := mul_pos hε₂ (zero_lt_one.trans_le hR₁)
  have ht₀ : 0 < t := ha.trans_le ht.1
  obtain ⟨h₁, h₂, h₃⟩ := href (t + ε ^ 2) ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
  have hA : outgoingSlowA ε c₀ (t + ε ^ 2) (r (t + ε ^ 2)) =
      outgoingSlowA ε (c₀ - 1) t (r (t + ε ^ 2)) := by
    rw [outgoingSlowA_delay, add_sub_cancel_right]
  rw [hA] at h₂ h₃
  refine ⟨h₁, by rw [deriv_comp_add_const, h₂], ?_⟩
  have hratio : (t + ε ^ 2) / (ε ^ 2 * R₀) ≤ t / (ε ^ 2 * (R₀ - 1)) := by
    rw [div_le_div_iff₀ (by positivity) ha]
    nlinarith only [mul_le_mul_of_nonneg_left ht.1 hε₂.le]
  have hlog := Real.log_le_log (by positivity) hratio
  have hL₁ : 0 ≤ Real.log (t / (ε ^ 2 * (R₀ - 1))) := Real.log_nonneg ((one_le_div ha).mpr ht.1)
  have hL₂ : 0 ≤ Real.log (R₀ - 1) := Real.log_nonneg hR₁
  set L := Real.log (t / (ε ^ 2 * (R₀ - 1)))
  have h₄ : |outgoingSlowA ε (c₀ - 1) t (r (t + ε ^ 2)) - t| ≤
      |outgoingSlowA ε (c₀ - 1) t (r (t + ε ^ 2)) - (t + ε ^ 2)| + ε ^ 2 := by
    have h : outgoingSlowA ε (c₀ - 1) t (r (t + ε ^ 2)) - t =
        (outgoingSlowA ε (c₀ - 1) t (r (t + ε ^ 2)) - (t + ε ^ 2)) + ε ^ 2 := by ring
    calc _ = |(outgoingSlowA ε (c₀ - 1) t (r (t + ε ^ 2)) - (t + ε ^ 2)) + ε ^ 2| := by rw [← h]
      _ ≤ _ := (abs_add_le _ _).trans_eq (by rw [abs_of_pos hε₂])
  have h₅ : 4 * B + 9 * Γ + 6 * Γ * Real.log ((t + ε ^ 2) / (ε ^ 2 * R₀)) + 1 ≤
      (4 * B + 15 * Γ + 1) * (1 + Real.log (R₀ - 1) + L) := by
    have h₆ := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 6 * Γ by positivity)
    have h₇ : 0 ≤ (4 * B + 15 * Γ + 1) * Real.log (R₀ - 1) := by positivity
    have h₈ : 0 ≤ (4 * B + 9 * Γ + 1) * L := by positivity
    linarith only [h₆, h₇, h₈, hΓ]
  have h₆ := mul_le_mul_of_nonneg_left h₅ hε₂.le
  linarith only [h₃, h₄, h₆]

/-- Lemma 4.7 on one disk, with the traces at `s = ε² R₀` and the solution on `[ε² R₀, 3 / 2 + ε²]`.
-/
private theorem eventually_exists_disk {m : ℕ} (hm : 8 ≤ m) {R₀ Γ c₀ M P₀ r : ℝ} (ℓ : ℝ)
    (hΓ : 0 < Γ) (hM : 0 ≤ M) (hP₀ : 0 ≤ P₀) (hr : 0 < r) (hR₀ : 1 ≤ R₀)
    (hmass : 4 * (4 * (|c₀| + Γ * (1 + Real.log R₀)) + 15 * Γ + 1) * (1 + Real.log R₀) ≤ R₀ - 1) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {J : ℝ}, 4 ≤ J →
      outerSlowCap r + 2 ≤ J / 2 → (Real.pi / 2) ^ 3 / 24 * (outerSlowCap r + 1) ^ 3 ≤ J ^ 2 / 2 →
      ∀ (p : UnitSphere) {U : Set Space}, IsOpen U →
      (∀ y : UnitSphere, J * sphericalArc y p < outerSlowCap r + 2 → (y : Space) ∈ U) →
      ∀ (Ri Gi : Space → ℝ), ContDiffOn ℝ ∞ Ri U → ContDiff ℝ ∞ Gi →
      (∀ (y : UnitSphere) (w : Word), J * sphericalArc y p < outerSlowCap r + 2 → w.length ≤ m →
        |scaledAngularWord J w (fun x => Ri x - outgoingSlowTrace ε Γ c₀ R₀) (y : Space)| ≤
          M * ε ^ (2 + 1 / 256 : ℝ) ∧
        |scaledAngularWord J w (fun x =>
          -(J ^ 2)⁻¹ * sphericalLaplaceAt Gi x / 2 - (Γ + 2 * ℓ) * ε ^ 2) (y : Space)| ≤
          M * ε ^ (2 + 1 / 256 : ℝ)) →
      (∀ (y : UnitSphere) (w : Word), J * sphericalArc y p < outerSlowCap r →
        0 < w.length → w.length ≤ m - 3 →
        |scaledAngularWord J w Gi (y : Space)| ≤ P₀ * ε ^ 2 * (ε ^ (-1 / 128 : ℝ)) ^ 2) →
      ∃ V P : ℝ × Space → ℝ,
        OuterSlowSolution ε c₀ ℓ J (ε ^ 2 * R₀) (3 / 2 + ε ^ 2) (m - 4)
          {x | J * sphericalArc x p < outerSlowCap r} Ri Gi V P ∧
        OuterSlowBounds ε Γ c₀ C R₀ J (ε ^ 2 * R₀) (3 / 2 + ε ^ 2) (m - 5)
          {x | J * sphericalArc x p < outerSlowCap r} V P := by
  set B := |c₀| + Γ * (1 + Real.log R₀)
  have hlogR : 0 ≤ Real.log R₀ := Real.log_nonneg hR₀
  have hB : 0 ≤ B := by positivity
  let K := 4 * B + 15 * Γ + 1
  have hK : 0 ≤ K := by positivity
  have hKR : 4 * K ≤ R₀ - 1 := (le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_right hlogR)).trans hmass
  have hR₅ : 4 ≤ R₀ - 1 := by
    have h : 4 * (1 : ℝ) ≤ 4 * K := mul_le_mul_of_nonneg_left (by
      change 1 ≤ 4 * B + 15 * Γ + 1
      linarith only [hB, hΓ]) (by norm_num)
    linarith only [h, hKR]
  have hR₁ : 1 ≤ R₀ - 1 := by linarith only [hR₅]
  have hcap₀ : 0 < outerSlowCap r := by
    unfold outerSlowCap
    linarith only [hr]
  have hmass' : 4 * K * (1 + Real.log (R₀ - 1)) ≤ R₀ - 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)) hmass
    exact Real.log_le_log (by linarith only [hR₁]) (by linarith only)
  obtain ⟨C, hC, hdisk⟩ :=
    eventually_exists_outerSlowDisk_of_reference hm hR₁ hΓ hK hM hcap₀ hmass'
  obtain ⟨Cm, hCm, hmassle⟩ := exists_outerSlowDisk_mass_le (m - 5) hC
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ^ 2 * R₀ < 3 / 2 ∧ ε ^ 2 * Γ < 1 / 8 ∧ ε ^ 2 * 1 < 1 / 16 := by
    have h (c d : ℝ) (hd : 0 < d) : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ^ 2 * c < d := by
      have h : Tendsto (fun ε : ℝ => ε ^ 2 * c) (𝓝[>] 0) (𝓝 (0 ^ 2 * c)) :=
        ((continuous_pow 2).mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact h.eventually_lt_const (by rwa [zero_pow two_ne_zero, zero_mul])
    exact (h R₀ _ (by norm_num)).and ((h Γ _ (by norm_num)).and (h 1 _ (by norm_num)))
  refine ⟨2 ^ (m - 5) * (C + P₀ + 268 + Cm), by positivity, ?_⟩
  filter_upwards [hdisk, hsmall, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (eventually_lt_nhds (zero_lt_one' ℝ))] with ε h ⟨hab, hεΓ, hε16⟩ hε hε₁
  intro J hJ₄ harea hscale p U hU hOU Ri Gi hRi hGi hdata hpot
  have hεpos : 0 < ε := hε
  have hε₂ : 0 < ε ^ 2 := pow_pos hεpos 2
  have hJpos : 0 < J := by linarith only [hJ₄]
  have ha : 0 < ε ^ 2 * (R₀ - 1) := mul_pos hε₂ (by linarith only [hR₁])
  have hab' : ε ^ 2 * (R₀ - 1) < 3 / 2 := by linarith only [hab, hε₂]
  -- The reference beyond the end of the slab.
  obtain ⟨r₀, hr₀, hra, href⟩ := exists_contDiff_outerSlow_long_reference hεpos hΓ hR₀ hε₂
    (by linarith only [hε16]) hab hεΓ.le (by
      change 8 * B + 12 * Γ < R₀
      have : 16 * B + 60 * Γ + 4 ≤ R₀ - 1 := by
        refine le_trans (le_of_eq ?_) hKR
        simp only [K]
        ring
      linarith only [this, hB, hΓ]) (fun t ht => by
      have haR : 0 < ε ^ 2 * R₀ := mul_pos hε₂ (by linarith only [hR₀])
      have hx : 1 ≤ t / (ε ^ 2 * R₀) := (one_le_div haR).mpr ht
      have hl := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hx)
      have hK' : ε ^ 2 * (4 * (4 * B + 15 * Γ)) ≤ ε ^ 2 * R₀ := by
        refine mul_le_mul_of_nonneg_left ?_ hε₂.le
        have h₁ : 4 * (4 * B + 15 * Γ) + 4 = 4 * K := by simp only [K]; ring
        linarith only [h₁, hKR]
      have hxt : ε ^ 2 * R₀ * (t / (ε ^ 2 * R₀)) = t := by field_simp
      have h₁ : 4 * B + 9 * Γ + 6 * Γ * Real.log (t / (ε ^ 2 * R₀)) ≤
          (4 * B + 15 * Γ) * (t / (ε ^ 2 * R₀)) := by
        have h₂ := mul_le_mul_of_nonneg_left hl (show 0 ≤ 6 * Γ by positivity)
        have h₃ := mul_le_mul_of_nonneg_left hx (show 0 ≤ 4 * B + 9 * Γ by positivity)
        linarith only [h₂, h₃, hΓ]
      have h₂ := mul_le_mul_of_nonneg_left h₁ hε₂.le
      have h₃ := mul_le_mul_of_nonneg_right hK' (zero_le_one.trans hx)
      rw [hxt] at h₃
      change ε ^ 2 * (4 * B + 9 * Γ + 6 * Γ * Real.log (t / (ε ^ 2 * R₀))) ≤ t / 4
      linarith only [h₂, h₃])
  have hr₁ : ContDiff ℝ ∞ (fun t => r₀ (t + ε ^ 2)) := hr₀.comp (contDiff_id.add contDiff_const)
  have hstart : ε ^ 2 * (R₀ - 1) + ε ^ 2 = ε ^ 2 * R₀ := by ring
  have hD : IsOpen {x : UnitSphere | J * sphericalArc x p < outerSlowCap r} :=
    isOpen_lt (continuous_const.mul (Real.continuous_arccos.comp
      (continuous_subtypeVal.inner continuous_const))) continuous_const
  obtain ⟨W, G, S₀, hs, hbetter⟩ := h (c₀ := c₀ - 1) hJ₄ harea hscale p hU hOU Ri Gi (Γ + 2 * ℓ) hRi
    hGi.contDiffOn hab' le_rfl (fun t => r₀ (t + ε ^ 2)) hr₁
    (delayed_reference hεpos hΓ (by linarith only [hR₅]) hB href)
    (fun y w hy hw => by
      change |scaledAngularWord J w (fun x => Ri x - r₀ (ε ^ 2 * (R₀ - 1) + ε ^ 2)) (y : Space)| ≤ _ ∧ _
      rw [hstart, hra]
      exact hdata y w hy hw)
  have h4 {t : ℝ} (ht : ε ^ 2 * (R₀ - 1) ≤ t) : 4 * ε ^ 2 ≤ t := by
    have := mul_le_mul_of_nonneg_left hR₅ hε₂.le
    linarith only [this, ht]
  have hvel (t : ℝ) (y : UnitSphere) : outerSlowVelocity (fun t => r₀ (t + ε ^ 2)) W (t, (y : Space)) =
      r₀ (t + ε ^ 2) + W t y := by
    simp only [outerSlowVelocity, sphereNormalize_coe]
  have hsol := hs.solution hm hJpos ha hab' hD hGi rfl (fun _ _ => rfl)
  have hbd := hs.bounds hεpos hε₁.le hC ha hab' hGi hR₁ hP₀ hCm
    (hmassle hs (by omega) hm ha hab' le_rfl (le_mul_of_one_le_right (sq_nonneg _) hR₁) hD)
    (fun y hy w hw hwm => hpot y w hy hw hwm)
  have h₁ := hsol.delay fun t ht y hy => by
    rw [hvel]
    linarith only [(hbetter t ht y hy).1, h4 ht.1]
  have h₂ := hbd.delay hεpos (by positivity) hΓ.le (by linarith only [hR₅]) fun t ht y hy q hq => by
    obtain ⟨-, q', hq', hle⟩ := hbetter t ht y hy
    have hqq : q = q' := by
      refine ((uniqueDiffOn_Icc hab') t ht).eq_deriv _ hq ?_
      exact hq'.congr (fun s _ => hvel s y) (hvel t y)
    have ht₀ : 0 < t := ha.trans_le ht.1
    rw [hqq]
    refine hle.trans ?_
    rw [div_le_div_iff₀ ht₀ (by positivity)]
    have h₃ : 0 ≤ Γ * ε ^ 2 := by positivity
    have h₄ := mul_le_mul_of_nonneg_left (h4 ht.1) h₃
    linarith only [h₄]
  rw [hstart] at h₁ h₂
  exact ⟨_, _, h₁, h₂⟩

/-- Lemma 4.7, on the interval `[ε² R₀, 3 / 2 + ε²]`. The order `m` of the data, `Γ = Γ_* > 0`,
`c₀`, `ℓ` and the constants `M`, `P₀` of the data are fixed first, then `R₀` is large (`hmass`),
then `ε` is small and `J` is large. The hypotheses on the traces are (4.34) with `A_* = Γ_* + 2 ℓ`
through `m` divided rotations, and the bound `O(ε² D₁²)` for the positive derivatives of `Gi`, `D₁ =
ε ^ (-1 / 128)`. The conclusion holds on the `r`-neighborhood of any set `O` of centers. The
constant `C` depends on `m`, `R₀`, `Γ`, `c₀`, `M`, `P₀`, `r` only. -/
theorem eventually_exists_outerSlow_region
    {m : ℕ} (hm : 8 ≤ m) {R₀ Γ c₀ M P₀ r : ℝ} (ℓ : ℝ)
    (hR₀ : 1 ≤ R₀) (hΓ : 0 < Γ) (hM : 0 ≤ M) (hP₀ : 0 ≤ P₀) (hr : 0 < r)
    (hmass : 4 * (4 * (|c₀| + Γ * (1 + Real.log R₀)) + 15 * Γ + 1) * (1 + Real.log R₀) ≤ R₀ - 1) :
    ∃ C ≥ (0 : ℝ), ∃ J₀ : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ^ 2 * R₀ < 3 / 2 ∧ ∀ J ≥ J₀,
      ∀ (O : Set UnitSphere) {U : Set Space}, IsOpen U →
      (∀ p ∈ O, ∀ y : UnitSphere, J * sphericalArc y p < outerSlowCap r + 2 → (y : Space) ∈ U) →
      ∀ (Ri Gi : Space → ℝ), ContDiffOn ℝ ∞ Ri U → ContDiff ℝ ∞ Gi →
      (∀ p ∈ O, ∀ (y : UnitSphere) (w : Word), J * sphericalArc y p < outerSlowCap r + 2 →
        w.length ≤ m →
        |scaledAngularWord J w (fun x => Ri x - outgoingSlowTrace ε Γ c₀ R₀) (y : Space)| ≤
          M * ε ^ (2 + 1 / 256 : ℝ) ∧
        |scaledAngularWord J w (fun x =>
          -(J ^ 2)⁻¹ * sphericalLaplaceAt Gi x / 2 - (Γ + 2 * ℓ) * ε ^ 2) (y : Space)| ≤
          M * ε ^ (2 + 1 / 256 : ℝ)) →
      (∀ p ∈ O, ∀ (y : UnitSphere) (w : Word), J * sphericalArc y p < outerSlowCap r →
        0 < w.length → w.length ≤ m - 3 →
        |scaledAngularWord J w Gi (y : Space)| ≤ P₀ * ε ^ 2 * (ε ^ (-1 / 128 : ℝ)) ^ 2) →
      ∃ V P : ℝ × Space → ℝ,
        OuterSlowSolution ε c₀ ℓ J (ε ^ 2 * R₀) (3 / 2 + ε ^ 2) (m - 4) (outerSlowNear J r O)
          Ri Gi V P ∧
        OuterSlowBounds ε Γ c₀ C R₀ J (ε ^ 2 * R₀) (3 / 2 + ε ^ 2) (m - 5) (outerSlowNear J r O)
          V P := by
  obtain ⟨C, hC, hdisk⟩ := eventually_exists_disk hm ℓ hΓ hM hP₀ hr hR₀ hmass
  obtain ⟨J₀, hJ₀⟩ := exists_outerSlow_radius (outerSlowCap r)
  have hsmall (c d : ℝ) (hd : 0 < d) : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ^ 2 * c < d := by
    have h : Tendsto (fun ε : ℝ => ε ^ 2 * c) (𝓝[>] 0) (𝓝 (0 ^ 2 * c)) :=
      ((continuous_pow 2).mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact h.eventually_lt_const (by rwa [zero_pow two_ne_zero, zero_mul])
  refine ⟨C, hC, J₀, ?_⟩
  filter_upwards [hdisk, hsmall R₀ (3 / 2) (by norm_num), hsmall 1 (1 / 20) (by norm_num),
    self_mem_nhdsWithin] with ε h hab hε20 hε
  refine ⟨hab, fun J hJ O U hU hOU Ri Gi hRi hGi hdata hpot => ?_⟩
  have hεpos : 0 < ε := hε
  obtain ⟨hJ₄, harea, hscale⟩ := hJ₀ J hJ
  have ha : 0 < ε ^ 2 * R₀ := mul_pos (sq_pos_of_pos hεpos) (zero_lt_one.trans_le hR₀)
  exact exists_outerSlow_glue (by omega) ha (by linarith only [hab, sq_nonneg ε])
    (by linarith only [hε20]) (by linarith only [hJ₄]) le_rfl fun p hp =>
      h hJ₄ harea hscale p hU (hOU p hp) Ri Gi hRi hGi (hdata p hp) (hpot p hp)

end NLW
