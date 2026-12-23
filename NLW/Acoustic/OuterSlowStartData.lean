module

public import NLW.Acoustic.OuterSlowStartLocal
public import NLW.Acoustic.OuterSlowStartHeat
public import NLW.Angular.OutgoingSlowComparison
import NLW.Acoustic.OuterSlowStartComp
import all NLW.Angular.RoundSlowSelectedTrace
import NLW.Angular.PolarCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # (4.34) for functions of the form of the layer traces

Section 4.5, (4.34). Suppose that near a direction the traces have the form of
`SeedTaperHistory.exists_outerSlowStart_local`. Then the trace of the velocity is the constant of
(4.34) up to `O(ε ^ (2 + 1 / 256))`, and the Laplacian of the trace of the potential in the slow
variables is `-2 A_* ε²` up to the same error, in every fixed number of rotations. The constant
depends on `A`, `ℓ`, the lower bound `lo`, the radius `r`, the constant `c₀`, the bound `K` of the
first slow coefficient and the order, not on the bounds of the remaining functions; only the range
of `ε` depends on these.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Word" => List (Fin 3 × Fin 3)

/-- (4.34) at one direction `y` for traces `Ri`, `Gi` on the sphere of radius `J`, for the radius `r
= s / ε²` of the initial graph: the words through order `m` of the velocity trace and of the
Laplacian of the potential trace minus their constants are at most `M ε ^ (2 + 1 / 256)`, the words
of positive order of the potential trace are at most `P ε² ε ^ (-1 / 64)`, and its value is at most
`1`. -/
structure OuterSlowStartTraces (ε Γ ℓ c₀ r J M P : ℝ) (m : ℕ) (Ri Gi : Space → ℝ) (y : UnitSphere) : Prop where
  velocity : ∀ w : Word, w.length ≤ m →
    |scaledAngularWord J w (fun x ↦ Ri x - outgoingSlowTrace ε Γ c₀ r) y| ≤ M * ε ^ (2 + 1 / 256 : ℝ)
  source : ∀ w : Word, w.length ≤ m →
    |scaledAngularWord J w (fun x ↦ -(J ^ 2)⁻¹ * sphericalLaplaceAt Gi x / 2 - (Γ + 2 * ℓ) * ε ^ 2) y| ≤
      M * ε ^ (2 + 1 / 256 : ℝ)
  word : ∀ w : Word, 0 < w.length → w.length ≤ m →
    |scaledAngularWord J w Gi y| ≤ P * ε ^ 2 * (ε ^ (-1 / 128 : ℝ)) ^ 2
  value : |Gi (y : Space)| ≤ 1

private theorem word_add (J : ℝ) (w : Word) {f g : Space → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (a b : ℝ)
    (x : Space) : scaledAngularWord J w (fun y ↦ a * f y + b * g y) x =
      a * scaledAngularWord J w f x + b * scaledAngularWord J w g x := by
  rw [scaledAngularWord_add' J w (contDiff_const.mul hf) (contDiff_const.mul hg), scaledAngularWord_const_mul J a w hf,
    scaledAngularWord_const_mul J b w hg]

private theorem word_add_le (J : ℝ) (w : Word) {f g : Space → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {a b C : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) {x : Space} (h₁ : |scaledAngularWord J w f x| ≤ C) (h₂ : |scaledAngularWord J w g x| ≤ C) :
    |scaledAngularWord J w (fun y ↦ a * f y + b * g y) x| ≤ (a + b) * C := by
  rw [word_add J w hf hg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)

/-- The words of the Laplacian depend on the values on the sphere near the point only. -/
private theorem source_congr {G F : Space → ℝ} (hG : ContDiff ℝ ∞ G) (hF : ContDiff ℝ ∞ F) {y : UnitSphere}
    (h : ∀ᶠ z : UnitSphere in 𝓝 y, G (z : Space) = F (z : Space)) (J b : ℝ) (w : Word) :
    scaledAngularWord J w (fun x ↦ -(J ^ 2)⁻¹ * sphericalLaplaceAt G x / 2 - b) y =
      scaledAngularWord J w (fun x ↦ -(J ^ 2)⁻¹ * sphericalLaplaceAt F x / 2 - b) y := by
  refine outerSlowStart_word_congr
    (((contDiff_const.mul (contDiff_sphericalLaplaceAt hG)).div_const 2).sub contDiff_const)
    (((contDiff_const.mul (contDiff_sphericalLaplaceAt hF)).div_const 2).sub contDiff_const) ?_ J w
  filter_upwards [h.eventually_nhds] with z hz
  rw [sphericalLaplaceAt_congr (hG.contDiffAt.of_le (by simp)) (hF.contDiffAt.of_le (by simp)) hz]

/-- The bounds of `ε` used below. -/
private theorem exists_small (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) : ∃ ε₁ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ →
    2 * C * ε ^ (1 / 2 : ℝ) ≤ ε ^ (1 / 256 : ℝ) ∧ D * ε ≤ 1 ∧ ε ≤ 1 := by
  have h : Tendsto (fun ε : ℝ ↦ ε ^ (1 / 4 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 (1 / 4 : ℝ) (Or.inr (by norm_num))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [Real.zero_rpow (by norm_num)] at this
  obtain ⟨t, ht, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (h.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * C + 1))))
  have ht₀ : (0 : ℝ) < t := ht
  refine ⟨min (t / 2) (min (1 / (D + 1)) 1), by positivity, fun ε hε hε' ↦ ?_⟩
  have h₁ : ε ≤ 1 := hε'.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h₂ : ε ≤ 1 / (D + 1) := hε'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h₃ : ε ^ (1 / 4 : ℝ) < 1 / (2 * C + 1) := hs ⟨hε, by linarith only [hε'.trans (min_le_left _ _), ht₀]⟩
  refine ⟨?_, ?_, h₁⟩
  · have h₄ : ε ^ (1 / 2 : ℝ) = ε ^ (1 / 4 : ℝ) * ε ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hε]; norm_num
    have h₅ : 0 < ε ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hε _
    have h₆ : 2 * C * ε ^ (1 / 4 : ℝ) ≤ 1 := by
      have := (lt_div_iff₀ (by positivity)).mp h₃
      linarith only [this, h₅]
    calc _ = 2 * C * ε ^ (1 / 4 : ℝ) * ε ^ (1 / 4 : ℝ) := by rw [h₄]; ring
      _ ≤ 1 * ε ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right h₆ h₅.le
      _ ≤ ε ^ (1 / 256 : ℝ) := by
        rw [one_mul]
        exact Real.rpow_le_rpow_of_exponent_ge hε h₁ (by norm_num)
  · have := (le_div_iff₀ (by positivity)).mp h₂
    linarith only [this, hε]

/-- (4.34) from the local form of the traces. The number `Γ = A - 2 ℓ`, the lower bound `lo` of the
values `γ`, the radius `r`, the constant `K` of the first slow coefficient, the constant `c₀` and
the order `m` give `M`. Then the bound `C` of the remaining functions gives the range of `ε`.
Assumed are, at the direction `y` on the sphere of radius `J > 0`: the bounds of the functions `h`
(the first slow coefficient at `κ = 1`) and `v` (its radial derivative); and the form of the smooth
functions `Ri`, `Gi` near `y` on the sphere. -/
theorem exists_outerSlowStart_traces {A ℓ lo : ℝ} (hlo : 0 < lo) (hΓ : lo ≤ A - 2 * ℓ) (r c₀ : ℝ) {K : ℝ} (hK : 0 ≤ K) (m : ℕ) :
    ∃ M ≥ (0 : ℝ), ∀ C ≥ (0 : ℝ), ∃ ε₁ > (0 : ℝ), ∀ {ε J : ℝ}, 0 < ε → ε ≤ ε₁ → 0 < J →
      ∀ {h v Ri Gi : Space → ℝ} {ψ : Fin 4 → Space → ℝ} {y : UnitSphere}, ContDiff ℝ ∞ h → ContDiff ℝ ∞ v → ContDiff ℝ ∞ Ri →
      ContDiff ℝ ∞ Gi → (∀ j, ContDiff ℝ ∞ (ψ j)) →
      (∀ w : Word, w.length ≤ m →
        |scaledAngularWord J w (fun x ↦ -(J ^ 2)⁻¹ * sphericalLaplaceAt h x / 2 - A) y| ≤ K * ε ^ (1 / 256 : ℝ) ∧
        |scaledAngularWord J w (fun x ↦ 2 * v x + A) y| ≤ K * ε ^ (1 / 256 : ℝ) ∧
        |scaledAngularWord J w h y| ≤ K * (ε ^ (-1 / 128 : ℝ)) ^ 2) →
      (∀ j, ∀ w : Word, w.length ≤ m + 2 → |scaledAngularWord J w (ψ j) y| ≤ C) →
      (∀ᶠ z : UnitSphere in 𝓝 y, ∃ γ : ℝ, lo ≤ γ ∧ γ = -(2 * ℓ) - 2 * v z + ε ^ (1 / 2 : ℝ) * ψ 0 z ∧
        Ri z = 1 + ε ^ 2 * (r - c₀ - γ - layerRoot γ r) + ε ^ 3 * ψ 1 z ∧
        Gi z = ε ^ 2 / 2 * (c₀ - r) + ε ^ 2 * (h z + ε ^ (1 / 2 : ℝ) * ψ 2 z) + ε ^ 3 * ψ 3 z) →
      OuterSlowStartTraces ε (A - 2 * ℓ) ℓ c₀ r J M M m Ri Gi y := by
  set Γ := A - 2 * ℓ with hΓe
  obtain ⟨f, hf, hfe⟩ := exists_outerSlowStart_root hlo r
  let K₁ := K + 1 + |Γ|
  have hK₁ : 0 ≤ K₁ := by positivity
  obtain ⟨Cf, hCf, hcomp⟩ := exists_outerSlowStart_comp_le m hf hK₁
  refine ⟨K₁ + Cf + K + 9 / 4, by positivity, fun C hC ↦ ?_⟩
  obtain ⟨ε₁, hε₁, hsmall⟩ := exists_small C (|c₀ - r| + K + 1) hC (by positivity)
  refine ⟨ε₁, hε₁, ?_⟩
  intro ε J hε hε' hJ h v Ri Gi ψ y hh hv hRi hGi hψ hheat hψb hform
  obtain ⟨hs₁, hs₂, hε1⟩ := hsmall ε hε hε'
  set σ := ε ^ (1 / 2 : ℝ) with hσ
  set δ := ε ^ (1 / 256 : ℝ) with hδ
  have hσ₀ : 0 ≤ σ := Real.rpow_nonneg hε.le _
  have hδ₀ : 0 ≤ δ := Real.rpow_nonneg hε.le _
  have hδ₁ : δ ≤ 1 := Real.rpow_le_one hε.le hε1 (by norm_num)
  have hεσ : ε ≤ σ := by
    have := Real.rpow_le_rpow_of_exponent_ge hε hε1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at this
  have hε2 : 0 < ε ^ 2 := pow_pos hε 2
  have hCσ : C * σ ≤ δ := by linarith only [hs₁, mul_nonneg hC hσ₀]
  have hCε : C * ε ≤ δ := (mul_le_mul_of_nonneg_left hεσ hC).trans hCσ
  have hpow : ε ^ (2 + 1 / 256 : ℝ) = ε ^ 2 * δ := by
    rw [Real.rpow_add hε, Real.rpow_ofNat]
  -- The coefficient `Γ`.
  let γ : Space → ℝ := fun x ↦ -(2 * ℓ) - 2 * v x + σ * ψ 0 x
  have hγ : ContDiff ℝ ∞ γ := (contDiff_const.sub (contDiff_const.mul hv)).add (contDiff_const.mul (hψ 0))
  have hv' : ContDiff ℝ ∞ fun x ↦ 2 * v x + A := (contDiff_const.mul hv).add contDiff_const
  have hγw (w : Word) (hw : w.length ≤ m) : |scaledAngularWord J w (fun x ↦ γ x - Γ) y| ≤ K₁ * δ := by
    have h₁ : (fun x ↦ γ x - Γ) = fun x ↦ (-1) * (2 * v x + A) + σ * ψ 0 x := funext fun x ↦ by
      simp only [γ, hΓe]
      ring
    rw [h₁, word_add J w hv' (hψ 0)]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_neg, abs_one, one_mul, abs_of_nonneg hσ₀]
    have h₂ := mul_le_mul_of_nonneg_left (hψb 0 w (by omega)) hσ₀
    have h₃ := (hheat w hw).2.1
    have h₄ : 0 ≤ |Γ| * δ := by positivity
    simp only [K₁]
    linarith only [h₂, h₃, h₄, hCσ]
  have hcw := hcomp hδ₀ hδ₁ hγ (le_add_of_nonneg_left (by positivity) : |Γ| ≤ K₁) hγw
  -- The velocity.
  let V : Space → ℝ := fun x ↦ (-1) * (γ x - Γ) + (-1) * (f (γ x) - f Γ)
  have hγ' : ContDiff ℝ ∞ fun x ↦ γ x - Γ := hγ.sub contDiff_const
  have hfγ : ContDiff ℝ ∞ fun x ↦ f (γ x) - f Γ := (hf.comp hγ).sub contDiff_const
  have hV : ContDiff ℝ ∞ V := (contDiff_const.mul hγ').add (contDiff_const.mul hfγ)
  let eR : Space → ℝ := fun x ↦ ε ^ 3 * ψ 1 x
  let eG : Space → ℝ := fun x ↦ (ε ^ 2 * σ) * ψ 2 x + ε ^ 3 * ψ 3 x
  have heR : ContDiff ℝ ∞ eR := contDiff_const.mul (hψ 1)
  have heG : ContDiff ℝ ∞ eG := (contDiff_const.mul (hψ 2)).add (contDiff_const.mul (hψ 3))
  have hVw (w : Word) (hw : w.length ≤ m) : |scaledAngularWord J w V y| ≤ (K₁ + Cf + K) * δ := by
    rw [word_add J w hγ' hfγ]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_neg, abs_one, one_mul, one_mul]
    have h₁ := hγw w hw
    have h₂ := hcw w hw
    have h₃ : 0 ≤ K * δ := by positivity
    linarith only [h₁, h₂, h₃]
  have h3 : ε ^ 3 = ε ^ 2 * ε := pow_succ ε 2
  have heRw (w : Word) (hw : w.length ≤ m) : |scaledAngularWord J w eR y| ≤ ε ^ 2 * δ := by
    rw [scaledAngularWord_const_mul J _ w (hψ 1), abs_mul, abs_of_pos (pow_pos hε 3), h3, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hε2.le
    exact (mul_le_mul_of_nonneg_left (hψb 1 w (by omega)) hε.le).trans (by linarith only [hCε])
  have heGw (w : Word) (hw : w.length ≤ m + 2) : |scaledAngularWord J w eG y| ≤ ε ^ 2 * δ := by
    refine (word_add_le J w (hψ 2) (hψ 3) (by positivity) (by positivity) (hψb 2 w hw) (hψb 3 w hw)).trans ?_
    rw [h3, ← mul_add, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hε2.le
    have h₁ := mul_le_mul_of_nonneg_right hεσ hC
    linarith only [h₁, hs₁]
  let Rs := outgoingSlowTrace ε Γ c₀ r
  let Gs := ε ^ 2 / 2 * (c₀ - r)
  let Ri' : Space → ℝ := fun x ↦ Rs + ε ^ 2 * V x + eR x
  let Gi' : Space → ℝ := fun x ↦ Gs + ε ^ 2 * h x + eG x
  have hRi' : ContDiff ℝ ∞ Ri' := (contDiff_const.add (contDiff_const.mul hV)).add heR
  have hGi' : ContDiff ℝ ∞ Gi' := (contDiff_const.add (contDiff_const.mul hh)).add heG
  have hRe : ∀ᶠ z : UnitSphere in 𝓝 y, Ri z = Ri' z := by
    filter_upwards [hform] with z hz
    obtain ⟨g, hg₀, hg, hR, -⟩ := hz
    have h₁ : g = γ z := hg
    have h₂ : f g = layerRoot g r := hfe g hg₀
    have h₃ : f Γ = layerRoot Γ r := hfe Γ hΓ
    rw [hR]
    simp only [Ri', V, eR, Rs, outgoingSlowTrace, ← h₁, h₂, h₃]
    ring
  have hGe : ∀ᶠ z : UnitSphere in 𝓝 y, Gi z = Gi' z := by
    filter_upwards [hform] with z hz
    obtain ⟨-, -, -, -, hG⟩ := hz
    rw [hG]
    simp only [Gi', eG, Gs]
    ring
  have key (w : Word) (hw : w.length ≤ m) := round_slow_cutoff_word_bounds_of_trace_errors (ε := ε) (Rstar := Rs) (Gstar := Gs)
    hJ y w hw hV hh heR heG (hVw w hw) (((hheat w hw).1).trans (mul_le_mul_of_nonneg_right
      (by linarith only [hK₁, hCf] : K ≤ K₁ + Cf + K) hδ₀)) (heRw w hw) heGw
  have hge : 1 ≤ (ε ^ (-1 / 128 : ℝ)) ^ 2 :=
    one_le_pow₀ (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε1 (by norm_num))
  refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_, fun w hw₀ hw ↦ ?_, ?_⟩
  · rw [outerSlowStart_word_congr (hRi.sub contDiff_const) (hRi'.sub contDiff_const)
      (hRe.mono fun z hz ↦ by rw [hz]) J w, hpow]
    refine (key w hw).1.trans (le_of_sub_nonneg ?_)
    have : (K₁ + Cf + K + 9 / 4) * (ε ^ 2 * δ) - (ε ^ 2 * ((K₁ + Cf + K) * δ) + ε ^ 2 * δ) = 5 / 4 * (ε ^ 2 * δ) := by ring
    rw [this]
    positivity
  · rw [source_congr hGi hGi' hGe J _ w, hpow, show Γ + 2 * ℓ = A by simp only [hΓe]; ring]
    refine (key w hw).2.trans (le_of_eq ?_)
    ring
  · rw [outerSlowStart_word_congr hGi hGi' hGe J w]
    have h₁ : scaledAngularWord J w Gi' = scaledAngularWord J w fun x ↦ ε ^ 2 * h x + 1 * eG x := by
      rw [← outerSlowStart_word_sub_const J Gs (List.ne_nil_of_length_pos hw₀) Gi']
      refine congrArg _ (funext fun x ↦ ?_)
      simp only [Gi']
      ring
    rw [h₁, word_add J w hh heG]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_one, one_mul, abs_of_pos hε2]
    have h₂ := mul_le_mul_of_nonneg_left (hheat w hw).2.2 hε2.le
    have h₃ := heGw w (by omega)
    have h₄ : ε ^ 2 * δ ≤ ε ^ 2 * (ε ^ (-1 / 128 : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left (hδ₁.trans hge) hε2.le
    have h₅ : 0 ≤ (K₁ + Cf + 5 / 4) * (ε ^ 2 * (ε ^ (-1 / 128 : ℝ)) ^ 2) := by positivity
    linarith only [h₂, h₃, h₄, h₅]
  · rw [hGe.self_of_nhds]
    have h₁ := heGw [] (Nat.zero_le _)
    have h₂ := (hheat [] (Nat.zero_le _)).2.2
    change |eG y| ≤ _ at h₁
    change |h y| ≤ _ at h₂
    have h₃ : ε * (ε ^ (-1 / 128 : ℝ)) ^ 2 ≤ 1 := by
      have h₄ : ε * (ε ^ (-1 / 128 : ℝ)) ^ 2 = ε ^ (63 / 64 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]
        nth_rewrite 1 [← Real.rpow_one ε]
        rw [← Real.rpow_add hε]
        norm_num
      rw [h₄]
      exact Real.rpow_le_one hε.le hε1 (by norm_num)
    have h₄ : |ε ^ 2 * h y| ≤ ε * K := by
      rw [abs_mul, abs_of_pos hε2]
      calc _ ≤ ε ^ 2 * (K * (ε ^ (-1 / 128 : ℝ)) ^ 2) := mul_le_mul_of_nonneg_left h₂ hε2.le
        _ = ε * K * (ε * (ε ^ (-1 / 128 : ℝ)) ^ 2) := by ring
        _ ≤ ε * K * 1 := mul_le_mul_of_nonneg_left h₃ (by positivity)
        _ = _ := mul_one _
    have h₅ : ε ^ 2 ≤ ε := pow_le_of_le_one hε.le hε1 two_ne_zero
    have h₆ : |Gs| ≤ ε * |c₀ - r| := by
      simp only [Gs]
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (by linarith only [h₅, hε2]) (abs_nonneg _)
    have h₇ : |eG y| ≤ ε := h₁.trans ((mul_le_of_le_one_right hε2.le hδ₁).trans h₅)
    change |Gs + ε ^ 2 * h y + eG y| ≤ 1
    refine (abs_add_le _ _).trans ?_
    have h₈ := abs_add_le Gs (ε ^ 2 * h y)
    linarith only [h₄, h₆, h₇, h₈, hs₂]

end NLW
