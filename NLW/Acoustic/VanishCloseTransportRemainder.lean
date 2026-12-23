module

public import NLW.Acoustic.VanishCloseTransportCutoff
public import NLW.Acoustic.GraphJoinPlateauVanishing

import Mathlib.Tactic.Linarith

/-! # The remainder of the band balance for every first band

Section 8.9, (8.14). The double limit of the band balance asks for a vanishing remainder for every
first band `J`, with one family of time cutoffs. The bands have to start above the transition of the
low-frequency cutoff, so the sequence of centers is replaced by one of its tails.

* `GraphJoinFailureSequence.eventually_exists_cutoffs_tendsto_bandRemainderRow`: for every late tail
  of the centers there are common time cutoffs for which the remainder tends to zero, for all tests
  and all first bands.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

namespace NLW

local notation "FT" => ℝ × Space

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)

/-- Section 8.9, (8.14): for every late tail of the band centers there is one family of time
cutoffs, equal to one on the time supports of the states, for which the remainder of the band
balance tends to zero for every compactly supported test and every first band. -/
theorem eventually_exists_cutoffs_tendsto_bandRemainderRow
    {n : ℕ → ℝ} (hn : Tendsto n atTop atTop) {α : ℝ} (hα : 0 < α) (w : ℕ → ℝ)
    {K : Set Space} (hK : IsCompact K) (hδ : 0 < δ) (hc₀ : 0 ≤ c₀) {K₀ : ℝ}
    (hF : ∀ h ∈ Ioo (0 : ℝ) h₀, (F h).EnergyBounds δ 0 1 K₀)
    (hb : ∀ m i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j))
    (hbE : ∀ m i j p, p.2 ∉ K → S.metric (S.σ m) i j p = if i = j then 1 else 0)
    {M κ : ℝ} (hM : 0 < M) (hκ : 0 < κ)
    (hbj : ∀ m t i j r, r ≤ 30 → ∀ y,
      ‖iteratedFDeriv ℝ r (fun x ↦ S.metric (S.σ m) i j (t, x)) y‖ ≤ M)
    (hell : ∀ m p (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, S.metric (S.σ m) i j p * (ξ i * ξ j))
    (hsym : ∀ m p i j, S.metric (S.σ m) i j p = S.metric (S.σ m) j i p)
    (hB : ∀ m, ContDiff ℝ ∞ (S.drift (S.σ m))) (hBE : ∀ m p, p.2 ∉ K → S.drift (S.σ m) p = 0)
    {M₁ : ℝ} (hM₁ : 0 ≤ M₁) (hBj : ∀ m i t r, r ≤ 12 → ∀ y : Space,
      ‖iteratedFDeriv ℝ r (fun x : Space ↦ S.drift (S.σ m) (t, x) i) y‖ ≤ M₁)
    {D : ℝ} (hrate : ∀ m t, ∃ P : WeylAmplitudeBounds
      (graphJoinMaterialRateAmplitude (S.metric (S.σ m)) (S.drift (S.σ m)) t) 0,
        P.C₀ = D ∧ P.C₁ = D ∧ P.C₂ = D)
    (hV : ∀ m, ContDiff ℝ ∞ (S.rapidPotential (S.σ m)))
    (hW : ∀ m, ContDiff ℝ ∞ (S.slowPotential (S.σ m)))
    (b₁ : ℕ → ℝ → Fin 3 → Fin 3 → 𝓢(Space, ℂ))
    (hb₁ : ∀ m t i j y,
      ↑(if i = j then (1 : ℝ) else 0) + b₁ m t i j y = (S.metric (S.σ m) i j (t, y) : ℂ))
    {c cs : ℝ} (hc : 0 < c) (hcs : 0 < cs) (hn₁ : ∀ j, 1 ≤ n j)
    (hw : ∀ j, c * Real.exp (-(2 * α * n j)) ≤ w j) (hw₁ : ∀ j, w j ≤ 1)
    (hhigh : ∀ j, 1 ≤ n j - 3 * w j) (hgap : ∀ j, n (j + 1) ≤ 2 * n j)
    (hsep : ∀ j, cs ≤ n (j + 1) - n j) (horder : ∀ j, n j + w j ≤ n (j + 1) - w (j + 1)) :
    ∀ᶠ N in atTop, ∃ χ : ℕ → ℝ → ℝ, (∀ m, ContDiff ℝ ∞ (χ m) ∧ HasCompactSupport (χ m) ∧
      tsupport (χ m) ⊆ Ioi (0 : ℝ) ∧ range (χ m) ⊆ Icc (0 : ℝ) 1 ∧
      ∀ t ∈ S.bandTimeSupport m, χ m =ᶠ[𝓝 t] 1) ∧
      ∀ Q : WeylTestAmbient → ℝ, ContDiff ℝ ∞ Q → HasCompactSupport Q → ∀ J,
        Tendsto (fun m ↦ S.bandRemainderRow ((tendsto_add_atTop_iff_nat N).mpr hn) hα J
          (fun j ↦ w (j + N)) Q m (χ m) (b₁ m)) atTop (𝓝 0) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hn.eventually_ge_atTop (3 * √(1 + 9 * M) + 1))
  filter_upwards [eventually_ge_atTop N₀] with N hN
  have hn' : Tendsto (fun j ↦ n (j + N)) atTop atTop := (tendsto_add_atTop_iff_nat N).mpr hn
  have hs (j : ℕ) : j + 1 + N = j + N + 1 := Nat.add_right_comm j 1 N
  obtain ⟨χ, hχ, hslab⟩ := S.exists_common_band_slab_cutoffs hn' hα (fun j ↦ w (j + N))
  refine ⟨χ, hχ, fun Q hQ hQc J ↦ ?_⟩
  refine S.tendsto_bandRemainderRow hn' hα J (fun j ↦ w (j + N)) Q hK hδ hc₀ hF hb hbE hM hκ hbj
    hell hQ hQc (fun m ↦ (hχ m).1) (fun m ↦ (hχ m).2.1)
    (fun m ↦ (hχ m).2.2.1.trans Ioi_subset_Ici_self) (fun m t ↦ ?_) hc hcs (fun j ↦ hn₁ _)
    (fun j ↦ hw _) (fun j _ ↦ hw₁ _) (fun j _ ↦ hhigh _) (fun j _ ↦ ?_) (fun j _ ↦ ?_) hB hBE hM₁
    hBj b₁ hb₁ (fun j ↦ ?_) (fun j _ ↦ ?_) hrate hV hW hsym (fun m ↦ hslab J Q m)
  · have h := (hχ m).2.2.2.1 (mem_range_self t)
    exact abs_le.mpr ⟨by linarith only [h.1], h.2⟩
  · rw [hs]
    exact hgap _
  · rw [hs]
    exact hsep _
  · rw [hs]
    exact horder _
  · have h₁ := hN₀ (j + N) (hN.trans (Nat.le_add_left N j))
    have h₂ := hw₁ (j + N)
    linarith only [h₁, h₂]

end GraphJoinFailureSequence
end NLW
