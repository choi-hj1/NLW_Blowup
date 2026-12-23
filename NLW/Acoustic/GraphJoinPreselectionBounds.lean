module

public import NLW.Acoustic.GraphJoinCutoffBudget

import NLW.Acoustic.GraphJoinLocalIntegrability
import NLW.Scalar.SmoothSchedule
import NLW.Scalar.ThresholdSchedule

/-! # Joint square integrability of the cutoff graph join

The outgoing coordinates provide the joint (L^2) inputs to the separated
frequency test before the weak time derivative is used to form a selection.
-/

public section

open Filter Function MeasureTheory Set FourierTransform
open scoped ENNReal SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "E[" a "]" => Lp ℂ 2 (sourceTailMeasure a)
local notation "L[" a "]" => Lp ℂ 2 (backwardSourceMeasure a)
local notation "ν[" a "]" => (volume.restrict (Ioi a) : Measure ℝ)
local notation "H[" h "," δ "]" => sourceScheduleScale h δ
local notation "U[" h "," δ "," A "," t "]" => backwardWaveWeight h δ (100 * δ) A t
local notation "W[" hs "," t "," K "," h "," δ "," C "]" =>
  sourceTemporalWeightedProfile hs t K (100 * δ) h δ (2 * C)
local notation "levels[" A "," hs "]" => sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hs
local notation "f[" A "," hs "," t "," δ "]" =>
  sourceFullExponent (levels[A,hs]) (smoothStageIncrement A t δ) (fun s ↦ 100 * δ * s)
local notation "plus[" hs "," t "," K "," h "," δ "," C "]" =>
  weightedLevelFrequencyWeight hs t K (100 * δ) h δ C⁻¹
local notation "X[" a "," A "," hs "," t "," K "," h "," δ "," C "]" =>
  sourceXNorm (sourceTailMeasure a) (H[h,δ]) (f[A,hs,t,δ]) (plus[hs,t,K,h,δ,C])

private theorem backward_memLp_of_cubic {a : ℝ} {u : ST → ℂ} (hu : Measurable u)
    (hu₃ : MemLp (fun x : ST ↦ japaneseBracket x.2 ^ (3 : ℕ) • u x)
      2 (sourceTailMeasure a)) :
    MemLp u 2 (backwardSourceMeasure a) := by
  rw [backwardSourceMeasure_eq_sourceTailMeasure]
  refine hu₃.of_le hu.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have hp := one_le_pow₀ (one_le_japaneseBracket x.2) (n := 3)
  rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hp)]
  exact le_mul_of_one_le_left (norm_nonneg _) hp

/-- The two outgoing coordinates and their almost-everywhere representatives
are jointly square-integrable on the backward source tail. -/
theorem graphJoin_memLp_of_schedule_coordinates
    {a h δ C : ℝ} {A t K : ℕ → ℝ}
    (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    (u v : E[a]) {w dw : ST → ℂ} :
    let q := graphJoinDisplacement (h := h) (δ := δ) (C := C)
      (levels := levels[A,hs]) (K := K) (Δ := smoothStageIncrement A t δ) u
    let dq := graphJoinVelocity (h := h) (δ := δ) (C := C)
      (levels := levels[A,hs]) (K := K) (Δ := smoothStageIncrement A t δ) v
    uncurry q =ᵐ[sourceTailMeasure a] w →
    uncurry dq =ᵐ[sourceTailMeasure a] dw →
    MemLp (uncurry q) 2 (backwardSourceMeasure a) ∧
    MemLp (uncurry dq) 2 (backwardSourceMeasure a) ∧
    MemLp w 2 (backwardSourceMeasure a) ∧ MemLp dw 2 (backwardSourceMeasure a) := by
  intro q dq hq hdq
  let H := H[h,δ]
  let W (x : ST) := thresholdWeightOut (levels[A,hs] x.1) K
    (fun i ↦ smoothStageIncrement A t δ i x.1) (100 * δ * x.1) C
    (H x.1) (japaneseBracket x.2) * thresholdD4 (H x.1) (japaneseBracket x.2)
  let Wd (x : ST) := W x * (japaneseBracket x.2 + (H x.1)⁻¹)⁻¹
  have hH : Measurable H := by
    change Measurable (fun s : ℝ ↦ h * Real.exp (-δ * s))
    exact measurable_const.mul (Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_id))
  have hHfst : Measurable (fun x : ST ↦ H x.1) := hH.comp measurable_fst
  have hJ : Measurable (fun x : ST ↦ japaneseBracket x.2) :=
    (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.comp measurable_snd
  have hbase : Measurable (fun s : ℝ ↦ 100 * δ * s) := measurable_const.mul measurable_id
  have hW : Measurable W :=
    (measurable_thresholdWeightOut_schedule_of_finite_levels levels[A,hs] K C
      (measurable_smoothStageIncrement_active ht hs δ) hbase hH).mul
      (measurable_const.add (((hHfst.pow_const 5).mul hJ).pow_const 4))
  have hWd : Measurable Wd := hW.mul (hJ.add hHfst.inv).inv
  have hmq : Measurable (uncurry q) := hW.inv.smul (Lp.stronglyMeasurable u).measurable
  have hmdq : Measurable (uncurry dq) := hWd.inv.smul (Lp.stronglyMeasurable v).measurable
  have hqW : MemLp (fun x : ST ↦ W x • q x.1 x.2) 2 (sourceTailMeasure a) :=
    (Lp.memLp u).ae_eq (Eventually.of_forall fun x ↦
      (graphJoinDisplacement_reencode (h := h) (δ := δ) (C := C)
        (levels := levels[A,hs]) (K := K) (Δ := smoothStageIncrement A t δ) u x).symm)
  have hdqW : MemLp (fun x : ST ↦ Wd x • dq x.1 x.2) 2 (sourceTailMeasure a) :=
    (Lp.memLp v).ae_eq (Eventually.of_forall fun x ↦
      (graphJoinVelocity_reencode (δ := δ) (C := C)
        (levels := levels[A,hs]) (K := K) (Δ := smoothStageIncrement A t δ) hh v x).symm)
  have hΔ : ∀ᵐ s ∂ν[a], ∀ i ∈ levels[A,hs] s, 0 ≤ smoothStageIncrement A t δ i s := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := a))] with s hs' i _
    exact (smoothStageIncrement_nonneg_le (ht i) (hA i) hδ (ha.trans hs'.le)).1
  obtain ⟨hq₃, hdq₃⟩ := graphJoin_cubic_memLp_of_weighted (C := C) (K := K)
    hh hh₁ hδ ha hΔ hmq hmdq hqW hdqW
  have hq₂ := backward_memLp_of_cubic hmq hq₃
  have hdq₂ := backward_memLp_of_cubic hmdq hdq₃
  rw [← backwardSourceMeasure_eq_sourceTailMeasure] at hq hdq
  exact ⟨hq₂, hdq₂, hq₂.ae_eq hq, hdq₂.ae_eq hdq⟩

/-- The corrected cutoff construction supplies the joint square-integrability
inputs for frequency testing, with the same corrected source, coordinate
maps, and cutoff budget. -/
theorem exists_graphJoin_maps_of_wave_correction_with_memLp {h δ C : ℝ}
    (ρ ψ : 𝓢(Space, ℂ)) (hρ : (ρ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ ↦ 1)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (hC : 0 < C) :
    ∃ (a₀ C₁ C₂ : ℝ) (delay : ℕ → ℝ) (ha₀ : 0 ≤ a₀), 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ {A t K : ℕ → ℝ} (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
        (ht : ∀ i, 0 < t i), (∀ i, 0 ≤ A i) → (∀ i, 1 ≤ K i) →
        Monotone (fun i ↦ A i - Real.sqrt (A i)) →
        (∀ i, delay i ≤ A i - Real.sqrt (A i)) →
        ∀ a (ha : a₀ ≤ a) (Ctemporal Creg : ℝ), 0 ≤ Ctemporal → 0 ≤ Creg →
        ∀ (g v : E[a] → ST → ℂ)
          (Rcorr Qhigh : L[a] →L[ℝ] L[a]) (Ghigh : L[a] →L[ℝ] (L[a] × L[a])),
          let enc := weightedTemporalJoinSourceEncode (K := K) (C_b := C)
            hs ht hh hh₁ hδ (ha₀.trans ha)
          let back := (graphJoinSourceEquiv a).symm
          let corrected := fun F : E[a] ↦ graphJoinSourceEquiv a (Rcorr (back F))
          let Xback := sourceXNorm (backwardSourceMeasure a) H[h,δ]
            (smoothLevelLimit (100 * δ) (δ / 32) A t) plus[hs,t,K,h,δ,C]
          let w := fun F ↦ g (enc (corrected F))
          let dw := fun F ↦ v (enc (corrected F))
          let z := fun F : E[a] ↦ backwardDecode U[h,δ,A,t] 0 (Ghigh (Qhigh (Rcorr (back F)))).1
          let dz := fun F : E[a] ↦ backwardDecode U[h,δ,A,t] 1 (Ghigh (Qhigh (Rcorr (back F)))).2
          let T := fun (j : ℕ) (u : ST → ℂ) (x : ST) ↦
            (U[h,δ,A,t] 0 x.1 * (d4 (H[h,δ] x.1) (japaneseBracket x.2) * (japaneseBracket x.2)⁻¹ ^ j)) • u x
          (∀ (r s : ℝ) F G, g (r • F + s • G) =ᵐ[sourceTailMeasure a] r • g F + s • g G) →
          (∀ (r s : ℝ) F G, v (r • F + s • G) =ᵐ[sourceTailMeasure a] r • v F + s • v G) →
          (∀ F, MemLp (W[hs,t,K,h,δ,C] 0 (g F)) 2 (sourceTailMeasure a) ∧
            MemLp (W[hs,t,K,h,δ,C] 1 (v F)) 2 (sourceTailMeasure a) ∧
            lpNorm (W[hs,t,K,h,δ,C] 0 (g F)) 2 (sourceTailMeasure a) +
              lpNorm (W[hs,t,K,h,δ,C] 1 (v F)) 2 (sourceTailMeasure a) ≤ Ctemporal * ‖F‖) →
          (∀ F, Xback (Rcorr F) ≤ 2 * Xback F) →
          (∀ F, MemLp (T 0 (z F)) 2 (sourceTailMeasure a) ∧
            MemLp (T 1 (dz F)) 2 (sourceTailMeasure a) ∧
            lpNorm (T 0 (z F)) 2 (sourceTailMeasure a) +
              lpNorm (T 1 (dz F)) 2 (sourceTailMeasure a) ≤ (2 * Creg) * Xback (back F)) →
          let D := 2 * C₂ * (C₁ * Ctemporal + Creg)
          0 ≤ D ∧ ∃ Q V : E[a] →L[ℝ] E[a], ∀ F,
            let pre := graphJoinUncutPair ρ h δ (w F) (dw F) (z F) (dz F)
            (∀ u ∈ ({(fun x ↦ joinLowSymbol ρ h δ x * w F x),
                (fun x ↦ joinLowSymbol ρ h δ x * dw F x),
                (fun x ↦ joinLowSymbolDt ρ h δ x * w F x), z F, dz F} : Set (ST → ℂ)),
              ∀ᵐ x ∂sourceTailMeasure a, Integrable (fun y ↦ 𝓕 (ψ : Space → ℂ) y * u (x.1, x.2 - y))) ∧
            (uncurry (graphJoinDisplacement (h := h) (δ := δ) (C := C)
              (levels := levels[A,hs]) (K := K) (Δ := smoothStageIncrement A t δ) (Q F)) =ᵐ[sourceTailMeasure a]
                joinRegularCutoff ψ pre.1) ∧
            (uncurry (graphJoinVelocity (h := h) (δ := δ) (C := C)
              (levels := levels[A,hs]) (K := K) (Δ := smoothStageIncrement A t δ) (V F)) =ᵐ[sourceTailMeasure a]
                joinRegularCutoff ψ pre.2) ∧
            (MemLp (uncurry (graphJoinDisplacement (h := h) (δ := δ) (C := C)
              (levels := levels[A,hs]) (K := K) (Δ := smoothStageIncrement A t δ) (Q F)))
              2 (backwardSourceMeasure a) ∧
             MemLp (uncurry (graphJoinVelocity (h := h) (δ := δ) (C := C)
              (levels := levels[A,hs]) (K := K) (Δ := smoothStageIncrement A t δ) (V F)))
              2 (backwardSourceMeasure a) ∧
             MemLp (joinRegularCutoff ψ pre.1) 2 (backwardSourceMeasure a) ∧
             MemLp (joinRegularCutoff ψ pre.2) 2 (backwardSourceMeasure a)) ∧
            ‖Q F‖ + ‖V F‖ ≤ D * X[a,A,hs,t,K,h,δ,C] F ∧
            ‖Q F‖ + ‖V F‖ ≤ (2 * D) * ‖F‖ := by
  obtain ⟨a₀, C₁, C₂, delay, ha₀, hC₁, hC₂, hmaps⟩ :=
    exists_graphJoin_maps_of_wave_correction ρ ψ hρ hh hh₁ hδ hC
  refine ⟨a₀, C₁, C₂, delay, ha₀, hC₁, hC₂, ?_⟩
  intro A t K hs ht hA hK hmono hdelay a ha Ctemporal Creg hCt hCr g v Rcorr Qhigh Ghigh
    enc back corrected Xback w dw z dz T hg hv hlow hNeumann hhigh D
  obtain ⟨hD, Q, V, hcoords⟩ :=
    hmaps hs ht hA hK hmono hdelay a ha Ctemporal Creg hCt hCr g v Rcorr Qhigh Ghigh
      hg hv hlow hNeumann hhigh
  refine ⟨hD, Q, V, fun F ↦ ?_⟩
  obtain ⟨hint, hq, hdq, hbound, hnorm⟩ := hcoords F
  exact ⟨hint, hq, hdq,
    graphJoin_memLp_of_schedule_coordinates hs ht hA hh hh₁ hδ.le (ha₀.trans ha)
      (Q F) (V F) hq hdq, hbound, hnorm⟩

end NLW
