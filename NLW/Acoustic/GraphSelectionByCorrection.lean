module

public import NLW.Acoustic.GraphJoinReflection
public import NLW.Acoustic.GraphJoinFrequencyTests
public import NLW.Acoustic.GraphJoinCutoffBudget

import NLW.Acoustic.GraphJoinPreselectionBounds

/-! # Regular selection from the common Neumann correction -/

public section

open Filter Function MeasureTheory Set FourierTransform
open scoped ComplexConjugate ContDiff ENNReal SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "μ[" a "]" => backwardSourceMeasure a
local notation "L[" a "]" => Lp ℂ 2 μ[a]
local notation "E[" a "]" => Lp ℂ 2 (sourceTailMeasure a)
local notation "J[" a "]" => jointConjReflection (volume.restrict (Ioi a))
local notation "JB[" a "]" => graphJoinBackwardReflection a
local notation "ref" => jointHermitianReflect

/-- The weighted input of the temporal inverse commutes with encoded
conjugate frequency reflection. -/
theorem weightedTemporalJoinSourceEncode_reflection
    {a h δ C : ℝ} {A t K : ℕ → ℝ}
    (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ht : ∀ i, 0 < t i) (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (ha : 0 ≤ a)
    (F : E[a]) :
    let enc := weightedTemporalJoinSourceEncode (K := K) (C_b := C) hs ht hh hh₁ hδ ha
    enc (J[a] F) = J[a] (enc F) := by
  intro enc
  let H := sourceScheduleScale h δ
  let f := sourceFullExponent (sourceActiveLevels _ hs)
    (smoothStageIncrement A t δ) (fun s ↦ 100 * δ * s)
  let W := weightedLevelFrequencyWeight hs t K (100 * δ) h δ C⁻¹
  let m (x : ST) := sourceTimeWeight H x.1 * (W x * (japaneseBracket x.2)⁻¹) *
    (sourceTotalWeight H f W x)⁻¹
  have henc (u : E[a]) : enc u =ᵐ[sourceTailMeasure a] fun x ↦ m x • u x := by
    dsimp only [enc, weightedTemporalJoinSourceEncode]
    refine (MemLp.coeFn_toLp _).mono fun x hx ↦ hx.trans ?_
    simp only [m, H, f, W, sourceX0Profile, sourceDecode, mul_smul]
  have hm (x : ST) : m (x.1, -x.2) = m x := by
    have hW := weightedLevelFrequencyWeight_even hs t K (100 * δ) h δ C⁻¹ x
    simp only [m, W, hW, sourceTotalWeight_frequency_neg x hW, japaneseBracket_neg]
  apply Lp.ext
  have hneg := (measurePreserving_joint_frequency_neg (volume.restrict (Ioi a))).quasiMeasurePreserving.ae
    (henc F)
  filter_upwards [henc (J[a] F), coeFn_jointConjReflection_ae F,
    coeFn_jointConjReflection_ae (enc F), hneg] with x h₁ h₂ h₃ h₄
  change enc F (x.1, -x.2) = m (x.1, -x.2) • F (x.1, -x.2) at h₄
  erw [h₁, h₂, h₃, h₄]
  rw [hm]
  rw [Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal]
  rfl

section Selection

variable {h δ C : ℝ}

local notation "H" => sourceScheduleScale h δ
local notation "levels[" A "," hs "]" => sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hs
local notation "inc[" A "," t "]" => smoothStageIncrement A t δ
local notation "expo[" A "," t "]" => smoothLevelLimit (100 * δ) (δ / 32) A t
local notation "Wsrc[" hs "," t "," K "]" => weightedLevelFrequencyWeight hs t K (100 * δ) h δ C⁻¹
local notation "Wlow[" hs "," t "," K "]" => sourceTemporalWeightedProfile hs t K (100 * δ) h δ (2 * C)
local notation "U[" A "," t "]" => backwardWaveWeight h δ (100 * δ) A t
local notation "Xback[" a "," A "," hs "," t "," K "]" =>
  sourceXNorm μ[a] H (expo[A,t]) (Wsrc[hs,t,K])
local notation "X[" a "," A "," hs "," t "," K "]" => sourceXNorm (sourceTailMeasure a) H
  (sourceFullExponent (levels[A,hs]) (inc[A,t]) (fun s ↦ 100 * δ * s)) (Wsrc[hs,t,K])
local notation "out[" A "," hs "," t "," K "]" =>
  (graphJoinDisplacement (h := h) (δ := δ) (C := C)
    (levels := levels[A,hs]) (K := K) (Δ := inc[A,t]))
local notation "outDt[" A "," hs "," t "," K "]" =>
  (graphJoinVelocity (h := h) (δ := δ) (C := C)
    (levels := levels[A,hs]) (K := K) (Δ := inc[A,t]))

/-- A common Neumann correction for the temporal and complementary wave
branches gives a regular selection on sufficiently late tails. The cutoff
delay is fixed before the schedule. The representations use the same corrected
source and include the five individual convolutions needed for joining. -/
theorem exists_graphRegularSelection_of_wave_correction
    (ρ ψ : 𝓢(Space, ℂ)) (hρ : (ρ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ ↦ 1)
    (hρc : HasCompactSupport (ρ : Space → ℂ)) (hρe : Function.Even ρ)
    (hρr : ∀ x, (ρ x).im = 0) (hψ : ∀ x, (ψ x).im = 0)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (hC : 0 < C)
    {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ}
    (b : ℝ) (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (hsym : ∀ s x i j, d i j (s, x) = d j i (s, x))
    {χ : Space → ℝ} (hχc : HasCompactSupport χ)
    {V₀ : ℝ → ℝ} {W₀ : ST → ℝ} {D₀ D₁ : ℝ} (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁) :
    ∃ (a₀ C₁ C₂ : ℝ) (delay : ℕ → ℝ), 0 ≤ a₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ {A t K : ℕ → ℝ}
        (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
        (ht : ∀ i, 0 < t i) (hAn : ∀ i, 0 ≤ A i) (hK : ∀ i, 1 ≤ K i),
        Monotone (fun i ↦ A i - Real.sqrt (A i)) →
        (∀ i, delay i ≤ A i - Real.sqrt (A i)) →
        ∀ (a₁ : ℝ), a₀ ≤ a₁ →
        ∀ (Ctemporal Creg : ℝ), 0 ≤ Ctemporal → 0 ≤ Creg →
        ∀ (g v : ∀ a, E[a] → ST → ℂ)
          (Rcorr Qhigh : ∀ a, L[a] →L[ℝ] L[a])
          (Ghigh : ∀ a, L[a] →L[ℝ] (L[a] × L[a]))
          (E₁ : ∀ a, L[a] → ST → ℂ)
          (hA : Tendsto A atTop atTop)
          (hlog : ∀ a ≥ a₁, Real.log h / δ < a),
          let decode := fun a (u : L[a]) ↦ sourceDecode H (expo[A,t]) (Wsrc[hs,t,K]) u
          let corrected := fun a (F : E[a]) ↦ Rcorr a ((graphJoinSourceEquiv a).symm F)
          let enc := fun a (F : E[a]) ↦
            if ha : 0 ≤ a then
              weightedTemporalJoinSourceEncode (K := K) (C_b := C) hs ht hh hh₁ hδ ha F
            else 0
          let low := fun a (F : E[a]) ↦ g a (enc a (graphJoinSourceEquiv a (corrected a F)))
          let lowDt := fun a (F : E[a]) ↦ v a (enc a (graphJoinSourceEquiv a (corrected a F)))
          let z := fun a (u : L[a]) ↦ backwardDecode (U[A,t]) 0 (Ghigh a (Qhigh a u)).1
          let dz := fun a (u : L[a]) ↦ backwardDecode (U[A,t]) 1 (Ghigh a (Qhigh a u)).2
          let E₂ := fun a (u : L[a]) ↦ joinWavePotential H (fun x ↦ (χ x : ℂ))
            (fun s _ ↦ (V₀ s : ℂ)) (fun s x ↦ (W₀ (s, x) : ℂ)) (z a u)
          let pre := fun a (F : E[a]) ↦ graphJoinUncutPair ρ h δ
            (low a F) (lowDt a F) (z a (corrected a F)) (dz a (corrected a F))
          let T := fun (j : ℕ) (u : ST → ℂ) (x : ST) ↦
            ((U[A,t]) 0 x.1 * (d4 (H x.1) (japaneseBracket x.2) * (japaneseBracket x.2)⁻¹ ^ j)) • u x
          (∀ a ≥ a₁, ∀ s ∈ Ioi a, 1 < Real.log (H s)⁻¹) →
          (∀ a (ha : a₁ ≤ a), closure (range (fun w : backwardWaveTestSpace ↦
            (backwardWaveEncodedRealLinear (γ := 100 * δ) b hB hd hh hδ ht hA (hlog a ha) w,
              (backwardWaveEncodedField (γ := 100 * δ) hh hδ ht hA (hlog a ha) w,
                backwardWaveEncodedTimeDerivative (γ := 100 * δ) hh hδ ht hA (hlog a ha) w)))) =
            (fun y ↦ Ghigh a y).graph) →
          (∀ a ≥ a₁, JoinWavePotentialBounds (tsupport χ) a D₀ D₁ (fun x ↦ (χ x : ℂ))
            (fun s _ ↦ (V₀ s : ℂ)) (fun s x ↦ (W₀ (s, x) : ℂ))) →
          (∀ a ≥ a₁, ∀ u : L[a],
            Qhigh a u =ᵐ[μ[a]] backwardEncode (U[A,t]) 1 (joinBackwardSource ρ h δ (decode a u))) →
          (∀ a ≥ a₁, ∀ u : L[a], E₁ a (JB[a] u) =ᵐ[μ[a]] ref (E₁ a u)) →
          (∀ a ≥ a₁, ∀ F : L[a], decode a (Rcorr a F) =ᵐ[μ[a]]
            decode a F - (E₁ a (Rcorr a F) + E₂ a (Rcorr a F))) →
          (∀ a ≥ a₁, ∀ F u : L[a],
            decode a u =ᵐ[μ[a]] decode a F - (E₁ a u + E₂ a u) → u = Rcorr a F) →
          (∀ a ≥ a₁, ∀ (r s : ℝ) F G,
            g a (r • F + s • G) =ᵐ[sourceTailMeasure a] r • g a F + s • g a G) →
          (∀ a ≥ a₁, ∀ (r s : ℝ) F G,
            v a (r • F + s • G) =ᵐ[sourceTailMeasure a] r • v a F + s • v a G) →
          (∀ a ≥ a₁, ∀ F,
            g a (J[a] F) =ᵐ[sourceTailMeasure a] ref (g a F) ∧
            v a (J[a] F) =ᵐ[sourceTailMeasure a] ref (v a F)) →
          (∀ a ≥ a₁, ∀ F, Nonempty (TemporalBranchRepresentative a (g a F) (v a F))) →
          (∀ a ≥ a₁, ∀ F, MemLp (Wlow[hs,t,K] 0 (g a F)) 2 (sourceTailMeasure a) ∧
            MemLp (Wlow[hs,t,K] 1 (v a F)) 2 (sourceTailMeasure a) ∧
            lpNorm (Wlow[hs,t,K] 0 (g a F)) 2 (sourceTailMeasure a) +
              lpNorm (Wlow[hs,t,K] 1 (v a F)) 2 (sourceTailMeasure a) ≤ Ctemporal * ‖F‖) →
          (∀ a ≥ a₁, ∀ F, Xback[a,A,hs,t,K] (Rcorr a F) ≤ 2 * Xback[a,A,hs,t,K] F) →
          (∀ a ≥ a₁, ∀ F, MemLp (T 0 (z a (corrected a F))) 2 (sourceTailMeasure a) ∧
            MemLp (T 1 (dz a (corrected a F))) 2 (sourceTailMeasure a) ∧
            lpNorm (T 0 (z a (corrected a F))) 2 (sourceTailMeasure a) +
              lpNorm (T 1 (dz a (corrected a F))) 2 (sourceTailMeasure a) ≤
                (2 * Creg) * Xback[a,A,hs,t,K] ((graphJoinSourceEquiv a).symm F)) →
          let D := 2 * C₂ * (C₁ * Ctemporal + Creg)
          ∃ a₂ ≥ a₁, ∃ (sel : GraphRegularSelection h δ C a₂ (levels[A,hs]) K (inc[A,t]))
              (V : ∀ a, E[a] →L[ℝ] E[a]), ∀ a ≥ a₂, ∀ F,
            graphJoinSourceEquiv a (corrected a (J[a] F)) =
              J[a] (graphJoinSourceEquiv a (corrected a F)) ∧
            sel.Q a (J[a] F) = J[a] (sel.Q a F) ∧ V a (J[a] F) = J[a] (V a F) ∧
            (∀ u ∈ ({(fun x ↦ joinLowSymbol ρ h δ x * low a F x),
                (fun x ↦ joinLowSymbol ρ h δ x * lowDt a F x),
                (fun x ↦ joinLowSymbolDt ρ h δ x * low a F x),
                z a (corrected a F), dz a (corrected a F)} : Set (ST → ℂ)),
              ∀ᵐ x ∂sourceTailMeasure a, Integrable (fun y ↦ 𝓕 (ψ : Space → ℂ) y * u (x.1, x.2 - y))) ∧
            uncurry (sel.q a F) =ᵐ[sourceTailMeasure a] joinRegularCutoff ψ (pre a F).1 ∧
            uncurry (sel.q' a F) =ᵐ[sourceTailMeasure a] joinRegularCutoff ψ (pre a F).2 ∧
            uncurry (outDt[A,hs,t,K] (V a F)) =ᵐ[sourceTailMeasure a] joinRegularCutoff ψ (pre a F).2 ∧
            ‖sel.Q a F‖ + ‖V a F‖ ≤ D * X[a,A,hs,t,K] F ∧
            ‖sel.Q a F‖ + ‖V a F‖ ≤ (2 * D) * ‖F‖ := by
  classical
  obtain ⟨a₀, C₁, C₂, delay, ha₀, hC₁, hC₂, hmaps⟩ :=
    exists_graphJoin_maps_of_wave_correction ρ ψ hρ hh hh₁ hδ hC
  refine ⟨a₀, C₁, C₂, delay, ha₀, hC₁, hC₂, ?_⟩
  intro A t K hs ht hAn hK hmono hdelay a₁ ha₁ Ctemporal Creg hCt hCr
    g v Rcorr Qhigh Ghigh E₁ hA hlog decode corrected enc low lowDt z dz E₂ pre T
    hlate hgraph hcoeff hQhigh hE₁ heq huniq hg hv hlowRefl hrep hlow hcorr hhigh D
  have hzero (a : ℝ) (ha : a₁ ≤ a) : 0 ≤ a := ha₀.trans (ha₁.trans ha)
  have htail (a : ℝ) (ha : a₁ ≤ a) :=
    hmaps hs ht hAn hK hmono hdelay a (ha₁.trans ha) Ctemporal Creg hCt hCr
      (g a) (v a) (Rcorr a) (Qhigh a) (Ghigh a)
      (hg a ha) (hv a ha) (hlow a ha) (hcorr a ha) (hhigh a ha)
  choose Q₀ V₀' hmaps₀ using fun a ha ↦ (htail a ha).2
  let Q (a : ℝ) : E[a] →L[ℝ] E[a] := if ha : a₁ ≤ a then Q₀ a ha else 0
  let V (a : ℝ) : E[a] →L[ℝ] E[a] := if ha : a₁ ≤ a then V₀' a ha else 0
  have hm (a : ℝ) (ha : a₁ ≤ a) (F : E[a]) := hmaps₀ a ha F
  have hQ (a : ℝ) (ha : a₁ ≤ a) (F : E[a]) :
      uncurry (out[A,hs,t,K] (Q a F)) =ᵐ[sourceTailMeasure a] joinRegularCutoff ψ (pre a F).1 := by
    simpa only [Q, pre, low, enc, corrected, z, lowDt, dz, dite_eq_left ha, dite_eq_left (hzero a ha)]
      using (hm a ha F).2.1
  have hV (a : ℝ) (ha : a₁ ≤ a) (F : E[a]) :
      uncurry (outDt[A,hs,t,K] (V a F)) =ᵐ[sourceTailMeasure a] joinRegularCutoff ψ (pre a F).2 := by
    simpa only [V, pre, low, enc, corrected, z, lowDt, dz, dite_eq_left ha, dite_eq_left (hzero a ha)]
      using (hm a ha F).2.2.1
  have hbound (a : ℝ) (ha : a₁ ≤ a) (F : E[a]) :
      ‖Q a F‖ + ‖V a F‖ ≤ D * X[a,A,hs,t,K] F ∧ ‖Q a F‖ + ‖V a F‖ ≤ (2 * D) * ‖F‖ := by
    simpa only [Q, V, dite_eq_left ha] using (hm a ha F).2.2.2
  have hreflection (a : ℝ) (ha : a₁ ≤ a) (F : E[a]) :
      graphJoinSourceEquiv a (corrected a (J[a] F)) =
        J[a] (graphJoinSourceEquiv a (corrected a F)) ∧
      z a (corrected a (J[a] F)) =ᵐ[sourceTailMeasure a] ref (z a (corrected a F)) ∧
      dz a (corrected a (J[a] F)) =ᵐ[sourceTailMeasure a] ref (dz a (corrected a F)) :=
    graphJoin_neumann_pair_reflection hh hδ ht hA (hlog a ha) b hB hd (hgraph a ha)
      hρe hρr (f := expo[A,t]) (weightedLevelFrequencyWeight_even hs t K (100 * δ) h δ C⁻¹)
      hχc hD₀ hD₁ (hcoeff a ha) (Rcorr a) (Qhigh a) (E₁ a)
      (hE₁ a ha) (hQhigh a ha) (heq a ha) (huniq a ha) F
  have hbranches (a : ℝ) (ha : a₁ ≤ a) (F : E[a]) :
      low a (J[a] F) =ᵐ[sourceTailMeasure a] ref (low a F) ∧
      lowDt a (J[a] F) =ᵐ[sourceTailMeasure a] ref (lowDt a F) ∧
      z a (corrected a (J[a] F)) =ᵐ[sourceTailMeasure a] ref (z a (corrected a F)) ∧
      dz a (corrected a (J[a] F)) =ᵐ[sourceTailMeasure a] ref (dz a (corrected a F)) := by
    obtain ⟨hc, hz, hdz⟩ := hreflection a ha F
    have henc := weightedTemporalJoinSourceEncode_reflection (K := K) (C := C)
      hs ht hh hh₁ hδ (hzero a ha) (graphJoinSourceEquiv a (corrected a F))
    have hlow' := hlowRefl a ha (enc a (graphJoinSourceEquiv a (corrected a F)))
    have he : enc a (graphJoinSourceEquiv a (corrected a (J[a] F))) =
        J[a] (enc a (graphJoinSourceEquiv a (corrected a F))) := by
      rw [hc]
      simpa only [enc, dite_eq_left (hzero a ha)] using henc
    exact ⟨by dsimp only [low]; rw [he]; exact hlow'.1,
      by dsimp only [lowDt]; rw [he]; exact hlow'.2, hz, hdz⟩
  have htime (a : ℝ) (ha : a₁ ≤ a) (F : E[a]) (φ : ℝ → ℝ)
      (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioi a)
      (η : Space → ℂ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) :
      (∫ x : ST, deriv φ x.1 • inner ℂ (η x.2) (joinRegularCutoff ψ (pre a F).1 x)
        ∂sourceTailMeasure a) =
        -(∫ x : ST, φ x.1 • inner ℂ (η x.2) (joinRegularCutoff ψ (pre a F).2 x)
          ∂sourceTailMeasure a) := by
    obtain ⟨_, _, hq, hdq⟩ := graphJoin_memLp_of_schedule_coordinates hs ht hAn hh hh₁ hδ.le
      (hzero a ha) (Q a F) (V a F) (hQ a ha F) (hV a ha F)
    have htest := graphJoin_corrected_frequency_test (K := K) (C := C) hs hAn hh hh₁ hδ
      ht hA (hzero a ha) (hlog a ha) b hB hd hsym (hgraph a ha) (hlate a ha)
      ρ ψ hρc (Rcorr a) (Qhigh a) F (g a) (v a) hq hdq
    refine htest (hrep a ha _) ?_ ?_ φ hφ hφc hφs η hη hηc
    all_goals
      simp only [pre, low, lowDt, enc, z, dz, corrected, dite_eq_left (hzero a ha)]
      exact EventuallyEq.rfl
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg zero_le_two hC₂)
    (add_nonneg (mul_nonneg hC₁ hCt) hCr)
  have hlarge := eventually_ge_atTop a₁
  obtain ⟨hcomm, a₂, ha₂, sel, hsel, hprofiles⟩ :=
    exists_graphRegularSelection_of_reflected_branch_coordinates hs a₁ hh hh₁ hδ ht hAn
      (ha₀.trans ha₁) Q V hD
      (hlarge.mono fun a ha F ↦ (hbound a ha F).1) ψ ρ hψ hρe hρr low lowDt
      (fun a F ↦ z a (corrected a F)) (fun a F ↦ dz a (corrected a F))
      (hlarge.mono hQ) (hlarge.mono hV) (hlarge.mono hbranches) (hlarge.mono htime)
  obtain ⟨a₃, h₃⟩ := eventually_atTop.mp hcomm
  refine ⟨max a₂ a₃, ha₂.trans (le_max_left _ _), sel.rebase (le_max_left _ _), V, ?_⟩
  intro a ha F
  have ha₂' := (le_max_left a₂ a₃).trans ha
  have ha₁' := ha₂.trans ha₂'
  have hselQ : (sel.rebase (le_max_left a₂ a₃)).Q = Q := hsel
  have hi := (hm a ha₁' F).1
  refine ⟨(hreflection a ha₁' F).1, ?_, (h₃ a ((le_max_right a₂ a₃).trans ha) F).2,
    ?_, (hprofiles a ha₂' F).1, (hprofiles a ha₂' F).2, hV a ha₁' F, ?_, ?_⟩
  · rw [hselQ]
    exact (h₃ a ((le_max_right a₂ a₃).trans ha) F).1
  · simpa only [low, lowDt, enc, corrected, z, dz, dite_eq_left (hzero a ha₁')] using hi
  · rw [hselQ]
    exact (hbound a ha₁' F).1
  · rw [hselQ]
    exact (hbound a ha₁' F).2

end Selection

end NLW
