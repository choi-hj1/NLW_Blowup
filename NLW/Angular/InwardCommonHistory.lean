module

public import NLW.Angular.InwardAnnulusHeatDefect
public import NLW.Angular.InwardPhysicalExtension
public import NLW.Angular.InwardSlowVelocityJets

import NLW.Angular.InwardPhysicalScale
import NLW.Angular.InwardRadialExact
import all NLW.Angular.InwardSpherePatch
import NLW.Radial.Center
import NLW.Radial.Principal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Common physical inward histories

The varying-start construction supplies one family of stages for the slow
velocity estimates, the closed-annulus heat defect, and the extended phase graph.
-/

public section

open Set Filter Metric
open scoped ContDiff Topology

namespace NLW

open SlowProfile

/-- The canonical physical histories give joint fast and slow jet budgets, slow
velocity jets, and the annular heat defect for the same stages. At the final
even Taylor degree the tapered slow argument is small through any prescribed
mixed order `n + 1`. One smallness threshold for that order gives this bound
and the graph velocity margin of every retained stage. The global phase extension preserves all
closed-half-line jets, both phase periods, and agreement with the radial
potential beyond the taper. -/
theorem exists_uniform_inward_singleton_histories_common
    {N Λ : ℕ} (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) {m : ℕ} (hm : 0 < m)
    {d : ℝ} (hd : 1 ≤ d) : (by
  exact
    let hN₀ : 0 < N := (by decide : 0 < (56033280 : ℕ)).trans_le hN
    let A := incidentLabels hN₀ hΛ
    let M := 2 * m - 2
    ∃ (aStar : ℝ) (c : ℕ → ℝ) (ε₀ : ℝ), 0 < ε₀ ∧
      let ℓ := (aStar / 16) / ((Λ : ℝ) ^ 2 * N)
      0 < aStar ∧ aStar ≤ 1 ∧ 0 < ℓ ∧ c 0 = 1 ∧ c 1 = 2 ∧
      (∀ j : ℕ, 0 < j →
        (j : ℝ) * radialStationaryLogCoeff c j = c j - (if j = 1 then 2 else 0)) ∧
      let I := Ioo (0 : ℝ) ε₀
      let ε : I → ℝ := Subtype.val
      let L := fun u => ε u ^ 2 * ℓ
      let D := fun u => ε u ^ (-1 / 256 : ℝ)
      let D₁ := fun u => ε u ^ (-1 / 128 : ℝ)
      let K := fun u => radialCut (ε u)
      let a := fun u => 1 - ε u ^ (1 / 8 : ℝ)
      ∃ exponent : I → ℕ,
        let α := fun u => 2 / ((exponent u : ℝ) - 1)
        let J := fun u => nullSphereRadius (α u * L u)
        (∀ η > (0 : ℝ), ∃ u : I, ε u < η) ∧
        (∀ u, Odd (exponent u) ∧ 5 < exponent u ∧
          |(exponent u : ℝ) - (1 + 2 * L u * Real.exp (1 / ε u))| ≤ 1 ∧
          0 < α u ∧ |1 / α u - L u * Real.exp (1 / ε u)| ≤ 1 / 2 ∧
          ε u ≤ 1 ∧ d ≤ D u ∧ 120 * D u ≤ D₁ u ∧ D₁ u ≤ J u ∧
          a u ∈ Ico (1 / 2 : ℝ) 1 ∧ 4 ≤ K u ∧
          K u / D₁ u ^ 2 = ε u ^ (-(1 / 64 : ℝ))) ∧
        ∃ (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) d)
          (p : ∀ u k, InitialProfile (a u) A ((P u).envelope k))
          (S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit => (P u).count))
          (v : I → ℝ → ℝ),
          (∀ u, InwardSequenceStage.History (fun _ : Unit => P u) (fun _ => D₁ u)
            hN₀ hΛ (fun _ => p u) c ℓ M (S u)) ∧
          (∀ u, ContDiff ℝ ∞ (v u) ∧ Function.Odd (v u) ∧ v u 0 = 0 ∧
            deriv (v u) 0 = 2 * (1 - α u) / 3 ∧
            ∀ t > (0 : ℝ), HasDerivAt (v u) (radialField (α u) t (v u t)) t ∧
              0 < v u t ∧ v u t < 1 - α u ∧ 0 < deriv (v u) t ∧
              ((1 - (1 + 2 * α u) * (v u t) ^ 2) / (1 - (v u t) ^ 2)) * deriv (v u) t =
                2 * (1 - α u) - 2 * v u t * (Real.cosh t / Real.sinh t) ∧
              (1 - α u) * radialReference t ≤ v u t ∧ v u t ≤ radialReference t) ∧
          (∀ n j b s : ℕ, ∃ C ≥ (0 : ℝ),
            (∀ r ≤ M, ∀ u k m, m ≤ r + 2 → ∀ l ≤ n, ∀ w ≤ j, ∀ z : profileDomain (a u),
              profileSlowWeight (tsupport ((P u).envelope k)) b s z *
                ((S u r).fast () k m).jetSeminorm l w z ≤ C * D₁ u ^ (8 * m)) ∧
            (∀ r ≤ M, ∀ u m, m ≤ r → ∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ n →
              ∀ t ≥ a u, ∀ y : UnitSphere,
                |scaledSphereWord (J u) w (fun v => iteratedDerivWithin l
                  (fun t' => ((S u r).slow () m).value (t', v)) (Ici (a u)) t) y| ≤
                  C * D₁ u ^ (8 * m + 2) / (1 + t / D₁ u ^ 2) ^ b)) ∧
          (∀ n j : ℕ, ∃ Cfast Cheat : ℝ, 0 ≤ Cfast ∧ 0 ≤ Cheat ∧
            ∀ u r, r ≤ M → ∀ k (z : profileDomain (a u)),
              (kappaDerivation (a u) (((S u r).slow () 0).chart ((P u).centers k)
                (P u).chart_pos (P u).chart_lt (P u).chart_inside)).jetSeminorm n j z ≤ Cheat ∧
              (z.val.1 ≤ 2 → ((S u r).fast () k 1).jetSeminorm n j z ≤ Cfast)) ∧
          (∀ i, 2 ≤ i → ∀ q : ℕ, ∃ C ≥ (0 : ℝ), ∀ r ≤ M, i ≤ r + 2 → ∀ u,
            ∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ q →
              ∀ t ∈ Icc (a u) (2 * K u), ∀ y : UnitSphere,
                |inwardSlowMixedJet (a u) (J u) l w (fun k x ↦ k *
                  inwardRealSlowVelocity (a u) c ℓ (fun j ↦ ((S u r).slow () j).value) i k x)
                  t y| ≤ C * ε u ^ (-(i : ℝ) / 4)) ∧
          (∀ l q : ℕ, ∀ b : ℝ, ∃ C ≥ (0 : ℝ), ∀ r ≤ M, ∀ i, 2 ≤ i → i ≤ r + 3 →
            ∀ u k (t : Ici (a u)) (y : UnitSphere),
              3 * D u ≤ dist (J u • (y : Space)) (J u • ((P u).centers k : Space)) →
              dist (J u • (y : Space)) (J u • ((P u).centers k : Space)) ≤ 4 * D u →
              ∀ w : List (Fin 3 × Fin 3), w.length ≤ q →
                |inwardSlowMixedJet (a u) (J u) l w (fun s z ↦
                  inwardStepHeatSource (P u) A c ℓ i ((S u r).fast ()) ((S u r).slow ()) s z -
                    (inwardSlowHeatSource (a u) c ℓ
                      (fun j ↦ Complex.ofRealCLM ∘ ((S u r).slow () j).value)
                      i s (z : Space)).re) t y| ≤ C * ε u ^ b) ∧
          ∀ n : ℕ, ∃ Cvel ≥ (0 : ℝ), ∃ Cslow ≥ (0 : ℝ), ∃ η > (0 : ℝ), η ≤ ε₀ ∧
            ∀ u, ε u < η →
            (let Gb := inwardRadialPotential (α u) (L u) (v u)
             ∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ n + 1 →
              ∀ t ∈ Icc (a u) (2 * K u), ∀ y,
                |inwardSlowMixedJet (a u) (J u) l w
                  (inwardTaperedSlowArgument (P u) (S u M) M (ε u) (K u) Gb) t y| ≤
                    Cslow * ε u ^ (3 / 2 : ℝ)) ∧
            ∀ r ≤ M,
            let Gb := inwardRadialPotential (α u) (L u) (v u)
            let s : Set ((ℝ × ℝ) × ℝ × Space) := univ ×ˢ (Ici (a u) ×ˢ univ)
            let f := fun z : (ℝ × ℝ) × ℝ × Space ↦ (S u r).physicalPotential (P u) A r
              (ε u) (K u) Gb (z.2.1, J u • z.2.2, z.1)
            ∃ V : (ℝ × ℝ) × ℝ × Space → ℝ, ContDiff ℝ ∞ V ∧ EqOn V f s ∧
              (∀ m : ℕ, EqOn (iteratedFDeriv ℝ m V) (iteratedFDerivWithin ℝ m f s) s) ∧
              (∀ t x θ₂, Function.Periodic (fun θ₁ ↦ V ((θ₁, θ₂), t, x)) (2 * Real.pi)) ∧
              (∀ t x θ₁, Function.Periodic (fun θ₂ ↦ V ((θ₁, θ₂), t, x)) (2 * Real.pi)) ∧
              (∀ θ t x, a u ≤ t → K u / 2 ≤ t → V (θ, t, x) = Gb t) ∧
              (∀ (Ω : ℝ × ℝ) (τ t : ℝ), a u ≤ t → ∀ x : UnitSphere,
                phaseGraphRadial (inwardPhaseGraph Ω (ε u) V) (τ, t, (x : Space)) =
                  (S u r).physicalVelocity (P u) A r (ε u) (K u) Gb
                    (t, J u • (x : Space), (τ / ε u) • Ω)) ∧
              ∀ (Ω : ℝ × ℝ) (τ t : ℝ), t ∈ Icc (a u) (2 * K u) → ∀ x : UnitSphere,
                let R := phaseGraphRadial (inwardPhaseGraph Ω (ε u) V) (τ, t, (x : Space))
                let Rb := radialRatio (α u) (L u) (v u) (radialXi (α u) (L u) t)
                |t * (R - Rb)| ≤ Cvel * ε u ^ (3 / 4 : ℝ) ∧
                  1 / (2 * t) ≤ R ∧ R ≤ 258 / t ∧ 0 < R ∧ |R⁻¹| ≤ 2 * t ∧
                  ∀ B : ℝ, 4 * K u ≤ B → B⁻¹ ≤ R) := by
  intro hN₀ A M
  have hM : 2 * m = M + 2 := by dsimp [M]; omega
  obtain ⟨aStar, c, ε₀, hε₀, hStar, hStar₁, hℓ, hc₀, hc₁, hrec,
    exponent, htailExists, hscales, P, p, _, S, hD, ha₀, _, hpackets,
    hist, _, hbounds, hsharp, _, _⟩ :=
    exists_uniform_inward_singleton_histories_physical_scale hN hΛ M d hd
  let I := Ioo (0 : ℝ) ε₀
  let ε : I → ℝ := Subtype.val
  let ℓ := (aStar / 16) / ((Λ : ℝ) ^ 2 * N)
  let L := fun u : I ↦ ε u ^ 2 * ℓ
  let D := fun u : I ↦ ε u ^ (-1 / 256 : ℝ)
  let D₁ := fun u : I ↦ ε u ^ (-1 / 128 : ℝ)
  let K := fun u : I ↦ radialCut (ε u)
  let α := fun u : I ↦ 2 / ((exponent u : ℝ) - 1)
  let J := fun u : I ↦ nullSphereRadius (α u * L u)
  let a := fun u : I ↦ 1 - ε u ^ (1 / 8 : ℝ)
  have hε (u : I) : 0 < ε u := u.property.1
  have hε₁ (u : I) : ε u ≤ 1 := (hscales u).2.2.2.2.2.1
  have ha (u : I) : 1 / 2 ≤ a u := (hscales u).2.2.2.2.2.2.2.2.2.1.1
  have hα (u : I) : 0 < α u := (hscales u).2.2.2.1
  have hround (u : I) : |1 / α u - L u * Real.exp (1 / ε u)| ≤ 1 / 2 :=
    (hscales u).2.2.2.2.1
  have hαhalf (u : I) : α u < 1 / 2 := by
    have hfive : (5 : ℝ) < (exponent u : ℝ) := Nat.cast_lt.mpr (hscales u).2.1
    have hden : 0 < (exponent u : ℝ) - 1 := by linarith only [hfive]
    exact (div_lt_iff₀ hden).2 (by linarith only [hfive])
  choose v hv hodd hzero hderiv₀ hfield hvBounds using fun u : I ↦
    exists_regular_radial_slope (hα u) ((hαhalf u).trans (by norm_num))
  have hode (u : I) (t : ℝ) (ht : 0 < t) :
      DifferentiableAt ℝ (v u) t ∧ 0 < v u t ∧ v u t < 1 - α u ∧ 0 < deriv (v u) t ∧
        ((1 - (1 + 2 * α u) * (v u t) ^ 2) / (1 - (v u t) ^ 2)) * deriv (v u) t =
          2 * (1 - α u) - 2 * v u t * (Real.cosh t / Real.sinh t) := by
    obtain ⟨hpos, hlt, heq, hder, _, _⟩ := hvBounds u t ht
    exact ⟨(hv u).differentiable (by simp) t, hpos, hlt, hder, heq⟩
  let Gb (u : I) := inwardRadialPotential (α u) (L u) (v u)
  have hL (u : I) : 0 < L u := mul_pos (pow_pos (hε u) _) hℓ
  have hGb (u : I) : ContDiffOn ℝ ∞ (Gb u) (Ici (a u)) :=
    (contDiffOn_inwardRadialPotential (hα u) (hL u) (hv u)).mono
      (fun s hs ↦ (by norm_num : (0 : ℝ) < 1 / 2).trans_le ((ha u).trans hs))
  have hfastRapid (u : I) (r : ℕ) (hr : r ≤ M) (k : Fin (P u).count)
      (j : ℕ) (hj : j ≤ r + 2) :=
    ((hist u).bounds r hr).rapid_sphere_fast (P u) (S u r) (ha₀ u) k hj
  refine ⟨aStar, c, ε₀, hε₀, hStar, hStar₁, hℓ, hc₀, hc₁, hrec, exponent,
    htailExists, ?_, P, p, S, v, hist, ?_, hbounds, hsharp, ?_, ?_, ?_⟩
  · simpa only [radialCut, neg_div] using hscales
  · intro u
    refine ⟨hv u, hodd u, hzero u, hderiv₀ u, fun t ht ↦ ?_⟩
    obtain ⟨hpos, hlt, heq, hder, _, hcmp⟩ := hvBounds u t ht
    exact ⟨hfield u t ht.ne', hpos, hlt, hder, heq, hcmp⟩
  · intro i hi q
    obtain ⟨B, hB, _, hb⟩ := hbounds (q + 1) 0 0 0
    obtain ⟨C, hC, hjet⟩ := exists_inwardRealSlowVelocity_mixedJet_bound c ℓ i q hi hB
    refine ⟨C, hC, fun r hr hir u ↦ hjet (J := J u) (hε u) (hε₁ u) (ha₀ u)
      (fun j ↦ ((S u r).slow () j).value) ((S u r).slow () (i - 2)).smooth ?_⟩
    intro l w hl t ht y
    simpa only [pow_zero, div_one] using hb r hr u (i - 2) (by omega) l w hl t ht y
  · have hsupport (u : I) (k : Fin (P u).count) : (tsupport ((P u).envelope k)).Nonempty := by
      obtain ⟨x, hx⟩ := hpackets u k
      have hx' : dist x x ≤ (d / J u) / 20 := by
        rw [dist_self]
        exact div_nonneg (div_nonneg (zero_le_one.trans hd)
          (zero_le_one.trans (P u).radius_ge_one)) (by norm_num)
      have he := ((P u).envelope_on_core k x hx x hx').2
      exact ⟨_, subset_closure (Function.mem_support.mpr (he.trans_ne one_ne_zero))⟩
    have hD₁ (u : I) : 1 ≤ D₁ u :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hε u) (hε₁ u) (by norm_num)
    have hJ (u : I) : 12 * D u ≤ J u := by
      have h : 1 ≤ D u := hD u
      have hscale := (hscales u).2.2.2.2.2.2.2
      exact (mul_le_mul_of_nonneg_right (by norm_num : (12 : ℝ) ≤ 120)
        (zero_le_one.trans h)).trans (hscale.1.trans hscale.2.1)
    exact InwardSequenceStage.exists_inward_heat_defect_annulus_le_rpow (ε := ε)
      P A c ℓ S ha₀ hε hε₁ (fun u ↦ by
        change ε u ^ (-1 / 256 : ℝ) = ε u ^ (-(1 / 256 : ℝ))
        rw [neg_div]) hD₁
      (fun u ↦ by simp only [D₁, neg_div, le_refl]) hJ hsupport hbounds
  · intro n
    obtain ⟨b, htaper⟩ :=
      exists_eventually_inwardTaperedSlowArgument_mixedJet_bound hc₀ hrec hℓ hM n
    obtain ⟨B, hB, _, hb⟩ := hbounds (2 * (n + 1) + 1) 0 b 0
    obtain ⟨Cslow, hCslow, htaper⟩ := htaper B hB
    obtain ⟨C₀, hC₀, hmargin⟩ := InwardSequenceStage.exists_abs_mul_physicalVelocity_sub_radial_le M
    obtain ⟨C₁, hC₁, hfast, hslow⟩ := hbounds 1 1 1 0
    let C := C₀ * (C₁ + C₁)
    have hC : 0 ≤ C := by positivity
    have hsmall : ∀ᶠ e : ℝ in 𝓝[>] 0, C * e ^ (3 / 4 : ℝ) < 1 / 2 := by
      have htend : Tendsto (fun e : ℝ ↦ C * e ^ (3 / 4 : ℝ)) (𝓝 0) (𝓝 0) := by
        have hc := (continuous_const (y := C)).mul
          (Real.continuous_rpow_const (show (0 : ℝ) ≤ 3 / 4 by norm_num))
        have hct := hc.continuousAt (x := (0 : ℝ))
        change Tendsto (fun e : ℝ ↦ C * e ^ (3 / 4 : ℝ)) (𝓝 0) (𝓝 (C * (0 : ℝ) ^ (3 / 4 : ℝ))) at hct
        simpa only [Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0), mul_zero] using hct
      exact (htend.mono_left nhdsWithin_le_nhds).eventually
        (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    obtain ⟨η, hη, htail⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (hsmall.and (eventually_radial_principal hℓ (by norm_num : (0 : ℝ) < 1 / 2)))
    obtain ⟨δ, hδ, hslowTail⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp htaper
    let ζ := min (min η δ) ε₀
    have hζη : ζ ≤ η := (min_le_left _ _).trans (min_le_left _ _)
    have hζδ : ζ ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
    refine ⟨C, hC, Cslow, hCslow, ζ, lt_min (lt_min hη hδ) hε₀, min_le_right _ _, ?_⟩
    intro u hu
    refine ⟨?_, ?_⟩
    · exact hslowTail (show ε u ∈ Ioo 0 δ from ⟨hε u, hu.trans_le hζδ⟩)
        (α u) (hα u) (hαhalf u) (hround u) (v u) (hv u) (hode u)
        (fun t ht ↦ (hvBounds u t ht).2.2.2.2.2)
        (P u) (S u M) (ha u) (hb M le_rfl u)
    intro r hr _ s f
    obtain ⟨V, hV, he, hj, hp₁, hp₂, hvel⟩ :=
      (S u r).exists_contDiff_physicalPotential_phase_extension (P u) A r (ε u)
        (K u) (hGb u) (hfastRapid u r hr)
    refine ⟨V, hV, he, hj, hp₁, hp₂, ?_, hvel, ?_⟩
    · intro θ t x ht hcut
      rw [he (show (θ, t, x) ∈ s from ⟨mem_univ _, ht, mem_univ _⟩)]
      exact inwardTaperedGraph_eq_radial (Real.rpow_pos_of_pos (hε u) _) (Gb u) _ _ hcut
    intro Ω τ t ht x R Rb
    have ht₀ : 0 < t := (by norm_num : (0 : ℝ) < 1 / 2).trans_le ((ha u).trans ht.1)
    have hK : 0 < K u := Real.rpow_pos_of_pos (hε u) _
    have hRb : 2 * derivWithin (Gb u) (Ici (a u)) t = Rb := by
      rw [(hasDerivAt_inwardRadialPotential (hα u) (hL u) (hv u) ht₀).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Ici (a u) t ht.1)]
      change 2 * (Rb / 2) = Rb
      ring
    have hest : |t * (R - Rb)| ≤ C * ε u ^ (3 / 4 : ℝ) := by
      change |t * (phaseGraphRadial (inwardPhaseGraph Ω (ε u) V) (τ, t, (x : Space)) - Rb)| ≤ _
      rw [hvel Ω τ t ht.1 x, ← hRb]
      exact hmargin (P u) (S u r) A (Gb u) hr (hε u) (hε₁ u) (ha₀ u) hC₁ hC₁
        (hGb u) (hfastRapid u r hr) (hfast r hr u)
        (fun j hj l hl s hs y ↦ by
          simpa only [scaledSphereWord, pow_one] using
            hslow r hr u j hj l [] (by simpa only [List.length_nil, add_zero] using hl) s hs y)
        t ht x ((τ / ε u) • Ω)
    have htailU := htail (show ε u ∈ Ioo 0 η from ⟨hε u, hu.trans_le hζη⟩)
    have hp := htailU.2 (α u) (hα u) (hαhalf u)
      (hround u) (abs_log_rounded_radial_scale_sub_inv_le (hα u) (hαhalf u) (hL u) (hround u))
      (v u) (hode u) (fun s hs ↦ (hvBounds u s hs).2.2.2.2.2) t
      ⟨(ha u).trans ht.1, ht.2.trans (by linarith only [hK])⟩
    have hRbLo : 1 < t * Rb := hp.2.1
    have hRbHi : t * Rb ≤ 257 := hp.2.2.1
    have herr := abs_le.mp (hest.trans htailU.1.le)
    have hlow : 1 / (2 * t) ≤ R := by
      apply (div_le_iff₀ (by positivity : 0 < 2 * t)).2
      rw [show R * (2 * t) = 2 * (t * R) by ring]
      have h := herr.1
      rw [mul_sub] at h
      linarith only [hRbLo, h]
    have hhigh : R ≤ 258 / t := by
      apply (le_div_iff₀ ht₀).2
      have h := herr.2
      rw [mul_sub] at h
      linarith only [hRbHi, h, mul_comm t R]
    have hpos : 0 < R := (by positivity : 0 < 1 / (2 * t)).trans_le hlow
    refine ⟨hest, hlow, hhigh, hpos, ?_, ?_⟩
    · rw [abs_of_pos (inv_pos.mpr hpos)]
      simpa only [one_div, inv_inv] using
        (inv_le_inv₀ hpos (by positivity : 0 < 1 / (2 * t))).2 hlow
    · intro B hB
      rw [← one_div]
      exact (div_le_div_of_nonneg_left zero_le_one (by positivity : 0 < 2 * t)
        (by linarith only [ht.2, hB])).trans hlow

end NLW
