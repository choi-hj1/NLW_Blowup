module

public import NLW.Acoustic.OuterSlowRegion
public import NLW.Angular.RoundSlowPacketComparison
import all NLW.Angular.RoundSlowSelectedTrace
import NLW.Angular.TraceErrors
import NLW.Angular.LowTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The slow solution on the complement of the packets

Lemma 4.7 (Section 4.5) with the set `O` of the paper, the points of the sphere of radius `J` at
distance at least `d / 4` from all packet centers. The traces are those of the transition
approximation at `s = ε² R₀`. The estimates (4.34) are not assumed: they follow from the selected
heat trace, for which the profile `F = -2 A_*` between the packets. What is assumed is the form of
the approximation on the collar and the size of its corrections.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Word" => List (Fin 3 × Fin 3)

/-- The points of the sphere at distance at least `d / 4`, for radius `J`, from the centers of all
packets, the set of centers of Lemma 4.7. -/
@[expose] def outerSlowCenters {N Λ : ℕ} {aStar J D d : ℝ} (P : InwardPacketData N Λ aStar J D d) :
    Set UnitSphere :=
  {p | ∀ i q, q ∈ P.packets i → d / 4 ≤ J * sphericalArc p q}

/-- Lemma 4.7 between the packets, on the `r`-neighborhood of the complement of the balls of radius
`d / 4` and for `ε² R₀ ≤ s ≤ 3 / 2 + ε²`. Assumed are: the packets and their heat profile `H₀` with
the rule of selection, the transition approximation `V`, `G` on the graph `κ = b` near `κ = 1`, its
layer part with `Γ = Γ_* + O(ε ^ (1 / 256))`, and polynomially small corrections `eV`, `eG`, `u`,
`h`, all through `m + 2` derivatives on the collar only. -/
theorem eventually_exists_outerSlow_between_packets
    {N Λ : ℕ} (hN : 1 ≤ N) (hΛ : 4 ≤ Λ)
    (B C : ℕ → ℝ) (hC : ∀ m, 0 ≤ C m) {m : ℕ} (hm : 8 ≤ m)
    (R₀ c₀ lo hi K M aStar ℓ r : ℝ)
    (hR₀ : 1 ≤ R₀) (hlo : 0 < lo) (hK : 1 ≤ K) (hM : 0 ≤ M) (hr : 0 < r) :
    let A := aStar / ((Λ : ℝ) ^ 2 * N)
    let ΓStar := A - 2 * ℓ
    ΓStar ∈ Icc lo hi →
    4 * (4 * (|c₀| + ΓStar * (1 + Real.log R₀)) + 15 * ΓStar + 1) * (1 + Real.log R₀) ≤ R₀ - 1 →
    ∃ Csol ≥ (0 : ℝ), ∃ J₀ : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {J d : ℝ}, J₀ ≤ J → 1 ≤ d →
      (Real.pi / 2) ^ 3 / 24 * (d / 4) ^ 3 ≤ J ^ 2 → outerSlowCap r + 4 ≤ 3 * d / 20 →
        let D := ε ^ (-1 / 256 : ℝ)
        let D₁ := ε ^ (-1 / 128 : ℝ)
        let a := 1 - ε ^ (1 / 8 : ℝ)
        120 * D ≤ D₁ → D₁ ≤ J →
        ∀ (P : InwardPacketData N Λ aStar J D d) (hD : 1 ≤ D),
          (∀ k j x, ‖iteratedFDeriv ℝ j (P.envelope k) x‖ ≤ C j) →
          (∀ j x, ‖iteratedFDeriv ℝ j (fun z : Space ↦
            ((Λ : ℝ) ^ 2 * N) * P.correction z) x‖ ≤ B j * ((d / J)⁻¹) ^ j) →
          ∀ (H₀ : InwardSmoothBackground a) (Gstar : ℝ),
            let f := globalFirstHeatSource N Λ P.centers P.envelope P.radius_ge_one hD
            inward_adjusted_heat_rule J D₁ P.correction 0 f H₀ →
            SolvesInwardSphericalHeat J f H₀ →
              ∀ {Γ b eV eG u h : Space → ℝ} {V G : ℝ × Space → ℝ},
              ContDiff ℝ ∞ Γ → (∀ x, 0 < Γ x) → ContDiff ℝ ∞ b →
              ContDiff ℝ ∞ eV → ContDiff ℝ ∞ eG → ContDiff ℝ ∞ u → ContDiff ℝ ∞ h →
              ContDiff ℝ ∞ V → ContDiff ℝ ∞ G →
              (∀ x : Space, V (1, J • x) = 1 +
                ε ^ 2 * (2 * ℓ + 2 * fderiv ℝ H₀.value (1, x) (1, 0)) + eV (J • x)) →
              (∀ x : Space, G (1, J • x) = Gstar + ε ^ 2 * H₀.value (1, x) + eG (J • x)) →
              let δ := ε ^ (1 / 256 : ℝ)
              let ρ := 1 - ε ^ 2 * R₀ + ε ^ 2 * c₀
              let Vlin := fun z : ℝ × Space ↦ V z + (z.1 - 1)
              let Glin := fun z : ℝ × Space ↦ G z - (z.1 - 1) / 2
              let n := m + 2
              (∀ p ∈ outerSlowCenters P, ∀ y : UnitSphere, J * sphericalArc y p < outerSlowCap r + 2 →
                let x := J • (y : Space)
                Γ x ∈ Icc lo hi ∧
                (∀ j ≤ n, ‖iteratedFDeriv ℝ j (fun z ↦ Γ z - ΓStar) x‖ ≤ M * δ) ∧
                (∀ j ≤ n, ‖iteratedFDeriv ℝ j b x‖ ≤ K ∧
                  ‖iteratedFDeriv ℝ j (fun z ↦ b z - 1) x‖ ≤ M * ε ^ 2 ∧
                  ‖iteratedFDeriv ℝ j (fun z ↦ b z - ρ) x‖ ≤ M * ε ^ 3) ∧
                (∀ t ∈ Icc (0 : ℝ) 1, ∀ j ≤ n,
                  ‖iteratedFDeriv ℝ j (fun z ↦ fderiv ℝ Vlin z (1, 0))
                    ((1 - t) + t * b x, x)‖ ≤ M * δ ∧
                  ‖iteratedFDeriv ℝ j (fun z ↦ fderiv ℝ Glin z (1, 0))
                    ((1 - t) + t * b x, x)‖ ≤ M * δ) ∧
                (∀ j ≤ n, ‖iteratedFDeriv ℝ j eV x‖ ≤ M * (ε ^ 2 * δ) ∧
                  ‖iteratedFDeriv ℝ j eG x‖ ≤ M * (ε ^ 2 * δ)) ∧
                (∀ j ≤ n, ‖iteratedFDeriv ℝ j u x‖ ≤ M ∧ ‖iteratedFDeriv ℝ j h x‖ ≤ M)) →
              let Ri (x : Space) := V (b (J • x), J • x) -
                ε ^ 2 * layerRoot (Γ (J • x)) R₀ + ε ^ 3 * u (J • x)
              let Gi (x : Space) := G (b (J • x), J • x) +
                ε ^ 4 * layerPrimitive (Γ (J • x)) R₀ + ε ^ 5 * h (J • x)
              ∃ Vs Ps : ℝ × Space → ℝ,
                OuterSlowSolution ε c₀ ℓ J (ε ^ 2 * R₀) (3 / 2 + ε ^ 2) (m - 4)
                  (outerSlowNear J r (outerSlowCenters P)) Ri Gi Vs Ps ∧
                OuterSlowBounds ε ΓStar c₀ Csol R₀ J (ε ^ 2 * R₀) (3 / 2 + ε ^ 2) (m - 5)
                  (outerSlowNear J r (outerSlowCenters P)) Vs Ps := by
  intro A ΓStar hΓStar hmass
  obtain ⟨M₀, P₀, hM₀, hP₀, htrace⟩ := exists_roundSlow_selected_trace_collar_of_pointwise_gap
    hN hΛ B C hC m R₀ c₀ lo hi K M hlo hK hM
  obtain ⟨Csol, hCsol, J₀, hsolve⟩ := eventually_exists_outerSlow_region hm ℓ hR₀
    (hlo.trans_le hΓStar.1) hM₀ hP₀ hr hmass
  refine ⟨Csol, hCsol, J₀, ?_⟩
  filter_upwards [eventually_mem_nhdsWithin, hsolve,
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds] with ε hε hsolve hε₁
  intro J d hJ hd hchord hgap D D₁ a hDD₁ hD₁J P hD henv hcorr H₀ Gstar f hsel hheat
    Γ b eV eG u h V G hΓsm hΓpos hb heV heG hu hh hV hG hVone hGone δ ρ Vlin Glin n hbudget Ri Gi
  have hdata (p : UnitSphere) (hp : p ∈ outerSlowCenters P) := htrace hε hε₁.le hd hDD₁ hD₁J P hD henv
    hcorr H₀ ℓ Gstar hsel hheat hΓStar p (outerSlowCap r)
    (fun y hy => P.packet_gap_of_geodesic_slow_collar hp hchord hgap hy)
    hΓsm hΓpos hb heV heG hu hh hV hG hVone hGone (hbudget p hp)
  have hroot : ContDiff ℝ ∞ (fun z ↦ layerRoot (Γ z) R₀) := by
    simpa only [Function.comp_def, contDiffOn_univ] using
      (contDiffOn_layer_root_fixed R₀).comp (s := univ) hΓsm.contDiffOn (fun z _ ↦ hΓpos z)
  have hprim : ContDiff ℝ ∞ (fun z ↦ layerPrimitive (Γ z) R₀) := by
    simpa only [Function.comp_def, contDiffOn_univ] using
      (contDiffOn_layer_primitive_fixed R₀).comp (s := univ) hΓsm.contDiffOn (fun z _ ↦ hΓpos z)
  have hsJ : ContDiff ℝ ∞ (fun x : Space ↦ J • x) := contDiff_id.const_smul J
  have hbJ := hb.comp hsJ
  have hRi : ContDiff ℝ ∞ Ri :=
    ((hV.comp (hbJ.prodMk hsJ)).sub (contDiff_const.mul (hroot.comp hsJ))).add
      (contDiff_const.mul (hu.comp hsJ))
  have hGi : ContDiff ℝ ∞ Gi :=
    ((hG.comp (hbJ.prodMk hsJ)).add (contDiff_const.mul (hprim.comp hsJ))).add
      (contDiff_const.mul (hh.comp hsJ))
  have hstar : outgoingSlowTrace ε ΓStar c₀ R₀ =
      1 + ε ^ 2 * (R₀ - c₀ - ΓStar - layerRoot ΓStar R₀) := by
    unfold outgoingSlowTrace
    ring
  have hA : ΓStar + 2 * ℓ = A := sub_add_cancel A (2 * ℓ)
  exact hsolve.2 J hJ (outerSlowCenters P) isOpen_univ (fun _ _ _ _ => mem_univ _) Ri Gi
    hRi.contDiffOn hGi
    (fun p hp y w hy hw => by
      rw [hstar, hA]
      exact ⟨(hdata p hp y w hy hw).1, (hdata p hp y w hy hw).2.1⟩)
    (fun p hp y w hy hw hwm => (hdata p hp y w (by linarith only [hy])
      (hwm.trans (Nat.sub_le _ _))).2.2 hw)

end NLW
