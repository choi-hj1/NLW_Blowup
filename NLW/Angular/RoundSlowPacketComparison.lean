module

public import NLW.Angular.RoundSlowFullSolution
public import NLW.Acoustic.ScaledModelEstimate
import all NLW.Angular.RoundSlowSelectedTrace
import all NLW.Angular.RoundSlowTameMass
import NLW.Angular.TraceErrors
import NLW.Angular.LowTransfer
import NLW.Angular.ChordAngle
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The slow outgoing comparison between packets -/

public section

open Filter Set intervalIntegral
open scoped ContDiff Topology

namespace NLW

/-- The affine exterior graph uses `s = 1 + ε² c₀ − κ`. -/
@[expose] def roundSlowPacketTime (ε c₀ κ : ℝ) : ℝ := 1 + ε ^ 2 * c₀ - κ

/-- The round Laplacian datum of the comparison potential, evaluated by
splitting the initial potential and its evolved perturbation. The time-only
reference integral contributes zero. -/
@[expose] noncomputable def roundSlowPacketLaplacian (J : ℝ)
    (Gi : Space → ℝ) (G : UnitSphere → ℝ) (x : UnitSphere) : ℝ :=
  (J ^ 2)⁻¹ * sphericalLaplaceAt Gi x + (J ^ 2)⁻¹ * sphereLaplacian G x

/-- Two retained rotation words control the change of the round Laplacian
datum with its exact physical normalization. -/
theorem abs_roundSlowPacket_laplacian_sub_initial_le {J B : ℝ}
    {Gi : Space → ℝ} {G : UnitSphere → ℝ} {x : UnitSphere} (_hB : 0 ≤ B)
    (hword : ∀ ij : Fin 3 × Fin 3, |scaledSphereWord J [ij, ij] G x| ≤ B) :
    |roundSlowPacketLaplacian J Gi G x - (J ^ 2)⁻¹ * sphericalLaplaceAt Gi x| ≤ (9 / 2) * B := by
  unfold roundSlowPacketLaplacian
  rw [add_sub_cancel_left,
    congrFun (inv_sq_mul_sphereLaplacian_eq_sum_scaledSphereWord J G) x, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc
    _ ≤ (1 / 2 : ℝ) * ∑ ij : Fin 3 × Fin 3, |scaledSphereWord J [ij, ij] G x| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * ∑ _ : Fin 3 × Fin 3, B :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ij _ => hword ij) (by norm_num)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul]
      ring

/-- The affine conversion retains the actual one-sided radial derivative
on the pullback of the closed comparison interval. -/
theorem hasDerivWithinAt_roundSlowPacket_radial
    {ε c₀ κ a b q : ℝ} {V : ℝ → ℝ}
    (hV : HasDerivWithinAt V q (Icc a b) (roundSlowPacketTime ε c₀ κ)) :
    HasDerivWithinAt (fun k => V (roundSlowPacketTime ε c₀ k)) (-q)
      (roundSlowPacketTime ε c₀ ⁻¹' Icc a b) κ := by
  have hd := (hasDerivAt_id κ).const_sub (1 + ε ^ 2 * c₀)
  have hd' : HasDerivWithinAt (roundSlowPacketTime ε c₀) (-1)
      (roundSlowPacketTime ε c₀ ⁻¹' Icc a b) κ := hd.hasDerivWithinAt
  have hh := hV.comp κ hd' (fun _ hk => hk)
  simpa only [Function.comp_def, mul_neg, mul_one] using hh

/-- The time-domain slow equation gives the signed zeroth-order model equation
in the affine radial coordinate. The two summands of the Laplacian datum
are the trace and evolved perturbation terms from the slow Cauchy problem. -/
theorem roundSlowPacket_affine_model_eq_zero {ε c₀ ℓ Astar Γ J t V q : ℝ}
    {Gi : Space → ℝ} {G : UnitSphere → ℝ} {x : UnitSphere}
    (hΓ : Γ = Astar - 2 * ℓ) (hpos : outgoingSlowA ε c₀ t V ≠ 0)
    (hq : q = (-(J ^ 2)⁻¹ * sphericalLaplaceAt Gi x / 2 - Astar * ε ^ 2 +
      ε ^ 2 * Γ - ((J ^ 2)⁻¹ / 2) * sphereLaplacian G x) /
      outgoingSlowA ε c₀ t V) :
    ((1 + ε ^ 2 * c₀ - t) - 1 / V) * (-q) +
      roundSlowPacketLaplacian J Gi G x / 2 + 2 * (ε ^ 2 * ℓ) = 0 := by
  have he : (1 + ε ^ 2 * c₀ - t) - 1 / V = -outgoingSlowA ε c₀ t V := by
    unfold outgoingSlowA
    ring
  rw [he, neg_mul_neg, hq, mul_comm (outgoingSlowA ε c₀ t V),
    div_mul_cancel₀ _ hpos, hΓ]
  unfold roundSlowPacketLaplacian
  ring

/-- The logarithmic factor in the slow comparison is bounded by `2/ε`
uniformly on its outgoing time slab. -/
theorem roundSlowPacket_log_weight_le {ε R₀ t : ℝ} (hε : 0 < ε) (hR₀ : 0 < R₀)
    (ht : 0 < t) (htb : t ≤ 3 / 2) :
    1 + Real.log R₀ + Real.log (t / (ε ^ 2 * R₀)) ≤ 2 / ε := by
  have he : Real.log (t / (ε ^ 2 * R₀)) =
      Real.log t - ((2 : ℝ) * Real.log ε + Real.log R₀) := by
    rw [Real.log_div ht.ne' (mul_ne_zero (pow_ne_zero _ hε.ne') hR₀.ne'),
      Real.log_mul (pow_ne_zero _ hε.ne') hR₀.ne', Real.log_pow]
    norm_num
  have hl : -Real.log ε ≤ ε⁻¹ - 1 := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hε)
    rwa [Real.log_inv] at h
  rw [he]
  have htlog := Real.log_le_sub_one_of_pos ht
  linarith only [htlog, htb, hl, show (2 : ℝ) / ε = 2 * ε⁻¹ from rfl]

/-- A finite positive outgoing phase margin for the affine slow solution.
The positive first time derivative gives the strictly negative radial
derivative. The large starting radius bounds its contribution to
`1 + κ Rκ / R` throughout the exterior disk. -/
theorem roundSlowPacket_affine_phase_margin {ε R₀ Γ t c₀ V q : ℝ}
    (hε : 0 < ε) (hΓ : 0 < Γ) (hR₀ : 18 * Γ ≤ R₀)
    (ha : ε ^ 2 * R₀ ≤ t) (htb : t ≤ 3 / 2)
    (hshift : |ε ^ 2 * c₀| ≤ 1 / 2) (hV : 1 / 2 ≤ V)
    (hq₀ : Γ / 4 * ε ^ 2 / t ≤ q) (hq₁ : q ≤ 9 * Γ / 4 * ε ^ 2 / t) :
    -q ≤ -(Γ / 6) * ε ^ 2 ∧
      1 / 2 ≤ 1 + (1 + ε ^ 2 * c₀ - t) * (-q) / V := by
  have ht : 0 < t := (mul_pos (sq_pos_of_pos hε)
    (lt_of_lt_of_le (by positivity : 0 < 18 * Γ) hR₀)).trans_le ha
  have hVpos : 0 < V := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hV
  have hq : 0 ≤ q := (div_nonneg (mul_nonneg (div_nonneg hΓ.le (by norm_num))
    (sq_nonneg _)) ht.le).trans hq₀
  have hκ : |1 + ε ^ 2 * c₀ - t| ≤ 2 := by
    obtain ⟨hl, hu⟩ := abs_le.mp hshift
    exact abs_le.mpr ⟨by linarith only [hl, htb], by linarith only [hu, ht]⟩
  constructor
  · have h := div_le_div_of_nonneg_left (by positivity : 0 ≤ Γ / 4 * ε ^ 2) ht htb
    calc
      _ ≤ -((Γ / 4 * ε ^ 2) / (3 / 2)) := neg_le_neg ((h.trans hq₀))
      _ = _ := by ring
  · have hratio : 9 * Γ * ε ^ 2 / t ≤ 1 / 2 := by
      apply (div_le_iff₀ ht).2
      have h := mul_le_mul_of_nonneg_right hR₀ (sq_nonneg ε)
      nlinarith only [h, ha]
    have hb : |(1 + ε ^ 2 * c₀ - t) * (-q) / V| ≤ 1 / 2 := by
      rw [abs_div, abs_mul, abs_neg, abs_of_nonneg hq, abs_of_pos hVpos]
      calc
        _ ≤ (2 * (9 * Γ / 4 * ε ^ 2 / t)) / (1 / 2 : ℝ) := by
          apply div_le_div₀ (by positivity) (mul_le_mul hκ hq₁ hq (by norm_num)) (by norm_num) hV
        _ = 9 * Γ * ε ^ 2 / t := by ring
        _ ≤ _ := hratio
    linarith only [(abs_le.mp hb).1]

/-- At the equator of the affine outgoing chart, the two angular traces
determine the signed radial logarithmic derivative. The error comes only
from the initial source defect and the evolved potential word bound. -/
theorem abs_roundSlowPacket_zero_radial_charge_sub_le
    {ε c₀ Γ J Astar V q B₀ B₁ : ℝ} {Gi : Space → ℝ} {G : UnitSphere → ℝ}
    {x : UnitSphere} (hV : V ≠ 0) (hB₁ : 0 ≤ B₁)
    (hS : |-(J ^ 2)⁻¹ * sphericalLaplaceAt Gi x / 2 - Astar * ε ^ 2| ≤ B₀)
    (hword : ∀ ij : Fin 3 × Fin 3, |scaledSphereWord J [ij, ij] G x| ≤ B₁)
    (hq : q = (-(J ^ 2)⁻¹ * sphericalLaplaceAt Gi x / 2 - Astar * ε ^ 2 +
      ε ^ 2 * Γ - ((J ^ 2)⁻¹ / 2) * sphereLaplacian G x) /
      outgoingSlowA ε c₀ (1 + ε ^ 2 * c₀) V) :
    |(-q) / V + Γ * ε ^ 2| ≤ B₀ + (9 / 4) * B₁ ∧
    |roundSlowPacketLaplacian J Gi G x + 2 * Astar * ε ^ 2| ≤ 2 * B₀ + (9 / 2) * B₁ := by
  have hlam : |(J ^ 2)⁻¹ * sphereLaplacian G x| ≤ (9 / 2) * B₁ := by
    simpa only [roundSlowPacketLaplacian, add_sub_cancel_left] using
      abs_roundSlowPacket_laplacian_sub_initial_le (Gi := Gi) hB₁ hword
  have hmass : outgoingSlowA ε c₀ (1 + ε ^ 2 * c₀) V = V⁻¹ := by
    unfold outgoingSlowA
    rw [one_div]
    ring
  have hq' : (-q) / V + Γ * ε ^ 2 =
      -(-(J ^ 2)⁻¹ * sphericalLaplaceAt Gi x / 2 - Astar * ε ^ 2) +
        (1 / 2 : ℝ) * ((J ^ 2)⁻¹ * sphereLaplacian G x) := by
    rw [hq, hmass]
    field_simp [hV]
    ring
  have he : roundSlowPacketLaplacian J Gi G x + 2 * Astar * ε ^ 2 =
      (-2 : ℝ) * (-(J ^ 2)⁻¹ * sphericalLaplaceAt Gi x / 2 - Astar * ε ^ 2) +
      (J ^ 2)⁻¹ * sphereLaplacian G x := by
    unfold roundSlowPacketLaplacian
    ring
  constructor
  · rw [hq']
    calc
      _ ≤ |-( -(J ^ 2)⁻¹ * sphericalLaplaceAt Gi x / 2 - Astar * ε ^ 2)| +
        |(1 / 2 : ℝ) * ((J ^ 2)⁻¹ * sphereLaplacian G x)| := abs_add_le _ _
      _ ≤ B₀ + (1 / 2 : ℝ) * ((9 / 2) * B₁) := by
        rw [abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact add_le_add hS (mul_le_mul_of_nonneg_left hlam (by norm_num))
      _ = _ := by ring
  · rw [he]
    calc
      _ ≤ |(-2 : ℝ) * (-(J ^ 2)⁻¹ * sphericalLaplaceAt Gi x / 2 - Astar * ε ^ 2)| +
        |(J ^ 2)⁻¹ * sphereLaplacian G x| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
        exact add_le_add (mul_le_mul_of_nonneg_left hS (by norm_num)) hlam

/-- At fixed physical separation, converting a lower geodesic bound to a
chord bound loses at most one unit once the round sphere is large enough. -/
theorem sub_one_le_physical_chord_of_arc_lower
    {J d : ℝ} (hJ : 0 < J)
    (hscale : (Real.pi / 2) ^ 3 / 24 * d ^ 3 ≤ J ^ 2)
    {x y : UnitSphere} (harc : d ≤ J * sphericalArc x y) :
    d - 1 ≤ J * dist x y := by
  by_contra! h
  have hd : J * dist x y ≤ d := by linarith only [h]
  have hC : 0 ≤ (Real.pi / 2) ^ 3 / 24 := by positivity
  have hpow := pow_le_pow_left₀ (mul_nonneg hJ.le dist_nonneg) hd 3
  have herror : J ^ 2 * (J * (sphericalArc x y - dist x y)) ≤ J ^ 2 := by
    calc
      _ ≤ J ^ 2 * (J * ((Real.pi / 2) ^ 3 / 24 * dist x y ^ 3)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (sphericalArc_sub_dist_le_cubic x y).2 hJ.le) (sq_nonneg J)
      _ = (Real.pi / 2) ^ 3 / 24 * (J * dist x y) ^ 3 := by ring
      _ ≤ (Real.pi / 2) ^ 3 / 24 * d ^ 3 := mul_le_mul_of_nonneg_left hpow hC
      _ ≤ _ := hscale
  have he := (mul_le_mul_iff_of_pos_left (sq_pos_of_pos hJ)).mp
    (herror.trans_eq (mul_one _).symm)
  linarith only [harc, he, h]

/-- The members of `P.packets i` are the packet centers. A geodesic
separation of `d/4` from these points supplies the precise chord
threshold needed for the selected heat and trace estimates on the
whole enlarged slow disk. -/
theorem InwardPacketData.packet_gap_of_geodesic_slow_collar
    {N Λ : ℕ} {aStar J D d r : ℝ} (P : InwardPacketData N Λ aStar J D d)
    {p y : UnitSphere}
    (hp : ∀ i q, q ∈ P.packets i → d / 4 ≤ J * sphericalArc p q)
    (hscale : (Real.pi / 2) ^ 3 / 24 * (d / 4) ^ 3 ≤ J ^ 2)
    (hd : r + 4 ≤ 3 * d / 20) (hy : J * sphericalArc y p < r + 2) :
    ∀ i q, q ∈ P.packets i → (d / 10 + 1) / J ≤ dist y q := by
  intro i q hq
  have hJ := zero_lt_one.trans_le P.radius_ge_one
  have hsep := sub_one_le_physical_chord_of_arc_lower hJ hscale (hp i q hq)
  have htri := mul_le_mul_of_nonneg_left (dist_triangle p y q) hJ.le
  rw [mul_add, dist_comm p y] at htri
  have hc := mul_le_mul_of_nonneg_left (dist_le_sphericalArc y p) hJ.le
  apply (div_le_iff₀ hJ).2
  linarith only [hsep, htri, hc, hd, hy]

/-- A fixed packet separation imposes only a fixed lower bound on the
physical sphere radius for the chord conversion. -/
theorem exists_roundSlowPacket_chord_threshold (d : ℝ) :
    ∃ J₀ : ℝ, ∀ J ≥ J₀, 0 < J ∧ (Real.pi / 2) ^ 3 / 24 * (d / 4) ^ 3 ≤ J ^ 2 := by
  let C := (Real.pi / 2) ^ 3 / 24 * (d / 4) ^ 3
  refine ⟨max 1 C, fun J hJ => ?_⟩
  have h₁ : 1 ≤ J := (le_max_left _ _).trans hJ
  exact ⟨zero_lt_one.trans_le h₁, (le_max_right _ _).trans (hJ.trans (le_self_pow₀ h₁ (by norm_num)))⟩


/-- The selected-trace estimates require the exterior chord threshold at
each point of the collar. They apply to any geometry supplying that threshold,
including a geodesic packet-center condition with one unit of slack. -/
theorem exists_roundSlow_selected_trace_collar_of_pointwise_gap
    {N Λ : ℕ} (hN : 1 ≤ N) (hΛ : 4 ≤ Λ)
    (B C : ℕ → ℝ) (hC : ∀ m, 0 ≤ C m)
    (m : ℕ) (R₀ c₀ lo hi K M : ℝ) (hlo : 0 < lo) (hK : 1 ≤ K) (hM : 0 ≤ M) :
    ∃ L P₀ : ℝ, 0 ≤ L ∧ 0 ≤ P₀ ∧ ∀ {ε J d : ℝ}, 0 < ε → ε ≤ 1 → 1 ≤ d →
        let D := ε ^ (-1 / 256 : ℝ)
        let D₁ := ε ^ (-1 / 128 : ℝ)
        let a := 1 - ε ^ (1 / 8 : ℝ)
        120 * D ≤ D₁ → D₁ ≤ J →
        ∀ {aStar : ℝ} (P : InwardPacketData N Λ aStar J D d) (hD : 1 ≤ D),
          (∀ k j x, ‖iteratedFDeriv ℝ j (P.envelope k) x‖ ≤ C j) →
          (∀ j x, ‖iteratedFDeriv ℝ j (fun z : Space ↦
            ((Λ : ℝ) ^ 2 * N) * P.correction z) x‖ ≤ B j * ((d / J)⁻¹) ^ j) →
          ∀ (H₀ : InwardSmoothBackground a) (ℓ Gstar : ℝ),
            let f := globalFirstHeatSource N Λ P.centers P.envelope P.radius_ge_one hD
            let A := aStar / ((Λ : ℝ) ^ 2 * N)
            let ΓStar := A - 2 * ℓ
            inward_adjusted_heat_rule J D₁ P.correction 0 f H₀ →
            SolvesInwardSphericalHeat J f H₀ → ΓStar ∈ Icc lo hi →
            ∀ (p : UnitSphere) (r : ℝ),
              (∀ y : UnitSphere, J * sphericalArc y p < r + 2 →
                ∀ i q, q ∈ P.packets i → (d / 10 + 1) / J ≤ dist y q) →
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
              (∀ y : UnitSphere, J * sphericalArc y p < r + 2 →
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
              let Rstar := 1 + ε ^ 2 * (R₀ - c₀ - ΓStar - layerRoot ΓStar R₀)
              ∀ (y : UnitSphere) (w : List (Fin 3 × Fin 3)), J * sphericalArc y p < r + 2 → w.length ≤ m →
                |scaledAngularWord J w (fun x ↦ Ri x - Rstar) y| ≤ L * ε ^ (2 + 1 / 256 : ℝ) ∧
                |scaledAngularWord J w (fun x ↦
                  -(J ^ 2)⁻¹ * sphericalLaplaceAt Gi x / 2 - A * ε ^ 2) y|
                    ≤ L * ε ^ (2 + 1 / 256 : ℝ) ∧
                (0 < w.length → |scaledAngularWord J w Gi y| ≤ P₀ * ε ^ 2 * D₁ ^ 2) := by
  obtain ⟨HT, hHT, hheat⟩ := exists_round_slow_selected_heat_coefficient_bounds hN hΛ B C hC
  obtain ⟨HA, hHA, hheatA⟩ := exists_round_slow_selected_heat_amplitude_word_bound hN hΛ B C hC
  let n := m + 2
  obtain ⟨E, hE, herr⟩ := exists_round_slow_moving_trace_error_jets n R₀ c₀ lo hi K M hlo hK hM
  let T := ((n : ℝ) + 1) ^ n * E
  have hT : 0 ≤ T := by positivity
  let L := HT m + (9 / 4) * T
  refine ⟨L, HA m + T, add_nonneg (hHT m) (mul_nonneg (by norm_num) hT),
    add_nonneg (hHA m) hT, ?_⟩
  intro ε J d hε hε₁ hd D D₁ a hDD₁ hD₁J aStar P hD henv hcorr H₀ ℓ Gstar f A ΓStar
    hsel hsolve hΓStar p r hfar Γ b eV eG u h V G hΓ hΓpos hb heV heG hu hh hV hG
    hVone hGone δ ρ Vlin Glin n' hbudget Ri Gi Rstar y w hy hw
  have hε2δ : ε ^ 2 * δ = ε ^ (2 + 1 / 256 : ℝ) := by
    dsimp only [δ]
    rw [Real.rpow_add hε]
    norm_num
  have hcoeff := hheat hε hε₁ hd hDD₁ hD₁J P hD henv hcorr H₀ hsel hsolve ℓ m w hw y
    (hfar y hy)
  obtain ⟨hbox, hΓjet, hbjet, hslope, hejet, hlayerjet⟩ := hbudget y hy
  let eR := fun z ↦ ((Vlin (b z, z) - Vlin (1, z) + eV z) + (-1 : ℝ) * (b z - ρ)) +
    (-(ε ^ 2)) * (layerRoot (Γ z) R₀ - layerRoot ΓStar R₀) + ε ^ 3 * u z
  let eP := fun z ↦ ((Glin (b z, z) - Glin (1, z) + eG z) + (1 / 2 : ℝ) * (b z - ρ)) +
    ε ^ 4 * layerPrimitive (Γ z) R₀ + ε ^ 5 * h z
  have hjets : ∀ j ≤ n,
      ‖iteratedFDeriv ℝ j eR (J • (y : Space))‖ ≤ E * (ε ^ 2 * δ) ∧
      ‖iteratedFDeriv ℝ j eP (J • (y : Space))‖ ≤ E * (ε ^ 2 * δ) :=
    herr hε hε₁ hΓStar hΓ hΓpos hb heV heG hu hh hV hG _ hbox hΓjet hbjet hslope hejet hlayerjet
  have hroot : ContDiff ℝ ∞ (fun z ↦ layerRoot (Γ z) R₀) := by
    simpa only [Function.comp_def, contDiffOn_univ] using
      (contDiffOn_layer_root_fixed R₀).comp (s := univ) hΓ.contDiffOn (fun z _ ↦ hΓpos z)
  have hprim : ContDiff ℝ ∞ (fun z ↦ layerPrimitive (Γ z) R₀) := by
    simpa only [Function.comp_def, contDiffOn_univ] using
      (contDiffOn_layer_primitive_fixed R₀).comp (s := univ) hΓ.contDiffOn (fun z _ ↦ hΓpos z)
  have hsV : ContDiff ℝ ∞ Vlin := hV.add (contDiff_fst.sub contDiff_const)
  have hsG : ContDiff ℝ ∞ Glin := hG.sub ((contDiff_fst.sub contDiff_const).div_const 2)
  have hsR : ContDiff ℝ ∞ eR :=
    (((((hsV.comp (hb.prodMk contDiff_id)).sub (hsV.comp (contDiff_const.prodMk contDiff_id))).add
      heV).add (contDiff_const.mul (hb.sub contDiff_const))).add
      (contDiff_const.mul (hroot.sub contDiff_const))).add (contDiff_const.mul hu)
  have hsP : ContDiff ℝ ∞ eP :=
    (((((hsG.comp (hb.prodMk contDiff_id)).sub (hsG.comp (contDiff_const.prodMk contDiff_id))).add
      heG).add (contDiff_const.mul (hb.sub contDiff_const))).add
      (contDiff_const.mul hprim)).add (contDiff_const.mul hh)
  have hword (v : List (Fin 3 × Fin 3)) (hv : v.length ≤ n) {e : Space → ℝ} (he : ContDiff ℝ ∞ e)
      (hjet : ∀ j ≤ n, ‖iteratedFDeriv ℝ j e (J • (y : Space))‖ ≤ E * (ε ^ 2 * δ)) :
      |scaledAngularWord J v (fun z ↦ e (J • z)) y| ≤ T * (ε ^ 2 * δ) := by
    have hv' : (v.length : ℝ) ≤ n := by exact_mod_cast hv
    have hv₀ : (0 : ℝ) ≤ (v.length : ℝ) + 1 := by positivity
    have hn₁ : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hpw : ((v.length : ℝ) + 1) ^ v.length ≤ ((n : ℝ) + 1) ^ n :=
      (pow_le_pow_left₀ hv₀ (add_le_add hv' le_rfl) _).trans (pow_le_pow_right₀ hn₁ hv)
    calc
      _ ≤ ((v.length : ℝ) + 1) ^ v.length * (E * (ε ^ 2 * δ)) :=
        abs_scaledAngularWord_physical_pullback_le P.radius_ge_one he y v
          (fun j hj ↦ hjet j (hj.trans hv))
      _ ≤ ((n : ℝ) + 1) ^ n * (E * (ε ^ 2 * δ)) :=
        mul_le_mul_of_nonneg_right hpw (mul_nonneg hE (mul_nonneg (sq_nonneg ε)
          (Real.rpow_nonneg hε.le _)))
      _ = T * (ε ^ 2 * δ) := by rw [mul_assoc]
  let Q (z : Space) := (2 * ℓ + 2 * fderiv ℝ H₀.value (1, z) (1, 0)) + ΓStar
  have ha : a < 1 := sub_lt_self _ (Real.rpow_pos_of_pos hε _)
  have hQ : ContDiff ℝ ∞ Q :=
    (contDiff_const.add (contDiff_const.mul (contDiff_background_velocity ha H₀))).add
      contDiff_const
  have hsJ : ContDiff ℝ ∞ (fun x : Space ↦ J • x) := contDiff_id.const_smul J
  have hRi : Ri = (fun x ↦ Rstar + ε ^ 2 * Q x + eR (J • x)) := by
    funext x
    dsimp only [Ri, Rstar, Q, eR, Vlin, ρ]
    rw [hVone]
    ring
  have hGi : Gi = (fun x ↦ (Gstar + (ρ - 1) / 2) + ε ^ 2 * H₀.value (1, x) + eP (J • x)) := by
    funext x
    dsimp only [Gi, eP, Glin]
    rw [hGone]
    ring
  have hout := round_slow_cutoff_word_bounds_of_trace_errors
    (ε := ε) (Rstar := Rstar) (Gstar := Gstar + (ρ - 1) / 2)
    (zero_lt_one.trans_le P.radius_ge_one) y w hw hQ
    (contDiff_background_slice ha H₀) (hsR.comp hsJ) (hsP.comp hsJ)
    hcoeff.1 hcoeff.2
    (hword w (by omega) hsR (fun j hj ↦ (hjets j hj).1))
    (fun v hv ↦ hword v hv hsP (fun j hj ↦ (hjets j hj).2))
  refine ⟨?_, ?_, ?_⟩
  · rw [hRi, ← hε2δ]
    refine hout.1.trans ?_
    have hεδ : 0 ≤ ε ^ 2 * δ := by positivity
    calc
      _ = (HT m + T) * (ε ^ 2 * δ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (add_le_add le_rfl (le_mul_of_one_le_left hT (by norm_num : (1 : ℝ) ≤ 9 / 4))) hεδ
  · rw [hGi, ← hε2δ]
    exact hout.2.trans_eq (by dsimp only [L]; ring)
  · intro hwp
    have hH := contDiff_background_slice ha H₀
    have heP : ContDiff ℝ ∞ (fun z : Space => eP (J • z)) := hsP.comp hsJ
    have heqGi : Gi = (fun x : Space => (Gstar + (ρ - 1) / 2) +
        (eP (J • x) + ε ^ 2 * H₀.value (1, x))) := by
      rw [hGi]
      funext x
      ring
    rw [heqGi, scaledAngularWord_const_add J _ w
      (heP.add (contDiff_const.mul hH)) hwp, scaledAngularWord_add_const_mul J (ε ^ 2) w heP hH]
    have hH₀ := hheatA hε hε₁ hd hDD₁ hD₁J P hD henv hcorr H₀ hsel m w hw y
    have hb₁ : 1 ≤ D₁ ^ 2 := (trace_scales_bounds hε hε₁).2.2.2.2
    have hδ₁ : δ ≤ 1 := Real.rpow_le_one hε.le hε₁ (by norm_num)
    have hδD : δ ≤ D₁ ^ 2 := hδ₁.trans hb₁
    have hEw := hword w (by omega) hsP (fun j hj => (hjets j hj).2)
    calc
      _ ≤ T * (ε ^ 2 * δ) + ε ^ 2 * (HA m * D₁ ^ 2) := by
        refine (abs_add_le _ _).trans (add_le_add hEw ?_)
        rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
        exact mul_le_mul_of_nonneg_left hH₀ (sq_nonneg ε)
      _ ≤ T * (ε ^ 2 * D₁ ^ 2) + ε ^ 2 * (HA m * D₁ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδD (sq_nonneg ε)) hT) le_rfl
      _ = _ := by ring

/-- The selected collar solution gives an affine packet-exterior comparison
with a positive radial phase margin, exact model identity, and the signed
charge at the section `κ = 0`. Both radial derivatives use the actual
potential and velocity of the same slow solution. -/
theorem eventually_exists_roundSlow_packet_affine_margin
    {N Λ : ℕ} (hN : 1 ≤ N) (hΛ : 4 ≤ Λ)
    (B C : ℕ → ℝ) (hC : ∀ m, 0 ≤ C m) {m : ℕ} (hm : 8 ≤ m)
    (R₀ c₀ lo hi K M aStar ℓ Rcap : ℝ)
    (hR₀ : 1 ≤ R₀) (hlo : 0 < lo) (hK : 1 ≤ K) (hM : 0 ≤ M)
    (hcap : 0 < Rcap) :
    let A := aStar / ((Λ : ℝ) ^ 2 * N)
    let ΓStar := A - 2 * ℓ
    ΓStar ∈ Icc lo hi →
    8 * (|c₀| + ΓStar * (1 + Real.log R₀)) + 12 * ΓStar < R₀ →
    4 * (4 * (|c₀| + ΓStar * (1 + Real.log R₀)) + 6 * ΓStar) *
      (1 + Real.log R₀) ≤ R₀ →
    ∃ Ccharge ≥ (0 : ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {J d : ℝ},
      1 ≤ d → 4 ≤ J → Rcap + 2 ≤ J / 2 →
      (Real.pi / 2) ^ 3 / 24 * (Rcap + 1) ^ 3 ≤ J ^ 2 / 2 →
      (Real.pi / 2) ^ 3 / 24 * (d / 4) ^ 3 ≤ J ^ 2 →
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
            ∀ (p : UnitSphere),
              (∀ i q, q ∈ P.packets i → d / 4 ≤ J * sphericalArc p q) →
              Rcap + 4 ≤ 3 * d / 20 →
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
              (∀ y : UnitSphere, J * sphericalArc y p < Rcap + 2 →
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
              let aOut := ε ^ 2 * R₀
              let S (x : UnitSphere) := -(J ^ 2)⁻¹ * sphericalLaplaceAt Gi (x : Space) / 2 - A * ε ^ 2
              let disk := {x : UnitSphere | J * sphericalArc x p < Rcap}
              let I := Icc aOut (3 / 2)
              ∃ (r : ℝ → ℝ) (W G : ℝ → C(UnitSphere, ℝ)),
                EqOn (fun x => r aOut + W aOut x) (fun x : UnitSphere => Ri x) disk ∧
                1 + ε ^ 2 * c₀ ∈ I ∧
                (∀ κ : ℝ, roundSlowPacketTime ε c₀ κ ∈ I → ∀ x ∈ disk,
                  let t := roundSlowPacketTime ε c₀ κ
                  let V (s : ℝ) := r s + W s x
                  let P (s : ℝ) := Gi x - (∫ u in aOut..s, r u) / 2 + G s x
                  let Q := (S x + ε ^ 2 * ΓStar - ((J ^ 2)⁻¹ / 2) * sphereLaplacian (G t) x) /
                    outgoingSlowA ε c₀ t (V t)
                  HasDerivWithinAt (fun k => V (roundSlowPacketTime ε c₀ k)) (-Q)
                    (roundSlowPacketTime ε c₀ ⁻¹' I) κ ∧
                  HasDerivWithinAt (fun k => P (roundSlowPacketTime ε c₀ k)) (V t / 2)
                    (roundSlowPacketTime ε c₀ ⁻¹' I) κ ∧
                  P aOut = Gi x ∧
                  (1 / 2 : ℝ) ≤ V t ∧ V t ≤ 3 / 2 ∧
                  0 < 1 / V t - κ ∧ -Q ≤ -(ΓStar / 6) * ε ^ 2 ∧
                  (1 / 2 : ℝ) ≤ 1 + κ * (-Q) / V t ∧
                  (κ - 1 / V t) * (-Q) +
                    roundSlowPacketLaplacian J Gi (G t) x / 2 + 2 * (ε ^ 2 * ℓ) = 0) ∧
                ∀ x ∈ disk,
                  let t := 1 + ε ^ 2 * c₀
                  let V := r t + W t x
                  let Q := (S x + ε ^ 2 * ΓStar - ((J ^ 2)⁻¹ / 2) * sphereLaplacian (G t) x) /
                    outgoingSlowA ε c₀ t V
                  |(-Q) / V + ΓStar * ε ^ 2| ≤ Ccharge * ε ^ (2 + (1 / 256 : ℝ) / 2) ∧
                  |roundSlowPacketLaplacian J Gi (G t) x + 2 * A * ε ^ 2| ≤
                    2 * Ccharge * ε ^ (2 + (1 / 256 : ℝ) / 2) := by
  intro A ΓStar hΓStar hlarge hmass
  obtain ⟨M₀, P₀, hM₀, hP₀, htrace⟩ := exists_roundSlow_selected_trace_collar_of_pointwise_gap
    hN hΛ B C hC m R₀ c₀ lo hi K M hlo hK hM
  obtain ⟨Csol, hCsol, hsolve⟩ := eventually_exists_roundSlow_full_of_local_data
    hm hR₀ (hlo.trans_le hΓStar.1) hM₀ hcap hP₀ hlarge hmass
  let D₀ := M₀ + (9 / 4) * 268
  have hD₀ : 0 < D₀ := by dsimp only [D₀]; linarith only [hM₀]
  have hΓ : 0 < ΓStar := hlo.trans_le hΓStar.1
  have hR₀Γ : 18 * ΓStar ≤ R₀ := by
    have hlog := Real.log_nonneg hR₀
    have he := mul_nonneg hΓ.le hlog
    linarith only [hlarge, abs_nonneg c₀, he, hΓ]
  refine ⟨D₀, hD₀.le, ?_⟩
  let ν : ℝ := (1 / 256 : ℝ) / 2
  have hν : 0 < ν := by norm_num [ν]
  have hpowT : Tendsto (fun ε : ℝ => ε ^ ν) (𝓝[>] 0) (𝓝 0) := by
    have hh : Tendsto (fun ε : ℝ => ε ^ ν) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ ν)) :=
      (Real.continuousAt_rpow_const 0 ν (Or.inr hν.le)).continuousWithinAt (s := Ioi 0)
    rwa [Real.zero_rpow hν.ne'] at hh
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ^ ν < ΓStar / (2 * D₀) :=
    hpowT.eventually (gt_mem_nhds (div_pos hΓ (by positivity)))
  have hpar : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ε < 1 / (4 * (1 + Csol + R₀ + |c₀|)) :=
    (gt_mem_nhds (show (0 : ℝ) < 1 / (4 * (1 + Csol + R₀ + |c₀|)) by positivity)).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [eventually_mem_nhdsWithin, hsolve, hsmall, hpar,
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with ε hε hsolve hsmall hpar hε₁
  intro J d hd hJ harea hscale hchord D D₁ a hDD₁ hD₁J P hD henv hcorr H₀ Gstar f hsel hheat
    p hp hgap Γ b eV eG u h V G hΓsm hΓpos hb heV heG hu hh hV hG hVone hGone δ ρ
    Vlin Glin n hbudget Ri Gi aOut S disk I
  have hεpos : 0 < ε := hε
  have hεle : ε ≤ 1 := hε₁.le
  have hsmallE : ε * (4 * (1 + Csol + R₀ + |c₀|)) ≤ 1 :=
    ((lt_div_iff₀ (by positivity)).1 hpar).le
  have hεsq : ε ^ 2 ≤ ε := by nlinarith only [mul_nonneg hεpos.le (sub_nonneg.mpr hεle)]
  have haOut4 : aOut ≤ 1 / 4 := by
    change ε ^ 2 * R₀ ≤ 1 / 4
    have h := mul_le_mul_of_nonneg_right hεsq (by positivity : 0 ≤ R₀)
    nlinarith only [h, hsmallE, mul_nonneg hεpos.le hCsol,
      mul_nonneg hεpos.le (abs_nonneg c₀), hεpos.le]
  have hshift : |ε ^ 2 * c₀| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
    have h := mul_le_mul_of_nonneg_right hεsq (abs_nonneg c₀)
    nlinarith only [h, hsmallE, mul_nonneg hεpos.le hCsol,
      mul_nonneg hεpos.le (zero_le_one.trans hR₀), hεpos.le]
  have haOut : 0 < aOut := mul_pos (sq_pos_of_pos hεpos) (zero_lt_one.trans_le hR₀)
  have hab : aOut < 3 / 2 := by linarith only [haOut4]
  have ht0 : 1 + ε ^ 2 * c₀ ∈ I :=
    ⟨by linarith only [haOut4, (abs_le.mp hshift).1], by linarith only [(abs_le.mp hshift).2]⟩
  have hfar (y : UnitSphere) (hy : J * sphericalArc y p < Rcap + 2) :=
    P.packet_gap_of_geodesic_slow_collar hp hchord hgap hy
  have hdata := htrace hεpos hεle hd hDD₁ hD₁J P hD henv hcorr H₀ ℓ Gstar hsel hheat
    hΓStar p Rcap hfar hΓsm hΓpos hb heV heG hu hh hV hG hVone hGone hbudget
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
  obtain ⟨r, W, G', _, _, _, hinit, hpde, hwords, hlog, _, _⟩ :=
    hsolve hJ harea hscale p isOpen_univ (fun _ _ => mem_univ _) Ri Gi A hRi.contDiffOn hGi hab le_rfl
      (fun x w hx hw => by
        rw [hstar]
        exact ⟨(hdata x w hx hw).1, (hdata x w hx hw).2.1⟩)
      (fun x hx w hp hw => (hdata x w (by
        change J * sphericalArc x p < Rcap at hx
        linarith only [hx]) (hw.trans (Nat.sub_le _ _))).2.2 hp)
  have hlower (t : ℝ) (ht : t ∈ I) (x : UnitSphere) :
      1 / 2 ≤ r t + W t x ∧ r t + W t x ≤ 3 / 2 := by
    have hl := roundSlowPacket_log_weight_le hεpos (zero_lt_one.trans_le hR₀)
      (haOut.trans_le ht.1) ht.2
    have hh := (hlog t ht x).trans (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ Csol * ε ^ 2))
    have he : Csol * ε ^ 2 * (2 / ε) = 2 * Csol * ε := by field_simp [hεpos.ne']
    rw [he] at hh
    have hεC : 2 * Csol * ε ≤ 1 / 2 := by
      nlinarith only [hsmallE, mul_nonneg hεpos.le (zero_le_one.trans hR₀),
        mul_nonneg hεpos.le (abs_nonneg c₀), hεpos.le]
    obtain ⟨hl, hu⟩ := abs_le.mp (hh.trans hεC)
    exact ⟨by linarith only [hl], by linarith only [hu]⟩
  have hS (x : UnitSphere) (hx : x ∈ disk) : |S x| ≤ M₀ * ε ^ (2 + ν) := by
    have hx' : J * sphericalArc x p < Rcap + 2 := by
      change J * sphericalArc x p < Rcap at hx
      linarith only [hx]
    have h := (hdata x [] hx' (Nat.zero_le _)).2.1
    rw [scaledAngularWord] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hεpos hεle (by dsimp only [ν]; norm_num)) hM₀)
  have hGwords (t : ℝ) (ht : t ∈ I) (x : UnitSphere) (ij : Fin 3 × Fin 3) :
      |scaledSphereWord J [ij, ij] (G' t) x| ≤ 268 * ε ^ (2 + ν) := by
    rw [← Real.norm_eq_abs]
    exact (hwords [ij, ij] (by simp; omega) t ht x).2
  have hF (t : ℝ) (ht : t ∈ I) (x : UnitSphere) (hx : x ∈ disk) :
      0 < S x + ε ^ 2 * ΓStar - ((J ^ 2)⁻¹ / 2) * sphereLaplacian (G' t) x := by
    have hlap := abs_roundSlowPacket_laplacian_sub_initial_le (Gi := Gi)
      (show 0 ≤ 268 * ε ^ (2 + ν) by positivity) (hGwords t ht x)
    rw [roundSlowPacketLaplacian, add_sub_cancel_left] at hlap
    have hlap' : |((J ^ 2)⁻¹ / 2) * sphereLaplacian (G' t) x| ≤
        (9 / 4) * (268 * ε ^ (2 + ν)) := by
      rw [show ((J ^ 2)⁻¹ / 2) * sphereLaplacian (G' t) x =
        (1 / 2 : ℝ) * ((J ^ 2)⁻¹ * sphereLaplacian (G' t) x) by ring, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact (mul_le_mul_of_nonneg_left hlap (by norm_num)).trans_eq (by ring)
    have he : |S x - ((J ^ 2)⁻¹ / 2) * sphereLaplacian (G' t) x| ≤ D₀ * ε ^ (2 + ν) :=
      (abs_sub _ _).trans ((add_le_add (hS x hx) hlap').trans_eq (by dsimp only [D₀]; ring))
    have hE : D₀ * ε ^ (2 + ν) ≤ ΓStar / 2 * ε ^ 2 := by
      have hh := (lt_div_iff₀ (show 0 < 2 * D₀ by positivity)).1 hsmall
      have hc : D₀ * ε ^ ν ≤ ΓStar / 2 := (le_div_iff₀ (by norm_num)).2
        (show D₀ * ε ^ ν * 2 ≤ ΓStar from (by calc
          _ = ε ^ ν * (2 * D₀) := by ring
          _ ≤ ΓStar := hh.le))
      rw [Real.rpow_add hεpos, Real.rpow_two]
      exact (show D₀ * (ε ^ 2 * ε ^ ν) = (D₀ * ε ^ ν) * ε ^ 2 by ring).le.trans
        (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
    linarith only [(abs_le.mp (he.trans hE)).1, mul_pos hΓ (sq_pos_of_pos hεpos)]
  refine ⟨r, W, G', hinit, ht0, ?_, ?_⟩
  · intro κ ht x hx t V Pcomp Q
    obtain ⟨hV, hP, hPi, hQ₀, hQ₁⟩ := hpde t ht x hx
    have hκ : κ = 1 + ε ^ 2 * c₀ - t := by dsimp only [t, roundSlowPacketTime]; ring
    have hv := hlower t ht x
    have hamp := roundSlowPacket_affine_phase_margin hεpos hΓ hR₀Γ ht.1 ht.2 hshift hv.1 hQ₀ hQ₁
    have hQpos : 0 < Q := (div_pos (mul_pos (div_pos hΓ (by norm_num))
      (sq_pos_of_pos hεpos)) (haOut.trans_le ht.1)).trans_le hQ₀
    have hApos : 0 < outgoingSlowA ε c₀ t (V t) :=
      (div_pos_iff.mp hQpos).resolve_right (fun h => (not_lt_of_gt (hF t ht x hx)) h.1) |>.2
    refine ⟨hasDerivWithinAt_roundSlowPacket_radial hV, ?_, hPi, hv.1, hv.2, ?_, hamp.1,
      ?_, ?_⟩
    · convert hasDerivWithinAt_roundSlowPacket_radial hP using 1
      ring
    · rw [hκ]
      convert hApos using 1
      unfold outgoingSlowA
      ring
    · exact hκ.symm ▸ hamp.2
    · rw [hκ]
      exact roundSlowPacket_affine_model_eq_zero rfl hApos.ne' rfl
  · intro x hx t V Q
    have hv : V ≠ 0 := ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hlower t ht0 x).1)
    have hh := abs_roundSlowPacket_zero_radial_charge_sub_le (q := Q) hv
      (show 0 ≤ 268 * ε ^ (2 + ν) by positivity) (hS x hx) (hGwords t ht0 x) rfl
    refine ⟨hh.1.trans_eq ?_, hh.2.trans_eq ?_⟩ <;> dsimp only [D₀, ν] <;> ring


/-- Integrating the logarithmic graph-energy inequality gives a polynomial
loss in the starting time. The forcing and initial energy enter separately. -/
theorem roundSlowPacket_energy_le_of_logarithmic_rate
    {a b F : ℝ} {E E' : ℝ → ℝ} (n : ℕ) (ha : 0 < a) (hab : a < b)
    (hF : 0 ≤ F) (hEc : ContinuousOn E (Icc a b))
    (hE : ∀ t ∈ Icc a b, HasDerivWithinAt E (E' t) (Icc a b) t)
    (hRate : ∀ t ∈ Icc a b, E' t ≤ (n : ℝ) * E t / t + F)
    {t : ℝ} (ht : t ∈ Icc a b) :
    E t ≤ (t / a) ^ n * (E a + F * (t - a)) := by
  let H (t : ℝ) := E t / t ^ n - (F / a ^ n) * (t - a)
  have hc : ContinuousOn H (Icc a b) :=
    (hEc.div ((continuous_id : Continuous (fun s : ℝ => s)).pow n).continuousOn (fun s hs => pow_ne_zero _ (ha.trans_le hs.1).ne')).sub
      ((continuous_const.mul (continuous_id.sub continuous_const)).continuousOn)
  have hHd (s : ℝ) (hs : s ∈ Ioo a b) :
      HasDerivAt H ((E' s - (n : ℝ) * E s / s) / s ^ n - F / a ^ n) s := by
    have hsI := Ioo_subset_Icc_self hs
    have hspos := ha.trans hs.1
    have hpowpos := pow_pos hspos n
    have hd := (hE s hsI).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    have hpow : HasDerivAt (fun y : ℝ => y ^ n) ((n : ℝ) * s ^ (n - 1)) s := by
      have hp := (hasDerivAt_id s).pow n
      exact (hp.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv (by
        simp only [id_eq, mul_one])
    have htder := ((hasDerivAt_id s).sub_const a).const_mul (F / a ^ n)
    have hh := (hd.div hpow hpowpos.ne').sub htder
    have hrepr : (n : ℝ) * s ^ (n - 1) = ((n : ℝ) / s) * s ^ n := by
      cases n with
      | zero => simp
      | succ n =>
        simp only [Nat.succ_sub_one, pow_succ]
        field_simp [hspos.ne']
    convert hh using 1
    · funext u
      rfl
    · simp only [mul_one]
      rw [hrepr]
      field_simp [hpowpos.ne', hspos.ne', ne_of_gt (pow_pos ha n)]
  have hanti : AntitoneOn H (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hc ?_ ?_
    · rw [interior_Icc]
      exact fun s hs => (hHd s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(hHd s hs).deriv]
      apply sub_nonpos.mpr
      exact (div_le_div_of_nonneg_right (by linarith only [hRate s (Ioo_subset_Icc_self hs)])
        (pow_nonneg (ha.trans hs.1).le _)).trans
        (div_le_div_of_nonneg_left hF (pow_pos ha n) (pow_le_pow_left₀ ha.le hs.1.le n))
  have htA : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have he := hanti htA ht ht.1
  change E t / t ^ n - (F / a ^ n) * (t - a) ≤
    E a / a ^ n - (F / a ^ n) * (a - a) at he
  rw [sub_self, mul_zero, sub_zero] at he
  have hdiv : E t / t ^ n ≤ (E a + F * (t - a)) / a ^ n := by
    rw [add_div, mul_div_right_comm]
    linarith only [he]
  have htpos := ha.trans_le ht.1
  calc
    E t ≤ ((E a + F * (t - a)) / a ^ n) * t ^ n := (div_le_iff₀ (pow_pos htpos n)).1 hdiv
    _ = _ := by rw [div_pow]; ring

/-- The integrated graph comparison loses only finitely many powers of
`ε`. A weighted square bound from the energy controls the radial
derivative error, and the trace and residual accuracies give the sign. -/
theorem roundSlowPacket_radial_margin_of_graph_energy
    {a b ε c : ℝ} {E E' : ℝ → ℝ} {reference actual : ℝ → ℝ}
    (n d : ℕ) (hε : 0 < ε) (ha : ε ^ 2 ≤ a) (hab : a < b) (hb : b ≤ 3 / 2)
    (hc : 0 < c)
    (hsmall : ε ^ 2 * ((3 / 2) ^ n * (5 / 2)) ≤ (c / 2) ^ 2)
    (hEc : ContinuousOn E (Icc a b))
    (hE : ∀ t ∈ Icc a b, HasDerivWithinAt E (E' t) (Icc a b) t)
    (hRate : ∀ t ∈ Icc a b, E' t ≤ (n : ℝ) * E t / t + ε ^ (2 * (n + d + 3)))
    (hTrace : E a ≤ ε ^ (2 * (n + d + 3)))
    (hRead : ∀ t ∈ Icc a b, ε ^ (2 * d) * (actual t - reference t) ^ 2 ≤ E t)
    (hReference : ∀ t ∈ Icc a b, reference t ≤ -c * ε ^ 2)
    {t : ℝ} (ht : t ∈ Icc a b) :
    actual t ≤ -(c / 2) * ε ^ 2 := by
  have ha₀ : 0 < a := (sq_pos_of_pos hε).trans_le ha
  have hF : 0 ≤ ε ^ (2 * (n + d + 3)) := pow_nonneg hε.le _
  have htpos := ha₀.trans_le ht.1
  have hEbound := roundSlowPacket_energy_le_of_logarithmic_rate n ha₀ hab hF hEc hE hRate ht
  have hspan : t - a ≤ 3 / 2 := by linarith only [ht.2.trans hb, ha₀]
  have hbase : E a + ε ^ (2 * (n + d + 3)) * (t - a) ≤ (5 / 2) * ε ^ (2 * (n + d + 3)) := by
    have h := mul_le_mul_of_nonneg_left hspan hF
    linarith only [hTrace, h]
  have htdiv : t / a ≤ (3 / 2) / ε ^ 2 :=
    div_le_div₀ (by norm_num) (ht.2.trans hb) (sq_pos_of_pos hε) ha
  have hscaled : E t ≤ ((3 / 2) ^ n * (5 / 2)) * ε ^ (2 * d + 6) := by
    calc
      E t ≤ (t / a) ^ n * (E a + ε ^ (2 * (n + d + 3)) * (t - a)) := hEbound
      _ ≤ ((3 / 2) / ε ^ 2) ^ n * ((5 / 2) * ε ^ (2 * (n + d + 3))) :=
        mul_le_mul (pow_le_pow_left₀ (div_nonneg htpos.le ha₀.le) htdiv _)
          hbase (by
            have hnon : 0 ≤ E t := (mul_nonneg (pow_nonneg hε.le _) (sq_nonneg _)).trans (hRead t ht)
            by_contra! hneg
            have hneg' := mul_neg_of_pos_of_neg (pow_pos (div_pos htpos ha₀) n) hneg
            linarith only [hneg', hnon, hEbound]) (by positivity)
      _ = _ := by
        rw [div_pow, ← pow_mul, show 2 * (n + d + 3) = 2 * n + (2 * d + 6) by omega, pow_add]
        field_simp [pow_ne_zero _ hε.ne']
  have herrSq : (actual t - reference t) ^ 2 ≤ ((3 / 2) ^ n * (5 / 2)) * ε ^ 6 := by
    apply (mul_le_mul_iff_of_pos_left (pow_pos hε (2 * d))).mp
    calc
      _ ≤ E t := hRead t ht
      _ ≤ ((3 / 2) ^ n * (5 / 2)) * ε ^ (2 * d + 6) := hscaled
      _ = _ := by rw [pow_add]; ring
  have herrSq' : (actual t - reference t) ^ 2 ≤ (c / 2 * ε ^ 2) ^ 2 := by
    calc
      _ ≤ ((3 / 2) ^ n * (5 / 2)) * ε ^ 6 := herrSq
      _ = (ε ^ 2 * ((3 / 2) ^ n * (5 / 2))) * ε ^ 4 := by ring
      _ ≤ (c / 2) ^ 2 * ε ^ 4 := mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ = _ := by ring
  have herr : actual t - reference t ≤ c / 2 * ε ^ 2 := by
    have h := sq_le_sq.mp herrSq'
    rw [abs_of_nonneg (by positivity : 0 ≤ c / 2 * ε ^ 2)] at h
    exact (le_abs_self _).trans h
  linarith only [herr, hReference t ht]


/-- The radial clock derivative follows from the local inverse graph
identity and the nonzero graph speed. -/
theorem hasDerivAt_roundSlowPacket_inverse_clock
    {B clock : ℝ → ℝ} {κ t d : ℝ} (hd : d ≠ 0) (hct : clock κ = t)
    (hB : HasDerivAt B (-d) t) (hc : DifferentiableAt ℝ clock κ)
    (he : B ∘ clock =ᶠ[𝓝 κ] id) :
    HasDerivAt clock (-1 / d) κ := by
  rw [← hct] at hB
  have hh := hB.comp κ hc.hasDerivAt
  have hi := (hasDerivAt_id κ).congr_of_eventuallyEq he
  have hmul := hh.unique hi
  apply hc.hasDerivAt.congr_deriv
  apply (eq_div_iff hd).2
  linarith only [hmul]

/-- Keeping the slow potential on a different outgoing graph changes the
graph velocity from `V` to `V / d`, where `d = −Bₛ`. The radial derivative
contains both derivatives of the quotient, with the sign of the inverse
graph clock. -/
theorem roundSlowPacket_retimed_velocity_derivatives
    {I U : Set ℝ} {clock V P speed : ℝ → ℝ} {κ q d' : ℝ}
    (hd : speed (clock κ) ≠ 0)
    (hclock : HasDerivWithinAt clock (-1 / speed (clock κ)) U κ)
    (hmap : MapsTo clock U I)
    (hV : HasDerivWithinAt V q I (clock κ))
    (hP : HasDerivWithinAt P (-(1 / 2 : ℝ) * V (clock κ)) I (clock κ))
    (hspeed : HasDerivWithinAt speed d' I (clock κ)) :
    HasDerivWithinAt (fun k => P (clock k)) (V (clock κ) / speed (clock κ) / 2) U κ ∧
    HasDerivWithinAt (fun k => V (clock k) / speed (clock k))
      (-q / speed (clock κ) ^ 2 + V (clock κ) * d' / speed (clock κ) ^ 3) U κ := by
  have hp := hP.comp κ hclock hmap
  have hv := (hV.div hspeed hd).comp κ hclock hmap
  constructor
  · exact hp.congr_deriv (by ring)
  · have hv' : HasDerivWithinAt (fun k => V (clock k) / speed (clock k))
        (((q * speed (clock κ) - V (clock κ) * d') / speed (clock κ) ^ 2) *
          (-1 / speed (clock κ))) U κ := hv
    exact hv'.congr_deriv (by field_simp [hd]; ring)

/-- Small variation in the independent outgoing graph speed preserves the
radial sign of the comparison. The constant uses only the velocity and
time-rate bounds produced by the packet-exterior slow solution. -/
theorem roundSlowPacket_retimed_radial_margin
    {V q d d' ε Γ : ℝ} (hΓ : 0 ≤ Γ)
    (hV₀ : 0 ≤ V) (hV₁ : V ≤ 3 / 2) (hd₀ : 1 / 2 ≤ d) (hd₁ : d ≤ 2)
    (hq : Γ / 6 * ε ^ 2 ≤ q) (hd' : |d'| ≤ Γ * ε ^ 2 / 576) :
    -q / d ^ 2 + V * d' / d ^ 3 ≤ -(Γ / 48) * ε ^ 2 := by
  have hdpos : 0 < d := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hd₀
  have hqpos : 0 ≤ q := (show 0 ≤ Γ / 6 * ε ^ 2 by positivity).trans hq
  have hu : Γ / 24 * ε ^ 2 ≤ q / d ^ 2 := by
    calc
      _ = (Γ / 6 * ε ^ 2) / 2 ^ 2 := by ring
      _ ≤ _ := div_le_div₀ hqpos hq (by positivity) (pow_le_pow_left₀ hdpos.le hd₁ 2)
  have hT : V * d' / d ^ 3 ≤ Γ / 48 * ε ^ 2 := by
    calc
      _ ≤ V * |d'| / d ^ 3 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self _) hV₀)
          (pow_nonneg hdpos.le _)
      _ ≤ ((3 / 2) * (Γ * ε ^ 2 / 576)) / (1 / 2) ^ 3 := by
        apply div_le_div₀ (by positivity) (mul_le_mul hV₁ hd' (abs_nonneg _) (by norm_num))
          (by norm_num)
        exact pow_le_pow_left₀ (by norm_num) hd₀ 3
      _ = _ := by ring
  rw [neg_div]
  linarith only [hu, hT]



/-- Given a geometric jet realization of the affine comparison, its
finite-power scalar residual is precisely the error of the existing
scaled-to-model estimate. No residual of the comparison is assumed. -/
theorem scaled_roundSlowPacket_comparison_residual_le (j : ScaledAcousticJet)
    {α ε c₀ ℓ Astar Γ J t q B : ℝ} {Gi : Space → ℝ} {G : UnitSphere → ℝ}
    {x : UnitSphere} (hB : 1 ≤ B) (hα : 0 ≤ α) (hsmall : α * (2 * B) ^ 64 ≤ 1)
    (hL : |ε ^ 2 * ℓ| ≤ B) (hκ : |1 + ε ^ 2 * c₀ - t| ≤ B)
    (hj : j.Bounded B) (hR : 0 < j.R) (hRi : j.R⁻¹ ≤ B)
    (hRa : j.Ra = 0) (hRκ : j.Rκ = -q)
    (hLap : j.lapG = roundSlowPacketLaplacian J Gi G x)
    (hΓ : Γ = Astar - 2 * ℓ) (hA : outgoingSlowA ε c₀ t j.R ≠ 0)
    (hq : q = (-(J ^ 2)⁻¹ * sphericalLaplaceAt Gi x / 2 - Astar * ε ^ 2 +
      ε ^ 2 * Γ - ((J ^ 2)⁻¹ / 2) * sphereLaplacian G x) /
      outgoingSlowA ε c₀ t j.R) :
    let κ := 1 + ε ^ 2 * c₀ - t
    0 < ScaledAcousticJet.chartDenom α (ε ^ 2 * ℓ) κ ∧
    0 < j.slope α ∧ 0 < j.numerator α (ε ^ 2 * ℓ) κ ∧
    |j.scaledRhs α (ε ^ 2 * ℓ) κ 0| ≤ α * (2 * B) ^ 128 := by
  intro κ
  have hz : j.modelRhs (ε ^ 2 * ℓ) κ 0 = 0 := by
    unfold ScaledAcousticJet.modelRhs
    rw [hRa, hRκ, hLap, zero_add, zero_mul, add_zero]
    exact roundSlowPacket_affine_model_eq_zero hΓ hA hq
  obtain ⟨hc, hs, hn, he⟩ := j.scaledRhs_model_estimate (δ := 0) hB hα hsmall hL hκ
    (by simpa only [abs_zero] using zero_le_one.trans hB) hj hR hRi
  change |j.scaledRhs α (ε ^ 2 * ℓ) κ 0 - j.modelRhs (ε ^ 2 * ℓ) κ 0| ≤
    α * (2 * B) ^ 128 at he
  rw [hz, sub_zero] at he
  exact ⟨hc, hs, hn, he⟩

/-- The energy comparison preserves the retimed exterior radial sign.
The inputs are the trace, residual energy rate, and weighted derivative
readout. The derivative error itself is estimated by the proof. -/
theorem roundSlowPacket_retimed_radial_margin_of_graph_energy
    {a b ε Γ : ℝ} {E E' actual V q d d' : ℝ → ℝ}
    (n p : ℕ) (hε : 0 < ε) (hΓ : 0 < Γ) (ha : ε ^ 2 ≤ a) (hab : a < b)
    (hb : b ≤ 3 / 2)
    (hsmall : ε ^ 2 * ((3 / 2) ^ n * (5 / 2)) ≤ (Γ / 96) ^ 2)
    (hEc : ContinuousOn E (Icc a b))
    (hE : ∀ t ∈ Icc a b, HasDerivWithinAt E (E' t) (Icc a b) t)
    (hRate : ∀ t ∈ Icc a b, E' t ≤ (n : ℝ) * E t / t + ε ^ (2 * (n + p + 3)))
    (hTrace : E a ≤ ε ^ (2 * (n + p + 3)))
    (hRead : ∀ t ∈ Icc a b, ε ^ (2 * p) *
      (actual t - (-q t / d t ^ 2 + V t * d' t / d t ^ 3)) ^ 2 ≤ E t)
    (hV : ∀ t ∈ Icc a b, 0 ≤ V t ∧ V t ≤ 3 / 2)
    (hd : ∀ t ∈ Icc a b, 1 / 2 ≤ d t ∧ d t ≤ 2)
    (hq : ∀ t ∈ Icc a b, Γ / 6 * ε ^ 2 ≤ q t)
    (hd' : ∀ t ∈ Icc a b, |d' t| ≤ Γ * ε ^ 2 / 576)
    {t : ℝ} (ht : t ∈ Icc a b) :
    actual t ≤ -(Γ / 96) * ε ^ 2 := by
  have hs : ε ^ 2 * ((3 / 2) ^ n * (5 / 2)) ≤ (Γ / 48 / 2) ^ 2 := by
    convert hsmall using 1
    ring
  have hsign := roundSlowPacket_radial_margin_of_graph_energy n p hε ha hab hb
    (div_pos hΓ (by norm_num)) hs hEc hE hRate hTrace hRead
    (fun t ht => roundSlowPacket_retimed_radial_margin hΓ.le (hV t ht).1 (hV t ht).2
      (hd t ht).1 (hd t ht).2 (hq t ht) (hd' t ht)) ht
  exact hsign.trans_eq (by ring)


end NLW
