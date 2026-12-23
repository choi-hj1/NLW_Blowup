module

public import NLW.Angular.CellIntegral
public import NLW.Angular.SelectCutoffs

import NLW.Angular.ScaledBump

/-! # Uniformly controlled packet cutoffs with cell balance -/

public section

open MeasureTheory Set
open scoped ContDiff

namespace NLW

/-- Bounds for the Fréchet derivatives of the three packet cutoffs at scale `r`. -/
@[expose] def PacketDerivativeBounds (B : ℕ → ℝ) (r : ℝ)
    (lam χ η : UnitSphere → Space → ℝ) : Prop :=
  ∀ (m : ℕ) (q : UnitSphere) (x : Space),
    ‖iteratedFDeriv ℝ m (lam q) x‖ ≤ B m * (r⁻¹) ^ m ∧
    ‖iteratedFDeriv ℝ m (χ q) x‖ ≤ B m * (r⁻¹) ^ m ∧
    ‖iteratedFDeriv ℝ m (η q) x‖ ≤ B m * (r⁻¹) ^ m

/-- The same derivative constants work for every scale and every packet center. -/
theorem exists_packet_cutoff_family {M : ℕ} (hM : 0 < M) :
    ∃ B : ℕ → ℝ, (∀ m, 0 ≤ B m) ∧
      ∀ r : ℝ, 0 < r → ∃ lam χ η : UnitSphere → Space → ℝ,
        (∀ q, PacketCutoffs M r q (lam q) (χ q) (η q)) ∧
        PacketDerivativeBounds B r lam χ η := by
  obtain ⟨lam, χ, η, hsmooth, _, hderiv, hchoose⟩ := exists_packet_cutoff_templates hM
  choose B hB hbound using hderiv
  refine ⟨B, hB, fun r hr => ?_⟩
  choose i hi using hchoose r hr
  refine ⟨fun q => packetAt r q (lam (i q)), fun q => packetAt r q (χ (i q)),
    fun q => packetAt r q (η (i q)), hi, ?_⟩
  intro m q x
  have hscaled {f : Space → ℝ} (hf : ContDiff ℝ ∞ f)
      (h : ‖iteratedFDeriv ℝ m f (r⁻¹ • (x - (q : Space)))‖ ≤ B m) :
      ‖iteratedFDeriv ℝ m (packetAt r q f) x‖ ≤ B m * (r⁻¹) ^ m := by
    change ‖iteratedFDeriv ℝ m (fun y => f (r⁻¹ • (y - (q : Space)))) x‖ ≤ _
    rw [norm_iteratedFDeriv_scaled_bump hf hr, mul_comm (B m)]
    exact mul_le_mul_of_nonneg_left h (pow_nonneg (inv_nonneg.mpr hr.le) _)
  obtain ⟨hLam, hChi, hEta⟩ := hbound m (i q) m le_rfl (r⁻¹ • (x - (q : Space)))
  exact ⟨hscaled (hsmooth (i q)).1 hLam, hscaled (hsmooth (i q)).2.1 hChi,
    hscaled (hsmooth (i q)).2.2 hEta⟩

/-- The background size, thinness and derivative constants can be fixed before
choosing the scales. At each pair of radii the packet cutoffs allow balancing
coefficients for the Voronoi cells. -/
theorem exists_balanced_packet_cutoff_family (C : ℝ) (hC : 0 ≤ C) :
    ∃ (a : ℝ) (M : ℕ) (B : ℕ → ℝ),
      0 < a ∧ a ≤ 1 ∧ 0 < M ∧ (∀ m, 0 ≤ B m) ∧
      ∀ {D r : ℝ}, 0 < r → r ≤ D →
        ∃ n : ℕ, 0 < n ∧
          ∃ (p : Fin n → UnitSphere) (S : Fin n → Finset UnitSphere),
            AngularPacketGeometry D r p S ∧
            ∃ (lam χ η : UnitSphere → Space → ℝ) (b : Fin n → ℝ),
              (∀ q, PacketCutoffs M r q (lam q) (χ q) (η q)) ∧
              PacketDerivativeBounds B r lam χ η ∧
              (∀ i, b i ∈ Icc (0 : ℝ) (1 / 2)) ∧
              ∀ i, (∫ x : UnitSphere in angularCell p i,
                (-2 * a - 2 * (C + 1) * packetSum (S i) χ (x : Space) +
                  b i * packetSum (S i) η (x : Space)) ∂sphereProb) = 0 := by
  obtain ⟨a, M, ha, ha₁, hM, hbalance⟩ := exists_angular_packet_cell_balance C hC
  obtain ⟨B, hB, hcutoff⟩ := exists_packet_cutoff_family hM
  refine ⟨a, M, B, ha, ha₁, hM, hB, fun {D r} hr hrD => ?_⟩
  obtain ⟨n, hn, p, S, hgeom⟩ := exists_angular_packet_geometry hr hrD
  obtain ⟨lam, χ, η, hcut, hderiv⟩ := hcutoff r hr
  obtain ⟨b, hb, hzero⟩ := hbalance hgeom hr hrD hcut
  exact ⟨n, hn, p, S, hgeom, lam, χ, η, b, hcut, hderiv, hb, hzero⟩

end NLW
