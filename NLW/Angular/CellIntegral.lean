module

public import NLW.Angular.Balance
public import NLW.Angular.Capacity
public import NLW.Angular.LocalCutoffs
public import NLW.Angular.Packets
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith

/-! # Packet cutoff integrals on spherical cells -/

public section

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff

namespace NLW

/-- The sum of a family of packet functions over a finite set of centers. -/
@[expose] noncomputable def packetSum (T : Finset UnitSphere) (f : UnitSphere → Space → ℝ)
    (x : Space) : ℝ :=
  ∑ q ∈ T, f q x

/-- A finite sum of smooth packet functions is smooth in the ambient space. -/
theorem contDiff_packetSum (T : Finset UnitSphere) {f : UnitSphere → Space → ℝ}
    (hf : ∀ q ∈ T, ContDiff ℝ ∞ (f q)) : ContDiff ℝ ∞ (packetSum T f) :=
  ContDiff.sum hf

private theorem integrable_sphere_restrict {f : Space → ℝ} (hf : Continuous f) :
    Integrable (fun x : UnitSphere => f (x : Space)) sphereProb := by
  let _ : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  exact (hf.comp continuous_subtypeVal).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem setIntegral_packetSum (T : Finset UnitSphere) (f : UnitSphere → Space → ℝ)
    (h : ∀ q ∈ T, Continuous (f q)) (V : Set UnitSphere) :
    (∫ x : UnitSphere in V, packetSum T f (x : Space) ∂sphereProb) =
      ∑ q ∈ T, ∫ x : UnitSphere in V, f q (x : Space) ∂sphereProb := by
  exact integral_finsetSum T (fun q hq => (integrable_sphere_restrict (h q hq)).integrableOn)

/-- The thin cutoff integrals are bounded by the packet cap masses and the
balancing cutoff integrals dominate the smaller cap masses in each cell. -/
theorem angular_cell_packet_integral_bounds {D r : ℝ} {n M : ℕ} {p : Fin n → UnitSphere}
    {S : Fin n → Finset UnitSphere} (hgeom : AngularPacketGeometry D r p S) (hr : 0 < r)
    {lam χ η : UnitSphere → Space → ℝ}
    (hcut : ∀ q, PacketCutoffs M r q (lam q) (χ q) (η q)) (i : Fin n) :
    (M : ℝ) * (∫ x : UnitSphere in angularCell p i, packetSum (S i) χ (x : Space) ∂sphereProb) ≤
      ∑ q ∈ S i, sphereProb.real (ball q r) ∧
    (∑ q ∈ S i, sphereProb.real (ball q (r / 60))) ≤
      ∫ x : UnitSphere in angularCell p i, packetSum (S i) η (x : Space) ∂sphereProb := by
  rw [setIntegral_packetSum (S i) χ (fun q _ => (hcut q).smooth_chi.continuous),
    setIntegral_packetSum (S i) η (fun q _ => (hcut q).smooth_eta.continuous), Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun q _ => ?_
    have hχ := integrable_sphere_restrict (hcut q).smooth_chi.continuous
    have hnonneg : ∀ x : UnitSphere, 0 ≤ χ q (x : Space) :=
      fun x => ((hcut q).range (x : Space)).2.1.1
    have hmono := setIntegral_le_integral (s := angularCell p i) hχ (Eventually.of_forall hnonneg)
    exact (mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg M)).trans (hcut q).thin
  · refine Finset.sum_le_sum fun q hq => ?_
    have hη := integrable_sphere_restrict (hcut q).smooth_eta.continuous
    have hnonneg : ∀ x : UnitSphere, 0 ≤ η q (x : Space) :=
      fun x => ((hcut q).range (x : Space)).2.2.1
    have hsmall : ball q (r / 60) ⊆ angularCell p i :=
      (ball_subset_ball (by linarith only [hr])).trans (hgeom.packet_subset_cell i q hq)
    calc
      _ = ∫ _ : UnitSphere in ball q (r / 60), (1 : ℝ) ∂sphereProb := by
        rw [setIntegral_const, smul_eq_mul, mul_one]
      _ = ∫ x : UnitSphere in ball q (r / 60), η q (x : Space) ∂sphereProb := by
        refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
        exact ((hcut q).eta_one_inner x (mem_ball.mp hx).le).symm
      _ ≤ _ := setIntegral_mono_set hη.integrableOn
        (Eventually.of_forall hnonneg) (Eventually.of_forall fun _ hx => hsmall hx)

/-- The background size and the required thinness can be chosen uniformly in
the two packet radii. Each cell then admits a balancing coefficient in `[0, 1/2]`. -/
theorem exists_angular_packet_cell_balance (C : ℝ) (hC : 0 ≤ C) :
    ∃ (a : ℝ) (M : ℕ), 0 < a ∧ a ≤ 1 ∧ 0 < M ∧
      ∀ {D r : ℝ} {n : ℕ} {p : Fin n → UnitSphere} {S : Fin n → Finset UnitSphere},
        AngularPacketGeometry D r p S → 0 < r → r ≤ D →
        ∀ {lam χ η : UnitSphere → Space → ℝ},
          (∀ q, PacketCutoffs M r q (lam q) (χ q) (η q)) →
          ∃ b : Fin n → ℝ, (∀ i, b i ∈ Icc (0 : ℝ) (1 / 2)) ∧
            ∀ i, (∫ x : UnitSphere in angularCell p i,
              (-2 * a - 2 * (C + 1) * packetSum (S i) χ (x : Space) +
                b i * packetSum (S i) η (x : Space)) ∂sphereProb) = 0 := by
  obtain ⟨a, M, ha, ha₁, hM, hcapacity⟩ := exists_sphereProb_cell_capacity C hC
  refine ⟨a, M, ha, ha₁, hM, ?_⟩
  intro D r n p S hgeom hr hrD lam χ η hcut
  have hcell (i : Fin n) : ∃ b ∈ Icc (0 : ℝ) (1 / 2),
      (∫ x : UnitSphere in angularCell p i,
        (-2 * a - 2 * (C + 1) * packetSum (S i) χ (x : Space) +
          b * packetSum (S i) η (x : Space)) ∂sphereProb) = 0 := by
    obtain ⟨hχ, hη⟩ := angular_cell_packet_integral_bounds hgeom hr hcut i
    have hcap := hcapacity (p i) r D hr hrD (angularCell p i) (S i)
      (hgeom.cell_subset_ball i) (hgeom.inner_cover i) _ _ hχ hη
    have hχcont := (contDiff_packetSum (S i) (fun q _ => (hcut q).smooth_chi)).continuous
    have hηcont := (contDiff_packetSum (S i) (fun q _ => (hcut q).smooth_eta)).continuous
    refine exists_cell_balance (measurableSet_angularCell p i)
      (integrable_sphere_restrict hχcont).integrableOn
      (integrable_sphere_restrict hηcont).integrableOn ?_ ?_ ha hC hcap
    · intro x _
      exact Finset.sum_nonneg fun q _ => ((hcut q).range (x : Space)).2.1.1
    · intro x _
      exact Finset.sum_nonneg fun q _ => ((hcut q).range (x : Space)).2.2.1
  choose b hb hzero using hcell
  exact ⟨b, hb, hzero⟩

end NLW
