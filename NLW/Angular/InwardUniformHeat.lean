module

public import NLW.Angular.PacketOverlap
public import NLW.Angular.PacketLocalSource

import NLW.Angular.InwardResidualHeat
import NLW.Angular.HeatRegularity
import NLW.Angular.HeatTheorem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The inward heat step for separated angular packets

The outer packet separation bounds the number of tapered charts near every
point. The heat step uses this local count together with the radial base
contribution to obtain jet constants uniform over the packet family.
-/

public section

open Function Set
open scoped BigOperators ContDiff

namespace NLW

open SlowProfile

/-- The open-radius index set used to localize the tapered source lies in
the closed-radius index set used for the overlap bound. -/
theorem nearbyPacketCenters_subset_nearbyChartIndices {ι : Type*} [Fintype ι]
    (s : Finset ι) (p : ι → UnitSphere) (J D : ℝ) (y : UnitSphere) :
    nearbyPacketCenters s p J D y ⊆ nearbyChartIndices p (5 * D / J) y := by
  intro k hk
  apply mem_nearbyChartIndices.mpr
  rw [dist_comm]
  exact (mem_nearbyPacketCenters.mp hk).2.le

/-- At most one outer packet center contributes to the local source count. -/
theorem AngularPacketGeometry.card_nearbyPacketCenters_le_one
    {n : ℕ} {J D r : ℝ} {p : Fin n → UnitSphere} {S : Fin n → Finset UnitSphere}
    (hgeom : AngularPacketGeometry (D / J) r p S) (hJ : 0 < J) (hD : 0 < D)
    (s : Finset (Fin n)) (y : UnitSphere) :
    (nearbyPacketCenters s p J D y).card ≤ 1 :=
  (Finset.card_le_card (nearbyPacketCenters_subset_nearbyChartIndices s p J D y)).trans
    (hgeom.card_nearbyChartIndices_le_one hJ hD y)

private theorem inward_log_heat_budget_nonneg (i N : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ inwardLogHeatBudget i N C := by
  unfold inwardLogHeatBudget
  apply add_nonneg zero_le_one
  apply Finset.sum_nonneg
  intro j _
  unfold inwardLogBudget
  positivity

/-- The earlier fast potential jets and spherical slow jets control the
actual inward heat step on separated outer packets. The heat inverse solves
the spherical equation on the closed time slab and has a smooth ambient
realization. Both its spherical jets and the cutoff slow chart jets have
scale-`D₁²` decay with amplitude `D₁^(8*(i-2)+2)`. Their constants are uniform
in the number of packets because at most one packet is counted alongside
the radial base contribution. -/
theorem exists_uniform_inward_residual_heat_step_of_packet_geometry (i d : ℕ) (hi : 2 ≤ i)
    (c : ℕ → ℝ) (ℓ : ℝ) (CF CH : ℕ → ℕ → ℝ)
    (hCF : ∀ n h, 0 ≤ CF n h) (hCH : ∀ n h, 0 ≤ CH n h) :
    ∃ M Q : ℕ → ℕ → ℝ, (∀ n h, 0 ≤ M n h) ∧ (∀ n h, 0 ≤ Q n h) ∧
      ∀ {n : ℕ} {a J D D₁ r : ℝ}
        (ha : 0 ≤ a) (hD : 1 ≤ D) (hJ : 12 * D ≤ J) (hD₁ : 1 ≤ D₁)
        (P Λ : ℕ) (p : Fin n → UnitSphere) (S : Fin n → Finset UnitSphere)
        (_hgeom : AngularPacketGeometry (D / J) r p S)
        (F : Fin n → ℕ → SlowProfile a) (H : ℕ → ℝ × Space → ℝ)
        (hH : ∀ j, ContDiffOn ℝ ∞ (H j) (Ici a ×ˢ (univ : Set Space))),
        (∀ N h k j, j + 1 < i → ∀ n ≤ N, ∀ q ≤ 1, ∀ z : profileDomain a,
          (F k j).jetSeminorm n q z ≤ CF N h * D₁ ^ (8 * j) / (1 + z.val.1) ^ h) →
        (∀ N h j, j + 2 < i → ∀ m (w : List (Fin 3 × Fin 3)), m + w.length ≤ N →
          ∀ t ≥ a, ∀ y : UnitSphere,
            |scaledSphereWord J w (fun x ↦ iteratedDerivWithin m
              (fun s ↦ H j (s, x)) (Ici a) t) y| ≤
              CH N h * D₁ ^ (8 * j + 2) / (1 + t / D₁ ^ 2) ^ h) →
        let hJ₁ : 1 ≤ J := by linarith
        let hb : 0 < 5 * D := by positivity
        let hbe : 5 * D < 6 * D := by linarith
        let heJ : 6 * D < J := by linarith
        let A := fun t x ↦ (inwardPacketHeatSourceAmbient P d Λ c ℓ (fun j ↦ Complex.ofRealCLM ∘ H j)
          (fun j ↦ Complex.ofRealCLM.contDiff.comp_contDiffOn (hH j)) F p
          (chart_taper_inner_pos hJ₁ hD) (chart_taper_inner_lt_outer hJ₁ hD)
          hb hbe heJ i t x).re
        let U := angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a A
        (∀ t ≥ a, ∀ y : UnitSphere,
          HasDerivWithinAt (fun s ↦ U s y)
            (A t y + (1 / (2 * J)) ^ 2 * sphereLaplacian (U t) y) (Ici a) t) ∧
        ∃ (G : ℝ × Space → ℝ) (hG : ContDiffOn ℝ ∞ G (Ici a ×ˢ (univ : Set Space))),
          (∀ t ≥ a, ∀ y : UnitSphere, G (t, y) = U t y) ∧
          (∀ N h m (w : List (Fin 3 × Fin 3)), m + w.length ≤ N → ∀ t ≥ a, ∀ y : UnitSphere,
            |scaledSphereWord J w (fun x ↦ iteratedDerivWithin m (fun s ↦ G (s, x)) (Ici a) t) y| ≤
              M N h * D₁ ^ (8 * (i - 2) + 2) / (1 + t / D₁ ^ 2) ^ h) ∧
          ∀ n h q (y : UnitSphere) (z : profileDomain a),
            (zeroMode (inwardChartSlowPotential y J hb hbe (Complex.ofRealCLM ∘ G))
              (contDiffOn_inwardChartSlowPotential y hb hbe heJ
                (Complex.ofRealCLM.contDiff.comp_contDiffOn hG))).jetSeminorm n q z ≤
              Q n h * D₁ ^ (8 * (i - 2) + 2) / (1 + z.val.1 / D₁ ^ 2) ^ h := by
  obtain ⟨C, hC, hfactor⟩ := exists_uniform_inward_packet_velocity_factor_bounds i d c ℓ CF CH hCF hCH
  obtain ⟨B, hB, K, hK, hheat⟩ := exists_uniform_inwardPacketHeatSource_and_inverse_jets_of_local_count
  obtain ⟨Achart, hAchart, hchart⟩ := exists_jetSeminorm_inwardChartSlowPotential_le
  let E (m L h : ℕ) := K m L h * (1 + 1) * inwardLogHeatBudget i (L + 3 * m) (C (L + 3 * m) (h + 2))
  have hE (m L h : ℕ) : 0 ≤ E m L h :=
    mul_nonneg (mul_nonneg (hK m L h) (add_nonneg zero_le_one zero_le_one))
      (inward_log_heat_budget_nonneg _ _ (hC _ _))
  let M (N h : ℕ) := ∑ m ∈ Finset.range (N + 1), E m (N - m) h
  have hM (N h : ℕ) : 0 ≤ M N h := Finset.sum_nonneg fun m _ ↦ hE m (N - m) h
  refine ⟨M, fun n h ↦ Achart n * M n h, hM, fun n h ↦ mul_nonneg (hAchart n) (hM n h), ?_⟩
  intro n a J D D₁ r ha hD hJ hD₁ P Λ p S hgeom F H hH hF hHs hJ₁ hb hbe heJ A U
  let Hc (j : ℕ) := Complex.ofRealCLM ∘ H j
  have hHc (j : ℕ) : ContDiffOn ℝ ∞ (Hc j) (Ici a ×ˢ (univ : Set Space)) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hH j)
  have hJpos := zero_lt_one.trans_le hJ₁
  have hcount (y : UnitSphere) : (nearbyPacketCenters Finset.univ p J D y).card ≤ 1 :=
    hgeom.card_nearbyPacketCenters_le_one hJpos (zero_lt_one.trans_le hD) _ y
  obtain ⟨hsource, hinverse⟩ := hheat ha hJ₁ hD hD₁ hb hbe heJ P d Λ c ℓ Hc hHc F p i hi
    C hC (hfactor ha hD hJ hD₁ P Λ p F H hH hF hHs)
  obtain ⟨G, hG, he, hU⟩ := hinverse 1 hcount
  have hAs : ContDiffOn ℝ ∞ (uncurry A) (Ici a ×ˢ (univ : Set Space)) :=
    Complex.reCLM.contDiff.comp_contDiffOn
      (contDiffOn_inwardPacketHeatSourceAmbient P d Λ c ℓ Hc hHc F p
        (chart_taper_inner_pos hJ₁ hD) (chart_taper_inner_lt_outer hJ₁ hD) hb hbe heJ i)
  have hAdec : HasScaledSphereSourceDecay J a (D₁ ^ 2) A := by
    intro w h
    let L := w.length
    let T := B L * (1 + 1) * inwardLogHeatBudget i L (C L h) * D₁ ^ (8 * (i - 2))
    have hbudget := inward_log_heat_budget_nonneg i L (hC L h)
    have hT : 0 ≤ T := by
      dsimp only [T]
      exact mul_nonneg (mul_nonneg (mul_nonneg (hB L) (add_nonneg zero_le_one zero_le_one)) hbudget)
        (by positivity)
    refine ⟨T, hT, ?_⟩
    intro t ht y
    have ht₀ := ha.trans ht
    have hc : ((nearbyPacketCenters Finset.univ p J D y).card : ℝ) ≤ 1 := by
      simpa only [Nat.cast_one] using (Nat.cast_le.mpr (hcount y) :
        ((nearbyPacketCenters Finset.univ p J D y).card : ℝ) ≤ ((1 : ℕ) : ℝ))
    have hbound := hsource 0 L h w le_rfl t ht y
    simp only [iteratedDerivWithin_zero, zero_add] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_left hc 1) (hB L))
          hbudget) (by positivity)) (by positivity))
  obtain ⟨f₀, hf₀, hf₀A⟩ := exists_contDiff_eqOn_timeSlab_unitSphere
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hAs)
  let f (t : ℝ) (x : Space) := (f₀ (t, x)).re
  have hf : ContDiff ℝ ∞ (uncurry f) := Complex.reCLM.contDiff.comp hf₀
  have hfA (t : ℝ) (ht : a ≤ t) (y : UnitSphere) : f t y = A t y :=
    (congrArg Complex.re (hf₀A ⟨t, ht⟩ y)).trans (Complex.ofReal_re _)
  have hdf := hAdec.congr (g := f) (fun t ht y ↦ (hfA t ht y).symm)
  have hb₁ : 1 ≤ D₁ ^ 2 := one_le_pow₀ hD₁
  have hEq := (angularHeatInverse_spec_of_scaledSphereSourceDecay hf hJpos
    ha hb₁ (zero_lt_one.trans_le hb₁) le_rfl hdf).1
  have hUf (t : ℝ) (ht : a ≤ t) (y : UnitSphere) :
      angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a f t y = U t y :=
    angularHeatInverse_congr_on_timeSlab hfA ht y
  have hJets (N h m : ℕ) (w : List (Fin 3 × Fin 3)) (hw : m + w.length ≤ N)
      (t : ℝ) (ht : a ≤ t) (y : UnitSphere) :
      |scaledSphereWord J w (fun x ↦ iteratedDerivWithin m (fun s ↦ G (s, x)) (Ici a) t) y| ≤
        M N h * D₁ ^ (8 * (i - 2) + 2) / (1 + t / D₁ ^ 2) ^ h := by
    have htime : (fun x : UnitSphere ↦ iteratedDerivWithin m (fun s ↦ G (s, x)) (Ici a) t) =
        fun x : UnitSphere ↦ iteratedDerivWithin m (fun s ↦ U s x) (Ici a) t :=
      funext fun x ↦ iteratedDerivWithin_congr (fun s hs ↦ he s hs x) ht
    rw [htime]
    have hBnd :
        |scaledSphereWord J w (fun x ↦ iteratedDerivWithin m (fun s ↦ U s x) (Ici a) t) y| ≤
          E m (N - m) h * D₁ ^ (8 * (i - 2) + 2) / (1 + t / D₁ ^ 2) ^ h := by
      simpa only [E, Nat.cast_one, ← div_eq_mul_inv] using hU m (N - m) h w (by omega) t ht y
    have hEM : E m (N - m) h ≤ M N h :=
      Finset.single_le_sum (fun l _ ↦ hE l (N - l) h) (Finset.mem_range.mpr (by omega))
    have ht₀ := ha.trans ht
    exact hBnd.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hEM (by positivity))
      (by positivity))
  refine ⟨?_, G, hG, he, hJets, ?_⟩
  · intro t ht y
    have hLap := congrArg sphereLaplacian (funext (hUf t ht))
    have hd := (hEq t ht y).congr (fun s hs ↦ (hUf s hs y).symm) (hUf t ht y).symm
    rwa [hfA t ht y, hLap] at hd
  · intro n h q y z
    let W (t : ℝ) := M n h * D₁ ^ (8 * (i - 2) + 2) / (1 + t / D₁ ^ 2) ^ h
    have hW (t : ℝ) (ht : a ≤ t) : 0 ≤ W t := by
      have := ha.trans ht
      have := hM n h
      dsimp only [W]
      positivity
    have hc := hchart hD hJ y hG (fun _ _ _ ↦ rfl) W hW n q (hJets n h) z
    exact hc.trans_eq (by dsimp only [W]; rw [← mul_div_assoc, ← mul_assoc])

end NLW
