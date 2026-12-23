module

public import NLW.Angular.HigherHeatSolution
public import NLW.Angular.ResonantUpdate

/-! # Causality of the patched inward heat source

The heat source for order `i` uses the earlier spherical potentials and the
earlier chart velocities. An insertion at order `i - 2` preserves all residuals
and velocities at orders below `i`.
-/

public section

open Set
open scoped BigOperators ContDiff

namespace NLW

open SlowProfile

section Algebra

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- A change to the slow potential at and beyond order `i - 2`
preserves each velocity below order `i`. -/
theorem profileVelocity_eq_of_slow_agree_below (D : ProfileOperators A)
    (F Gb : ℕ → A) {H H' : ℕ → A} {i j : ℕ}
    (hj : j < i) (hH : ∀ k < i - 2, H k = H' k) :
    profileVelocity D F H Gb j = profileVelocity D F H' Gb j := by
  by_cases h : 2 ≤ j
  · simp only [profileVelocity, ite_eq_left h, profilePotential, hH (j - 2) (by omega)]
  · simp only [profileVelocity, ite_eq_right h]

/-- A change to the slow potential at and beyond order `i - 2`
preserves every residual below order `i`, including its fast logarithmic term. -/
theorem profileResidualCoeff_eq_of_slow_agree_below (D : ProfileOperators A) (κ ℓ : A)
    (F Gb : ℕ → A) {H H' : ℕ → A} {i j : ℕ}
    (hj : j < i) (hH : ∀ k < i - 2, H k = H' k) :
    profileResidualCoeff D κ ℓ j F H Gb = profileResidualCoeff D κ ℓ j F H' Gb := by
  have hlog (n : ℕ) (hn : n ≤ i) :
      logCoeff κ (profileVelocity D F H Gb) n = logCoeff κ (profileVelocity D F H' Gb) n :=
    logCoeff_eq_of_agree_below κ (by simp [profileVelocity]) (by simp [profileVelocity])
      (fun _ hk ↦ profileVelocity_eq_of_slow_agree_below D F Gb (hk.trans_le hn) hH)
  unfold profileResidualCoeff
  rw [hlog j hj.le, hlog (j + 1) (by omega),
    profileVelocity_eq_of_slow_agree_below D F Gb hj hH]
  by_cases h : 2 ≤ j
  · simp only [ite_eq_left h, profilePotential, hH (j - 2) (by omega)]
  · simp only [ite_eq_right h]

end Algebra

variable {a : ℝ}

/-- Scalar forcing uses only the earlier slow potentials along the time slice
through the spatial evaluation point. -/
theorem inward_slow_heat_source_eq_of_agree_below {Y : Type*}
    (c : ℕ → ℝ) (ℓ : ℝ) {H H' : ℕ → ℝ × Y → ℂ}
    {i : ℕ} (t : Ici a) (y : Y)
    (hH : ∀ j < i - 2, EqOn (fun u ↦ H j (u, y)) (fun u ↦ H' j (u, y)) (Ici a)) :
    inwardSlowHeatSource a c ℓ H i t y = inwardSlowHeatSource a c ℓ H' i t y := by
  have hvel (u : ℝ) (hu : u ∈ Ici a) :
      truncateProfile i (fun j ↦ inwardScalarSlowVelocity a c ℓ H j u y) =
        truncateProfile i (fun j ↦ inwardScalarSlowVelocity a c ℓ H' j u y) := by
    funext j
    by_cases hj : j < i
    · simp only [truncateProfile, ite_eq_left hj, inwardScalarSlowVelocity]
      by_cases h : 2 ≤ j
      · have he := hH (j - 2) (by omega)
        rw [ite_eq_left h, ite_eq_left h, derivWithin_congr he (he hu)]
      · rw [ite_eq_right h, ite_eq_right h]
    · simp only [truncateProfile, ite_eq_right hj]
  unfold inwardSlowHeatSource
  congr 1
  exact derivWithin_congr (fun u hu ↦ by rw [hvel u hu]) (by rw [hvel t t.property])

private theorem zeroMode_eq_of_eqOn {K K' : ProfilePoint → ℂ}
    (hK : ContDiffOn ℝ ∞ K (profileDomain a))
    (hK' : ContDiffOn ℝ ∞ K' (profileDomain a))
    (h : EqOn K K' (profileDomain a)) :
    zeroMode K hK = zeroMode K' hK' := by
  apply SlowProfile.ext
  intro z q
  rw [zeroMode_apply, zeroMode_apply, h z.property]

/-- The tapered chart term uses only oscillatory potential orders below
`i - 1` and slow potential orders below `i - 2`. -/
theorem inward_oscillatory_heat_source_eq_of_agree_below (P d Λ : ℕ)
    (c : ℕ → ℝ) (ℓ : ℝ) {F F' : ℕ → SlowProfile a}
    {K K' : ℕ → ProfilePoint → ℂ}
    (hK : ∀ j, ContDiffOn ℝ ∞ (K j) (profileDomain a))
    (hK' : ∀ j, ContDiffOn ℝ ∞ (K' j) (profileDomain a))
    {i : ℕ} (z : profileDomain a) (hF : ∀ j < i - 1, F j = F' j)
    (h : ∀ j < i - 2, EqOn (K j) (K' j) (profileDomain a)) :
    inwardOscillatoryHeatSource P d Λ c ℓ F K hK i z =
      inwardOscillatoryHeatSource P d Λ c ℓ F' K' hK' i z := by
  have hH : ∀ j < i - 2, zeroMode (K j) (hK j) = zeroMode (K' j) (hK' j) :=
    fun j hj ↦ zeroMode_eq_of_eqOn (hK j) (hK' j) (h j hj)
  unfold inwardOscillatoryHeatSource
  apply inward_joint_heat_source_eq_of_agree_below
  · intro j hj
    exact (profileVelocity_eq_of_agree_below _ _ _ (by omega : j ≤ i - 1) hF).trans
      (profileVelocity_eq_of_slow_agree_below _ _ _ hj hH)
  · exact fun _ hj ↦ profileVelocity_eq_of_slow_agree_below _ _ _ hj hH

/-- The global source is unchanged by replacing the oscillatory potentials
from order `i - 1` on and the global and chart slow potentials from order
`i - 2` on. The scalar agreement is needed only on the sampled time slice. -/
theorem global_inward_heat_source_eq_of_agree_below {ι Y : Type*} [Fintype ι]
    (P d Λ : ℕ) (c : ℕ → ℝ) (ℓ : ℝ) {H H' : ℕ → ℝ × Y → ℂ}
    {F F' : ι → ℕ → SlowProfile a} {K K' : ι → ℕ → ProfilePoint → ℂ}
    (hK : ∀ k j, ContDiffOn ℝ ∞ (K k j) (profileDomain a))
    (hK' : ∀ k j, ContDiffOn ℝ ∞ (K' k j) (profileDomain a))
    (project : ι → Y → ℝ × ℝ) (taper : ι → Y → ℝ)
    {i : ℕ} (t : Ici a) (y : Y)
    (hF : ∀ k j, j < i - 1 → F k j = F' k j)
    (hH : ∀ j < i - 2, EqOn (fun u ↦ H j (u, y)) (fun u ↦ H' j (u, y)) (Ici a))
    (h : ∀ k j, j < i - 2 → EqOn (K k j) (K' k j) (profileDomain a)) :
    globalInwardHeatSource P d Λ c ℓ H F K hK project taper i t y =
      globalInwardHeatSource P d Λ c ℓ H' F' K' hK' project taper i t y := by
  unfold globalInwardHeatSource
  rw [inward_slow_heat_source_eq_of_agree_below c ℓ t y hH]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [inward_oscillatory_heat_source_eq_of_agree_below P d Λ c ℓ (hK k) (hK' k)
    _ (hF k) (h k)]

private theorem inward_chart_slow_potential_eqOn {J B C : ℝ}
    (p : UnitSphere) (hB : 0 < B) (hBC : B < C) {H H' : ℝ × Space → ℂ}
    (h : EqOn H H' (Ici a ×ˢ (univ : Set Space))) :
    EqOn (inwardChartSlowPotential p J hB hBC H)
      (inwardChartSlowPotential p J hB hBC H') (profileDomain a) := by
  intro z hz
  unfold inwardChartSlowPotential
  rw [h (show (z.1, J⁻¹ • frameChart p J z.2) ∈ Ici a ×ˢ (univ : Set Space)
    from ⟨hz.1, mem_univ _⟩)]

/-- Packet heat forcing uses only orders below `i - 1` of the chart
oscillations and orders below `i - 2` of the ambient slow potentials. -/
theorem inward_packet_heat_source_eq_of_agree_below {ι : Type*} [Fintype ι]
    {J r R B C : ℝ} (P d Λ : ℕ) (c : ℕ → ℝ) (ℓ : ℝ) {H H' : ℕ → ℝ × Space → ℂ}
    (hH : ∀ j, ContDiffOn ℝ ∞ (H j) (Ici a ×ˢ (univ : Set Space)))
    (hH' : ∀ j, ContDiffOn ℝ ∞ (H' j) (Ici a ×ˢ (univ : Set Space)))
    {F F' : ι → ℕ → SlowProfile a} (p : ι → UnitSphere)
    (hr : 0 < r) (hrR : r < R) (hB : 0 < B) (hBC : B < C) (hCJ : C < J)
    {i : ℕ} (t : Ici a) (y : UnitSphere)
    (hF : ∀ k j, j < i - 1 → F k j = F' k j)
    (h : ∀ j < i - 2, EqOn (H j) (H' j) (Ici a ×ˢ (univ : Set Space))) :
    inwardPacketHeatSource P d Λ c ℓ H hH F p hr hrR hB hBC hCJ i t y =
      inwardPacketHeatSource P d Λ c ℓ H' hH' F' p hr hrR hB hBC hCJ i t y := by
  unfold inwardPacketHeatSource
  exact global_inward_heat_source_eq_of_agree_below P d Λ c ℓ
    (H := fun j (w : ℝ × UnitSphere) ↦ H j (w.1, w.2))
    (H' := fun j (w : ℝ × UnitSphere) ↦ H' j (w.1, w.2))
    (fun k j ↦ contDiffOn_inwardChartSlowPotential (p k) hB hBC hCJ (hH j))
    (fun k j ↦ contDiffOn_inwardChartSlowPotential (p k) hB hBC hCJ (hH' j))
    (fun k x ↦ frameProjection (p k) (J • (x : Space)))
    (fun k ↦ inwardPacketTaper (p k) hr hrR) t y hF
    (fun j hj _ hu ↦ h j hj ⟨hu, mem_univ _⟩)
    (fun k j hj ↦ inward_chart_slow_potential_eqOn (p k) hB hBC (h j hj))

/-- At order at least three the last oscillatory input may change in the angular
mean. Its only contribution to the change of the joint logarithmic coefficient
would pair with the angular mean of the incident velocity, which vanishes. -/
theorem inward_joint_heat_source_eq_of_last_axial_change (P d Λ : ℕ)
    {F F' : ℕ → SlowProfile a} (H Gb : ℕ → SlowProfile a) {i : ℕ} (hi : 3 ≤ i)
    (hF : ∀ j < i - 2, F j = F' j)
    (hlast : ∀ (z : profileDomain a) q, q.1 ≠ 0 → F (i - 2) z q = F' (i - 2) z q)
    (hincident : ∀ (z : profileDomain a) q, q.1 = 0 → F 0 z q = 0)
    (z : profileDomain a) :
    let D := inwardProfileOperators a P d Λ
    inwardJointHeatSource i (profileVelocity D F H Gb) (profileVelocity D 0 H Gb) z =
      inwardJointHeatSource i (profileVelocity D F' H Gb) (profileVelocity D 0 H Gb) z := by
  let D := inwardProfileOperators a P d Λ
  let R := profileVelocity D F H Gb
  let R' := profileVelocity D F' H Gb
  let S := profileVelocity D 0 H Gb
  change inwardJointHeatSource i R S z = inwardJointHeatSource i R' S z
  have hR₀ : R 0 = 0 := by simp [R, profileVelocity]
  have hR'₀ : R' 0 = 0 := by simp [R', profileVelocity]
  have hR (j : ℕ) (hj : j < i - 1) : R j = R' j :=
    profileVelocity_eq_of_agree_below D H Gb (by omega : j ≤ i - 2) hF
  have hlog : logCoeff (kappa a) R i - logCoeff (kappa a) R' i =
      kappa a ^ 2 * R 1 * (R (i - 1) - R' (i - 1)) := by
    have he := logCoeff_succ_sub_of_agree_below (kappa a) hR₀ hR'₀
      (show 2 ≤ i - 1 by omega) hR
    rwa [show i - 1 + 1 = i by omega] at he
  have hfast (V : SlowProfile a) (w : profileDomain a) (q : WaveLattice) :
      (2 * D.fast V) w q =
        2 * ((Complex.I * (-((quadValue q.2 / (d : ℝ) : ℝ) : ℂ))) * V w q) := by
    rw [two_mul, SlowProfile.add_apply, two_mul]
    change fastAxialDerivation d V w q + fastAxialDerivation d V w q = _
    rw [fastAxialDerivation_apply]
  have hvel (w : profileDomain a) (q : WaveLattice) (hq : q.1 ≠ 0) :
      R (i - 1) w q = R' (i - 1) w q := by
    have hj : 2 ≤ i - 1 := by omega
    have hf : F (i - 1 - 2) = F' (i - 1 - 2) := hF _ (by omega)
    simp only [R, R', profileVelocity, ite_eq_left hj,
      ite_eq_left (show 1 ≤ i - 1 by omega), profilePotential, hf, SlowProfile.add_apply,
      show i - 1 - 1 = i - 2 by omega]
    rw [hfast, hfast, hlast w q hq]
  have hprod (w : profileDomain a) : (R 1 * (R (i - 1) - R' (i - 1))) w 0 = 0 := by
    rw [SlowProfile.mul_apply, latticeConv]
    refine (tsum_congr fun q ↦ ?_).trans tsum_zero
    by_cases hq : q.1 = 0
    · rw [show R 1 = 2 * D.fast (F 0) from profileVelocity_one D F H Gb,
        hfast, hincident w q hq, mul_zero, mul_zero, zero_mul]
    · have hneg : (0 - q).1 ≠ 0 := by simpa using hq
      change R 1 w q * SlowProfile.eval w (R (i - 1) - R' (i - 1)) (0 - q) = 0
      rw [map_sub, RapidSeries.sub_apply, SlowProfile.eval_apply, SlowProfile.eval_apply,
        hvel w (0 - q) hneg, sub_self, mul_zero]
  have hcoeff (w : profileDomain a) : logCoeff (kappa a) R i w 0 =
      logCoeff (kappa a) R' i w 0 := by
    have he := congrArg (fun u : SlowProfile a ↦ SlowProfile.eval w u 0) hlog
    simp only [map_sub, RapidSeries.sub_apply, SlowProfile.eval_apply] at he
    rw [pow_two, mul_assoc, mul_assoc] at he
    simp only [kappa, zeroMode_mul_apply, hprod, mul_zero] at he
    exact sub_eq_zero.mp he
  simp only [inwardJointHeatSource, ← logCoeff_eq_truncate (kappa a) R hR₀ i,
    ← logCoeff_eq_truncate (kappa a) R' hR'₀ i, map_sub]
  have hd : kappaDerivation a (logCoeff (kappa a) R i) z 0 =
      kappaDerivation a (logCoeff (kappa a) R' i) z 0 :=
    directionalDerivation_apply_congr (1, 0, 0) hcoeff z
  change SlowProfile.eval z (_ - _) 0 / 2 = SlowProfile.eval z (_ - _) 0 / 2
  simp only [map_sub, RapidSeries.sub_apply, SlowProfile.eval_apply, hd]


/-- The patched source ignores changes in the angular mean of the last
oscillatory input in each chart whose incident potential has zero angular mean. -/
theorem global_inward_heat_source_eq_of_last_axial_change {ι Y : Type*} [Fintype ι]
    (P d Λ : ℕ) (c : ℕ → ℝ) (ℓ : ℝ) {H H' : ℕ → ℝ × Y → ℂ}
    {F F' : ι → ℕ → SlowProfile a} {K K' : ι → ℕ → ProfilePoint → ℂ}
    (hK : ∀ k j, ContDiffOn ℝ ∞ (K k j) (profileDomain a))
    (hK' : ∀ k j, ContDiffOn ℝ ∞ (K' k j) (profileDomain a))
    (project : ι → Y → ℝ × ℝ) (taper : ι → Y → ℝ)
    {i : ℕ} (hi : 3 ≤ i) (t : Ici a) (y : Y)
    (hF : ∀ k j, j < i - 2 → F k j = F' k j)
    (hlast : ∀ k (z : profileDomain a) q, q.1 ≠ 0 → F k (i - 2) z q = F' k (i - 2) z q)
    (hincident : ∀ k (z : profileDomain a) q, q.1 = 0 → F k 0 z q = 0)
    (hH : ∀ j < i - 2, EqOn (fun u ↦ H j (u, y)) (fun u ↦ H' j (u, y)) (Ici a))
    (h : ∀ k j, j < i - 2 → EqOn (K k j) (K' k j) (profileDomain a)) :
    globalInwardHeatSource P d Λ c ℓ H F K hK project taper i t y =
      globalInwardHeatSource P d Λ c ℓ H' F' K' hK' project taper i t y := by
  unfold globalInwardHeatSource
  rw [inward_slow_heat_source_eq_of_agree_below c ℓ t y hH]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ congrArg ((taper k y : ℂ) * ·) ?_
  have he := inward_joint_heat_source_eq_of_last_axial_change P d Λ
    (fun j ↦ zeroMode (K k j) (hK k j)) (radialPotentialCoeff a c ℓ) hi
    (hF k) (hlast k) (hincident k) ⟨(t, project k y), t.property, mem_univ _⟩
  exact he.trans (inward_oscillatory_heat_source_eq_of_agree_below P d Λ c ℓ
    (hK k) (hK' k) _ (fun _ _ ↦ rfl) (h k))

/-- For packet forcing at order at least three, the last oscillatory input
at order `i - 2` need agree only at nonzero angular labels. -/
theorem inward_packet_heat_source_eq_of_last_axial_change {ι : Type*} [Fintype ι]
    {J r R B C : ℝ} (P d Λ : ℕ) (c : ℕ → ℝ) (ℓ : ℝ) {H H' : ℕ → ℝ × Space → ℂ}
    (hH : ∀ j, ContDiffOn ℝ ∞ (H j) (Ici a ×ˢ (univ : Set Space)))
    (hH' : ∀ j, ContDiffOn ℝ ∞ (H' j) (Ici a ×ˢ (univ : Set Space)))
    {F F' : ι → ℕ → SlowProfile a} (p : ι → UnitSphere)
    (hr : 0 < r) (hrR : r < R) (hB : 0 < B) (hBC : B < C) (hCJ : C < J)
    {i : ℕ} (hi : 3 ≤ i) (t : Ici a) (y : UnitSphere)
    (hF : ∀ k j, j < i - 2 → F k j = F' k j)
    (hlast : ∀ k (z : profileDomain a) q, q.1 ≠ 0 → F k (i - 2) z q = F' k (i - 2) z q)
    (hincident : ∀ k (z : profileDomain a) q, q.1 = 0 → F k 0 z q = 0)
    (h : ∀ j < i - 2, EqOn (H j) (H' j) (Ici a ×ˢ (univ : Set Space))) :
    inwardPacketHeatSource P d Λ c ℓ H hH F p hr hrR hB hBC hCJ i t y =
      inwardPacketHeatSource P d Λ c ℓ H' hH' F' p hr hrR hB hBC hCJ i t y := by
  unfold inwardPacketHeatSource
  exact global_inward_heat_source_eq_of_last_axial_change P d Λ c ℓ
    (H := fun j (w : ℝ × UnitSphere) ↦ H j (w.1, w.2))
    (H' := fun j (w : ℝ × UnitSphere) ↦ H' j (w.1, w.2))
    (fun k j ↦ contDiffOn_inwardChartSlowPotential (p k) hB hBC hCJ (hH j))
    (fun k j ↦ contDiffOn_inwardChartSlowPotential (p k) hB hBC hCJ (hH' j))
    (fun k x ↦ frameProjection (p k) (J • (x : Space)))
    (fun k ↦ inwardPacketTaper (p k) hr hrR) hi t y hF hlast hincident
    (fun j hj _ hu ↦ h j hj ⟨hu, mem_univ _⟩)
    (fun k j hj ↦ inward_chart_slow_potential_eqOn (p k) hB hBC (h j hj))

/-- The preceding stage's actual axial correction changes only the angular
mean of the last oscillatory input and leaves the current packet source fixed. -/
theorem inward_packet_heat_source_eq_of_previous_axial_update {ι : Type*} [Fintype ι]
    {J r R B C : ℝ} (P d Λ : ℕ) (c : ℕ → ℝ) (ℓ : ℝ) (H : ℕ → ℝ × Space → ℂ)
    (hH : ∀ j, ContDiffOn ℝ ∞ (H j) (Ici a ×ˢ (univ : Set Space)))
    (F Hchart : ι → ℕ → SlowProfile a) (p : ι → UnitSphere)
    (hr : 0 < r) (hrR : r < R) (hB : 0 < B) (hBC : B < C) (hCJ : C < J)
    {i : ℕ} (hi : 3 ≤ i) (t : Ici a) (y : UnitSphere)
    (hincident : ∀ k (z : profileDomain a) q, q.1 = 0 → F k 0 z q = 0) :
    inwardPacketHeatSource P d Λ c ℓ H hH F p hr hrR hB hBC hCJ i t y =
      inwardPacketHeatSource P d Λ c ℓ H hH
        (fun k ↦ inwardAxialPotentialUpdate P d Λ (i - 1) (F k) (Hchart k)
          (radialPotentialCoeff a c ℓ)) p hr hrR hB hBC hCJ i t y := by
  apply inward_packet_heat_source_eq_of_last_axial_change P d Λ c ℓ hH hH p
    hr hrR hB hBC hCJ hi t y _ _ hincident (fun _ _ _ _ ↦ rfl)
  · intro k j hj
    unfold inwardAxialPotentialUpdate
    exact (Function.update_of_ne (show j ≠ i - 1 - 1 by omega) _ _).symm
  · intro k z q hq
    have hnot : q ∉ meanOscillationModes := fun hq' ↦ hq hq'.1
    simp only [inwardAxialPotentialUpdate, show i - 1 - 1 = i - 2 by omega,
      Function.update_self, SlowProfile.add_apply, mask_apply,
      indicator_of_mem (show q ∈ meanOscillationModesᶜ from hnot),
      axial_mean_potential_apply_of_notMem _ _ _ _ z hnot, add_zero]

/-- Replacing ambient slow potentials from order `i - 2` on preserves both
the actual chart residuals and the chart velocities at earlier stages. -/
theorem inward_packet_chart_residual_velocity_eq_of_slow_agree_below
    {J B C : ℝ} (P d Λ : ℕ) (c : ℕ → ℝ) (ℓ : ℝ)
    {H H' : ℕ → ℝ × Space → ℂ}
    (hH : ∀ j, ContDiffOn ℝ ∞ (H j) (Ici a ×ˢ (univ : Set Space)))
    (hH' : ∀ j, ContDiffOn ℝ ∞ (H' j) (Ici a ×ˢ (univ : Set Space)))
    (F : ℕ → SlowProfile a) (p : UnitSphere) (hB : 0 < B) (hBC : B < C) (hCJ : C < J)
    {i j : ℕ} (hj : j < i)
    (h : ∀ k < i - 2, EqOn (H k) (H' k) (Ici a ×ˢ (univ : Set Space))) :
    let D := inwardProfileOperators a P d Λ
    let Gb := radialPotentialCoeff a c ℓ
    let K := fun k ↦ zeroMode (inwardChartSlowPotential p J hB hBC (H k))
      (contDiffOn_inwardChartSlowPotential p hB hBC hCJ (hH k))
    let K' := fun k ↦ zeroMode (inwardChartSlowPotential p J hB hBC (H' k))
      (contDiffOn_inwardChartSlowPotential p hB hBC hCJ (hH' k))
    profileResidualCoeff D (kappa a) (ell a ℓ) j F K Gb =
        profileResidualCoeff D (kappa a) (ell a ℓ) j F K' Gb ∧
      profileVelocity D F K Gb j = profileVelocity D F K' Gb j := by
  intro D Gb K K'
  have he : ∀ k < i - 2, K k = K' k := fun k hk ↦
    zeroMode_eq_of_eqOn _ _ (inward_chart_slow_potential_eqOn p hB hBC (h k hk))
  exact ⟨profileResidualCoeff_eq_of_slow_agree_below D _ _ F Gb hj he,
    profileVelocity_eq_of_slow_agree_below D F Gb hj he⟩

end NLW
