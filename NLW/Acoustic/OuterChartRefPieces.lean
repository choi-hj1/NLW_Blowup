module

public import NLW.Acoustic.OuterChartRefChart
public import NLW.Acoustic.OuterExactPartition
public import NLW.Acoustic.OuterExactNetExists
import all NLW.Acoustic.OuterExactPartition
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The chart solutions over the partition of the sphere

Section 6.3, (6.9), on the angular charts, for all caps of a net and all points of the support of
the cutoff of a chart. This is the form of the field `chart_bounds` of `OuterExactOutgoingPieces`,
with the lower bound `t / 12` of the time matrix, for one chart and under the hypotheses of
`eventually_outerChartRef_chart_bounds`.
-/

public section

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Angles" => ℝ × ℝ

private theorem point_mono {M : ℕ} {C C' m Λ lam tau θ r σ s₀ Cr Cr' ε α L J : ℝ} {Ω : Angles}
    {b : List AcousticMixedLetter → FiniteAcousticBackground}
    (h : OuterExactPointBounds .outgoing M C m Λ lam tau θ r σ s₀ Cr ε α L J Ω b) (hC : C ≤ C') (hCr : Cr ≤ Cr')
    (hlam : 0 ≤ lam) (htau : 0 ≤ tau) :
    OuterExactPointBounds .outgoing M C' m Λ lam tau θ r σ s₀ Cr' ε α L J Ω b :=
  { h with
    mass := fun p h₀ hp ↦ (h.mass p h₀ hp).trans (mul_le_mul_of_nonneg_right hC htau)
    flux := fun j p h₀ hp ↦ (h.flux j p h₀ hp).trans (mul_le_mul_of_nonneg_right hC hlam)
    reaction := fun p hp ↦ (h.reaction p hp).trans hC
    rotation := fun j ↦ (h.rotation j).trans hC
    angular := fun j ↦ (h.angular j).trans hC
    principal := fun v u hv hu ↦ by
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h.principal v u hv hu
      exact ⟨h₁, h₂, h₃, h₄, h₅, fun z ↦ (h₆ z).trans
        (mul_le_mul_of_nonneg_right hCr (Real.sqrt_nonneg _))⟩ }

/-- Section 6.3, (6.9), for a chart solution over the support of the cutoff of its chart, in every
cap of a net. The order of the constants: the net, `Ω` and the order `M`; the function `p₀`; the
constant `C` of the chart bounds; `Cc` and `Cr`; the power `q`; the radius `ε ^ P` and the residual
`ε ^ H`; `N`; and then small `ε`. The chart has the center `c` and the frame `e` tangent there. The
disk of the cutoff has the center `cen k` and the radius `R`; `cen k` need not be `c`, but the slow
distance of `cen k` and `c` plus `2 R` is at most `2 R'`, where `R' ≤ ε⁻¹`. Over the disk of radius
`2 R'` about `c` the chart solution has the properties `OuterChartRefSolution` at all times in `[a,
b]`; at the times in the open interval the height is that of the profile and the flat equation holds
near the graphs. The lower bound of the time matrix is `t / 12`. -/
theorem eventually_outerChartRef_chart_bounds {n : ℕ} {pole : Fin n → UnitSphere}
    {ρ : Fin n → Space → UnitSphere} (hnet : OuterExactNet pole ρ) (Ω : Angles) (M : ℕ) :
    ∃ p₀ : ℕ → ℕ, ∀ C ≥ (0 : ℝ), ∃ Cc ≥ (0 : ℝ), ∃ Cr ≥ (1 : ℝ), ∀ q : ℕ, ∀ P ≥ p₀ q, ∀ H : ℕ, ∃ N : ℕ, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ {κ : Type} [Fintype κ] {α ℓ J R R' a b s₀ : ℝ} {cen : κ → UnitSphere} {k : κ} {c : UnitSphere} {e : Fin 2 → Space}
        {F : OuterFrame} {O : OuterProfile} {g w : OuterChartPoint → ℝ} {p : Fin 2 → OuterChartPoint → ℝ}
        {h : Phys → ℝ},
      OuterChartRefSetting ε J Ω e F → (∀ v, ⟪e v, (c : Space)⟫_ℝ = 0) → 0 < R →
      ε * J * ‖(cen k : Space) - c‖ + 2 * R ≤ 2 * R' → R' ≤ ε⁻¹ →
      |α| ≤ ε ^ N → |ε ^ 2 * ℓ| ≤ 1 → (ε ^ N)⁻¹ ≤ J → 2 * ε ^ 2 ≤ a → a < b → b ≤ 3 / 2 → s₀ ≤ a / 2 →
      ContDiff ℝ ∞ h → AcousticPhysicalPeriodic h → (∀ x, fderiv ℝ h x (1, (0, 0), 0) ≠ 0) →
      (∀ t ∈ Icc a b, ∀ y : UnitSphere, ε * J * ‖(y : Space) - c‖ ≤ 2 * R' →
        ∀ θ : Angles, OuterChartRefSolution ε C (2 / 3 * t) M q O F g w p
          (outerChartRefMap ε (ε * J) e F (t, (θ, (y : Space))))) →
      (∀ t ∈ Ioo a b, ∀ y : UnitSphere, ε * J * ‖(y : Space) - c‖ ≤ 2 * R' →
        OuterChartRefGraph ε J e F O h t y ∧ ∀ θ : Angles, ∀ᶠ ζ in 𝓝 (outerChartRefMap ε (ε * J) e F
          (t, (θ, (y : Space)))), OuterProfile.flatResidual F ε (ε ^ 2 * ℓ) g (O.graphPoint ε ζ) = 0) →
      ∀ i, ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere),
        (ρ i y : Space) ∈ tsupport (outerExactPartition (ε * J) R cen (some k)) →
        OuterExactPointBounds .outgoing M Cc (1 / 12 * t) (ε ^ P)⁻¹ (ε ^ (1 / 2 : ℝ)) (ε ^ (9 / 4 : ℝ)) ε (ε ^ P)
          (ε ^ H) s₀ Cr ε α (ε ^ 2 * ℓ) J Ω (outerExactCapWord .outgoing ε J Ω h
            (fun z ↦ g (outerChartRefMap ε (ε * J) e F z)) (pole i) (ρ i) (t, (θ, (y : Space)))) := by
  choose p₀ hp₀ using fun i ↦ exists_outerChartRef_chart_pointBounds (hnet.smooth i) (hnet.mem i) Ω M
  have hsum (f : Fin n → ℕ) (i : Fin n) : f i ≤ ∑ i, f i :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  refine ⟨fun q ↦ ∑ i, p₀ i q, fun C hC ↦ ?_⟩
  choose Cc hCc Cr hCr hmain using fun i ↦ hp₀ i C hC
  have hCr₀ (i : Fin n) : 0 ≤ Cr i := zero_le_one.trans (hCr i)
  refine ⟨∑ i, Cc i, Finset.sum_nonneg fun i _ ↦ hCc i, 1 + ∑ i, Cr i,
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hCr₀ i), fun q P hP H ↦ ?_⟩
  choose N ε₁ hε₁ hmain using fun i ↦ hmain i q P ((hsum (fun i ↦ p₀ i q) i).trans hP) (H + 4) (by omega)
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i, ε < ε₁ i :=
    Filter.eventually_all.mpr fun i ↦ mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hε₁ i))
  refine ⟨∑ i, N i + 3, ?_⟩
  filter_upwards [hev, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hεm hε₂
  intro κ _ α ℓ J R R' a b s₀ cen k c e F O g w p h S he hR hRR hRε hα hL hJ ha hab hb hs₀ hh hhp hrate hdisk hopen i t ht θ y hy
  have hε := S.eps_pos
  have hε₁' := S.eps_le
  have hpow {m n : ℕ} (hmn : m ≤ n) : ε ^ n ≤ ε ^ m := pow_le_pow_of_le_one hε.le hε₁' hmn
  have hJ₀ : 0 < J := zero_lt_one.trans_le S.one_le
  have hQ : 0 < ε * J := mul_pos hε hJ₀
  have hsupp : ε * J * ‖(ρ i y : Space) - c‖ ≤ 2 * R' := by
    have h₁ : ε * J * ‖(ρ i y : Space) - cen k‖ ≤ 2 * R := outerExactDisk_support hR hy
    have h₂ := mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub (ρ i y : Space) (cen k) c) hQ.le
    linarith only [h₁, h₂, hRR]
  have hsol := hdisk t ht (ρ i y) hsupp
  have hres : ∃ᶠ τ in 𝓝 t, OuterChartRefGraph ε J e F O h τ (ρ i y) ∧ ∀ᶠ ζ in 𝓝 ((τ, (outerChartRefMap ε
      (ε * J) e F (t, (θ, (ρ i (y : Space) : Space)))).2) : OuterChartPoint),
        OuterProfile.flatResidual F ε (ε ^ 2 * ℓ) g (O.graphPoint ε ζ) = 0 := by
    have h₁ : t ∈ closure (Ioo a b) := by
      rw [closure_Ioo hab.ne]
      exact ht
    refine (mem_closure_iff_frequently.mp h₁).mono fun τ hτ ↦ ?_
    obtain ⟨h₂, h₃⟩ := hopen τ hτ (ρ i y) hsupp
    exact ⟨h₂, h₃ θ⟩
  have ht₀ : 2 * ε ^ 2 ≤ t := ha.trans ht.1
  have hsq := sq_nonneg ε
  -- The slow coordinates divided by the radius.
  have hX (v : Fin 2) : |⟪e v, (ρ i (y : Space) : Space)⟫_ℝ| ≤ ε ^ N i := by
    have h₁ : ‖e v‖ ≤ 1 := by
      have h₂ := S.frame v v
      rw [ite_eq_left rfl, real_inner_self_eq_norm_sq] at h₂
      exact (sq_le_one_iff₀ (norm_nonneg _)).mp h₂.le
    have h₂ : ⟪e v, (ρ i (y : Space) : Space)⟫_ℝ = ⟪e v, (ρ i (y : Space) : Space) - c⟫_ℝ := by
      rw [inner_sub_right, he, sub_zero]
    have h₃ : |⟪e v, (ρ i (y : Space) : Space)⟫_ℝ| ≤ ‖(ρ i (y : Space) : Space) - c‖ := by
      rw [h₂]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) h₁)
    have h₄ : ‖(ρ i (y : Space) : Space) - c‖ ≤ 2 * R' / (ε * J) := (le_div_iff₀' hQ).mpr hsupp
    have h₅ : 1 ≤ ε ^ (∑ i, N i + 3) * J := by
      have := mul_le_mul_of_nonneg_left hJ (pow_pos hε (∑ i, N i + 3)).le
      rwa [mul_inv_cancel₀ (pow_pos hε _).ne'] at this
    refine (h₃.trans h₄).trans ((div_le_iff₀ hQ).mpr ?_)
    have h₆ : 2 * R' ≤ 2 * ε⁻¹ := mul_le_mul_of_nonneg_left hRε zero_le_two
    have h₇ : 2 * ε⁻¹ ≤ (2 * ε) * ε⁻¹ ^ 2 := le_of_eq (by field_simp)
    have h₈ : ε⁻¹ ^ 2 ≤ ε⁻¹ ^ 2 * (ε ^ (∑ i, N i + 3) * J) := le_mul_of_one_le_right (by positivity) h₅
    have h₉ : ε⁻¹ ^ 2 * (ε ^ (∑ i, N i + 3) * J) = ε ^ (∑ i, N i) * (ε * J) := by
      rw [pow_add]
      field_simp
    have h₁₀ : ε ^ (∑ i, N i) * (ε * J) ≤ ε ^ N i * (ε * J) :=
      mul_le_mul_of_nonneg_right (hpow (hsum N i)) hQ.le
    have h₁₁ : (2 * ε) * ε⁻¹ ^ 2 ≤ 1 * ε⁻¹ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith only [hε₂.2]) (by positivity)
    linarith only [h₆, h₇, h₈, h₉, h₁₀, h₁₁]
  have hJi : (ε ^ N i)⁻¹ ≤ J :=
    (inv_anti₀ (pow_pos hε _) (hpow ((hsum N i).trans (Nat.le_add_right _ 3)))).trans hJ
  have hpt := hmain i (α := α) (L := ε ^ 2 * ℓ) (s := 2 / 3 * t) (s₀ := s₀) (θ := θ) (y := y) (hεm i) S
    (hα.trans (hpow ((hsum N i).trans (Nat.le_add_right _ 3)))) hL (by linarith only [ht₀, hsq])
      (by linarith only [ht.2, hb]) (by linarith only [hs₀, ht.1, ha, hsq]) hh hhp hrate hJi hX (hsol θ) hres
  have hlam : 0 ≤ ε ^ (1 / 2 : ℝ) := Real.rpow_nonneg hε.le _
  have htau : 0 ≤ ε ^ (9 / 4 : ℝ) := Real.rpow_nonneg hε.le _
  have h₁ := point_mono hpt (Finset.single_le_sum (fun i _ ↦ hCc i) (Finset.mem_univ i))
    ((Finset.single_le_sum (fun i _ ↦ hCr₀ i) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))
      hlam htau
  have e₁ : 2 / 3 * t / 8 = 1 / 12 * t := by ring
  rw [e₁] at h₁
  exact { h₁ with residual := fun v hv ↦ (h₁.residual v hv).trans (hpow (Nat.le_add_right H 4)) }

end NLW
