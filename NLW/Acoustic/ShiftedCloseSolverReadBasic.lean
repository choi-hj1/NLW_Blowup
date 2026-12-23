module

public import NLW.Acoustic.ShiftedCloseSolverReadWeak
public import NLW.Acoustic.ShiftedCloseSolverReadPoint
public import NLW.Acoustic.ShiftedOrderSolverActual

/-! # Order-indexed local periodic solvers from (5.40)

Section 5.6 (the proof of Proposition 5.3, with (5.40) and removal of the smoothing) and Section
6.5, Theorem 3(i). The compact native regularizations of the joined radial problem, the estimate
(5.40) and a bounded readback of the joined solutions give for every order a bounded operator into
the periodic Dirichlet energy space. Its values satisfy the weak equation for core tests supported
in the physical cylinder of radius `ρ`.

The readback is not required to have a left inverse, so the boundary condition
of the joined problem at the far end of the shell need not match the Dirichlet
condition on the periodic ball. The ball weight `ρb` is arbitrary, and the
source transfer `F` and source tests `F₀` are related only on tests supported in
the physical cylinder.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NLW

local notation "Order" => {n : ℕ // 3 ≤ n ∧ n ≤ 200}

variable {I : Type*} [Fintype I] (dirs : I → (ℝ × ℝ) × Space)
variable {R a b S R₀ ρ ε ε₀ α L δ : ℝ} {Ω : ℝ × ℝ} {H d : ℝ → ℝ}
variable {ρb : C(BallForcingDomain R, ℝ)}

local notation "E" => JoinedPhysicalModalL2 R a b S
local notation "Src" => JoinedL2Source R a b S ρb 1
local notation "Core" => periodicDirichletCore R₀
local notation "V" => (periodicDirichletEnergy dirs R₀ : Type _)
local notation "S₂" => Lp ℝ 2 (periodicEnergyMeasure R₀)
local notation "Kernels" => Order → ℝ → C(ℝ × (OuterTorus × UnitSphere), E →L[ℝ] ℝ)

/-- Section 5.4, (5.40). The conclusion of the joined basic estimate, with the ball source size
bounded by the ball part of the source, bounds the joined field by the whole source. -/
theorem norm_joinedField_le_of_basicB (u : E) (f : Src)
    {E₀ Sb k r Cb : ℝ} (hε : 0 < ε) (hk : 0 ≤ k) (hr : 0 < r) (hCb : 0 ≤ Cb)
    (hE : ε * (‖u‖ / r) ^ 2 ≤ E₀) (hSb : Sb ≤ ‖f.fst‖)
    (hB : ε * ((Real.sqrt ε)⁻¹ * Real.sqrt E₀) ≤
      (k * ‖joinedShellForcingStripIsometry a b S f.snd‖ + Cb * Sb) / (1 / 32)) :
    ‖u‖ ≤ r * (32 * (k + Cb) / ε) * ‖f‖ := by
  have hh : ‖joinedShellForcingStripIsometry a b S f.snd‖ ≤ ‖f‖ := by
    rw [LinearIsometryEquiv.norm_map]
    exact WithLp.norm_snd_le (x := f)
  have hB' : ε * ((Real.sqrt ε)⁻¹ * Real.sqrt E₀) ≤ (k * ‖f‖ + Cb * ‖f‖) / (1 / 32) :=
    hB.trans (div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left hh hk)
        (mul_le_mul_of_nonneg_left (hSb.trans (WithLp.norm_fst_le (x := f))) hCb))
      (by norm_num))
  have hu := le_of_joinedBasicB_conclusion hε (div_nonneg (norm_nonneg u) hr.le) hE le_rfl hB'
  calc ‖u‖ = r * (‖u‖ / r) := by field_simp
    _ ≤ r * (32 * (k + Cb) / ε * ‖f‖) := mul_le_mul_of_nonneg_left hu hr.le
    _ = _ := (mul_assoc ..).symm

/-- Section 6.5, Theorem 3(i), and Section 5.6 (the proof of Proposition 5.3, with (5.40) and
removal of the smoothing). For every order there is a bounded operator `G n` into the periodic
Dirichlet energy space whose values satisfy the weak equation for all core tests supported in the
cylinder of radius `ρ`.

`hbasicB` is (5.40) in the form of the conclusion of the joined basic estimate, for each positive
smoothing width. The smoothing is removed after pairing with a fixed test (`hP`), and `hform`
identifies the joined weak form with the periodic form of the read back field on the same tests. The
paired tests of the radial solve are needed only for these tests. -/
theorem exists_shiftedLocalPeriodicSolvers_of_basicB
    {J Q : Type*} (hab : a < b)
    (hH : Continuous H) (hε : ε ∈ Ioo 0 ε₀) (hα : 0 < α) (hL : 0 < L) (hδ : 0 < δ)
    (hd : Continuous d) (hd₀ : ∀ r, d r ≠ 0) (Kb Kx : Kernels)
    (test : Order → J → E →L[ℝ] ℝ)
    (lhs : Order → Q → E →L[ℝ] ℝ) (rhs : Order → Q → Src →L[ℝ] ℝ)
    (Gj : ∀ n, Src →L[ℝ] joinedDirichletEnergy (test n) (joinedPhysicalModalTrace hab))
    (hGj : ∀ n g q, lhs n q (Gj n g : E) = rhs n q g)
    (L₀ : Order → Core → E →L[ℝ] ℝ) (F₀ : Order → Core → Src →L[ℝ] ℝ)
    (hpairDense : ∀ n, ∀ v ∈ periodicLocalTests ρ R₀, (L₀ n v, F₀ n v) ∈
      (Submodule.span ℝ (range fun q ↦ (lhs n q, rhs n q))).topologicalClosure)
    (Dsrc : Order → Set Src) (hDsrc : ∀ n, Dense (Dsrc n))
    (k r Cb : Order → ℝ) (hk : ∀ n, 0 ≤ k n) (hr : ∀ n, 0 < r n) (hCb : ∀ n, 0 ≤ Cb n)
    (hbasicB : ∀ n τ, 0 < τ → ∀ g ∈ Dsrc n,
      let B := shiftedOrderNativeRegularizer (Ω := Ω) ρb hH hε hα hL hδ hd hd₀ Kb Kx n τ
      let u : E := Gj n g
      let f := g + B u
      ∃ E₀ Sb : ℝ, ε * (‖u‖ / r n) ^ 2 ≤ E₀ ∧ Sb ≤ ‖f.fst‖ ∧
        ε * ((Real.sqrt ε)⁻¹ * Real.sqrt E₀) ≤
          (k n * ‖joinedShellForcingStripIsometry a b S f.snd‖ + Cb n * Sb) / (1 / 32))
    (P₀ : Order → Core → E →L[ℝ] ℝ)
    (hP : ∀ n, ∀ v ∈ periodicLocalTests ρ R₀, Tendsto (fun τ : ℝ ↦ (F₀ n v).comp
      (shiftedOrderNativeRegularizer (Ω := Ω) ρb hH hε hα hL hδ hd hd₀ Kb Kx n τ))
      (𝓝[>] 0) (𝓝 (P₀ n v)))
    (A : Order → PeriodicEnergyCoefficients I R₀)
    (T : ∀ n, joinedDirichletEnergy (test n) (joinedPhysicalModalTrace hab) →L[ℝ] V)
    (Dread : ∀ n, Set (joinedDirichletEnergy (test n) (joinedPhysicalModalTrace hab)))
    (hDread : ∀ n, Dense (Dread n))
    (hform : ∀ n, ∀ v ∈ periodicLocalTests ρ R₀, ∀ u ∈ Dread n,
      periodicEnergyForm dirs R₀ (A n) (T n u) (periodicDirichletCoreInclusion dirs R₀ v) =
        (L₀ n v + P₀ n v) (u : E))
    (F : Order → S₂ →L[ℝ] Src)
    (hsource : ∀ n, ∀ v ∈ periodicLocalTests ρ R₀, ∀ f, F₀ n v (F n f) =
      periodicEnergySourceTest dirs R₀ f (periodicDirichletCoreInclusion dirs R₀ v)) :
    ∃ G : Order → S₂ →L[ℝ] V,
      (∀ n, ‖G n‖ ≤ ‖T n‖ * (r n * (32 * (k n + Cb n) / ε) * ‖F n‖)) ∧
      ∀ n f, ∀ v ∈ periodicLocalTests ρ R₀,
        periodicEnergyForm dirs R₀ (A n) (G n f) (periodicDirichletCoreInclusion dirs R₀ v) =
          periodicEnergySourceTest dirs R₀ f (periodicDirichletCoreInclusion dirs R₀ v) := by
  let ι : Ioi (0 : ℝ) → ℝ := Subtype.val
  let l := Filter.comap ι (𝓝[>] (0 : ℝ))
  have hmap : l.map ι = 𝓝[>] (0 : ℝ) := by
    apply Filter.map_comap_of_mem
    rw [show range ι = Ioi (0 : ℝ) from Subtype.range_val]
    exact self_mem_nhdsWithin
  let instNeBotShiftedCloseSolverReadBasic : l.NeBot := (Filter.map_neBot_iff ι).mp
    (hmap.symm ▸ nhdsWithin_Ioi_neBot le_rfl)
  let B := shiftedOrderNativeRegularizer (Ω := Ω) ρb hH hε hα hL hδ hd hd₀ Kb Kx
  have hεpos : 0 < ε := hε.1
  have hex (n : Order) := by
    have : CompleteSpace (joinedDirichletEnergy (test n) (joinedPhysicalModalTrace hab)) :=
      (isClosed_joinedDirichletEnergy (test n) (joinedPhysicalModalTrace hab)).completeSpace_coe
    have hK : 0 ≤ r n * (32 * (k n + Cb n) / ε) := by
      have := (hr n).le
      have := hk n
      have := hCb n
      positivity
    exact exists_periodicLocalSolver_of_compactBound dirs R₀ (l := l)
      (joinedDirichletEnergy (test n) (joinedPhysicalModalTrace hab)) (Gj n)
      (periodicLocalTests ρ R₀) (L₀ n) (F₀ n)
      (fun v hv g ↦ apply_eq_of_mem_pairedTest_closure (lhs n) (rhs n)
        ((joinedDirichletEnergy (test n) (joinedPhysicalModalTrace hab)).subtypeL.comp (Gj n))
        (hGj n) (hpairDense n v hv) g)
      (fun τ : Ioi (0 : ℝ) ↦ B n τ)
      (fun τ ↦ isCompactOperator_shiftedOrderNativeRegularizer (Ω := Ω) hH hε hα hL hδ hd hd₀
        Kb Kx n τ)
      hK (hDsrc n)
      (fun τ g hg ↦ by
        obtain ⟨E₀, Sb, hE, hSb, hB⟩ := hbasicB n τ τ.2 g hg
        exact norm_joinedField_le_of_basicB _ _ hεpos (hk n) (hr n) (hCb n) hE hSb hB)
      (P₀ n)
      (fun v hv ↦ (hP n v hv).comp (show Tendsto ι l (𝓝[>] 0) from hmap.le))
      (T n) (A n) (hDread n) (hform n) (F n) (hsource n)
  choose G hG hs using hex
  exact ⟨G, hG, hs⟩

end NLW
