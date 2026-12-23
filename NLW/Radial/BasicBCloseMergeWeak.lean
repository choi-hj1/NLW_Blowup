module

public import NLW.Radial.JoinedCompatibleSpace
public import NLW.Acoustic.ShiftedOrderSolverActual
public import NLW.Acoustic.ShiftedActualSolver

import all NLW.Radial.JoinedCompatibleSpace
import all NLW.Acoustic.ShiftedPeriodicEnergySpace
import NLW.Acoustic.AcousticTubeLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From the smooth basic estimate to regularized and weak solutions

Section 5.6 (the proof of Proposition 5.3). The estimate (5.40) is stated for smooth functions. The
radial inverse `G` maps a dense set of smooth sources to smooth fields, the regularized
perturbations `B_τ` are compact, and the solutions of the regularized problems are bounded uniformly
in `τ`. A weak limit solves the limit equation for each smooth test, and stays in the compatible
space, so its outer trace vanishes.

The basic estimate enters in one form only, `hsmooth`: its conclusion for
finite sums of smooth compatible jets `u` with
`base u + rhs (B_τ u) = rhs f`. The norms are the physical norms of the joined
source and energy spaces.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NLW

/-- Section 5.4, Proposition 5.7. The conclusion of the basic estimate has a polynomial loss: if the
energy controls the field with a factor `C_r ε^{-n}`, the shell constant is bounded and the ball
constant is `C_b ε^{-817/32}`, then the field is bounded with the loss `ε^{n + 27}`. -/
theorem pow_mul_norm_le_of_basicB_conclusion {ε E₀ Cr Ck Cball k Cb h s f u : ℝ} (n : ℕ)
    (hε : ε ∈ Ioc (0 : ℝ) 1) (hu : 0 ≤ u) (hCr : 0 < Cr)
    (hk : 0 ≤ k) (hkC : k ≤ Ck) (hCball : 0 ≤ Cball)
    (hCb₀ : 0 ≤ Cb) (hCb : Cb ≤ Cball * ε ^ (-817 / 32 : ℝ))
    (hh : h ≤ f) (hs : s ≤ f) (hf : 0 ≤ f)
    (hE : ε * (u / (Cr / ε ^ n)) ^ 2 ≤ E₀)
    (hB : ε * ((Real.sqrt ε)⁻¹ * Real.sqrt E₀) ≤ (k * h + Cb * s) / (1 / 32)) :
    ε ^ (n + 27) * u ≤ 32 * Cr * (Ck + Cball) * f := by
  have he := hε.1
  have hpn : 0 < ε ^ n := pow_pos he n
  have hr : 0 < Cr / ε ^ n := div_pos hCr hpn
  have hB' : ε * ((Real.sqrt ε)⁻¹ * Real.sqrt E₀) ≤ (k * f + Cb * f) / (1 / 32) :=
    hB.trans (div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hh hk)
      (mul_le_mul_of_nonneg_left hs hCb₀)) (by norm_num))
  have h₁ := le_of_joinedBasicB_conclusion he (div_nonneg hu hr.le) hE le_rfl hB'
  have hpow : ε ^ 26 * ε ^ (-817 / 32 : ℝ) ≤ 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add he]
    exact Real.rpow_le_one he.le hε.2 (by norm_num)
  have hC : ε ^ 26 * (k + Cb) ≤ Ck + Cball := by
    have h₂ : ε ^ 26 * k ≤ Ck :=
      (mul_le_of_le_one_left hk (pow_le_one₀ he.le hε.2)).trans hkC
    have h₃ : ε ^ 26 * Cb ≤ Cball := by
      calc
        _ ≤ ε ^ 26 * (Cball * ε ^ (-817 / 32 : ℝ)) :=
          mul_le_mul_of_nonneg_left hCb (pow_nonneg he.le _)
        _ = Cball * (ε ^ 26 * ε ^ (-817 / 32 : ℝ)) := by ring
        _ ≤ Cball := mul_le_of_le_one_right hCball hpow
    linarith only [h₂, h₃]
  rw [div_le_iff₀ hr] at h₁
  calc
    ε ^ (n + 27) * u ≤ ε ^ (n + 27) * (32 * (k + Cb) / ε * f * (Cr / ε ^ n)) :=
      mul_le_mul_of_nonneg_left h₁ (pow_nonneg he.le _)
    _ = 32 * Cr * (ε ^ 26 * (k + Cb)) * f := by
      field_simp
      ring
    _ ≤ _ := by gcongr

section Abstract

/-- A continuous linear functional on the closed span of a family vanishes if
it vanishes on the family. -/
theorem functional_eq_zero_of_closedSpan {E Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (jet : Q → E)
    (L : (Submodule.span ℝ (range jet)).topologicalClosure →L[ℝ] ℝ)
    (hL : ∀ (q : Q) (hq : jet q ∈ (Submodule.span ℝ (range jet)).topologicalClosure),
      L ⟨jet q, hq⟩ = 0) : L = 0 := by
  let V := (Submodule.span ℝ (range jet)).topologicalClosure
  have hV : IsClosed (V : Set E) := Submodule.isClosed_topologicalClosure _
  have hcl : IsClosed ((L.ker.map V.subtype : Submodule ℝ E) : Set E) :=
    hV.isClosedEmbedding_subtypeVal.isClosedMap _ L.isClosed_ker
  have hle : V ≤ L.ker.map V.subtype :=
    Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr (by
      rintro _ ⟨q, rfl⟩
      have hq : jet q ∈ V := subset_closure (Submodule.subset_span (mem_range_self q))
      exact ⟨⟨jet q, hq⟩, hL q hq, rfl⟩)) hcl
  ext z
  obtain ⟨w, hw, hwz⟩ := hle z.property
  have he : w = z := Subtype.ext hwz
  rw [← he]
  exact hw

/-- Section 5.6, for a Hilbert space `V`: an a priori bound for the regularized equations on a dense
set of sources gives the bound for all sources and bounded solution operators for the regularized
equations. The limit equation, tested against a total family, is solved by a weak limit. -/
theorem exists_regularized_and_limit_solver_of_bound {ι V F Q : Type*} {l : Filter ι} [l.NeBot]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (base : V →L[ℝ] V →L[ℝ] ℝ) (rhs : F →L[ℝ] V →L[ℝ] ℝ)
    (G : F →L[ℝ] V) (hG : ∀ g, base (G g) = rhs g)
    {Dsrc : Set F} (hDsrc : Dense Dsrc)
    (B : ι → V →L[ℝ] F) (hcompact : ∀ i, IsCompactOperator (B i)) {K : ℝ} (hK : 0 ≤ K)
    (hdense : ∀ i, ∀ g ∈ Dsrc, ‖G g‖ ≤ K * ‖g + B i (G g)‖)
    (P : V →L[ℝ] V →L[ℝ] ℝ) (z : Q → V)
    (htotal : ∀ L : V →L[ℝ] ℝ, (∀ q, L (z q) = 0) → L = 0)
    (hP : ∀ q, Tendsto (fun i => (rhs.flip (z q)).comp (B i)) l (𝓝 (P.flip (z q)))) :
    (∀ i g, ‖G g‖ ≤ K * ‖g + B i (G g)‖) ∧
    (∀ i, ∃ N : F →L[ℝ] V, ‖N‖ ≤ K ∧ ∀ f, base (N f) + rhs (B i (N f)) = rhs f) ∧
    ∃ H : F →L[ℝ] V, ‖H‖ ≤ K ∧ ∀ f, base (H f) + P (H f) = rhs f := by
  have hbound (i : ι) (g : F) : ‖G g‖ ≤ K * ‖g + B i (G g)‖ := by
    have hcl : IsClosed {f : F | ‖G f‖ ≤ K * ‖f + B i (G f)‖} :=
      isClosed_le G.continuous.norm (continuous_const.mul
        (continuous_id.add ((B i).continuous.comp G.continuous)).norm)
    exact closure_minimal (fun f hf => hdense i f hf) hcl (hDsrc g)
  choose N hN hNb using fun i =>
    exists_compactRegularizedSourceSolver_of_bound G (B i) (hcompact i) (hbound i)
  have hreg (i : ι) (f : F) : base (G (N i f)) + rhs (B i (G (N i f))) = rhs f := by
    rw [hG, ← map_add, hN]
  refine ⟨hbound, fun i => ⟨G.comp (N i), ContinuousLinearMap.opNorm_le_bound _ hK (hNb i),
    hreg i⟩, ?_⟩
  have hsol (f : F) : ∃ u : V, ‖u‖ ≤ K * ‖f‖ ∧ (base + P) u = rhs f := by
    obtain ⟨g, u, hg, hgl, hu, hlim⟩ :=
      exists_weak_limit_of_eventually_norm_le (l := l)
        (Eventually.of_forall fun i => hNb i f)
    refine ⟨u, hu, sub_eq_zero.mp (htotal _ fun q => ?_)⟩
    change (base + P) u (z q) - rhs f (z q) = 0
    have hweak (t : V →L[ℝ] ℝ) : Tendsto (fun i => t (G (N i f))) g (𝓝 (t u)) := by
      have h := (tendsto_weakSpace_iff_inner.mp hlim) ((InnerProductSpace.toDual ℝ V).symm t)
      simpa only [InnerProductSpace.toDual_symm_apply] using h
    let e (i : ι) : V →L[ℝ] ℝ := P.flip (z q) - (rhs.flip (z q)).comp (B i)
    have he : Tendsto (fun i => ‖e i‖ * (K * ‖f‖)) g (𝓝 0) := by
      have h := ((tendsto_const_nhds (x := P.flip (z q))).sub
        ((hP q).mono_left hgl)).norm.mul_const (K * ‖f‖)
      simpa only [sub_self, norm_zero, zero_mul] using h
    have heq (i : ι) : (base + P) (G (N i f)) (z q) - rhs f (z q) = e i (G (N i f)) := by
      have h := congrArg (fun L : V →L[ℝ] ℝ => L (z q)) (hreg i f)
      change base (G (N i f)) (z q) + rhs (B i (G (N i f))) (z q) = rhs f (z q) at h
      change base (G (N i f)) (z q) + P (G (N i f)) (z q) - rhs f (z q) =
        P (G (N i f)) (z q) - rhs (B i (G (N i f))) (z q)
      linarith only [h]
    have hz : Tendsto (fun i => (base + P) (G (N i f)) (z q) - rhs f (z q)) g (𝓝 0) := by
      refine squeeze_zero_norm (fun i => ?_) he
      rw [heq]
      exact ((e i).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hNb i f) (norm_nonneg _))
    exact tendsto_nhds_unique ((hweak ((base + P).flip (z q))).sub_const _) hz
  obtain ⟨H, hH, hHe⟩ := exists_boundedLinearSolver_of_solvable (base + P) rhs hK hsol
  exact ⟨H, hH, fun f => DFunLike.congr_fun hHe f⟩

/-- Section 5.6, for a closed subspace `V` of a Hilbert space and a total family `jet` in it: the a
priori bound is assumed only for solutions of the regularized equations that are finite sums of the
family. -/
theorem exists_regularized_and_limit_solver_of_smooth {ι E F Q : Type*} {l : Filter ι} [l.NeBot]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (V : Submodule ℝ E) (hV : IsClosed (V : Set E)) (jet : Q → E) (hmem : ∀ q, jet q ∈ V)
    (htotal : ∀ L : V →L[ℝ] ℝ, (∀ q, L ⟨jet q, hmem q⟩ = 0) → L = 0)
    (base : V →L[ℝ] V →L[ℝ] ℝ) (rhs : F →L[ℝ] V →L[ℝ] ℝ)
    (G : F →L[ℝ] V) (hG : ∀ g, base (G g) = rhs g)
    {Dsrc : Set F} (hDsrc : Dense Dsrc)
    (hjet : ∀ g ∈ Dsrc, (G g : E) ∈ Submodule.span ℝ (range jet))
    (B : ι → V →L[ℝ] F) (hcompact : ∀ i, IsCompactOperator (B i)) {K : ℝ} (hK : 0 ≤ K)
    (hsmooth : ∀ i (f : F) (u : V), (u : E) ∈ Submodule.span ℝ (range jet) →
      base u + rhs (B i u) = rhs f → ‖u‖ ≤ K * ‖f‖)
    (P : V →L[ℝ] V →L[ℝ] ℝ)
    (hP : ∀ q, Tendsto (fun i => (rhs.flip ⟨jet q, hmem q⟩).comp (B i)) l
      (𝓝 (P.flip ⟨jet q, hmem q⟩))) :
    (∀ i g, ‖G g‖ ≤ K * ‖g + B i (G g)‖) ∧
    (∀ i, ∃ N : F →L[ℝ] V, ‖N‖ ≤ K ∧ ∀ f, base (N f) + rhs (B i (N f)) = rhs f) ∧
    ∃ H : F →L[ℝ] V, ‖H‖ ≤ K ∧ ∀ f, base (H f) + P (H f) = rhs f := by
  have : CompleteSpace V := hV.completeSpace_coe
  exact exists_regularized_and_limit_solver_of_bound base rhs G hG hDsrc B hcompact hK
    (fun i g hg => hsmooth i _ (G g) (hjet g hg) (by rw [hG, map_add])) P
    (fun q => ⟨jet q, hmem q⟩) htotal hP

/-- Section 5.6: a bound for a dense set of smooth solutions gives the same bound for every weak
solution once the homogeneous equation has only the zero solution. The triviality of the kernel is a
separate input: it does not follow from an estimate for smooth fields. -/
theorem weak_bound_of_smooth_core {W V F : Type*} [AddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (base : V →L[ℝ] V →L[ℝ] ℝ) (rhs : F →L[ℝ] V →L[ℝ] ℝ)
    (source : W →ₗ[ℝ] F) (energy : W →ₗ[ℝ] V) (hdense : DenseRange source)
    (hcore : ∀ w, base (energy w) = rhs (source w)) {C : ℝ}
    (hbound : ∀ w, ‖energy w‖ ≤ C * ‖source w‖)
    (hker : ∀ z, base z = 0 → z = 0) (f : F) (u : V) (hu : base u = rhs f) :
    ‖u‖ ≤ C * ‖f‖ := by
  let G : F →L[ℝ] V := energy.extendOfNorm source
  have hGcore (w : W) : G (source w) = energy w :=
    LinearMap.extendOfNorm_eq hdense ⟨C, hbound⟩ w
  have hG (g : F) : base (G g) = rhs g := by
    refine hdense.induction_on (p := fun g => base (G g) = rhs g) g
      (isClosed_eq (base.continuous.comp G.continuous) rhs.continuous) fun w => ?_
    rw [hGcore, hcore]
  have hGb (g : F) : ‖G g‖ ≤ C * ‖g‖ := by
    refine hdense.induction_on (p := fun g => ‖G g‖ ≤ C * ‖g‖) g
      (isClosed_le G.continuous.norm (continuous_const.mul continuous_norm)) fun w => ?_
    rw [hGcore]
    exact hbound w
  have he : u = G f := sub_eq_zero.mp (hker _ (by rw [map_sub, hu, hG, sub_self]))
  rw [he]
  exact hGb f

end Abstract

section Regularized

variable {ι : Type*} {R a b S ε : ℝ} {Ω : ℝ × ℝ}
variable {ρb : C(BallForcingDomain R, ℝ)} {ρx : C(UnitSphere, ℝ)}
variable (hR : 0 < R) (hab : a < b)

local notation "Energy" => JoinedPhysicalModalL2 R a b S
local notation "Src" => JoinedL2Source R a b S ρb ρx
local notation "U" => (joinedCompatibleSpace ε Ω S hR hab)
local notation "SmoothJets" =>
  (Submodule.span ℝ (Set.range fun p : JoinedSmoothJetMode R a b => p.jet ε Ω S hR hab))

/-- A continuous linear functional on the compatible space that vanishes on
the smooth jets vanishes. -/
theorem joinedCompatible_functional_eq_zero (L : U →L[ℝ] ℝ)
    (hL : ∀ p : JoinedSmoothJetMode R a b,
      L ⟨p.jet ε Ω S hR hab, p.jet_mem_joinedCompatibleSpace hR hab⟩ = 0) : L = 0 :=
  functional_eq_zero_of_closedSpan
    (fun p : JoinedSmoothJetMode R a b => p.jet ε Ω S hR hab) L fun p _ => hL p

/-- Section 5.6, Proposition 5.3 at order zero. Suppose the radial inverse `G` maps a dense set of
sources to finite sums of smooth jets, the regularized perturbations `B_i` are compact, and every
finite sum `u` of smooth jets with `base u + rhs (B_i u) = rhs f` satisfies `‖u‖ ≤ K ‖f‖`. Then:

* every regularized equation has a bounded solution operator with bound `K`;
* `‖G g‖ ≤ K ‖g + B_i (G g)‖` for every source `g`;
* if the perturbations converge to the form `P` against each fixed smooth
  test, the limit equation has a bounded solution operator with bound `K`.

The values lie in the compatible space, so their outer trace is zero by
`joinedPhysicalModalTrace_eq_zero_of_mem_joinedCompatibleSpace`. -/
theorem exists_regularized_and_limit_solver_of_smooth_basicB
    {l : Filter ι} [l.NeBot]
    (base : U →L[ℝ] U →L[ℝ] ℝ) (rhs : Src →L[ℝ] U →L[ℝ] ℝ)
    (G : Src →L[ℝ] U) (hG : ∀ g, base (G g) = rhs g)
    {Dsrc : Set Src} (hDsrc : Dense Dsrc)
    (hjet : ∀ g ∈ Dsrc, (G g : Energy) ∈ SmoothJets)
    (B : ι → U →L[ℝ] Src) (hcompact : ∀ i, IsCompactOperator (B i))
    {K : ℝ} (hK : 0 ≤ K)
    (hsmooth : ∀ i (f : Src) (u : U), (u : Energy) ∈ SmoothJets →
      base u + rhs (B i u) = rhs f → ‖u‖ ≤ K * ‖f‖)
    (P : U →L[ℝ] U →L[ℝ] ℝ)
    (hP : ∀ p : JoinedSmoothJetMode R a b,
      let z : U := ⟨p.jet ε Ω S hR hab, p.jet_mem_joinedCompatibleSpace hR hab⟩
      Tendsto (fun i => (rhs.flip z).comp (B i)) l (𝓝 (P.flip z))) :
    (∀ i g, ‖G g‖ ≤ K * ‖g + B i (G g)‖) ∧
    (∀ i, ∃ N : Src →L[ℝ] U, ‖N‖ ≤ K ∧ ∀ f, base (N f) + rhs (B i (N f)) = rhs f) ∧
    ∃ H : Src →L[ℝ] U, ‖H‖ ≤ K ∧ ∀ f, base (H f) + P (H f) = rhs f := by
  have hU : IsClosed (U : Set Energy) := isClosed_joinedCompatibleSpace hR hab
  exact exists_regularized_and_limit_solver_of_smooth (l := l) U hU
    (fun p : JoinedSmoothJetMode R a b => p.jet ε Ω S hR hab)
    (fun p => p.jet_mem_joinedCompatibleSpace hR hab)
    (joinedCompatible_functional_eq_zero hR hab)
    base rhs G hG hDsrc hjet B hcompact hK hsmooth P hP

end Regularized

section OrderConsumer

local notation "Order" => {n : ℕ // 3 ≤ n ∧ n ≤ 200}

variable {R a b S ε ε₀ α L δ : ℝ} {Ω : ℝ × ℝ} {H d : ℝ → ℝ}
variable {ρb : C(BallForcingDomain R, ℝ)}

local notation "E" => JoinedPhysicalModalL2 R a b S
local notation "Src" => JoinedL2Source R a b S ρb 1
local notation "Kernels" => Order → ℝ → C(ℝ × (OuterTorus × UnitSphere), E →L[ℝ] ℝ)

/-- Section 5.4, (5.40), and Section 5.6, in the form of the hypothesis `hbasicB` of
`exists_shiftedLocalPeriodicSolvers_of_basicB`. The radial inverses with values in the compatible
space, smooth on a dense set of sources, give radial solves in the joined Dirichlet space of any
tests vanishing on smooth jets. For these solves the basic estimate for smooth solutions of the
regularized equations gives `hbasicB` for every positive smoothing width. -/
theorem exists_joinedDirichlet_solves_basicB_of_smooth {J : Type*} (hR : 0 < R) (hab : a < b)
    (hH : Continuous H) (hε : ε ∈ Ioo 0 ε₀) (hα : 0 < α) (hL : 0 < L) (hδ : 0 < δ)
    (hd : Continuous d) (hd₀ : ∀ r, d r ≠ 0) (Kb Kx : Kernels)
    (test : Order → J → E →L[ℝ] ℝ)
    (htest : ∀ n j (p : JoinedSmoothJetMode R a b), test n j (p.jet ε Ω S hR hab) = 0)
    (base : Order → joinedCompatibleSpace ε Ω S hR hab →L[ℝ]
      joinedCompatibleSpace ε Ω S hR hab →L[ℝ] ℝ)
    (rhs : Order → Src →L[ℝ] joinedCompatibleSpace ε Ω S hR hab →L[ℝ] ℝ)
    (G : Order → Src →L[ℝ] joinedCompatibleSpace ε Ω S hR hab)
    (hG : ∀ n g, base n (G n g) = rhs n g) (Dsrc : Order → Set Src)
    (hjet : ∀ n, ∀ g ∈ Dsrc n, (G n g : E) ∈ Submodule.span ℝ
      (Set.range fun p : JoinedSmoothJetMode R a b => p.jet ε Ω S hR hab))
    (k r Cb : Order → ℝ)
    (hsmooth : ∀ n τ, 0 < τ → ∀ (f : Src) (u : joinedCompatibleSpace ε Ω S hR hab),
      (u : E) ∈ Submodule.span ℝ
        (Set.range fun p : JoinedSmoothJetMode R a b => p.jet ε Ω S hR hab) →
      base n u + rhs n
        (shiftedOrderNativeRegularizer (Ω := Ω) ρb hH hε hα hL hδ hd hd₀ Kb Kx n τ u) = rhs n f →
      ∃ E₀ Sb : ℝ, ε * (‖(u : E)‖ / r n) ^ 2 ≤ E₀ ∧ Sb ≤ ‖f.fst‖ ∧
        ε * ((Real.sqrt ε)⁻¹ * Real.sqrt E₀) ≤
          (k n * ‖joinedShellForcingStripIsometry a b S f.snd‖ + Cb n * Sb) / (1 / 32)) :
    ∃ Gj : ∀ n, Src →L[ℝ] joinedDirichletEnergy (test n) (joinedPhysicalModalTrace hab),
      (∀ n g, (Gj n g : E) = G n g) ∧
      ∀ n τ, 0 < τ → ∀ g ∈ Dsrc n,
        let B := shiftedOrderNativeRegularizer (Ω := Ω) ρb hH hε hα hL hδ hd hd₀ Kb Kx n τ
        let u : E := Gj n g
        let f := g + B u
        ∃ E₀ Sb : ℝ, ε * (‖u‖ / r n) ^ 2 ≤ E₀ ∧ Sb ≤ ‖f.fst‖ ∧
          ε * ((Real.sqrt ε)⁻¹ * Real.sqrt E₀) ≤
            (k n * ‖joinedShellForcingStripIsometry a b S f.snd‖ + Cb n * Sb) / (1 / 32) := by
  have hmem (n : Order) (u : joinedCompatibleSpace ε Ω S hR hab) :
      (u : E) ∈ joinedDirichletEnergy (test n) (joinedPhysicalModalTrace hab) :=
    (mem_joinedDirichletEnergy _ _ _).2 ⟨fun j =>
      joinedCompatibleSpace_le_ker hR hab (test n j) (htest n j) u.property,
      joinedPhysicalModalTrace_eq_zero_of_mem_joinedCompatibleSpace hR hab u.property⟩
  refine ⟨fun n => ((joinedCompatibleSpace ε Ω S hR hab).subtypeL.comp (G n)).codRestrict _
    fun g => hmem n (G n g), fun n g => rfl, fun n τ hτ g hg => ?_⟩
  exact hsmooth n τ hτ _ (G n g) (hjet n g hg) (by rw [hG, map_add]; rfl)

end OrderConsumer

end NLW
