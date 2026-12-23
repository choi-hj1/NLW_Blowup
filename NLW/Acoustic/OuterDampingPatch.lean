module

public import NLW.Acoustic.OuterDampingUndamped
public import NLW.Acoustic.OuterDampingEvolution
public import NLW.Acoustic.OuterDampingData
import NLW.Acoustic.OuterDampingReference
import NLW.Acoustic.BaseFamilyOuterPrefixSmall
import NLW.Acoustic.BaseFamilyInteriorDamping
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.OuterDampingBackground
import all NLW.Acoustic.FiniteNonlinearGalerkin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The damped evolutions on one cap

Corollary 6.4, the limit `δ → 0`: near the known solution the time matrix keeps half of its lower
bound, and the finite system can be solved on the whole slab for small damping and small differences
of the initial traces. Here this is done in the clamped coordinates of one cap. The smallness of the
comparison error, of the damping and of the traces is chosen from the exact undamped solution, the
orders, `η₀` and the cap, before the comparison potential.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ContDiff Matrix Topology

namespace NLW

local notation "P" => AcousticPhysicalSectionPoint
local notation "X" => OuterTorus × UnitSphere
local notation "L" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ
local notation "MixedLetter" => AcousticMixedLetter
local notation "Jet" => AcousticJet
local notation "mixedJet" => finiteAcousticMixedJet
local notation "toL2" => shiftedAcousticArrayToL2

local instance instCompactSpaceUnitSphereOuterDampingPatch : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

variable {k : ℕ} {ε α ℓ J a D : ℝ} {Ω : ℝ × ℝ}

/-- The background of the exact solution at zero difference is the zero point
of the graph in the frame of the cap. -/
private theorem dampingBackground_zeroPoint (height f : P → ℝ) (pole : UnitSphere)
    (ρ : Space → UnitSphere) (t : ℝ) (θ : ℝ × ℝ) (y : Space) :
    ((dampingBackground ε J Ω height pole ρ f (t, (θ, y)), (0 : Vec)) : FiniteAcousticPoint) =
      dampingZeroPoint ε J Ω height f pole (ρ y) t θ := by
  rfl

/-- Corollary 6.4, the limit `δ → 0`, on one cap. For the exact undamped solution `u` there are `η,
s > 0` with the following property. Let `f` be a smooth comparison potential which is `η`-close to
the graph with `k` derivatives on the slab. For every damping `|δ| ≤ η` and every difference `w` of
the initial graph which is `s`-small with `n + 2` derivatives, the finite system in the clamped
coordinates of the cap has a solution on the whole slab, with values in a tube of radius `R` where
the coefficients are defined. Its words through order `m - 1` are at most `η₀` in `L²`, its time
matrix has the scalar lower bound `u.mass / 2`, its angular flux entries have absolute value at most
`2 * u.flux`, and its mixed words through order `m - 5` are pointwise at most `η₀` for `a < t < D`.
The orders satisfy `12 ≤ m`, `2 m + 5 ≤ n` and `n + 2 ≤ k`. -/
theorem OuterDampingUndamped.exists_patch (u : OuterDampingUndamped k ε α ℓ J a D Ω) {m n : ℕ}
    (hm : 12 ≤ m) (hn : 2 * m + 5 ≤ n) (hk : n + 2 ≤ k) {η₀ : ℝ} (hη₀ : 0 < η₀)
    (pole : UnitSphere) {ρ : Space → UnitSphere} (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space)))
    (hcap : ∀ y, (ρ y : Space) ∈ acousticSphericalCap pole (1 / 2)) :
    ∃ η > (0 : ℝ), ∃ s > (0 : ℝ), ∃ R > (0 : ℝ),
      ∀ f : P → ℝ, ContDiff ℝ ∞ f → AcousticPhysicalPeriodic f →
      (∀ t ∈ Icc a D, ∀ (θ : ℝ × ℝ) (y : UnitSphere), ∀ i ≤ k,
        ‖iteratedFDeriv ℝ i (fun x ↦ f x - u.graph x)
          (u.height (t, θ, (y : Space)), θ, (y : Space))‖ ≤ η) →
      ∃ B : ℝ → C(X, FiniteAcousticBackground),
        (∀ (t : ℝ) (θ : ℝ × ℝ) (y : UnitSphere),
          B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
            dampingBackground ε J Ω u.height pole ρ f (t, (θ, (y : Space)))) ∧
        (∀ t ∈ Icc a D, ∀ (x : X) (v : Vec), ‖v‖ ≤ R →
          (B t x, v) ∈ finiteAcousticPointDomain .outgoing ε α ℓ 0) ∧
        ∀ δ : ℝ, |δ| ≤ η → ∀ w : P → ℝ, ContDiff ℝ (n + 2 : ℕ) w → AcousticPhysicalPeriodic w →
          (∀ (θ : ℝ × ℝ) (y : UnitSphere), ∀ i ≤ n + 2,
            ‖iteratedFDeriv ℝ i w (u.height (a, θ, (y : Space)), θ, (y : Space))‖ ≤ s) →
          ∃ (g : C(X, Vec)) (G : List L → ℝ → C(X, Vec)) (V : ℝ → C(X, Vec)),
            (∀ (θ : ℝ × ℝ) (y : UnitSphere),
              g (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
                dampingArray ε J Ω u.height w 0 (a, (θ, (ρ y : Space)))) ∧
            FiniteAcousticLocalEvolution .outgoing u.eps_pos.ne' α ℓ δ 0 J Ω B a D (u.mass / 2)
              (n - 5) g G V ∧
            (∀ t ∈ Icc a D, FiniteAcousticWordBound J (m - 1) (toL2 (G [] t)) η₀) ∧
            (∀ t ∈ Icc a D, ∀ x : X, ‖G [] t x‖ ≤ R) ∧
            (∀ t ∈ Icc a D, ∀ x : X, ∀ (i : Fin 3) (l l' : Fin 6),
              |(finiteAcousticPointCoefficients .outgoing ε α ℓ δ 0
                (B t x, G [] t x)).2.1 i.succ l l'| ≤ 2 * u.flux) ∧
            ∀ t ∈ Ioo a D, ∀ p : List MixedLetter, p.length ≤ m - 5 → ∀ x,
              ‖mixedJet 1 G p t x‖ ≤ η₀ := by
  have hε := u.eps_pos.ne'
  have hD : 0 < D := u.start_pos.trans u.start_lt
  have hrate (x : P) := (u.height_rate x).ne
  let M := 2 * (m - 1)
  have hMk : M + 2 ≤ k := by omega
  let U := finiteAcousticPointDomain .outgoing ε α ℓ 0
  have hU : IsOpen U := isOpen_finiteAcousticPointDomain .outgoing hε α ℓ 0
  -- The words of the exact background.
  let F₀ : P → FiniteAcousticBackground := dampingBackground ε J Ω u.height pole ρ u.graph
  have hF₀ : ContDiff ℝ M F₀ := contDiff_dampingBackground hε u.height_smooth hrate hρ hcap
    (u.graph_smooth.of_le (by exact_mod_cast hMk))
  have hF₀p : DampingPeriodic F₀ :=
    dampingPeriodic_dampingBackground u.height_periodic u.graph_periodic
  let b₀ : Jet FiniteAcousticBackground := fun p t x ↦ dampingDescend (dampingAmbientWord J F₀ p) t x
  have hb₀ (t : ℝ) (θ : ℝ × ℝ) (y : UnitSphere) :
      ((b₀ [] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y), (0 : Vec)) :
        FiniteAcousticPoint) = dampingZeroPoint ε J Ω u.height u.graph pole (ρ y) t θ := by
    rw [← dampingBackground_zeroPoint]
    exact congrArg (fun B ↦ ((B, (0 : Vec)) : FiniteAcousticPoint)) (hF₀p.descend_eq t θ y)
  have hlift (x : X) : ∃ (θ : ℝ × ℝ) (y : UnitSphere),
      x = (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) := by
    obtain ⟨p, rfl⟩ := isOpenQuotientMap_traceCoverMap.surjective x
    exact ⟨p.1, p.2, rfl⟩
  have hdom : ∀ t ∈ Icc a D, ∀ x, (b₀ [] t x, (0 : Vec)) ∈ U := by
    intro t ht x
    obtain ⟨θ, y, rfl⟩ := hlift x
    rw [hb₀]
    exact u.domain t ht θ pole (ρ y) (hcap y)
  have hmass : ∀ t ∈ Icc a D, ∀ x, ∀ z : Vec, u.mass * (∑ i, z i ^ 2) ≤ z ⬝ᵥ
      (Matrix.of (finiteAcousticPointCoefficients .outgoing ε α ℓ 0 0 (b₀ [] t x, 0)).1 *ᵥ z) := by
    intro t ht x
    obtain ⟨θ, y, rfl⟩ := hlift x
    rw [hb₀]
    exact u.mass_lower t ht θ pole (ρ y) (hcap y)
  have hk₂ : (2 : ℕ∞ω) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
  have hzero : ∀ t ∈ Ioo a D, ∀ x,
      (finiteAcousticPointCoefficients .outgoing ε α ℓ 0 0 (b₀ [] t x, 0)).2.2.2 = 0 := by
    intro t ht x
    obtain ⟨θ, y, rfl⟩ := hlift x
    rw [hb₀]
    have htI := Ioo_subset_Icc_self ht
    exact damping_forcing_eq_zero u.radius_eq Ω u.height (hcap y) t θ
      (u.graph_smooth.of_le hk₂).contDiffAt (u.domain t htI θ pole (ρ y) (hcap y))
      (u.equation t htI θ (ρ y))
  have hjet : HasMixedJets 1 J a D M b₀ := hasMixedJets_dampingDescend J a D hF₀ hF₀p
  have hcont (p : List MixedLetter) (hp : p.length ≤ M) :
      ContinuousOn (fun q : ℝ × X ↦ b₀ p q.1 q.2) (Icc a D ×ˢ univ) :=
    (continuous_dampingDescend_word J hF₀ hF₀p p hp).continuousOn
  -- The angular fluxes in a tube.
  let K₀ : Set FiniteAcousticPoint :=
    (fun q : ℝ × X ↦ (b₀ [] q.1 q.2, (0 : Vec))) '' (Icc a D ×ˢ univ)
  have hK₀ : IsCompact K₀ := (isCompact_Icc.prod isCompact_univ).image_of_continuousOn
    ((hcont [] (Nat.zero_le _)).prodMk continuousOn_const)
  obtain ⟨r₁, hr₁, hfluxtube⟩ : ∃ r₁ > (0 : ℝ), ∀ y ∈ K₀, ∀ z, dist z y ≤ r₁ →
      ∀ (i : Fin 3) (l l' : Fin 6),
        |(finiteAcousticPointCoefficients .outgoing ε α ℓ 0 0 z).2.1 i.succ l l'| ≤ 2 * u.flux := by
    refine exists_dist_le_of_eventually_nhds hK₀ ?_
    rintro _ ⟨⟨t, x⟩, ⟨ht, -⟩, rfl⟩
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun l ↦ eventually_all.mpr fun l' ↦ ?_
    have hc : ContinuousAt (fun z ↦
        (finiteAcousticPointCoefficients .outgoing ε α ℓ 0 0 z).2.1 i.succ l l')
        (b₀ [] t x, (0 : Vec)) := by
      have h := ((contDiffOn_finiteAcousticPointCoefficients .outgoing hε α ℓ 0
        0).continuousOn.continuousAt (hU.mem_nhds (hdom t ht x))).snd.fst
      exact continuousAt_pi.mp (continuousAt_pi.mp (continuousAt_pi.mp h i.succ) l) l'
    have hle : |(finiteAcousticPointCoefficients .outgoing ε α ℓ 0 0
        (b₀ [] t x, (0 : Vec))).2.1 i.succ l l'| < 2 * u.flux := by
      obtain ⟨θ, y, rfl⟩ := hlift x
      rw [hb₀]
      exact (u.flux_le t ht θ pole (ρ y) (hcap y) i l l').trans_lt
        (by linarith only [u.flux_pos])
    exact (hc.abs.eventually (Iio_mem_nhds hle)).mono fun z hz ↦ le_of_lt hz
  obtain ⟨C₀, hC₀, Λ, hΛ, r, hr, hrr₁, href⟩ := exists_outerDamping_referenceEstimates (Ω := Ω)
    hε u.start_pos u.start_lt u.mass_pos hr₁ hjet hcont hdom hmass hzero
  obtain ⟨s₁, hs₁, -, hevol⟩ := exists_outerDamping_evolution hm u.radius_large u.start_pos
    u.start_lt (half_pos u.mass_pos) hC₀ (m₀ := u.mass / (2 * D))
    (div_pos u.mass_pos (by positivity)) hΛ hr hη₀
  obtain ⟨η₁, hη₁, href⟩ := href s₁ hs₁
  -- The words of nearby backgrounds and of the data.
  let S : Set P := Icc a D ×ˢ ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ closedBall 0 1)
  have hS : IsCompact S := isCompact_Icc.prod
    ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _))
  obtain ⟨C₁, hC₁, hsub₁⟩ := exists_dampingBackground_sub_le (ε := ε) (J := J) (Ω := Ω)
    u.height_smooth hρ hcap M hS
  obtain ⟨C₂, hC₂, hsub₂⟩ := exists_norm_dampingDescend_sub_le (W := FiniteAcousticBackground)
    J a D M
  obtain ⟨C₃, hC₃, hwords⟩ := exists_dampingInitial_words (ε := ε) (a := a) (Ω := Ω) J
    u.height_smooth u.height_periodic hρ n
  let e := min η₁ (min r₁ 1) / (C₂ * C₁ + 1)
  have he : 0 < e := div_pos (lt_min hη₁ (lt_min hr₁ one_pos)) (by positivity)
  have hCe : C₂ * (C₁ * e) ≤ min η₁ (min r₁ 1) := by
    have h : e * (C₂ * C₁ + 1) = min η₁ (min r₁ 1) := div_mul_cancel₀ _ (by positivity)
    nlinarith only [h, he]
  refine ⟨min e η₁, lt_min he hη₁, s₁ / (C₃ + 1), by positivity, r, hr, fun f hf hfp hclose ↦ ?_⟩
  let F : P → FiniteAcousticBackground := dampingBackground ε J Ω u.height pole ρ f
  have hF : ContDiff ℝ ∞ F := contDiff_dampingBackground_infty hε u.height_smooth hrate hρ hcap hf
  have hFp : DampingPeriodic F := dampingPeriodic_dampingBackground u.height_periodic hfp
  have hFM : ContDiff ℝ M F := hF.of_le (by simp)
  let B : ℝ → C(X, FiniteAcousticBackground) := fun t ↦
    ⟨dampingDescend F t, (hFp.continuous_descend hF.continuous).comp
      (continuous_const.prodMk continuous_id)⟩
  have hB (t : ℝ) (θ : ℝ × ℝ) (y : UnitSphere) :
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = F (t, (θ, y)) :=
    hFp.descend_eq t θ y
  let b : Jet FiniteAcousticBackground := fun p t x ↦ dampingDescend (dampingAmbientWord J F p) t x
  have hbjet : HasMixedJets 1 J a D M b := hasMixedJets_dampingDescend J a D hFM hFp
  have hbb₀ (t : ℝ) (ht : t ∈ Icc a D) (x : X) (p : List MixedLetter) (hp : p.length ≤ M) :
      ‖b p t x - b₀ p t x‖ ≤ min η₁ (min r₁ 1) := by
    refine (hsub₂ hFM hF₀ hFp hF₀p (B := C₁ * e) (by positivity) (fun t ht θ hθ y i hi ↦ ?_)
      t ht x p hp).trans hCe
    refine hsub₁ f u.graph (hf.of_le (by simp))
      (u.graph_smooth.of_le (by exact_mod_cast hMk)) (t, (θ, (y : Space))) ⟨ht, hθ, ?_⟩ e he.le
      (fun i hi ↦ ?_) i hi
    · rw [mem_closedBall_zero_iff]
      exact (mem_sphere_zero_iff_norm.mp y.property).le
    · exact (hclose t ht θ (ρ y) i (by omega)).trans (min_le_left _ _)
  have hBb₀ (t : ℝ) (ht : t ∈ Icc a D) (x : X) :
      ‖B t x - b₀ [] t x‖ ≤ min η₁ (min r₁ 1) := hbb₀ t ht x [] (Nat.zero_le _)
  have hE' {δ : ℝ} (hδ : |δ| ≤ min e η₁) := href hbjet (fun t _ x ↦ rfl)
    (fun t ht x p hp ↦ (hbb₀ t (Ioo_subset_Icc_self ht) x p hp).trans (min_le_left _ _))
    (fun t ht x ↦ (hBb₀ t ht x).trans (min_le_left _ _)) (hδ.trans (min_le_right _ _))
  refine ⟨B, hB, fun t ht x v hv ↦ ((hE' (δ := 0)
    (by rw [abs_zero]; exact (lt_min he hη₁).le)).2 t ht x v hv).1, fun δ hδ w hw hwp hws ↦ ?_⟩
  obtain ⟨⟨A₀, Rr, S₀, f₀, hE⟩, htube⟩ := hE' hδ
  obtain ⟨g₀, hg₀, hgd, hgb⟩ := hwords w hw hwp
  have hsmall (q : List L) (hq : q.length ≤ n) : ‖g₀ q‖ ≤ s₁ := by
    refine (hgb (s₁ / (C₃ + 1)) (by positivity) hws q hq).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith only [hs₁, hC₃]
  have hQ := finiteAcousticWordBound_of_small_words (l := n) hgd hsmall
  obtain ⟨G, V, hG, -, hw, hsup, hj⟩ := hevol hε F hF hB hE htube hn hQ rfl
    (fun q hq ↦ hgd q (by omega)) (fun q hq ↦ hsmall q (by omega))
  refine ⟨g₀ [], G, V, hg₀, hG, hw, hsup, fun t ht x i l l' ↦ ?_, hj⟩
  have hp := (htube t ht x (G [] t x) (hsup t ht x)).1
  rw [(finiteAcousticPointCoefficients_damping .outgoing δ hp).2.1]
  refine hfluxtube (b₀ [] t x, 0) ⟨(t, x), ⟨ht, mem_univ _⟩, rfl⟩ (B t x, G [] t x) ?_ i l l'
  rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, sub_zero]
  exact max_le ((hBb₀ t ht x).trans ((min_le_right _ _).trans (min_le_left _ _)))
    ((hsup t ht x).trans hrr₁)

end NLW
