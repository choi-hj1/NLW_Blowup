module

public import NLW.Acoustic.OuterDampingPatch
import NLW.Acoustic.OuterDampingSmoothing
import NLW.Acoustic.BaseFamilyOuterSlabPatches
import all NLW.Acoustic.OuterDampingData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The damped evolutions on a net of caps

Corollary 6.4, the limit `δ → 0`. A finite net of caps covers the sphere. For small damping the
finite system is solved on all caps with one comparison potential, starting from the traces of the
interior phases. All smallness thresholds are chosen from the exact undamped solution and from the
interior family.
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
local notation "mixedJet" => finiteAcousticMixedJet
local notation "toL2" => shiftedAcousticArrayToL2

local instance instCompactSpaceUnitSphereOuterDampingCaps : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

variable {k : ℕ} {ε α ℓ J a D : ℝ} {Ω : ℝ × ℝ}

/-- The evolutions of the finite system on a net of caps for the dampings
`0 ≤ δ ≤ cap`, with the comparison potential `f`. The initial array is the
trace of the interior phase `base δ`, read in the clamped coordinates of the
cap. The low words are at most `η₀`; `r` is the number of continuous word
derivatives. -/
structure DampingCaps (u : OuterDampingUndamped k ε α ℓ J a D Ω) (f : P → ℝ) (base : ℝ → P → ℝ)
    (cap η₀ : ℝ) (m r : ℕ) where
  count : ℕ
  pole : Fin count → UnitSphere
  clamp : Fin count → Space → UnitSphere
  background : Fin count → ℝ → C(X, FiniteAcousticBackground)
  tube : Fin count → ℝ
  initial : Fin count → ℝ → C(X, Vec)
  words : Fin count → ℝ → List L → ℝ → C(X, Vec)
  velocity : Fin count → ℝ → ℝ → C(X, Vec)
  cover : ∀ y : UnitSphere, ∃ i, dist y (pole i) < 1 / 16
  clamp_smooth : ∀ i, ContDiff ℝ ∞ (fun y ↦ (clamp i y : Space))
  clamp_mem : ∀ i y, (clamp i y : Space) ∈ acousticSphericalCap (pole i) (1 / 2)
  clamp_eq : ∀ i (y : UnitSphere), (y : Space) ∈ acousticSphericalCap (pole i) (1 / 4) →
    clamp i y = y
  background_eq : ∀ i (t : ℝ) (θ : ℝ × ℝ) (y : UnitSphere),
    background i t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
      dampingBackground ε J Ω u.height (pole i) (clamp i) f (t, (θ, (y : Space)))
  tube_domain : ∀ i, ∀ t ∈ Icc a D, ∀ (x : X) (v : Vec), ‖v‖ ≤ tube i →
    (background i t x, v) ∈ finiteAcousticPointDomain .outgoing ε α ℓ 0
  initial_eq : ∀ i, ∀ δ ∈ Icc 0 cap, ∀ (θ : ℝ × ℝ) (y : UnitSphere),
    initial i δ (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
      dampingArray ε J Ω u.height (base δ) f (a, (θ, (clamp i y : Space)))
  evolution : ∀ i, ∀ δ ∈ Icc 0 cap, FiniteAcousticLocalEvolution .outgoing u.eps_pos.ne' α ℓ δ 0
    J Ω (background i) a D (u.mass / 2) r (initial i δ) (words i δ) (velocity i δ)
  word_bound : ∀ i, ∀ δ ∈ Icc 0 cap, ∀ t ∈ Icc a D,
    FiniteAcousticWordBound J (m - 1) (toL2 (words i δ [] t)) η₀
  tube_bound : ∀ i, ∀ δ ∈ Icc 0 cap, ∀ t ∈ Icc a D, ∀ x, ‖words i δ [] t x‖ ≤ tube i
  flux_bound : ∀ i, ∀ δ ∈ Icc 0 cap, ∀ t ∈ Icc a D, ∀ x : X, ∀ (j : Fin 3) (l l' : Fin 6),
    |(finiteAcousticPointCoefficients .outgoing ε α ℓ δ 0
      (background i t x, words i δ [] t x)).2.1 j.succ l l'| ≤ 2 * u.flux
  jet_bound : ∀ i, ∀ δ ∈ Icc 0 cap, ∀ t ∈ Ioo a D, ∀ p : List MixedLetter, p.length ≤ m - 5 →
    ∀ x, ‖mixedJet 1 (words i δ) p t x‖ ≤ η₀

/-- A function of the two angles with period one takes its values on the unit
square. -/
theorem exists_angle_representative {Z : Type*} {g : ℝ × ℝ → Z}
    (h₁ : ∀ s, Function.Periodic (fun r ↦ g (r, s)) 1)
    (h₂ : ∀ r, Function.Periodic (fun s ↦ g (r, s)) 1) (θ : ℝ × ℝ) :
    ∃ θ' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, g θ = g θ' := by
  obtain ⟨r, hr, hr'⟩ := (h₁ θ.2).exists_mem_Ico₀ one_pos θ.1
  obtain ⟨s, hs, hs'⟩ := (h₂ r).exists_mem_Ico₀ one_pos θ.2
  exact ⟨(r, s), ⟨Ico_subset_Icc_self hr, Ico_subset_Icc_self hs⟩, hr'.trans hs'⟩

/-- The derivatives of a periodic function at the points of a periodic graph
are periodic in the angles. -/
theorem damping_norm_iteratedFDeriv_periodic {height w : P → ℝ}
    (hh : AcousticPhysicalPeriodic height) (hw : AcousticPhysicalPeriodic w) (i : ℕ) (t : ℝ)
    (y : Space) :
    (∀ s, Function.Periodic (fun r ↦
      ‖iteratedFDeriv ℝ i w (height (t, (r, s), y), (r, s), y)‖) 1) ∧
    ∀ r, Function.Periodic (fun s ↦
      ‖iteratedFDeriv ℝ i w (height (t, (r, s), y), (r, s), y)‖) 1 := by
  have hW (j : Fin 2) (x : P) : iteratedFDeriv ℝ i w (x + acousticPhysicalAnglePeriod j) =
      iteratedFDeriv ℝ i w x := by
    rw [← iteratedFDeriv_comp_add_right]
    exact congrArg (fun g ↦ iteratedFDeriv ℝ i g x) (funext fun z ↦ hw j z)
  constructor
  · intro s r
    have e₁ : height (t, (r + 1, s), y) = height (t, (r, s), y) :=
      acousticPhysicalPeriodic_firstAngle hh t s y r
    have e₂ : ((height (t, (r, s), y), (r + 1, s), y) : P) =
        (height (t, (r, s), y), (r, s), y) + acousticPhysicalAnglePeriod 0 :=
      Prod.ext (add_zero _).symm (Prod.ext (Prod.ext rfl (add_zero _).symm) (add_zero _).symm)
    change ‖iteratedFDeriv ℝ i w (height (t, (r + 1, s), y), (r + 1, s), y)‖ = _
    rw [e₁, e₂, hW 0]
  · intro r s
    have e₁ : height (t, (r, s + 1), y) = height (t, (r, s), y) :=
      acousticPhysicalPeriodic_secondAngle hh t r y s
    have e₂ : ((height (t, (r, s), y), (r, s + 1), y) : P) =
        (height (t, (r, s), y), (r, s), y) + acousticPhysicalAnglePeriod 1 :=
      Prod.ext (add_zero _).symm (Prod.ext (Prod.ext (add_zero _).symm rfl) (add_zero _).symm)
    change ‖iteratedFDeriv ℝ i w (height (t, (r, s + 1), y), (r, s + 1), y)‖ = _
    rw [e₁, e₂, hW 1]

/-- A smooth periodic comparison potential close to the graph of the exact
undamped solution on the slab. -/
theorem OuterDampingUndamped.exists_potential (u : OuterDampingUndamped k ε α ℓ J a D Ω) {η : ℝ}
    (hη : 0 < η) : ∃ f : P → ℝ, ContDiff ℝ ∞ f ∧ AcousticPhysicalPeriodic f ∧
      ∀ t ∈ Icc a D, ∀ (θ : ℝ × ℝ) (y : UnitSphere), ∀ i ≤ k,
        ‖iteratedFDeriv ℝ i (fun x ↦ f x - u.graph x)
          (u.height (t, θ, (y : Space)), θ, (y : Space))‖ ≤ η := by
  let ζ : ℝ × ((ℝ × ℝ) × UnitSphere) → P := fun q ↦
    (u.height (q.1, q.2.1, (q.2.2 : Space)), q.2.1, (q.2.2 : Space))
  have hζ : Continuous ζ := by
    have h : Continuous fun q : ℝ × ((ℝ × ℝ) × UnitSphere) ↦
        ((q.1, q.2.1, (q.2.2 : Space)) : P) :=
      continuous_fst.prodMk (continuous_snd.fst.prodMk
        (continuous_subtypeVal.comp continuous_snd.snd))
    exact (u.height_smooth.continuous.comp h).prodMk h.snd
  let S : Set P := ζ '' (Icc a D ×ˢ ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ univ))
  have hS : IsCompact S := (isCompact_Icc.prod
    ((isCompact_Icc.prod isCompact_Icc).prod isCompact_univ)).image hζ
  obtain ⟨f, hf, hfp, hfS⟩ :=
    exists_smooth_periodic_approximation u.graph_smooth u.graph_periodic hS hη
  refine ⟨f, hf, hfp, fun t ht θ y i hi ↦ ?_⟩
  have hw : AcousticPhysicalPeriodic (fun x ↦ f x - u.graph x) := fun j x ↦ by
    simp only [hfp j x, u.graph_periodic j x]
  obtain ⟨h₁, h₂⟩ := damping_norm_iteratedFDeriv_periodic u.height_periodic hw i t (y : Space)
  obtain ⟨θ', hθ', he⟩ := exists_angle_representative (g := fun θ : ℝ × ℝ ↦
    ‖iteratedFDeriv ℝ i (fun x ↦ f x - u.graph x)
      (u.height (t, θ, (y : Space)), θ, (y : Space))‖) h₁ h₂ θ
  refine he.trans_le ?_
  exact hfS _ ⟨(t, (θ', y)), ⟨ht, hθ', mem_univ _⟩, rfl⟩ i hi

/-- The heights of the initial graph lie in a compact interval of the region of
the interior phase. -/
theorem OuterDampingInterior.exists_start_interval {u : OuterDampingUndamped k ε α ℓ J a D Ω}
    {low high cap : ℝ} {base : ℝ → P → ℝ} (I : OuterDampingInterior u low high cap base) :
    ∃ κ₁ κ₂ : ℝ, low < κ₁ ∧ κ₂ < high ∧ ∀ (θ : ℝ × ℝ) (y : UnitSphere),
      u.height (a, θ, (y : Space)) ∈ Icc κ₁ κ₂ := by
  let Q : Set ((ℝ × ℝ) × UnitSphere) := (Icc 0 1 ×ˢ Icc 0 1) ×ˢ univ
  have hQ : IsCompact Q := (isCompact_Icc.prod isCompact_Icc).prod isCompact_univ
  have hQn : Q.Nonempty := ⟨((0, 0), ⟨EuclideanSpace.single 0 1, by simp⟩),
    ⟨⟨by simp, by simp⟩, mem_univ _⟩⟩
  have hc : Continuous fun q : (ℝ × ℝ) × UnitSphere ↦ u.height (a, q.1, (q.2 : Space)) :=
    u.height_smooth.continuous.comp (continuous_const.prodMk
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)))
  obtain ⟨q₁, -, h₁⟩ := hQ.exists_isMinOn hQn hc.continuousOn
  obtain ⟨q₂, -, h₂⟩ := hQ.exists_isMaxOn hQn hc.continuousOn
  refine ⟨_, _, I.low_lt q₁.1 q₁.2, I.lt_high q₂.1 q₂.2, fun θ y ↦ ?_⟩
  obtain ⟨θ', hθ', he⟩ := exists_angle_representative
    (g := fun θ : ℝ × ℝ ↦ u.height (a, θ, (y : Space)))
    (fun s ↦ acousticPhysicalPeriodic_firstAngle u.height_periodic a s y)
    (fun r ↦ acousticPhysicalPeriodic_secondAngle u.height_periodic a r y) θ
  have hm : (θ', y) ∈ Q := ⟨hθ', mem_univ _⟩
  rw [show u.height (a, θ, (y : Space)) = u.height (a, θ', (y : Space)) from he]
  exact ⟨h₁ hm, h₂ hm⟩

/-- Finitely many positive numbers have a positive lower bound. -/
private theorem exists_pos_le_fin {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) :
    ∃ d > (0 : ℝ), ∀ i, d ≤ c i := by
  rcases isEmpty_or_nonempty (Fin n) with h | h
  · exact ⟨1, one_pos, fun i ↦ (h.false i).elim⟩
  · obtain ⟨i, hi⟩ := Finite.exists_min c
    exact ⟨c i, hc i, hi⟩

/-- Corollary 6.4, existence for small damping on the continuation interval. For every accuracy
there are a smooth comparison potential close to the exact undamped graph and a positive number
`cap'` such that the finite system has solutions on all caps of a net for all dampings `0 ≤ δ ≤
cap'`. An interior family (`OuterDampingInterior`) is assumed, and `12 ≤ m`, `2 m + 5 ≤ n`, `n + 2 ≤
k`. -/
theorem OuterDampingInterior.exists_caps {u : OuterDampingUndamped k ε α ℓ J a D Ω}
    {low high cap : ℝ} {base : ℝ → P → ℝ} (I : OuterDampingInterior u low high cap base) {m n : ℕ}
    (hm : 12 ≤ m) (hn : 2 * m + 5 ≤ n) (hk : n + 2 ≤ k) {η₀ η' : ℝ} (hη₀ : 0 < η₀)
    (hη' : 0 < η') :
    ∃ cap' > (0 : ℝ), cap' ≤ cap ∧ ∃ f : P → ℝ, ContDiff ℝ ∞ f ∧ AcousticPhysicalPeriodic f ∧
      (∀ t ∈ Icc a D, ∀ (θ : ℝ × ℝ) (y : UnitSphere), ∀ i ≤ k,
        ‖iteratedFDeriv ℝ i (fun x ↦ f x - u.graph x)
          (u.height (t, θ, (y : Space)), θ, (y : Space))‖ ≤ η') ∧
      Nonempty (DampingCaps u f base cap' η₀ m (n - 5)) := by
  obtain ⟨N, pole, hpole⟩ := exists_finite_pole_net (ρ := 1 / 16) (by norm_num)
  choose ρ hρ hρm hρe using fun i ↦ exists_smooth_acousticSphericalCap_clamp (pole i)
    (r := 1 / 4) (s := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  choose η hη s hs R hR hpatch using fun i ↦
    u.exists_patch hm hn hk hη₀ (pole i) (hρ i) (hρm i)
  obtain ⟨η₁, hη₁, hη₁le⟩ := exists_pos_le_fin hη
  obtain ⟨s₁, hs₁, hs₁le⟩ := exists_pos_le_fin hs
  obtain ⟨f, hf, hfp, hfc⟩ := u.exists_potential (η := min η' (min η₁ (s₁ / 2)))
    (lt_min hη' (lt_min hη₁ (half_pos hs₁)))
  obtain ⟨κ₁, κ₂, hκ₁, hκ₂, hκ⟩ := I.exists_start_interval
  obtain ⟨δ₀, hδ₀, hclose⟩ := I.close κ₁ κ₂ hκ₁ hκ₂ (s₁ / 2) (half_pos hs₁)
  let cap' := min η₁ (min δ₀ cap)
  have hcap' : 0 < cap' := lt_min hη₁ (lt_min hδ₀ I.cap_pos)
  have hcle : cap' ≤ cap := (min_le_right _ _).trans (min_le_right _ _)
  have hsub {δ : ℝ} (hδ : δ ∈ Icc 0 cap') : δ ∈ Icc 0 cap := ⟨hδ.1, hδ.2.trans hcle⟩
  have h0 : (0 : ℝ) ∈ Icc 0 cap := ⟨le_rfl, I.cap_pos.le⟩
  have haI : a ∈ Icc a D := ⟨le_rfl, u.start_lt.le⟩
  choose B hB hBd hev using fun i ↦ hpatch i f hf hfp fun t ht θ y j hj ↦
    (hfc t ht θ y j hj).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (hη₁le i)))
  let w (δ : ℝ) : P → ℝ := fun x ↦ base δ x - f x
  have hwsmooth (δ : ℝ) (hδ : δ ∈ Icc 0 cap') : ContDiff ℝ (n + 2 : ℕ) (w δ) :=
    ((I.smooth δ (hsub hδ)).of_le (by exact_mod_cast hk)).sub (hf.of_le (by simp))
  have hwp (δ : ℝ) (hδ : δ ∈ Icc 0 cap') : AcousticPhysicalPeriodic (w δ) := fun j x ↦ by
    simp only [w, I.periodic δ (hsub hδ) j x, hfp j x]
  have hwsmall (δ : ℝ) (hδ : δ ∈ Icc 0 cap') (θ : ℝ × ℝ) (y : UnitSphere) (j : ℕ)
      (hj : j ≤ n + 2) :
      ‖iteratedFDeriv ℝ j (w δ) (u.height (a, θ, (y : Space)), θ, (y : Space))‖ ≤ s₁ := by
    let x₀ : P := (u.height (a, θ, (y : Space)), θ, (y : Space))
    have hjk : j ≤ k := hj.trans hk
    have hjk' : (j : ℕ∞ω) ≤ k := by exact_mod_cast hjk
    have h₁ := hclose δ ⟨hδ.1, hδ.2.trans (min_le_right _ _)⟩ θ _ (hκ θ y) y j hjk
    have h₂ := (hfc a haI θ y j hjk).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hz := I.zero θ _ ⟨I.low_lt θ y, I.lt_high θ y⟩ y
    have hsplit : w δ =ᶠ[𝓝 x₀] (fun x ↦ base δ x - base 0 x) - fun x ↦ f x - u.graph x := by
      filter_upwards [hz] with x hx
      simp only [w, Pi.sub_apply, hx]
      ring
    have hd₁ : ContDiff ℝ j (fun x ↦ base δ x - base 0 x) :=
      ((I.smooth δ (hsub hδ)).sub (I.smooth 0 h0)).of_le hjk'
    have hd₂ : ContDiff ℝ j (fun x ↦ f x - u.graph x) :=
      (hf.of_le (by simp)).sub (u.graph_smooth.of_le hjk')
    rw [(hsplit.iteratedFDeriv ℝ j).eq_of_nhds,
      iteratedFDeriv_sub_apply hd₁.contDiffAt hd₂.contDiffAt]
    refine (norm_sub_le _ _).trans ?_
    linarith only [h₁, h₂]
  have hex (i : Fin N) (δ : ℝ) : ∃ (g : C(X, Vec)) (G : List L → ℝ → C(X, Vec)) (V : ℝ → C(X, Vec)),
      δ ∈ Icc 0 cap' →
      (∀ (θ : ℝ × ℝ) (y : UnitSphere),
        g (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
          dampingArray ε J Ω u.height (w δ) 0 (a, (θ, (ρ i y : Space)))) ∧
      FiniteAcousticLocalEvolution .outgoing u.eps_pos.ne' α ℓ δ 0 J Ω (B i) a D (u.mass / 2)
        (n - 5) g G V ∧
      (∀ t ∈ Icc a D, FiniteAcousticWordBound J (m - 1) (toL2 (G [] t)) η₀) ∧
      (∀ t ∈ Icc a D, ∀ x : X, ‖G [] t x‖ ≤ R i) ∧
      (∀ t ∈ Icc a D, ∀ x : X, ∀ (j : Fin 3) (l l' : Fin 6),
        |(finiteAcousticPointCoefficients .outgoing ε α ℓ δ 0
          (B i t x, G [] t x)).2.1 j.succ l l'| ≤ 2 * u.flux) ∧
      ∀ t ∈ Ioo a D, ∀ p : List MixedLetter, p.length ≤ m - 5 → ∀ x,
        ‖mixedJet 1 G p t x‖ ≤ η₀ := by
    by_cases hδ : δ ∈ Icc 0 cap'
    · obtain ⟨g, G, V, h⟩ := hev i δ (by
        rw [abs_of_nonneg hδ.1]
        exact hδ.2.trans ((min_le_left _ _).trans (hη₁le i))) (w δ) (hwsmooth δ hδ) (hwp δ hδ)
        fun θ y j hj ↦ (hwsmall δ hδ θ y j hj).trans (hs₁le i)
      exact ⟨g, G, V, fun _ ↦ h⟩
    · exact ⟨0, fun _ _ ↦ 0, fun _ ↦ 0, fun h ↦ (hδ h).elim⟩
  choose g G V hall using hex
  refine ⟨cap', hcap', hcle, f, hf, hfp, fun t ht θ y j hj ↦
    (hfc t ht θ y j hj).trans (min_le_left _ _), ⟨?_⟩⟩
  exact
    { count := N
      pole := pole
      clamp := ρ
      background := B
      tube := R
      initial := g
      words := G
      velocity := V
      cover := fun y ↦ hpole y
      clamp_smooth := hρ
      clamp_mem := hρm
      clamp_eq := hρe
      background_eq := hB
      tube_domain := hBd
      initial_eq := fun i δ hδ θ y ↦ ((hall i δ hδ).1 θ y).trans
        (congrFun (dampingArray_sub ε J Ω u.height (base δ) f) _).symm
      evolution := fun i δ hδ ↦ (hall i δ hδ).2.1
      word_bound := fun i δ hδ ↦ (hall i δ hδ).2.2.1
      tube_bound := fun i δ hδ ↦ (hall i δ hδ).2.2.2.1
      flux_bound := fun i δ hδ ↦ (hall i δ hδ).2.2.2.2.1
      jet_bound := fun i δ hδ ↦ (hall i δ hδ).2.2.2.2.2 }

end NLW
