module

public import NLW.Acoustic.FiniteNonlinearOverlap
public import NLW.Acoustic.FiniteFrameCovariance
import all NLW.Acoustic.FiniteNonlinearOverlap
import all NLW.Acoustic.FiniteNonlinearPatch
import all NLW.Acoustic.FiniteNonlinearLocalSolution
import all NLW.Acoustic.FiniteNonlinearTrace

/-! # Gluing finite acoustic solutions in local angular frames -/

public section

namespace NLW

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff InnerProductSpace Matrix Topology

local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Ambient" => (ℝ × ℝ) × Space
local notation "flow" => finiteAcousticTangentialFlow

local instance : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

/-- A patch witness consists of the auxiliary evolution, a compact core,
and the larger open region where its background is the physical one. -/
structure FiniteAcousticPatchEvolution
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ J : ℝ) (Ω : ℝ × ℝ) (a : ℝ) (k : ℕ) where
  stop : ℝ
  time_pos : a < stop
  margin : ℝ
  margin_pos : 0 < margin
  background : ℝ → C(X, FiniteAcousticBackground)
  ambient : ℝ × Ambient → FiniteAcousticBackground
  ambient_smooth : ContDiff ℝ ∞ ambient
  background_eq : ∀ (t : ℝ) (θ : ℝ × ℝ) (y : UnitSphere),
    background t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = ambient (t, (θ, y))
  initial : C(X, Vec)
  words : List Letter → ℝ → C(X, Vec)
  velocity : ℝ → C(X, Vec)
  equation : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω background
    a stop margin k initial words velocity
  core : Set UnitSphere
  core_compact : IsCompact core
  region : Set UnitSphere
  region_open : IsOpen region
  core_subset_region : core ⊆ region

private theorem localEvolution_restrict
    {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0} {α ℓ δ γ J a b c d : ℝ} {Ω : ℝ × ℝ}
    {k : ℕ} {B : ℝ → C(X, FiniteAcousticBackground)} {g : C(X, Vec)}
    {G : List Letter → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
    (h : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V) (hd : d ≤ b) :
    FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a d c k g G V := by
  have hI : Icc a d ⊆ Icc a b := fun _ ht => ⟨ht.1, ht.2.trans hd⟩
  refine ⟨h.1, h.2.1.mono hI, fun w hw => (h.2.2.1 w hw).mono hI,
    fun t ht => h.2.2.2.1 t (hI ht), fun t ht => ?_⟩
  obtain ⟨hV, hEq⟩ := h.2.2.2.2 t (hI ht)
  exact ⟨hV.mono hI, hEq⟩

private theorem exists_pos_le_finite {ι : Type*} (s : Finset ι) (d : ι → ℝ)
    (hd : ∀ i ∈ s, 0 < d i) : ∃ T > (0 : ℝ), ∀ i ∈ s, T ≤ d i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert i s hi ih =>
    obtain ⟨T, hT, hsmall⟩ := ih (fun j hj => hd j (Finset.mem_insert_of_mem hj))
    exact ⟨min T (d i), lt_min hT (hd i (Finset.mem_insert_self _ _)), fun j hj => by
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hsmall j hj)⟩

private theorem exists_acousticPatchOverlapTime
    {mode : FiniteGraphNormalization} {ε : ℝ} (hε : ε ≠ 0) {α ℓ δ γ J a : ℝ} {Ω : ℝ × ℝ} {k : ℕ} (hk : 1 ≤ k)
    (P Q : FiniteAcousticPatchEvolution mode hε α ℓ δ γ J Ω a k)
    (g : C(X, Vec))
    (hP : ∀ x : X, x.2 ∈ P.region → P.initial x = g x)
    (hQ : ∀ x : X, x.2 ∈ Q.region → Q.initial x = g x)
    (hframe : ∀ t ∈ Icc a (min P.stop Q.stop), ∀ x : X, x.2 ∈ P.region → x.2 ∈ Q.region →
      ∀ z : Vec, ∃ O : Matrix (Fin 2) (Fin 2) ℝ, Oᵀ * O = 1 ∧
        (P.background t x, z) = finiteAcousticPointChangeFrame O (Q.background t x, z)) :
    ∃ T > (0 : ℝ), a + T ≤ min P.stop Q.stop ∧
      ∀ t ∈ Icc a (a + T), ∀ x : X, x.2 ∈ P.core → x.2 ∈ Q.core →
        P.words [] t x = Q.words [] t x := by
  classical
  let b := min P.stop Q.stop
  have hab : a < b := lt_min P.time_pos Q.time_pos
  let K := P.core ∩ Q.core
  have hK : IsCompact K := P.core_compact.inter_right Q.core_compact.isClosed
  have hlocal (y : K) : ∃ r > (0 : ℝ), ∃ T > (0 : ℝ), a + T ≤ b ∧
      ∀ t ∈ Icc a (a + T), ∀ x : X, dist x.2 (y : UnitSphere) < r →
        P.words [] t x = Q.words [] t x := by
    have hy : (y : UnitSphere) ∈ P.region ∩ Q.region :=
      ⟨P.core_subset_region y.property.1, Q.core_subset_region y.property.2⟩
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp (P.region_open.inter Q.region_open) y hy
    have hnear (x : X) (hx : acousticChordSq (y : UnitSphere) x < r ^ 2) :
        x.2 ∈ P.region ∩ Q.region := by
      apply hrU
      change ‖(x.2 : Space) - ((y : UnitSphere) : Space)‖ < r
      exact (sq_lt_sq₀ (norm_nonneg _) hr.le).mp hx
    have hPe := localEvolution_restrict P.equation (min_le_left P.stop Q.stop)
    have hQe := localEvolution_restrict Q.equation (min_le_right P.stop Q.stop)
    have hcomp (t : ℝ) (ht : t ∈ Icc a b) (x : X) (hx : acousticChordSq (y : UnitSphere) x < r ^ 2) :
        (P.background t x, Q.words [] t x) ∈ finiteAcousticPointDomain mode ε α ℓ γ ∧
          finiteAcousticPointCoefficients mode ε α ℓ δ γ (P.background t x, Q.words [] t x) =
            finiteAcousticPointCoefficients mode ε α ℓ δ γ (Q.background t x, Q.words [] t x) := by
      obtain ⟨O, hO, he⟩ := hframe t ht x (hnear x hx).1 (hnear x hx).2 (Q.words [] t x)
      exact finiteAcousticPoint_overlap_compatible_of_frame hO mode ε α ℓ δ γ
        ((hQe.2.2.2.2 t ht).2 x).1 he
    have hrad : (r / 2) ^ 2 < r ^ 2 :=
      (sq_lt_sq₀ (half_pos hr).le hr.le).mpr (half_lt_self hr)
    obtain ⟨T, hT, hTb, he⟩ := finiteAcousticLocalEvolution_eq_on_smaller_cap mode hε α ℓ δ γ J Ω
      hab P.margin_pos hrad y hk P.ambient P.ambient_smooth P.background_eq hPe hQe hcomp
      (fun x hx => (hP x (hnear x hx).1).trans (hQ x (hnear x hx).2).symm)
    refine ⟨r / 2, half_pos hr, T, hT, hTb, fun t ht x hx => he t ht x ?_⟩
    change ‖(x.2 : Space) - ((y : UnitSphere) : Space)‖ < r / 2 at hx
    exact (sq_le_sq₀ (norm_nonneg _) (half_pos hr).le).mpr hx.le
  choose radius hr time ht htb he using hlocal
  let U (y : K) := ball (y : UnitSphere) (radius y)
  have hcover : K ⊆ ⋃ y : K, U y := fun y hy =>
    mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (hr ⟨y, hy⟩)⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U (fun _ => isOpen_ball) hcover
  obtain ⟨T, hT, hsmall⟩ := exists_pos_le_finite s time (fun i _ => ht i)
  let τ := min T (b - a)
  have hτ : 0 < τ := lt_min hT (sub_pos.mpr hab)
  refine ⟨τ, hτ, by dsimp [τ]; linarith [min_le_right T (b - a)], fun t ht' x hx₁ hx₂ => ?_⟩
  obtain ⟨i, hi, hix⟩ := mem_iUnion₂.mp (hs ⟨hx₁, hx₂⟩)
  refine he i t ⟨ht'.1, ht'.2.trans (add_le_add_right ?_ a)⟩ x hix
  exact (min_le_left T (b - a)).trans (hsmall i hi)

/-- A compact covering by cores inside open physical regions admits one
positive interval of agreement for a finite subcover. -/
theorem exists_finiteAcousticPatchCommonTime
    {ι : Type*} {mode : FiniteGraphNormalization} {ε : ℝ} (hε : ε ≠ 0)
    {α ℓ δ γ J a : ℝ} {Ω : ℝ × ℝ} {k : ℕ} (hk : 1 ≤ k)
    (P : ι → FiniteAcousticPatchEvolution mode hε α ℓ δ γ J Ω a k) (g : C(X, Vec))
    (hcover : univ ⊆ ⋃ i, interior (P i).core)
    (hinit : ∀ i, ∀ x : X, x.2 ∈ (P i).region → (P i).initial x = g x)
    (hframe : ∀ i j, ∀ t ∈ Icc a (min (P i).stop (P j).stop),
      ∀ x : X, x.2 ∈ (P i).region → x.2 ∈ (P j).region →
        ∀ z : Vec, ∃ O : Matrix (Fin 2) (Fin 2) ℝ, Oᵀ * O = 1 ∧
          ((P i).background t x, z) = finiteAcousticPointChangeFrame O ((P j).background t x, z)) :
    ∃ s : Finset ι, univ ⊆ ⋃ i ∈ s, interior (P i).core ∧
      ∃ T > (0 : ℝ), (∀ i ∈ s, a + T ≤ (P i).stop) ∧
        ∀ i ∈ s, ∀ j ∈ s, ∀ t ∈ Icc a (a + T), ∀ x : X,
          x.2 ∈ (P i).core → x.2 ∈ (P j).core → (P i).words [] t x = (P j).words [] t x := by
  classical
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun i => interior (P i).core)
    (fun _ => isOpen_interior) hcover
  have hpair (ij : ι × ι) := exists_acousticPatchOverlapTime hε hk (P ij.1) (P ij.2)
    g (hinit ij.1) (hinit ij.2) (hframe ij.1 ij.2)
  choose d hd hdb he using hpair
  obtain ⟨T, hT, hsmall⟩ := exists_pos_le_finite (s ×ˢ s) d (fun ij _ => hd ij)
  refine ⟨s, hs, T, hT, ?_, ?_⟩
  · intro i hi
    have hh := hsmall (i, i) (Finset.mem_product.mpr ⟨hi, hi⟩)
    exact (add_le_add_right hh a).trans ((hdb (i, i)).trans (min_le_left _ _))
  · intro i hi j hj t ht x hx₁ hx₂
    have hh := hsmall (i, j) (Finset.mem_product.mpr ⟨hi, hj⟩)
    exact he (i, j) t ⟨ht.1, ht.2.trans (add_le_add_right hh a)⟩ x hx₁ hx₂

private theorem exists_glued_acousticSections {ι : Type*} {a b : ℝ} (hab : a ≤ b)
    (U : ι → Set UnitSphere) (hU : ∀ i, IsOpen (U i)) (hcov : ∀ y : UnitSphere, ∃ i, y ∈ U i)
    (f : ι → ℝ → C(X, Vec)) (hf : ∀ i, ContinuousOn (f i) (Icc a b))
    (heq : ∀ i j, ∀ t ∈ Icc a b, ∀ x : X, x.2 ∈ U i → x.2 ∈ U j → f i t x = f j t x) :
    ∃ F : ℝ → C(X, Vec), Continuous F ∧
      ∀ i t, t ∈ Icc a b → ∀ x : X, x.2 ∈ U i → F t x = f i t x := by
  classical
  let p := Set.projIcc a b hab
  let idx (y : UnitSphere) := (hcov y).choose
  let f' (i : ι) (t : ℝ) : C(X, Vec) := f i (p t)
  have hfc (i : ι) : Continuous (f' i) :=
    (hf i).comp_continuous (continuous_subtypeVal.comp continuous_projIcc) (fun t => (p t).property)
  let F (q : ℝ × X) : Vec := f' (idx q.2.2) q.1 q.2
  have hread (i : ι) (q : ℝ × X) (hq : q.2.2 ∈ U i) :
      F q = f' i q.1 q.2 := heq _ _ (p q.1) (p q.1).property q.2 (hcov q.2.2).choose_spec hq
  have hc : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro q
    let i := idx q.2.2
    have hi : q.2.2 ∈ U i := (hcov q.2.2).choose_spec
    have hfi : Continuous (fun q : ℝ × X => f' i q.1 q.2) :=
      continuous_eval.comp (((hfc i).comp continuous_fst).prodMk continuous_snd)
    apply hfi.continuousAt.congr
    have hu : ∀ᶠ r : ℝ × X in 𝓝 q, r.2.2 ∈ U i :=
      (hU i).mem_nhds (x := q.2.2) hi |> continuous_snd.snd.continuousAt
    exact hu.mono fun r hr => (hread i r hr).symm
  let F' (t : ℝ) : C(X, Vec) := ⟨fun x => F (t, x), hc.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨F', ContinuousMap.continuous_of_continuous_uncurry _ hc, fun i t ht x hx => ?_⟩
  change F (t, x) = f i t x
  rw [hread i (t, x) hx]
  exact congrArg (fun s : Icc a b => f i s x) (Set.projIcc_of_mem hab ht)

private theorem acousticPatch_wordAgreement
    {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0} {α ℓ δ γ J a b c₁ c₂ : ℝ} {Ω : ℝ × ℝ}
    {k : ℕ} {B₁ B₂ : ℝ → C(X, FiniteAcousticBackground)}
    {g₁ g₂ : C(X, Vec)} {G₁ G₂ : List Letter → ℝ → C(X, Vec)} {V₁ V₂ : ℝ → C(X, Vec)}
    (h₁ : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B₁ a b c₁ k g₁ G₁ V₁)
    (h₂ : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B₂ a b c₂ k g₂ G₂ V₂)
    {U : Set UnitSphere} (hU : IsOpen U)
    (he : ∀ t ∈ Icc a b, ∀ x : X, x.2 ∈ U → G₁ [] t x = G₂ [] t x) :
    ∀ w, w.length ≤ k → ∀ t ∈ Icc a b, ∀ x : X, x.2 ∈ U → G₁ w t x = G₂ w t x := by
  intro w
  induction w with
  | nil => exact fun _ => he
  | cons j w ih =>
    intro hw t ht x hx
    have hw' : w.length < k := hw
    let ev : C(X, Vec) →L[ℝ] Vec := ContinuousMap.evalCLM ℝ x
    have hcomp (G : List Letter → ℝ → C(X, Vec))
        (hd : HasDerivAt (fun s => (G w t).comp (flow J j s))
          ((G (j :: w) t).comp (flow J j 0)) 0) :
        HasDerivAt (fun s => G w t (flow J j s x)) (G (j :: w) t x) 0 := by
      rw [finiteAcousticTangentialFlow_zero, ContinuousMap.comp_id] at hd
      exact ev.hasFDerivAt.comp_hasDerivAt 0 hd
    have hd₁ := hcomp G₁ (h₁.2.2.2.1 t ht w hw' j 0)
    have hd₂ := hcomp G₂ (h₂.2.2.2.1 t ht w hw' j 0)
    have hflow : Continuous (fun s => (flow J j s x).2) :=
      continuous_snd.comp ((continuous_finiteAcousticTangentialFlow J j).comp (continuous_id.prodMk continuous_const))
    have hstay : ∀ᶠ s in 𝓝 0, (flow J j s x).2 ∈ U :=
      hflow.continuousAt (hU.mem_nhds (by simpa only [finiteAcousticTangentialFlow_zero,
        ContinuousMap.id_apply] using hx))
    exact hd₁.unique (hd₂.congr_of_eventuallyEq (hstay.mono fun s hs => ih hw'.le t ht _ hs))

private theorem acousticPatch_velocityAgreement
    {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0} {α ℓ δ γ J a b c₁ c₂ : ℝ} {Ω : ℝ × ℝ}
    {k : ℕ} {B₁ B₂ : ℝ → C(X, FiniteAcousticBackground)}
    {g₁ g₂ : C(X, Vec)} {G₁ G₂ : List Letter → ℝ → C(X, Vec)} {V₁ V₂ : ℝ → C(X, Vec)}
    (hab : a < b)
    (h₁ : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B₁ a b c₁ k g₁ G₁ V₁)
    (h₂ : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B₂ a b c₂ k g₂ G₂ V₂)
    {x : X} (he : ∀ t ∈ Icc a b, G₁ [] t x = G₂ [] t x) :
    ∀ t ∈ Icc a b, V₁ t x = V₂ t x := by
  intro t ht
  let ev : C(X, Vec) →L[ℝ] Vec := ContinuousMap.evalCLM ℝ x
  have hd₁ : HasDerivWithinAt (fun s => G₁ [] s x) (V₁ t x) (Icc a b) t :=
    ev.hasFDerivAt.comp_hasDerivWithinAt t (h₁.2.2.2.2 t ht).1
  have hd₂ : HasDerivWithinAt (fun s => G₂ [] s x) (V₂ t x) (Icc a b) t :=
    ev.hasFDerivAt.comp_hasDerivWithinAt t (h₂.2.2.2.2 t ht).1
  exact (hd₁.derivWithin (uniqueDiffOn_Icc hab t ht)).symm.trans
    ((hd₂.congr he (he t ht)).derivWithin (uniqueDiffOn_Icc hab t ht))

/-- Ordered transverse words and the normal derivative glue in the section
supremum norm whenever the patch states agree on the open cover. -/
theorem exists_finiteAcousticGluedWords
    {ι : Type*} {mode : FiniteGraphNormalization} {ε : ℝ} (hε : ε ≠ 0)
    {α ℓ δ γ J a b : ℝ} {Ω : ℝ × ℝ} {k : ℕ} (hab : a < b)
    (P : ι → FiniteAcousticPatchEvolution mode hε α ℓ δ γ J Ω a k)
    (U : ι → Set UnitSphere) (hU : ∀ i, IsOpen (U i))
    (hcov : ∀ y : UnitSphere, ∃ i, y ∈ U i) (hb : ∀ i, b ≤ (P i).stop)
    (heq : ∀ i j, ∀ t ∈ Icc a b, ∀ x : X, x.2 ∈ U i → x.2 ∈ U j →
      (P i).words [] t x = (P j).words [] t x) :
    ∃ (G : List Letter → ℝ → C(X, Vec)) (V : ℝ → C(X, Vec)),
      Continuous V ∧ (∀ w, Continuous (G w)) ∧
      (∀ w, w.length ≤ k → ∀ i t, t ∈ Icc a b → ∀ x : X, x.2 ∈ U i →
        G w t x = (P i).words w t x) ∧
      (∀ i t, t ∈ Icc a b → ∀ x : X, x.2 ∈ U i → V t x = (P i).velocity t x) ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt (G []) (V t) (Icc a b) t) ∧
      ∀ t ∈ Icc a b, ∀ w : List Letter, w.length < k → ∀ (j : Letter) (s : ℝ),
        HasDerivAt (fun r => (G w t).comp (flow J j r))
          ((G (j :: w) t).comp (flow J j s)) s := by
  classical
  let I := Icc a b
  have hP (i : ι) := localEvolution_restrict (P i).equation (hb i)
  have hwEq (w : List Letter) (hw : w.length ≤ k) (i j : ι)
      (t : ℝ) (ht : t ∈ I) (x : X) (hi : x.2 ∈ U i) (hj : x.2 ∈ U j) :
      (P i).words w t x = (P j).words w t x :=
    acousticPatch_wordAgreement (hP i) (hP j) ((hU i).inter (hU j))
      (fun t ht x hx => heq i j t ht x hx.1 hx.2) w hw t ht x ⟨hi, hj⟩
  have hvEq (i j : ι) (t : ℝ) (ht : t ∈ I) (x : X) (hi : x.2 ∈ U i) (hj : x.2 ∈ U j) :
      (P i).velocity t x = (P j).velocity t x :=
    acousticPatch_velocityAgreement hab (hP i) (hP j) (fun t ht => heq i j t ht x hi hj) t ht
  obtain ⟨V, hV, hVread⟩ := exists_glued_acousticSections hab.le U hU hcov (fun i => (P i).velocity)
    (fun i => (hP i).2.1) hvEq
  have hG (w : List Letter) (hw : w.length ≤ k) :=
    exists_glued_acousticSections hab.le U hU hcov (fun i => (P i).words w)
      (fun i => (hP i).2.2.1 w hw) (hwEq w hw)
  choose Z hZc hZread using hG
  let G (w : List Letter) : ℝ → C(X, Vec) := if hw : w.length ≤ k then Z w hw else 0
  have hGc (w : List Letter) : Continuous (G w) := by
    by_cases hw : w.length ≤ k
    · simpa only [G, dite_eq_left hw] using hZc w hw
    · rw [show G w = 0 from dite_eq_right hw]
      change Continuous (fun _ : ℝ => (0 : C(X, Vec)))
      exact continuous_const
  have hRead (w : List Letter) (hw : w.length ≤ k) (i : ι) (t : ℝ) (ht : t ∈ I) (x : X) (hx : x.2 ∈ U i) :
      G w t x = (P i).words w t x := by
    simpa only [G, dite_eq_left hw] using hZread w hw i t ht x hx
  have hZint (s : ℝ) (hs : s ∈ I) (t : ℝ) (ht : t ∈ I) :
      G [] t = G [] s + ∫ r in s..t, V r := by
    apply ContinuousMap.ext
    intro x
    obtain ⟨i, hi⟩ := hcov x.2
    let E : C(X, Vec) →L[ℝ] Vec := ContinuousMap.evalCLM ℝ x
    have hseg : uIcc s t ⊆ I := uIcc_subset_Icc hs ht
    have hloc : ∫ r in s..t, V r x = (P i).words [] t x - (P i).words [] s x := by
      apply intervalIntegral.integral_eq_sub_of_hasDeriv_right
      · exact E.continuous.comp_continuousOn (((hP i).2.2.1 [] (Nat.zero_le _)).mono hseg)
      · intro r hr
        have har : a < r := (le_min hs.1 ht.1).trans_lt hr.1
        have hrb : r < b := hr.2.trans_le (max_le hs.2 ht.2)
        have hmem : r ∈ I := ⟨har.le, hrb.le⟩
        rw [hVread i r hmem x hi]
        exact (E.hasFDerivAt.comp_hasDerivWithinAt r ((hP i).2.2.2.2 r hmem).1)
          |>.hasDerivAt (Icc_mem_nhds har hrb) |>.hasDerivWithinAt
      · exact (E.continuous.comp hV).intervalIntegrable _ _
    change G [] t x = G [] s x + E (∫ r in s..t, V r)
    rw [hRead [] (Nat.zero_le _) i t ht x hi, hRead [] (Nat.zero_le _) i s hs x hi,
      ← E.intervalIntegral_comp_comm (hV.intervalIntegrable _ _)]
    change _ = _ + ∫ r in s..t, V r x
    rw [hloc, add_sub_cancel]
  refine ⟨G, V, hV, hGc, hRead, hVread,
    fun t ht => hasDerivWithinAt_of_shifted_normal_integral hV.continuousOn hZint ht, ?_⟩
  intro t ht w hw j s
  have hw' : (j :: w).length ≤ k := hw
  let N (r : ℝ) := (G (j :: w) t).comp (flow J j r)
  have hN : Continuous N :=
    ContinuousMap.continuous_of_continuous_uncurry _
      ((G (j :: w) t).continuous.comp (continuous_finiteAcousticTangentialFlow J j))
  apply hasDerivAt_continuousMap_of_pointwise hN
  intro r x
  obtain ⟨i, hi⟩ := hcov (flow J j r x).2
  let E : C(X, Vec) →L[ℝ] Vec := ContinuousMap.evalCLM ℝ x
  have hread : N r x = (P i).words (j :: w) t (flow J j r x) :=
    hRead (j :: w) hw' i t ht _ hi
  rw [hread]
  have hd : HasDerivAt (fun s => (P i).words w t (flow J j s x))
      ((P i).words (j :: w) t (flow J j r x)) r :=
    E.hasFDerivAt.comp_hasDerivAt r ((hP i).2.2.2.1 t ht w hw j r)
  apply hd.congr_of_eventuallyEq
  have hflow : Continuous (fun s => (flow J j s x).2) :=
    continuous_snd.comp ((continuous_finiteAcousticTangentialFlow J j).comp (continuous_id.prodMk continuous_const))
  have hstay : ∀ᶠ s in 𝓝 r, (flow J j s x).2 ∈ U i :=
    hflow.continuousAt ((hU i).mem_nhds hi)
  exact hstay.mono (fun s hs => hRead w hw.le i t ht (flow J j s x) hs)

/-- Local physical input at one pole. All smoothness and positivity
assumptions concern its open larger cap, with no global frame required. -/
structure FiniteAcousticPhysicalChart
    (mode : FiniteGraphNormalization) (ε α ℓ δ γ a : ℝ) (g : C(X, Vec)) (pole : UnitSphere) where
  innerRadius : ℝ
  outerRadius : ℝ
  inner_pos : 0 < innerRadius
  inner_lt_outer : innerRadius < outerRadius
  outer_lt_one : outerRadius < 1
  background : ℝ × Ambient → FiniteAcousticBackground
  smooth_background : ContDiffOn ℝ ∞ background {p | p.2.2 ∈ acousticSphericalCap pole outerRadius}
  background_periodic₁ : ∀ (t v : ℝ) (y : UnitSphere), (y : Space) ∈ acousticSphericalCap pole outerRadius →
    Function.Periodic (fun u => background (t, ((u, v), y))) 1
  background_periodic₂ : ∀ (t u : ℝ) (y : UnitSphere), (y : Space) ∈ acousticSphericalCap pole outerRadius →
    Function.Periodic (fun v => background (t, ((u, v), y))) 1
  direction : ∀ (t : ℝ) (θ : ℝ × ℝ) (y : UnitSphere), (y : Space) ∈ acousticSphericalCap pole outerRadius →
    FiniteAcousticPoint.sphere (background (t, (θ, y)), (0 : Vec)) = (y : Space)
  initial : Ambient → Vec
  smooth_initial : ContDiffOn ℝ ∞ initial {p | p.2 ∈ acousticSphericalCap pole outerRadius}
  initial_eq : ∀ (θ : ℝ × ℝ) (y : UnitSphere), (y : Space) ∈ acousticSphericalCap pole outerRadius →
    g (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = initial (θ, y)
  admissible : ∀ (θ : ℝ × ℝ) (y : UnitSphere), (y : Space) ∈ acousticSphericalCap pole outerRadius →
    (background (a, (θ, y)), initial (θ, y)) ∈ finiteAcousticPointDomain mode ε α ℓ γ
  mass : ℝ
  mass_pos : 0 < mass
  initial_mass : ∀ (θ : ℝ × ℝ) (y : UnitSphere), (y : Space) ∈ acousticSphericalCap pole outerRadius →
    ∀ z : Vec, mass * (∑ i, z i ^ 2) ≤ z ⬝ᵥ
      (Matrix.of (finiteAcousticPhysicalPointCoefficients mode ε α ℓ δ γ
        (background (a, (θ, y)), initial (θ, y)) y).1 *ᵥ z)

/-- A compact hemisphere core with strictly positive angular radius. -/
noncomputable def acousticPhysicalChartCore (pole : UnitSphere) (r : ℝ) : Set UnitSphere :=
  {y | √(1 - (r / 2) ^ 2) ≤ ⟪(pole : Space), (y : Space)⟫_ℝ}

private theorem exists_acousticPatchEvolution_of_physicalChart
    (m : ℕ) (hm : 10 ≤ m) {mode : FiniteGraphNormalization} {ε : ℝ} (hε : ε ≠ 0)
    {α ℓ δ γ J a : ℝ} {Ω : ℝ × ℝ} (hJ : 4 ≤ J) {g : C(X, Vec)} {pole : UnitSphere}
    (A : FiniteAcousticPhysicalChart mode ε α ℓ δ γ a g pole) :
    ∃ P : FiniteAcousticPatchEvolution mode hε α ℓ δ γ J Ω a (m - 5),
      P.core = acousticPhysicalChartCore pole A.innerRadius ∧
      P.region = {y : UnitSphere | (y : Space) ∈ acousticSphericalCap pole A.innerRadius} ∧
      (∀ t (θ : ℝ × ℝ) (y : UnitSphere), y ∈ P.region →
        P.background t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = A.background (t, (θ, y))) ∧
      ∀ x : X, x.2 ∈ P.region → P.initial x = g x := by
  obtain ⟨ρ, hρ, hρs, hρr⟩ := exists_smooth_acousticSphericalCap_clamp pole A.inner_pos A.inner_lt_outer A.outer_lt_one
  let F (p : ℝ × Ambient) := A.background (p.1, (p.2.1, ρ p.2.2))
  let f (p : Ambient) := A.initial (p.1, ρ p.2)
  have hF : ContDiff ℝ ∞ F := A.smooth_background.comp_contDiff
    (contDiff_fst.prodMk (contDiff_snd.fst.prodMk (hρ.comp contDiff_snd.snd))) (fun p => hρs p.2.2)
  have hf : ContDiff ℝ ∞ f := A.smooth_initial.comp_contDiff
    (contDiff_fst.prodMk (hρ.comp contDiff_snd)) (fun p => hρs p.2)
  obtain ⟨B, hB⟩ := exists_finiteAcousticBackground_of_periodic F hF.continuous
    (fun t v y => A.background_periodic₁ t v (ρ y) (hρs y))
    (fun t u y => A.background_periodic₂ t u (ρ y) (hρs y))
  have hper₁ (v : ℝ) (y : UnitSphere) : Function.Periodic (fun u => f ((u, v), y)) 1 := by
    intro u
    change A.initial ((u + 1, v), ρ y) = A.initial ((u, v), ρ y)
    rw [← A.initial_eq _ _ (hρs y), ← A.initial_eq _ _ (hρs y), AddCircle.coe_add]
    rw [AddCircle.coe_period, add_zero]
  have hper₂ (u : ℝ) (y : UnitSphere) : Function.Periodic (fun v => f ((u, v), y)) 1 := by
    intro v
    change A.initial ((u, v + 1), ρ y) = A.initial ((u, v), ρ y)
    rw [← A.initial_eq _ _ (hρs y), ← A.initial_eq _ _ (hρs y), AddCircle.coe_add]
    rw [AddCircle.coe_period, add_zero]
  obtain ⟨d, hd⟩ := exists_shiftedAcousticTrace_of_periodic f hf.continuous hper₁ hper₂
  have hD (x : X) : (B a x, d x) ∈ finiteAcousticPointDomain mode ε α ℓ γ := by
    obtain ⟨⟨θ, y⟩, rfl⟩ := isOpenQuotientMap_traceCoverMap.surjective x
    exact (hB a θ y).symm ▸ (hd θ y).symm ▸ A.admissible θ (ρ y) (hρs y)
  have hMass (x : X) (z : Vec) : A.mass * (∑ i, z i ^ 2) ≤ z ⬝ᵥ
      (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ (B a x, d x)).1 *ᵥ z) := by
    obtain ⟨⟨θ, y⟩, rfl⟩ := isOpenQuotientMap_traceCoverMap.surjective x
    let p : FiniteAcousticPoint := (A.background (a, (θ, ρ y)), A.initial (θ, ρ y))
    have hp : (B a (traceCoverMap (θ, y)), d (traceCoverMap (θ, y))) = p :=
      Prod.ext (hB a θ y) (hd θ y)
    rw [hp]
    have he : finiteAcousticPointCoefficients mode ε α ℓ δ γ p =
        finiteAcousticPhysicalPointCoefficients mode ε α ℓ δ γ p (ρ y) :=
      finiteAcousticPointCoefficients_physical mode ε α ℓ δ γ p (ρ y) (A.direction a θ _ (hρs y))
    rw [he]
    exact A.initial_mass θ (ρ y) (hρs y) z
  obtain ⟨T, hT, G, V, hEq⟩ := exists_finiteAcousticNonlinearLocalSolution m hm mode hε α ℓ δ γ Ω hJ
    B F hF hB a d f hf hd hD A.mass_pos hMass
  let core := acousticPhysicalChartCore pole A.innerRadius
  let region := {y : UnitSphere | (y : Space) ∈ acousticSphericalCap pole A.innerRadius}
  have hcore : IsCompact core :=
    (isClosed_le continuous_const (continuous_const.inner continuous_subtypeVal)).isCompact
  have hopen : IsOpen region := continuous_subtypeVal.isOpen_preimage _ (isOpen_acousticSphericalCap _ _)
  have hlt : A.innerRadius < 1 := A.inner_lt_outer.trans A.outer_lt_one
  have hin : core ⊆ region := by
    intro y hy
    apply (mem_acousticSphericalCap_iff A.inner_pos hlt).mpr
    have hr : A.innerRadius / 2 < A.innerRadius := half_lt_self A.inner_pos
    have hs := (sq_lt_sq₀ (half_pos A.inner_pos).le A.inner_pos.le).mpr hr
    have h₁ : 0 ≤ 1 - A.innerRadius ^ 2 := by
      apply sub_nonneg.mpr
      simpa only [one_pow] using ((sq_le_sq₀ A.inner_pos.le zero_le_one).mpr hlt.le)
    exact (Real.sqrt_lt_sqrt h₁ (sub_lt_sub_left hs 1)).trans_le hy
  let P : FiniteAcousticPatchEvolution mode hε α ℓ δ γ J Ω a (m - 5) :=
    ⟨a + T, lt_add_of_pos_right _ hT, A.mass / 4, div_pos A.mass_pos (by norm_num), B, F, hF, hB, d, G, V,
      hEq, core, hcore, region, hopen, hin⟩
  refine ⟨P, rfl, rfl, ?_, ?_⟩
  · intro t θ y hy
    change B t _ = _
    rw [hB t θ y]
    change A.background (t, (θ, ρ y)) = _
    rw [hρr y hy]
  · intro x hx
    obtain ⟨⟨θ, y⟩, rfl⟩ := isOpenQuotientMap_traceCoverMap.surjective x
    change d (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
      g (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
    rw [hd θ y]
    change A.initial (θ, ρ y) = _
    have hy : (y : Space) ∈ acousticSphericalCap pole A.innerRadius := hx
    rw [hρr y hy]
    exact (A.initial_eq θ y ⟨hy.1, hy.2.trans A.inner_lt_outer⟩).symm

/-- Compatible local physical frames give a single positive-time evolution
on the compact phase torus times sphere. The solution is a global array
and its equation is read in the physical frame of each selected chart. -/
theorem exists_finiteAcousticGlobalPhysicalSolution
    (m : ℕ) (hm : 10 ≤ m) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ : ℝ) {J : ℝ} (Ω : ℝ × ℝ) (hJ : 4 ≤ J) (a : ℝ) (g : C(X, Vec))
    (A : ∀ pole : UnitSphere, FiniteAcousticPhysicalChart mode ε α ℓ δ γ a g pole)
    (hframe : ∀ (p q : UnitSphere) (t : ℝ) (θ : ℝ × ℝ) (y : UnitSphere),
      (y : Space) ∈ acousticSphericalCap p (A p).innerRadius →
      (y : Space) ∈ acousticSphericalCap q (A q).innerRadius →
      ∀ z : Vec, ∃ O : Matrix (Fin 2) (Fin 2) ℝ, Oᵀ * O = 1 ∧
        ((A p).background (t, (θ, y)), z) =
          finiteAcousticPointChangeFrame O ((A q).background (t, (θ, y)), z)) :
    ∃ T > (0 : ℝ), ∃ c > (0 : ℝ), ∃ s : Finset UnitSphere,
      ∃ (G : List Letter → ℝ → C(X, Vec)) (V : ℝ → C(X, Vec)),
        let I := Icc a (a + T)
        univ ⊆ ⋃ pole ∈ s, interior (acousticPhysicalChartCore pole (A pole).innerRadius) ∧
        G [] a = g ∧ Continuous V ∧ (∀ w, Continuous (G w)) ∧
        (∀ t ∈ I, HasDerivWithinAt (G []) (V t) I t) ∧
        (∀ t ∈ I, ∀ w : List Letter, w.length < m - 5 → ∀ (j : Letter) (u : ℝ),
          HasDerivAt (fun r => (G w t).comp (flow J j r))
            ((G (j :: w) t).comp (flow J j u)) u) ∧
        ∀ pole ∈ s, ∀ t ∈ I, ∀ (θ : ℝ × ℝ) (y : UnitSphere),
          y ∈ interior (acousticPhysicalChartCore pole (A pole).innerRadius) →
          let x : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
          let p : FiniteAcousticPoint := ((A pole).background (t, (θ, y)), G [] t x)
          let C := finiteAcousticPhysicalPointCoefficients mode ε α ℓ δ γ p y
          p ∈ finiteAcousticPointDomain mode ε α ℓ γ ∧
          (∀ z : Vec, c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of C.1 *ᵥ z)) ∧
          (Matrix.of C.1 *ᵥ V t x) + (∑ j, Matrix.of (C.2.1 j) *ᵥ
            finiteAcousticClockDirections Ω (fun i => G [i] t x) j) =
            (Matrix.of C.2.2.1 *ᵥ G [] t x) + C.2.2.2 := by
  classical
  have hpatch (pole : UnitSphere) :=
    exists_acousticPatchEvolution_of_physicalChart (Ω := Ω) m hm hε hJ (A pole)
  choose P hcore hregion hread hinit using hpatch
  have hcover : univ ⊆ ⋃ i, interior (P i).core := by
    intro y _
    apply mem_iUnion.mpr
    refine ⟨y, ?_⟩
    rw [hcore y]
    let r := (A y).innerRadius / 2
    have hr : 0 < r := half_pos (A y).inner_pos
    have hr₁ : r < 1 := (half_lt_self (A y).inner_pos).trans
      ((A y).inner_lt_outer.trans (A y).outer_lt_one)
    have hsubset : {z : UnitSphere | (z : Space) ∈ acousticSphericalCap y r} ⊆
        acousticPhysicalChartCore y (A y).innerRadius := by
      intro z hz
      exact ((mem_acousticSphericalCap_iff hr hr₁).mp hz).le
    exact mem_interior_iff_mem_nhds.mpr (mem_of_superset
      ((continuous_subtypeVal.isOpen_preimage _ (isOpen_acousticSphericalCap y r)).mem_nhds
        (show (y : Space) ∈ acousticSphericalCap y r from pole_mem_acousticSphericalCap y hr)) hsubset)
  have hcovLaw (i j : UnitSphere) (t : ℝ) (_ : t ∈ Icc a (min (P i).stop (P j).stop))
      (x : X) (hi : x.2 ∈ (P i).region) (hj : x.2 ∈ (P j).region) (z : Vec) :
      ∃ O : Matrix (Fin 2) (Fin 2) ℝ, Oᵀ * O = 1 ∧
        ((P i).background t x, z) = finiteAcousticPointChangeFrame O ((P j).background t x, z) := by
    obtain ⟨⟨θ, y⟩, rfl⟩ := isOpenQuotientMap_traceCoverMap.surjective x
    rw [hregion i] at hi
    rw [hregion j] at hj
    obtain ⟨O, hO, hE⟩ := hframe i j t θ y hi hj z
    have hBi : (P i).background t (traceCoverMap (θ, y)) = (A i).background (t, (θ, y)) :=
      hread i t θ y ((hregion i).symm ▸ hi)
    have hBj : (P j).background t (traceCoverMap (θ, y)) = (A j).background (t, (θ, y)) :=
      hread j t θ y ((hregion j).symm ▸ hj)
    exact ⟨O, hO, by rw [hBi, hBj, hE]⟩
  have hk : 1 ≤ m - 5 := by omega
  obtain ⟨s, hs, T, hT, hTs, hEq⟩ := exists_finiteAcousticPatchCommonTime hε hk P g hcover hinit hcovLaw
  obtain ⟨c, hc, hcs⟩ := exists_pos_le_finite s (fun i => (P i).margin) (fun i _ => (P i).margin_pos)
  let U (i : ↥s) := interior (P i).core
  have hcov (y : UnitSphere) : ∃ i : ↥s, y ∈ U i := by
    obtain ⟨i, hi, hy⟩ := mem_iUnion₂.mp (hs (mem_univ y))
    exact ⟨⟨i, hi⟩, hy⟩
  obtain ⟨G, V, hv, hg, hgread, hvread, htime, hflow⟩ := exists_finiteAcousticGluedWords
    hε (lt_add_of_pos_right _ hT) (fun i : ↥s => P i) U (fun _ => isOpen_interior) hcov
    (fun i => hTs i i.property)
    (fun i j t ht x hi hj => hEq i i.property j j.property t ht x (interior_subset hi) (interior_subset hj))
  have htrace : G [] a = g := by
    apply ContinuousMap.ext
    intro x
    obtain ⟨i, hi⟩ := hcov x.2
    rw [hgread [] (Nat.zero_le _) i a ⟨le_rfl, le_add_of_nonneg_right hT.le⟩ x hi, (P i).equation.1]
    exact hinit i x ((P i).core_subset_region (interior_subset hi))
  refine ⟨T, hT, c, hc, s, G, V, ?_, htrace, hv, hg, htime, hflow, ?_⟩
  · simpa only [hcore] using hs
  · intro pole hp t ht θ y hy x p C
    let i : ↥s := ⟨pole, hp⟩
    have hUi : y ∈ U i := by simpa only [U, hcore] using hy
    have hyi : y ∈ (P pole).region := (P pole).core_subset_region (interior_subset hUi)
    have hphys : (y : Space) ∈ acousticSphericalCap pole (A pole).outerRadius := by
      rw [hregion pole] at hyi
      exact ⟨hyi.1, hyi.2.trans (A pole).inner_lt_outer⟩
    have ht' : t ∈ Icc a (P pole).stop := ⟨ht.1, ht.2.trans (hTs pole hp)⟩
    let D := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ
      (((P pole).background t).prodMk ((P pole).words [] t))
    have hEq' (x' : X) := ((P pole).equation.2.2.2.2 t ht').2 x'
    have hpEq : ((P pole).background t x, (P pole).words [] t x) = p :=
      Prod.ext (hread pole t θ y hyi) (hgread [] (Nat.zero_le _) i t ht x hUi).symm
    have hCoeff : (D.1 x, fun j => D.2.1 j x, D.2.2.1 x, D.2.2.2 x) = C := by
      refine (finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ _
        (fun x' => (hEq' x').1) x).trans ?_
      change finiteAcousticPointCoefficients mode ε α ℓ δ γ
        ((P pole).background t x, (P pole).words [] t x) = C
      rw [hpEq]
      exact finiteAcousticPointCoefficients_physical mode ε α ℓ δ γ p y
        ((A pole).direction t θ y hphys)
    have hM : D.1 x = C.1 := congrArg Prod.fst hCoeff
    have hS (j : Fin 4) : D.2.1 j x = C.2.1 j :=
      congrArg (fun q : FiniteAcousticCoefficientTuple => q.2.1 j) hCoeff
    have hL : D.2.2.1 x = C.2.2.1 := congrArg (fun q : FiniteAcousticCoefficientTuple => q.2.2.1) hCoeff
    have hF : D.2.2.2 x = C.2.2.2 := congrArg (fun q : FiniteAcousticCoefficientTuple => q.2.2.2) hCoeff
    refine ⟨hpEq ▸ (hEq' x).1, fun z => ?_, ?_⟩
    · rw [← hM]
      exact (mul_le_mul_of_nonneg_right (hcs pole hp)
        (Finset.sum_nonneg fun j _ => sq_nonneg (z j))).trans ((hEq' x).2.1 z)
    · have hFluxRead : (fun j : Letter => G [j] t x) = fun j => (P pole).words [j] t x :=
        funext fun j => hgread [j] hk i t ht x hUi
      simp only [← hM, ← hS, ← hL, ← hF, hvread i t ht x hUi,
        hgread [] (Nat.zero_le _) i t ht x hUi, hFluxRead]
      exact (hEq' x).2.2

end NLW
