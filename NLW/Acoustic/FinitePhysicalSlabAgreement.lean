module

public import NLW.Acoustic.FinitePhysicalCapReach
public import NLW.Acoustic.FiniteNonlinearGluing
import all NLW.Acoustic.FiniteNonlinearLocalSolution
import all NLW.Acoustic.FiniteNonlinearOverlap
import NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.FiniteNonlinearTrace

/-! # Full-slab agreement of physical acoustic patches

The moving-cap uniqueness estimate is applied to the difference of the two
nonlinear evolutions, not to an evolution with the state replaced by its
difference. A ball about each point of an overlap is used as the initial
comparison cap, so the argument does not require the overlap to be round.
-/

public section

namespace NLW

open Set Metric
open scoped ContDiff Matrix

local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ

/-- The normal-symbol bounds for outgoing propagation in Section 4.4, (4.22). -/
def FiniteAcousticOutgoingPrincipalBounds (mode : FiniteGraphNormalization)
    (ε α ℓ γ C t : ℝ) (p : FiniteAcousticPoint) : Prop :=
  let P := acousticOuterPhysicalSignedPrincipal mode ε p.speed α ℓ p.height
    (finiteAcousticPointJet mode ε γ p) p.shear (Matrix.of p.frame)
  let M := finiteGraphComplete (shiftedRotationKernel p.sphere) P.2.2
  let N := finiteGraphModifiedMatrix ε (mode.eta ε) P.1 (mode.b ε p.speed) P.2.1 M
  t / 3 ≤ P.1 ∧ |mode.b ε p.speed| ≤ 2 ∧ N.IsSymm ∧
    (∀ y : Fin 4 → ℝ, 0 ≤ y ⬝ᵥ (N *ᵥ y)) ∧
    (∀ u : Fin 3 → ℝ,
      (Fin.cases 0 u) ⬝ᵥ (N *ᵥ Fin.cases 0 u) ≤ 4 * ∑ i : Fin 3, u i ^ 2) ∧
    (∀ u : Fin 3 → ℝ,
      |∑ i : Fin 3, u i * P.2.1 i.succ| ≤ C * ε * Real.sqrt (∑ i : Fin 3, u i ^ 2))

private theorem agreement_restrict_stop
    {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0} {α ℓ δ γ J a b c d : ℝ}
    {Ω : ℝ × ℝ} {k : ℕ} {B : ℝ → C(X, FiniteAcousticBackground)} {g : C(X, Vec)}
    {G : List ShiftedAcousticTangentialLetter → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
    (h : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V) (hd : d ≤ b) :
    FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a d c k g G V := by
  have hs : Icc a d ⊆ Icc a b := fun _ ht => ⟨ht.1, ht.2.trans hd⟩
  exact ⟨h.1, h.2.1.mono hs, fun w hw => (h.2.2.1 w hw).mono hs,
    fun t ht => h.2.2.2.1 t (hs ht), fun t ht =>
      ⟨((h.2.2.2.2 t (hs ht)).1).mono hs, (h.2.2.2.2 t (hs ht)).2⟩⟩

private theorem chordSq_lt_iff_mem_ball (y : UnitSphere) (x : X) {r : ℝ} (hr : 0 ≤ r) :
    acousticChordSq y x < r ^ 2 ↔ x.2 ∈ ball y r := by
  rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
  change ‖(x.2 : Space) - (y : Space)‖ ^ 2 < r ^ 2 ↔
    ‖(x.2 : Space) - (y : Space)‖ < r
  exact sq_lt_sq₀ (norm_nonneg _) hr

/-- **Domains** (Section 4.4, (4.22)): the two patch states agree on the full outgoing shrinking cap
inside their common physical region. The difference estimate in `FinitePhysicalPropagation` absorbs
the coefficient and source differences into a term bounded by the state difference. Its energy
argument already propagates uniqueness to the end of the slab. -/
theorem FiniteAcousticPatchEvolution.eq_on_outgoing_shrinking_ball
    {mode : FiniteGraphNormalization} {ε α ℓ δ γ J Rstart K C b r ρ : ℝ}
    {Ω : ℝ × ℝ} {k : ℕ} (hε : 0 < ε) (hJ : 0 < J) (hk : 1 ≤ k)
    (hRstart : 0 < Rstart) (hC : 0 ≤ C) (hK : 16 ≤ K) (hKC : 3 * C ≤ K)
    (hab : ε ^ 2 * Rstart ≤ b) (hr : 0 < r) (hrρ : r < ρ) (y : UnitSphere)
    (A B : FiniteAcousticPatchEvolution mode (ne_of_gt hε) α ℓ δ γ J Ω (ε ^ 2 * Rstart) k)
    (hA : b ≤ A.stop) (hB : b ≤ B.stop)
    (hball : ball y (ρ / J) ⊆ A.region ∩ B.region)
    (hinit : ∀ x : X, x.2 ∈ A.region → x.2 ∈ B.region → A.initial x = B.initial x)
    (hframe : ∀ t ∈ Icc (ε ^ 2 * Rstart) b, ∀ x : X, x.2 ∈ A.region → x.2 ∈ B.region →
      ∀ z : Vec, ∃ O : Matrix (Fin 2) (Fin 2) ℝ, Oᵀ * O = 1 ∧
        (A.background t x, z) = finiteAcousticPointChangeFrame O (B.background t x, z))
    (hprincipal : ∀ t ∈ Ioo (ε ^ 2 * Rstart) b, ∀ x : X, x.2 ∈ A.region →
      FiniteAcousticOutgoingPrincipalBounds mode ε α ℓ γ C t (A.background t x, A.words [] t x))
    (hreach : ∀ t ∈ Icc (ε ^ 2 * Rstart) b, outgoingReach K ε Rstart t ≤ r) :
    ∀ t ∈ Icc (ε ^ 2 * Rstart) b, ∀ x : X,
      x.2 ∈ ball y ((r - outgoingReach K ε Rstart t) / J) → A.words [] t x = B.words [] t x := by
  have hrJ := div_pos hr hJ
  have hρJ := div_pos (hr.trans hrρ) hJ
  have hrad : (r / J) ^ 2 < (ρ / J) ^ 2 :=
    (sq_lt_sq₀ hrJ.le hρJ.le).mpr (div_lt_div_of_pos_right hrρ hJ)
  have hnear (x : X) (hx : acousticChordSq y x < (ρ / J) ^ 2) :
      x.2 ∈ A.region ∩ B.region := hball ((chordSq_lt_iff_mem_ball y x hρJ.le).mp hx)
  have hAe := agreement_restrict_stop A.equation hA
  have hBe := agreement_restrict_stop B.equation hB
  have hAc := (finiteAcousticBackground_regular_of_ambient J A.background A.ambient
    A.ambient_smooth A.background_eq).1.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  obtain ⟨Bx, hBxc, hBx⟩ := exists_finiteAcousticBackground_flow_words J A.background A.ambient
    A.ambient_smooth A.background_eq
  have h := finiteAcousticLocalEvolution_eq_on_shrinking_physical_cap_outgoingReach
    mode hε α ℓ δ γ J Ω hJ hRstart hC hK hKC hab A.margin_pos hr hrad y hk hAc
    (fun j => (hBxc j).continuousOn) (fun t _ j => hBx t j) hAe hBe
    (fun t ht x hx => by
      obtain ⟨O, hO, he⟩ := hframe t ht x (hnear x hx).1 (hnear x hx).2 (B.words [] t x)
      exact finiteAcousticPoint_overlap_compatible_of_frame hO mode ε α ℓ δ γ
        ((hBe.2.2.2.2 t ht).2 x).1 he)
    hreach
    (fun t ht x hx => by
      have ht' := Ioo_subset_Icc_self ht
      have hr' := div_nonneg (sub_nonneg.mpr (hreach t ht')) hJ.le
      have hle := div_le_div_of_nonneg_right
        (sub_le_self r (outgoingReach_nonneg (by linarith only [hK]) hε hRstart ht.1.le)) hJ.le
      exact hprincipal t ht x (hnear x (hx.trans_le ((sq_le_sq₀ hr' hρJ.le).mpr
        (hle.trans (div_le_div_of_nonneg_right hrρ.le hJ.le))))).1)
    (fun x hx => hinit x (hnear x hx).1 (hnear x hx).2)
  intro t ht x hx
  exact h t ht x ((chordSq_lt_iff_mem_ball y x
    (div_nonneg (sub_nonneg.mpr (hreach t ht)) hJ.le)).mpr hx)

private theorem outgoingReach_le_of_time_le {ε Rstart K s t : ℝ}
    (hε : 0 < ε) (hRstart : 0 < Rstart) (hK : 0 ≤ K)
    (hs : ε ^ 2 * Rstart ≤ s) (hst : s ≤ t) :
    outgoingReach K ε Rstart s ≤ outgoingReach K ε Rstart t := by
  have ha : 0 < ε ^ 2 * Rstart := by positivity
  unfold outgoingReach
  apply mul_le_mul_of_nonneg_left _ hK
  exact add_le_add (sub_le_sub_right (Real.sqrt_le_sqrt hst) _)
    (mul_le_mul_of_nonneg_left
      (Real.log_le_log (div_pos (ha.trans_le hs) ha) (div_le_div_of_nonneg_right hst ha.le)) hε.le)

/-- **Domains** (Section 4.4, (4.22)): agreement at a point and any time of the common slab requires
only a ball about that point in the physical overlap with radius strictly greater than the reach at
that time. Apply local uniqueness on the interval up to the requested time, including its right
endpoint; no estimate on an auxiliary continuation time is needed. -/
theorem FiniteAcousticPatchEvolution.eq_at_of_outgoing_domain_of_dependence
    {mode : FiniteGraphNormalization} {ε α ℓ δ γ J Rstart K C b : ℝ}
    {Ω : ℝ × ℝ} {k : ℕ} (hε : 0 < ε) (hJ : 0 < J) (hk : 1 ≤ k)
    (hRstart : 0 < Rstart) (hC : 0 ≤ C) (hK : 16 ≤ K) (hKC : 3 * C ≤ K)
    (A B : FiniteAcousticPatchEvolution mode (ne_of_gt hε) α ℓ δ γ J Ω (ε ^ 2 * Rstart) k)
    (hA : b ≤ A.stop) (hB : b ≤ B.stop)
    (hinit : ∀ x : X, x.2 ∈ A.region → x.2 ∈ B.region → A.initial x = B.initial x)
    (hframe : ∀ t ∈ Icc (ε ^ 2 * Rstart) b, ∀ x : X, x.2 ∈ A.region → x.2 ∈ B.region →
      ∀ z : Vec, ∃ O : Matrix (Fin 2) (Fin 2) ℝ, Oᵀ * O = 1 ∧
        (A.background t x, z) = finiteAcousticPointChangeFrame O (B.background t x, z))
    (hprincipal : ∀ t ∈ Ioo (ε ^ 2 * Rstart) b, ∀ x : X, x.2 ∈ A.region →
      FiniteAcousticOutgoingPrincipalBounds mode ε α ℓ γ C t (A.background t x, A.words [] t x))
    {t : ℝ} (ht : t ∈ Icc (ε ^ 2 * Rstart) b) (x : X) {ρ : ℝ}
    (hρ : outgoingReach K ε Rstart t < ρ) (hball : ball x.2 (ρ / J) ⊆ A.region ∩ B.region) :
    A.words [] t x = B.words [] t x := by
  let d := outgoingReach K ε Rstart t
  let r := (d + ρ) / 2
  have hK₀ : 0 ≤ K := (by norm_num : (0 : ℝ) ≤ 16).trans hK
  have hd : 0 ≤ d := outgoingReach_nonneg hK₀ hε hRstart ht.1
  have hdr : d < r := by dsimp [r]; linarith only [show d < ρ from hρ]
  have hrρ : r < ρ := by dsimp [r]; linarith only [show d < ρ from hρ]
  exact A.eq_on_outgoing_shrinking_ball hε hJ hk hRstart hC hK hKC ht.1 (hd.trans_lt hdr)
    hrρ x.2 B (ht.2.trans hA) (ht.2.trans hB) hball hinit
    (fun s hs => hframe s ⟨hs.1, hs.2.trans ht.2⟩)
    (fun s hs => hprincipal s ⟨hs.1, hs.2.trans_le ht.2⟩)
    (fun s hs => (outgoingReach_le_of_time_le hε hRstart hK₀ hs.1 hs.2).trans hdr.le)
    t ⟨ht.1, le_rfl⟩ x (mem_ball_self (div_pos (sub_pos.mpr hdr) hJ))

/-- Reading one tensor background in different cap frames gives the coefficient compatibility needed
by full-slab patch uniqueness (Section 6.3). -/
theorem finiteAcousticPatchEvolution_overlap_frame_of_tensorBackground
    {ι : Type*} {mode : FiniteGraphNormalization} {ε α ℓ δ γ J a b : ℝ} {hε : ε ≠ 0}
    {Ω : ℝ × ℝ} {k : ℕ} (A : ι → FiniteAcousticPatchEvolution mode hε α ℓ δ γ J Ω a k)
    (pole : ι → UnitSphere) (radius : ι → ℝ)
    (T : AcousticPhysicalSectionPoint → AcousticPhysicalBackgroundPoint)
    (hT : ∀ x u v, (T x).prevHessian u v = (T x).prevHessian v u)
    (hcap : ∀ i (y : UnitSphere), y ∈ (A i).region →
      (y : Space) ∈ acousticSphericalCap (pole i) (radius i))
    (hread : ∀ i, ∀ t ∈ Icc a b, ∀ (θ : ℝ × ℝ) (y : UnitSphere), y ∈ (A i).region →
      (A i).background t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        acousticCapBackground (pole i) y (T (t, θ, y))) :
    ∀ i j, ∀ t ∈ Icc a b, ∀ x : X, x.2 ∈ (A i).region → x.2 ∈ (A j).region → ∀ z : Vec,
      ∃ O : Matrix (Fin 2) (Fin 2) ℝ, Oᵀ * O = 1 ∧
        ((A i).background t x, z) = finiteAcousticPointChangeFrame O ((A j).background t x, z) := by
  intro i j t ht x
  obtain ⟨⟨θ, y⟩, rfl⟩ := isOpenQuotientMap_traceCoverMap.surjective x
  intro hi hj z
  change y ∈ (A i).region at hi
  change y ∈ (A j).region at hj
  change ∃ O : Matrix (Fin 2) (Fin 2) ℝ, Oᵀ * O = 1 ∧
    ((A i).background t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y), z) =
      finiteAcousticPointChangeFrame O
        ((A j).background t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y), z)
  rw [hread i t ht θ y hi, hread j t ht θ y hj]
  exact acousticCapBackground_overlap T hT (pole i) (pole j) t θ y
    (hcap i y hi) (hcap j y hj) z

/-- **Continuation of the exact phase** (Corollary 6.4): shrink each initial physical cap by a
uniform bound `R` on its reach. On every overlap of the resulting fixed open caps the patch states
agree on the entire common slab. This is the value-agreement input to outer gluing. -/
theorem finiteAcousticPatchEvolution_agree_on_buffered_caps
    {ι : Type*} {mode : FiniteGraphNormalization} {ε α ℓ δ γ J Rstart K C b R : ℝ}
    {Ω : ℝ × ℝ} {k : ℕ} (hε : 0 < ε) (hJ : 0 < J) (hk : 1 ≤ k)
    (hRstart : 0 < Rstart) (hC : 0 ≤ C) (hK : 16 ≤ K) (hKC : 3 * C ≤ K)
    (A : ι → FiniteAcousticPatchEvolution mode (ne_of_gt hε) α ℓ δ γ J Ω (ε ^ 2 * Rstart) k)
    (hstop : ∀ i, b ≤ (A i).stop) (pole : ι → UnitSphere) (ρ : ι → ℝ)
    (hregion : ∀ i, ball (pole i) (ρ i / J) ⊆ (A i).region)
    (hinit : ∀ i j, ∀ x : X, x.2 ∈ (A i).region → x.2 ∈ (A j).region →
      (A i).initial x = (A j).initial x)
    (hframe : ∀ i j, ∀ t ∈ Icc (ε ^ 2 * Rstart) b,
      ∀ x : X, x.2 ∈ (A i).region → x.2 ∈ (A j).region → ∀ z : Vec,
        ∃ O : Matrix (Fin 2) (Fin 2) ℝ, Oᵀ * O = 1 ∧
          ((A i).background t x, z) = finiteAcousticPointChangeFrame O ((A j).background t x, z))
    (hprincipal : ∀ i, ∀ t ∈ Ioo (ε ^ 2 * Rstart) b, ∀ x : X, x.2 ∈ (A i).region →
      FiniteAcousticOutgoingPrincipalBounds mode ε α ℓ γ C t ((A i).background t x, (A i).words [] t x))
    (hreach : ∀ t ∈ Icc (ε ^ 2 * Rstart) b, outgoingReach K ε Rstart t ≤ R) :
    ∀ i j, ∀ t ∈ Icc (ε ^ 2 * Rstart) b, ∀ x : X,
      x.2 ∈ ball (pole i) ((ρ i - R) / J) → x.2 ∈ ball (pole j) ((ρ j - R) / J) →
      (A i).words [] t x = (A j).words [] t x := by
  intro i j t ht x hi hj
  let margin (l : ι) := ρ l - dist x.2 (pole l) * J
  have hm (l : ι) (hl : x.2 ∈ ball (pole l) ((ρ l - R) / J)) : R < margin l := by
    have hh := (lt_div_iff₀ hJ).mp (Metric.mem_ball.mp hl)
    dsimp [margin]
    linarith only [hh]
  let m := min (margin i) (margin j)
  have hRm : R < m := lt_min (hm i hi) (hm j hj)
  have hnear (l : ι) (hl : m ≤ margin l) : ball x.2 (m / J) ⊆ (A l).region := by
    intro y hy
    apply hregion l
    apply Metric.mem_ball.mpr
    have hd := (lt_div_iff₀ hJ).mp (Metric.mem_ball.mp hy)
    have htri := mul_le_mul_of_nonneg_right (dist_triangle y x.2 (pole l)) hJ.le
    apply (lt_div_iff₀ hJ).mpr
    dsimp [margin] at hl
    linarith only [hd, htri, hl]
  exact (A i).eq_at_of_outgoing_domain_of_dependence hε hJ hk hRstart hC hK hKC (A j)
    (hstop i) (hstop j) (hinit i j) (hframe i j) (hprincipal i) ht x ((hreach t ht).trans_lt hRm)
    (fun y hy => ⟨hnear i (min_le_left _ _) hy, hnear j (min_le_right _ _) hy⟩)

/-- Coverage criterion for gluing: the centers cover with radii `q`, and
there is room for one full reach between `q` and each initial radius `ρ`. -/
theorem covers_finiteAcoustic_buffered_caps {ι : Type*} {J R : ℝ} (hJ : 0 < J)
    (pole : ι → UnitSphere) (q ρ : ι → ℝ)
    (hnet : ∀ y : UnitSphere, ∃ i, y ∈ ball (pole i) (q i / J))
    (hmargin : ∀ i, q i + R ≤ ρ i) :
    ∀ y : UnitSphere, ∃ i, y ∈ ball (pole i) ((ρ i - R) / J) := by
  intro y
  obtain ⟨i, hi⟩ := hnet y
  exact ⟨i, ball_subset_ball (div_le_div_of_nonneg_right (le_sub_iff_add_le.mpr (hmargin i)) hJ.le) hi⟩

/-- **Continuation of the exact phase** (Corollary 6.4): the comparison radii `2D` and `R+2` retain
the covering radii `D+d` and `1/4`, respectively, even after subtracting the uniform reach budget `R
= 4K`. The smallness assumption makes `D = ε ^ (-1/256)` at least `d + R + 1`. All radii here are in
slow units. -/
theorem outgoing_comparison_buffer_margins {ε K d : ℝ} (hε : 0 < ε)
    (hK : 0 ≤ K) (hd : 0 ≤ d) (hsmall : ε ≤ ((d + 4 * K + 1) ^ (256 : ℕ))⁻¹) :
    let D := ε ^ (-(1 : ℝ) / 256)
    let R := 4 * K
    D + d + R < 2 * D ∧ (1 / 4 : ℝ) + R < R + 2 := by
  dsimp only
  have hD := le_outgoing_chart_scale hε (show 0 < d + 4 * K + 1 by positivity) hsmall
  constructor <;> linarith only [hD]

/-- The comparison caps on the charts and between the packets in Corollary 6.4, measured in chord
distance in slow units, supply a fixed open cover after losing one full outgoing reach. The net
hypothesis describes the choice of centers, independently of the PDE. -/
theorem outgoing_comparison_buffered_cover {ι₁ ι₂ : Type*} {ε J K Rstart b d : ℝ}
    (hε : 0 < ε) (hJ : 0 < J) (hK : 0 ≤ K) (hRstart : 1 ≤ Rstart) (hb : b ≤ 3 / 2)
    (hd : 0 ≤ d) (hsmall : ε ≤ ((d + 4 * K + 1) ^ (256 : ℕ))⁻¹)
    (pole : ι₁ ⊕ ι₂ → UnitSphere)
    (hnet : ∀ y : UnitSphere, ∃ i, y ∈ ball (pole i)
      (Sum.elim (fun _ => ε ^ (-(1 : ℝ) / 256) + d) (fun _ => 1 / 4) i / J)) :
    let R := 4 * K
    let ρ : ι₁ ⊕ ι₂ → ℝ := Sum.elim (fun _ => 2 * ε ^ (-(1 : ℝ) / 256)) (fun _ => R + 2)
    (∀ t ∈ Icc (ε ^ 2 * Rstart) b, outgoingReach K ε Rstart t ≤ R) ∧
      ∀ y : UnitSphere, ∃ i, y ∈ ball (pole i) ((ρ i - R) / J) := by
  dsimp only
  refine ⟨fun t ht => outgoingReach_le_four_mul hK hε hRstart ht.1 (ht.2.trans hb), ?_⟩
  obtain ⟨hangular, hslow⟩ := outgoing_comparison_buffer_margins hε hK hd hsmall
  apply covers_finiteAcoustic_buffered_caps hJ pole _ _ hnet
  intro i
  cases i
  · exact hangular.le
  · exact hslow.le

end NLW
