module

public import NLW.Acoustic.ShiftedPeriodicEnergySpace
public import NLW.Radial.JoinedShellAverages
public import NLW.Radial.CompactInverse

/-! # Compact regularized solves and transfer to the shifted energy space

The compact inversion is on the joined **source** space, not on the energy
space. Thus the radial right inverse need not be an isomorphism, and no
uniqueness assertion about the collar equation tests is needed. The transfer
keeps the normalization of the source separate from the readback of the field.
-/

public section

open Filter MeasureTheory
open scoped ContDiff InnerProductSpace Topology

namespace NLW

/-- Section 5.6, existence at positive smoothing width. A radial right solver `G` only needs the
paired inequality on its range. Use Fredholm on the source space for `1 + B G`; in its kernel, the
paired inequality first kills `G g`, and the equation then kills `g`. -/
theorem exists_compactRegularizedSourceSolver_of_pairing
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (G : F →L[ℝ] E) (B : E →L[ℝ] F) (hB : IsCompactOperator B)
    (pair : F → E → ℝ) {c K : ℝ} (hc : 0 < c) (hK₀ : 0 ≤ K)
    (hK : ∀ f u, pair f u ≤ K * ‖f‖ * ‖u‖)
    (hbasic : ∀ g, c * ‖G g‖ ^ 2 ≤ pair (g + B (G g)) (G g)) :
    ∃ N : F →L[ℝ] F, (∀ f, N f + B (G (N f)) = f) ∧
      ∀ f, ‖G (N f)‖ ≤ K / c * ‖f‖ := by
  have hbound (g : F) : ‖G g‖ ≤ K / c * ‖g + B (G g)‖ := by
    let u := G g
    let f := g + B u
    have hp := hK f u
    change ‖u‖ ≤ K / c * ‖f‖
    by_cases hu : ‖u‖ = 0
    · rw [hu]
      exact mul_nonneg (div_nonneg hK₀ hc.le) (norm_nonneg f)
    have hn := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
    have hh : c * ‖u‖ * ‖u‖ ≤ K * ‖f‖ * ‖u‖ := by
      rw [mul_assoc, ← pow_two]
      exact (hbasic g).trans hp
    rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm ‖u‖ c]
    exact le_of_mul_le_mul_right hh hn
  let L := ContinuousLinearEquiv.refl ℝ F
  let D := B.comp G
  have hD : IsCompactOperator D := hB.comp_clm G
  have hinj : Function.Injective ((L : F →L[ℝ] F) + D) := by
    intro g g' h
    have hz : (g - g') + B (G (g - g')) = 0 := by
      change ((L : F →L[ℝ] F) + D) (g - g') = 0
      rw [map_sub, h, sub_self]
    have hb := hbound (g - g')
    rw [hz, norm_zero, mul_zero] at hb
    rw [norm_le_zero_iff] at hb
    rw [hb, map_zero, add_zero] at hz
    exact sub_eq_zero.mp hz
  let N := (compactPerturbationEquiv L D hD hinj).symm.toContinuousLinearMap
  have hN (f : F) : N f + B (G (N f)) = f :=
    add_compact_apply_compactPerturbationEquiv_symm L D hD hinj f
  exact ⟨N, hN, fun f ↦ by simpa only [hN] using hbound (N f)⟩

section Transfer

variable {I : Type*} [Fintype I] (d : I → (ℝ × ℝ) × Space) (R₀ : ℝ)
variable {R a b S ε : ℝ} {J Q : Type*}
variable {ρb : C(BallForcingDomain R, ℝ)} {ρx : C(UnitSphere, ℝ)}

local notation "V" => (periodicDirichletEnergy d R₀ : Type _)
local notation "Core" => periodicDirichletCore R₀
local notation "S₂" => Lp ℝ 2 (periodicEnergyMeasure R₀)
local notation "Src" => JoinedL2Source R a b S ρb ρx
local notation "E" => JoinedPhysicalModalL2 R a b S
local notation "Hx" => JoinedPhysicalShellScalarL2 a b S
/-- The source formula of `exists_joinedPhysicalSeparatedCoreWeakEquationInverse`
sees only the ball and shell intervals on which its test is cut off. In this
formula `B` and `X` are the normalized clock amplitudes of the source. -/
theorem joinedCollarSource_eq_zero_of_amplitudes {Ω : ℝ × ℝ} {s rc t : ℝ}
    (hs : s ≤ rc) (ht : rc ≤ t) (q : JoinedCollarEquationTest ε Ω s t)
    (m : ℤ × ℤ) {Y : Space → ℝ} (hY : Continuous Y) {B X : ℝ → ℂ}
    (hB : Set.EqOn B 0 (Set.Ioo s rc)) (hX : Set.EqOn X 0 (Set.Ioo rc t)) :
    joinedModalTest S (joinedProductTest q.phase q.sphere q.sphere_smooth.continuous) m hY
      ((∫ r in s..rc, B r * (q.radial r : ℂ)) + ∫ r in rc..t, X r * (q.radial r : ℂ)) = 0 := by
  have hb : (∫ r in s..rc, B r * (q.radial r : ℂ)) = 0 := by
    rw [intervalIntegral.integral_congr_Ioo_of_le hs (g := fun _ ↦ (0 : ℂ))]
    · exact intervalIntegral.integral_zero
    · intro r hr
      change B r * (q.radial r : ℂ) = 0
      rw [show B r = 0 from hB hr, zero_mul]
  have hx : (∫ r in rc..t, X r * (q.radial r : ℂ)) = 0 := by
    rw [intervalIntegral.integral_congr_Ioo_of_le ht (g := fun _ ↦ (0 : ℂ))]
    · exact intervalIntegral.integral_zero
    · intro r hr
      change X r * (q.radial r : ℂ) = 0
      rw [show X r = 0 from hX hr, zero_mul]
  rw [hb, hx, add_zero, map_zero]

/-- Section 5.4, (5.41): the negative of the pairing in the proof of Proposition 5.7, whose two
contributions are the local joined difference and `ε` times the outer test against `Π S₀ Π` applied
to the weighted radial slot. `Wf` puts a shell source into the conjugated pairing coordinates; `Wu`
puts the radial derivative into those same coordinates. -/
noncomputable def shiftedJoinedPairing (localPair : Src →L[ℝ] E →L[ℝ] ℝ)
    (Wf : Src →L[ℝ] Hx) (Wu Pi S₀ : Hx →L[ℝ] Hx) (f : Src) (u : E) : ℝ :=
  -(localPair f u + ε * ⟪Wf f, joinedPairingMultiplier Pi S₀ (Wu (joinedFluxSlot R a b S u))⟫_ℝ)

theorem continuous_shiftedJoinedPairing (localPair : Src →L[ℝ] E →L[ℝ] ℝ)
    (Wf : Src →L[ℝ] Hx) (Wu Pi S₀ : Hx →L[ℝ] Hx) :
    Continuous (fun p : Src × E ↦ shiftedJoinedPairing (ε := ε) localPair Wf Wu Pi S₀ p.1 p.2) := by
  let Jx := (joinedPairingMultiplier Pi S₀).comp (Wu.comp (joinedFluxSlot R a b S))
  have hl : Continuous (fun p : Src × E ↦ localPair p.1 p.2) := localPair.continuous₂
  have hi : Continuous (fun p : Src × E ↦ ⟪Wf p.1, Jx p.2⟫_ℝ) :=
    (Wf.continuous.comp continuous_fst).inner (Jx.continuous.comp continuous_snd)
  exact (hl.add (continuous_const.mul hi)).neg

private theorem shiftedJoinedPairing_le (localPair : Src →L[ℝ] E →L[ℝ] ℝ)
    (Wf : Src →L[ℝ] Hx) (Wu Pi S₀ : Hx →L[ℝ] Hx) (hPi : ‖Pi‖ ≤ 1) (f : Src) (u : E) :
    shiftedJoinedPairing (ε := ε) localPair Wf Wu Pi S₀ f u ≤
      (‖localPair‖ + |ε| * (‖Wf‖ * (‖S₀‖ * ‖Wu‖))) * ‖f‖ * ‖u‖ := by
  have hloc := localPair.le_opNorm₂ f u
  rw [Real.norm_eq_abs] at hloc
  have hS : ‖joinedPairingMultiplier Pi S₀‖ ≤ ‖S₀‖ := norm_joinedSmoothedDefect_le hPi
  have hrad : ‖joinedFluxSlot R a b S u‖ ≤ ‖u‖ :=
    ((joinedFluxSlot R a b S).le_opNorm u).trans
      (mul_le_of_le_one_left (norm_nonneg u) (norm_joinedFluxSlot_le R a b S))
  have htest : ‖joinedPairingMultiplier Pi S₀ (Wu (joinedFluxSlot R a b S u))‖ ≤
      ‖S₀‖ * (‖Wu‖ * ‖u‖) := by
    refine ((joinedPairingMultiplier Pi S₀).le_opNorm _).trans ?_
    gcongr
    exact (Wu.le_opNorm _).trans (mul_le_mul_of_nonneg_left hrad (norm_nonneg _))
  let z := joinedPairingMultiplier Pi S₀ (Wu (joinedFluxSlot R a b S u))
  let h : ℝ := ⟪Wf f, z⟫_ℝ
  have hp : |h| ≤ ‖Wf f‖ * ‖z‖ := abs_real_inner_le_norm _ _
  have hp' : |h| ≤ (‖Wf‖ * ‖f‖) * (‖S₀‖ * (‖Wu‖ * ‖u‖)) :=
    hp.trans (mul_le_mul (Wf.le_opNorm f) htest (norm_nonneg z) (by positivity))
  have hneg : -(ε * h) ≤ |ε| * ((‖Wf‖ * ‖f‖) * (‖S₀‖ * (‖Wu‖ * ‖u‖))) := by
    refine (neg_le_abs (ε * h)).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hp' (abs_nonneg ε)
  change -(localPair f u + ε * h) ≤ _
  rw [neg_add]
  calc
    _ ≤ ‖localPair‖ * ‖f‖ * ‖u‖ + |ε| * ((‖Wf‖ * ‖f‖) * (‖S₀‖ * (‖Wu‖ * ‖u‖))) :=
      add_le_add ((neg_le_abs (localPair f u)).trans hloc) hneg
    _ = _ := by ring

private theorem tendsto_add_comp_fixed {ι X Y : Type*} {l : Filter ι}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {p : ι → Y →L[ℝ] ℝ} {p₀ : Y →L[ℝ] ℝ} (hp : Tendsto p l (𝓝 p₀))
    (q : Y →L[ℝ] ℝ) (j : X →L[ℝ] Y) :
    Tendsto (fun i ↦ (q + p i).comp j) l (𝓝 ((q + p₀).comp j)) :=
  (((ContinuousLinearMap.compL ℝ X Y ℝ).flip j).continuous.tendsto (q + p₀)).comp
    (tendsto_const_nhds.add hp)

/-- A source invisible to all radial tests cannot be read back by taking limits
of their finite linear combinations if the periodic test still detects it.
In particular a fixed collar omitting an interior region cannot be used alone
for an extension respecting support there. -/
theorem not_periodicSourceIdentification_of_invisible
    (rhs : Q → Src →L[ℝ] ℝ) (F : S₂ →L[ℝ] Src) (v : Core) (f : S₂)
    (hv : periodicEnergySourceTest d R₀ f (periodicDirichletCoreInclusion d R₀ v) ≠ 0)
    (hblind : ∀ q, rhs q (F f) = 0) :
    ¬ ∃ terms : ℕ → Q →₀ ℝ, ∀ f : S₂,
      Tendsto (fun n ↦ (terms n).sum fun q c ↦ c * rhs q (F f)) atTop
        (𝓝 (periodicEnergySourceTest d R₀ f (periodicDirichletCoreInclusion d R₀ v))) := by
  rintro ⟨terms, h⟩
  have hz : Tendsto (fun n ↦ (terms n).sum fun q c ↦ c * rhs q (F f))
      atTop (𝓝 0) := tendsto_const_nhds.congr fun n ↦ by
    simp [Finsupp.sum, hblind]
  exact hv (tendsto_nhds_unique (h f) hz)

/-- (5.40), Section 5.6 and Theorem 3(i): construct a shifted weak right solver from the completed
radial solver and positive-width compact perturbations. The paired estimate is only imposed on dense
radial sources, then extended before the Fredholm step. The coefficient identification is only
needed on smooth trial and test jets. The hypotheses on adjoints are for the remainder after
separating off a tested radial term (`Pdiv`); in particular they do not require uniform bounds on
differentiated averages. The radial consistency lemma below treats the radial-only kernel. -/
theorem exists_periodicEnergySolver_of_joinedCompactPaired
    {ι : Type*} {l : Filter ι} [l.NeBot] (hab : a < b)
    (test : J → E →L[ℝ] ℝ) (lhs : Q → E →L[ℝ] ℝ) (rhs : Q → Src →L[ℝ] ℝ)
    (G : Src →L[ℝ] joinedDirichletEnergy test (joinedPhysicalModalTrace hab))
    (hG : ∀ f q, lhs q (G f : E) = rhs q f)
    (L₀ : Core → E →L[ℝ] ℝ) (F₀ : Core → Src →L[ℝ] ℝ)
    (combine : Core → ℕ → Q →₀ ℝ)
    (hL : ∀ v u, Tendsto (fun n ↦ (combine v n).sum fun q c ↦ c * lhs q u) atTop (𝓝 (L₀ v u)))
    (hF : ∀ v f, Tendsto (fun n ↦ (combine v n).sum fun q c ↦ c * rhs q f) atTop (𝓝 (F₀ v f)))
    (B : ι → E →L[ℝ] Src) (hcompact : ∀ i, IsCompactOperator (B i))
    (localPair : Src →L[ℝ] E →L[ℝ] ℝ) (Wf : Src →L[ℝ] Hx)
    (Wu S₀ : Hx →L[ℝ] Hx) (Pi : ι → Hx →L[ℝ] Hx) (hPi : ∀ i, ‖Pi i‖ ≤ 1)
    {c : ℝ} (hc : 0 < c) {Dsrc : Set Src} (hDsrc : Dense Dsrc)
    (hbasic : ∀ i g, g ∈ Dsrc → c * ‖(G g : E)‖ ^ 2 ≤
      shiftedJoinedPairing (ε := ε) localPair Wf Wu (Pi i) S₀ (g + B i (G g)) (G g))
    (Pdiv : ι → Core → E →L[ℝ] ℝ) (Pdiv₀ : Core → E →L[ℝ] ℝ)
    (hdiv : ∀ v, Tendsto (fun i ↦ Pdiv i v) l (𝓝 (Pdiv₀ v)))
    (Prest : Core → E →L[ℝ] ℝ) (Adj : ι → E →L[ℝ] E) (w : Core → E)
    (hAdj : ∀ i v, (F₀ v).comp (B i) - Pdiv i v = innerSL ℝ (Adj i (w v)))
    (hPrest : ∀ v, Prest v = innerSL ℝ (w v)) {C : ℝ} (hAdjC : ∀ i, ‖Adj i‖ ≤ C)
    {D : Set E} (hD : Dense D) (hconv : ∀ u ∈ D, Tendsto (fun i ↦ Adj i u) l (𝓝 u))
    (T : joinedDirichletEnergy test (joinedPhysicalModalTrace hab) →L[ℝ] V)
    (embed : V →L[ℝ] E) (hread : ∀ u, embed (T u) = u.val)
    (F : S₂ →L[ℝ] Src)
    (A : PeriodicEnergyCoefficients I R₀)
    (hA : ∀ p v : Core,
      (L₀ v + (Prest v + Pdiv₀ v)) (embed (periodicDirichletCoreInclusion d R₀ p)) =
        periodicEnergyForm d R₀ A (periodicDirichletCoreInclusion d R₀ p)
          (periodicDirichletCoreInclusion d R₀ v))
    (hsource : ∀ f v, F₀ v (F f) =
      periodicEnergySourceTest d R₀ f (periodicDirichletCoreInclusion d R₀ v)) :
    let K := ‖localPair‖ + |ε| * (‖Wf‖ * (‖S₀‖ * ‖Wu‖))
    ∃ H : S₂ →L[ℝ] V, ‖H‖ ≤ ‖T‖ * (K / c) * ‖F‖ ∧
      ∀ f v, periodicEnergyForm d R₀ A (H f) v = periodicEnergySourceTest d R₀ f v := by
  dsimp only
  set K := ‖localPair‖ + |ε| * (‖Wf‖ * (‖S₀‖ * ‖Wu‖))
  have hK : 0 ≤ K := by positivity
  let W := joinedDirichletEnergy test (joinedPhysicalModalTrace hab)
  let G' : Src →L[ℝ] E := W.subtypeL.comp G
  have hbasic' (i : ι) (g : Src) : c * ‖G' g‖ ^ 2 ≤
      shiftedJoinedPairing (ε := ε) localPair Wf Wu (Pi i) S₀ (g + B i (G' g)) (G' g) := by
    have hcl : IsClosed {f : Src | c * ‖G' f‖ ^ 2 ≤
        shiftedJoinedPairing (ε := ε) localPair Wf Wu (Pi i) S₀ (f + B i (G' f)) (G' f)} :=
      isClosed_le (continuous_const.mul (G'.continuous.norm.pow 2))
        ((continuous_shiftedJoinedPairing localPair Wf Wu (Pi i) S₀).comp
          ((continuous_id.add ((B i).continuous.comp G'.continuous)).prodMk G'.continuous))
    exact closure_minimal (fun f hf ↦ hbasic i f hf) hcl (hDsrc g)
  have hs (i : ι) := exists_compactRegularizedSourceSolver_of_pairing G' (B i) (hcompact i)
    (shiftedJoinedPairing (ε := ε) localPair Wf Wu (Pi i) S₀) hc hK
    (shiftedJoinedPairing_le localPair Wf Wu (Pi i) S₀ (hPi i)) (hbasic' i)
  choose N hN hNb using hs
  let U (f : S₂) (i : ι) : V := T (G (N i (F f)))
  let P (i : ι) (v : Core) : V →L[ℝ] ℝ := (L₀ v + (F₀ v).comp (B i)).comp embed
  have hM : 0 ≤ ‖T‖ * (K / c) * ‖F‖ := by positivity
  refine exists_periodicEnergySolver_of_regularized d R₀ (l := l) A P hM U ?_ ?_ ?_
  · intro f
    exact Eventually.of_forall fun i ↦ calc
      ‖U f i‖ ≤ ‖T‖ * ‖G (N i (F f))‖ := T.le_opNorm _
      _ ≤ ‖T‖ * (K / c * ‖F f‖) := mul_le_mul_of_nonneg_left (hNb i _) (norm_nonneg T)
      _ = (‖T‖ * (K / c)) * ‖F f‖ := (mul_assoc ..).symm
      _ ≤ (‖T‖ * (K / c)) * (‖F‖ * ‖f‖) :=
        mul_le_mul_of_nonneg_left (F.le_opNorm f) (by positivity)
      _ = _ := (mul_assoc ..).symm
  · intro f v
    exact Eventually.of_forall fun i ↦ by
      change L₀ v (embed (U f i)) + F₀ v (B i (embed (U f i))) = _
      rw [show embed (U f i) = (G (N i (F f)) : E) from hread _, ← hsource]
      have hbase (g : Src) : L₀ v (G g) = F₀ v g := by
        apply tendsto_nhds_unique (hL v (G g))
        exact (hF v g).congr fun n ↦
          Finset.sum_congr rfl fun q _ ↦ congrArg (_ * ·) (hG g q).symm
      rw [hbase, ← map_add]
      exact congrArg (F₀ v) (hN i (F f))
  · intro v
    have hlim := tendsto_apply_of_dense_of_norm_le Adj hAdjC hD hconv (w v)
    have hrest : Tendsto (fun i ↦ (F₀ v).comp (B i) - Pdiv i v) l (𝓝 (Prest v)) := by
      simp only [hAdj, hPrest]
      exact ((innerSL ℝ).continuous.tendsto _).comp hlim
    have hsum : Tendsto (fun i ↦ (F₀ v).comp (B i)) l (𝓝 (Prest v + Pdiv₀ v)) := by
      simpa only [sub_add_cancel] using hrest.add (hdiv v)
    have ht : Tendsto (fun i ↦ P i v) l (𝓝 ((L₀ v + (Prest v + Pdiv₀ v)).comp embed)) :=
      tendsto_add_comp_fixed hsum (L₀ v) embed
    have he : (L₀ v + (Prest v + Pdiv₀ v)).comp embed =
        (periodicEnergyForm d R₀ A).flip (periodicDirichletCoreInclusion d R₀ v) := by
      have hd : DenseRange (periodicDirichletCoreInclusion d R₀) :=
        denseRange_periodicDirichletCoreInclusion d R₀
      apply ContinuousLinearMap.ext_on (s := Set.range (periodicDirichletCoreInclusion d R₀))
        ((show Dense (Set.range (periodicDirichletCoreInclusion d R₀)) from hd).mono
          Submodule.subset_span)
      rintro _ ⟨p, rfl⟩
      exact hA p v
    rwa [← he]

end Transfer

section RadialConsistency

open Set

variable {a b S : ℝ}
local notation "Y" => Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure)
local notation "Hs" => JoinedPhysicalShellScalarL2 a b S
local notation "Extend" => shellZeroExtend (V := Y) (Ioc a b) measurableSet_Ioc

private theorem shellLineKernel_translate {Y₀ : Type*} [NormedAddCommGroup Y₀]
    [InnerProductSpace ℝ Y₀] [CompleteSpace Y₀] (τ t : ℝ)
    (u : Lp Y₀ 2 (volume : Measure ℝ)) :
    shellLineTranslate t (shellLineKernel joinedShellKernel integrable_joinedShellKernel τ u) =
      shellLineKernel joinedShellKernel integrable_joinedShellKernel τ (shellLineTranslate t u) := by
  let f := fun v : ℝ ↦ joinedShellKernel v • shellLineTranslate (τ * v) u
  have hf : Integrable f := by
    apply (integrable_norm_iff ?_).mp
    · simpa only [f, norm_smul, LinearIsometry.norm_map] using
        integrable_joinedShellKernel.norm.mul_const ‖u‖
    · exact integrable_joinedShellKernel.aestronglyMeasurable.smul
        ((continuous_shellLineTranslate u).comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  change (shellLineTranslate t).toContinuousLinearMap (∫ v, f v) =
    ∫ v, joinedShellKernel v • shellLineTranslate (τ * v) (shellLineTranslate t u)
  rw [← (shellLineTranslate t).toContinuousLinearMap.integral_comp_comm hf]
  congr 1
  funext v
  change shellLineTranslate t (f v) = _
  rw [show f v = joinedShellKernel v • shellLineTranslate (τ * v) u from rfl, map_smul,
    ← shellLineTranslate_add_apply, ← shellLineTranslate_add_apply, add_comm t]

/-- Section 5.6, consistency on radial tests: the differentiated kernel can be moved onto the
derivative of a test whose zero extension has a strong radial translation derivative. No
artificial-boundary derivative is discarded. -/
theorem joinedShellAverageDeriv_apply_of_hasDerivAt {τ : ℝ} (hτ : τ ≠ 0) (v v' : Hs)
    (hv : HasDerivAt (fun t : ℝ ↦ shellLineTranslate t (Extend v)) (Extend v') 0) :
    joinedShellAverageDeriv a b S τ v = joinedShellAverage a b S τ v' := by
  let R := LpToLpRestrictCLM ℝ Y ℝ (volume : Measure ℝ) 2 (Ioc a b)
  let K := shellLineKernel (V := Y) joinedShellKernel integrable_joinedShellKernel τ
  have h := R.hasFDerivAt.comp_hasDerivAt 0 (K.hasFDerivAt.comp_hasDerivAt 0 hv)
  have he : (fun t : ℝ ↦ R (K (shellLineTranslate t (Extend v)))) =
      (fun t : ℝ ↦ R (shellLineTranslate t (K (Extend v)))) :=
    funext fun t ↦ congrArg R (shellLineKernel_translate τ t (Extend v)).symm
  change HasDerivAt (fun t : ℝ ↦ R (K (shellLineTranslate t (Extend v)))) (R (K (Extend v'))) 0 at h
  rw [he] at h
  exact (hasDerivAt_joinedShellAverage a b S τ hτ v).unique h

private theorem tendsto_joinedShellAverage_apply {y : ℝ → Hs} {z : Hs}
    (hy : Tendsto y (𝓝 0) (𝓝 z)) :
    Tendsto (fun τ ↦ joinedShellAverage a b S τ (y τ)) (𝓝 0) (𝓝 z) := by
  let P := joinedShellAverage a b S
  have hh : Tendsto (fun τ ↦ P τ (y τ - z)) (𝓝 0) (𝓝 0) := by
    apply squeeze_zero_norm (fun τ ↦ ?_) (tendsto_iff_norm_sub_tendsto_zero.mp hy)
    exact ((P τ).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_joinedShellAverage_le a b S τ))
  have hadd := hh.add (tendsto_joinedShellAverage a b S z)
  simpa only [← map_add, sub_add_cancel, zero_add, P] using hadd

/-- Section 5.6 (removal of the smoothing) for the radial part of (5.37): after moving the
differentiated average onto a fixed test, the remaining two averages converge strongly, yielding
dual-norm consistency on the actual flux slot. This treats radial averaging, not the full ball/shell
partition and its torus and rotation averages. -/
theorem tendsto_tested_joinedRadialDivergence {R : ℝ} (P : Hs →L[ℝ] Hs)
    (hP : ∀ x y, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ) (v v' : Hs)
    (hv : HasDerivAt (fun t : ℝ ↦ shellLineTranslate t (Extend v)) (Extend v') 0) :
    Tendsto (fun τ ↦ (innerSL ℝ v).comp
      ((joinedSmoothedDivergence 0 (joinedShellAverage a b S τ) (joinedShellAverageDeriv a b S τ)
        P 0).comp (joinedFluxSlot R a b S))) (𝓝[≠] 0)
      (𝓝 ((innerSL ℝ (-(P v'))).comp (joinedFluxSlot R a b S))) := by
  let K := joinedShellAverage a b S
  let J := joinedFluxSlot R a b S
  have hlim : Tendsto (fun τ ↦ K τ (P (K τ v'))) (𝓝 0) (𝓝 (P v')) :=
    tendsto_joinedShellAverage_apply ((P.continuous.tendsto _).comp (tendsto_joinedShellAverage a b S v'))
  have hcomp := (((ContinuousLinearMap.compL ℝ _ Hs ℝ).flip J).continuous.tendsto
    (innerSL ℝ (-(P v')))).comp ((innerSL ℝ).continuous.continuousAt.tendsto.comp hlim.neg)
  refine (hcomp.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  have hτ' : τ ≠ 0 := hτ
  ext1 u
  change ⟪-(K τ (P (K τ v'))), J u⟫_ℝ =
    ⟪v, joinedSmoothedDivergence 0 (K τ) (joinedShellAverageDeriv a b S τ) P 0 (J u)⟫_ℝ
  have hd := joinedShellAverageDeriv_apply_of_hasDerivAt hτ' v v' hv
  simp only [joinedSmoothedDivergence, zero_smul, add_zero, ContinuousLinearMap.comp_apply]
  rw [inner_neg_left, real_inner_comm (joinedShellAverageDeriv a b S τ (P (K τ (J u)))) v,
    joinedShellAverageDeriv_skew, hd, hP, joinedShellAverage_symm]
  exact congrArg Neg.neg (real_inner_comm (K τ (J u)) (P (K τ v')))

end RadialConsistency

/-- Section 6.5, Theorem 3(i): at a fixed background, changes to the shift and damping parameters
leave the entire Hessian block unchanged, including at the center. The difference has explicit value
and first-jet terms; this does not assert coefficient bounds or extension across the seam. -/
theorem shiftedInteriorNormalizedOperator_sub_eq_lowerOrder {α ε : ℝ}
    (hα : α ≠ 0) (hε : ε ≠ 0) (e : OrthonormalBasis (Fin 3) ℝ Space)
    (G u : ℝ × Space → ℝ) (y : Space) (δ γ δ' γ' : ℝ)
    (hu : ContDiffAt ℝ 2 u (0, similarityToHyperboloid y)) :
    let z : ℝ × Space := (0, similarityToHyperboloid y)
    let p := acousticInteriorCartesianFirst e G z
    let v := acousticInteriorCartesianFirst e u z
    let H := acousticInteriorCartesianSecond e G z
    let K (g : ℝ) : SeedHessianJet 3 := (0, fun i ↦ -g * v.2 i, -2 * g * v.1 + g ^ 2 * u z)
    shiftedInteriorNormalizedOperator α δ γ ε e G u y -
      shiftedInteriorNormalizedOperator α δ' γ' ε e G u y =
        acousticInteriorVariation α δ p (v.1 - γ * u z, v.2) H (K γ) -
          acousticInteriorVariation α δ' p (v.1 - γ' * u z, v.2) H (K γ') := by
  dsimp only
  rw [shiftedInteriorNormalizedOperator_principalPart hα hε e G u y hu (δ := δ) (γ := γ),
    shiftedInteriorNormalizedOperator_principalPart hα hε e G u y hu (δ := δ') (γ := γ')]
  exact add_sub_add_left_eq_sub _ _ _

end NLW
