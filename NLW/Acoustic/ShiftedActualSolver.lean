module

public import NLW.Acoustic.ShiftedPairedSolver

/-! # Shifted periodic solver from the a priori form of (5.40)

Section 5.4, (5.40), Section 5.6 and Section 6.5, Theorem 3(i). The conclusion of
`joined_basic_B_of_integrated_wave_test` is an a priori estimate: energy controlled by the source.
This is weaker than the signed paired inequality `ShiftedPeriodicBasicB`, but it is all that the
Fredholm step and the limit of the smoothing need. This module gives the compact regularized solves
and the equivariant periodic solver from that a priori form. For each smoothing index and source in
the dense set, assume witnesses satisfying the displayed inequalities; no identification with the
actual PDE field, source, energy, or ball pairing is asserted.
-/

public section

open Filter MeasureTheory
open scoped ContDiff InnerProductSpace Topology

namespace NLW

/-- Section 5.6, existence at positive smoothing width, from an a priori estimate: Fredholm on the
source space for `1 + B G`. -/
theorem exists_compactRegularizedSourceSolver_of_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (G : F →L[ℝ] E) (B : E →L[ℝ] F) (hB : IsCompactOperator B) {K : ℝ}
    (hbound : ∀ g, ‖G g‖ ≤ K * ‖g + B (G g)‖) :
    ∃ N : F →L[ℝ] F, (∀ f, N f + B (G (N f)) = f) ∧
      ∀ f, ‖G (N f)‖ ≤ K * ‖f‖ := by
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

/-- The conclusion of `joined_basic_B_of_integrated_wave_test` controls the
radial slot `U` by the source `hx`, given `ε ‖U‖² ≤ E₀` and an absorption
`Cb Sb ≤ s ‖hx‖` of the ball pairing constant. -/
theorem le_of_joinedBasicB_conclusion {ε E₀ k Cb Sb s u h : ℝ} (hε : 0 < ε)
    (hu : 0 ≤ u) (hE : ε * u ^ 2 ≤ E₀) (hS : Cb * Sb ≤ s * h)
    (hB : ε * ((Real.sqrt ε)⁻¹ * Real.sqrt E₀) ≤ (k * h + Cb * Sb) / (1 / 32)) :
    u ≤ 32 * (k + s) / ε * h := by
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  have h1 : ε * ((Real.sqrt ε)⁻¹ * Real.sqrt E₀) = Real.sqrt (ε * E₀) := by
    rw [Real.sqrt_mul hε.le]
    calc ε * ((Real.sqrt ε)⁻¹ * Real.sqrt E₀)
        = (Real.sqrt ε * Real.sqrt ε) * ((Real.sqrt ε)⁻¹ * Real.sqrt E₀) := by
          rw [Real.mul_self_sqrt hε.le]
      _ = Real.sqrt ε * Real.sqrt E₀ := by field_simp
  have h2 : ε * u ≤ Real.sqrt (ε * E₀) := by
    rw [← Real.sqrt_sq (mul_nonneg hε.le hu)]
    apply Real.sqrt_le_sqrt
    calc (ε * u) ^ 2 = ε * (ε * u ^ 2) := by ring
      _ ≤ ε * E₀ := mul_le_mul_of_nonneg_left hE hε.le
  have h3 : (k * h + Cb * Sb) / (1 / 32) = 32 * (k * h + Cb * Sb) := by ring
  rw [h1, h3] at hB
  rw [div_mul_eq_mul_div, le_div_iff₀ hε]
  linarith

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

private theorem tendsto_add_comp_fixed_shiftedActual {ι X Y : Type*} {l : Filter ι}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {p : ι → Y →L[ℝ] ℝ} {p₀ : Y →L[ℝ] ℝ} (hp : Tendsto p l (𝓝 p₀))
    (q : Y →L[ℝ] ℝ) (j : X →L[ℝ] Y) :
    Tendsto (fun i ↦ (q + p i).comp j) l (𝓝 ((q + p₀).comp j)) :=
  (((ContinuousLinearMap.compL ℝ X Y ℝ).flip j).continuous.tendsto (q + p₀)).comp
    (tendsto_const_nhds.add hp)

/-- Sections 5.6 and 6.5: the shifted weak right solver from compact regularizations and a uniform a
priori estimate (the form of (5.40)) imposed only on dense sources. -/
theorem exists_periodicEnergySolver_of_joinedCompactBound
    {ι : Type*} {l : Filter ι} [l.NeBot] (hab : a < b)
    (test : J → E →L[ℝ] ℝ) (lhs : Q → E →L[ℝ] ℝ) (rhs : Q → Src →L[ℝ] ℝ)
    (G : Src →L[ℝ] joinedDirichletEnergy test (joinedPhysicalModalTrace hab))
    (hG : ∀ f q, lhs q (G f : E) = rhs q f)
    (L₀ : Core → E →L[ℝ] ℝ) (F₀ : Core → Src →L[ℝ] ℝ)
    (combine : Core → ℕ → Q →₀ ℝ)
    (hL : ∀ v u, Tendsto (fun n ↦ (combine v n).sum fun q c ↦ c * lhs q u) atTop (𝓝 (L₀ v u)))
    (hF : ∀ v f, Tendsto (fun n ↦ (combine v n).sum fun q c ↦ c * rhs q f) atTop (𝓝 (F₀ v f)))
    (B : ι → E →L[ℝ] Src) (hcompact : ∀ i, IsCompactOperator (B i))
    {K : ℝ} (hK : 0 ≤ K) {Dsrc : Set Src} (hDsrc : Dense Dsrc)
    (hbound : ∀ i g, g ∈ Dsrc → ‖(G g : E)‖ ≤ K * ‖g + B i (G g)‖)
    (Pdiv : ι → Core → E →L[ℝ] ℝ) (Pdiv₀ : Core → E →L[ℝ] ℝ)
    (hdiv : ∀ v, Tendsto (fun i ↦ Pdiv i v) l (𝓝 (Pdiv₀ v)))
    (Prest : Core → E →L[ℝ] ℝ) (Adj : ι → E →L[ℝ] E) (w : Core → E)
    (hAdj : ∀ i v, (F₀ v).comp (B i) - Pdiv i v = innerSL ℝ (Adj i (w v)))
    (hPrest : ∀ v, Prest v = innerSL ℝ (w v)) {C : ℝ} (hAdjC : ∀ i, ‖Adj i‖ ≤ C)
    {D : Set E} (hD : Dense D) (hconv : ∀ u ∈ D, Tendsto (fun i ↦ Adj i u) l (𝓝 u))
    (T : joinedDirichletEnergy test (joinedPhysicalModalTrace hab) →L[ℝ] V)
    (embed : V →L[ℝ] E) (hread : ∀ u, embed (T u) = u.val)
    (F : S₂ →L[ℝ] Src) (A : PeriodicEnergyCoefficients I R₀)
    (hA : ∀ p v : Core,
      (L₀ v + (Prest v + Pdiv₀ v)) (embed (periodicDirichletCoreInclusion d R₀ p)) =
        periodicEnergyForm d R₀ A (periodicDirichletCoreInclusion d R₀ p)
          (periodicDirichletCoreInclusion d R₀ v))
    (hsource : ∀ f v, F₀ v (F f) =
      periodicEnergySourceTest d R₀ f (periodicDirichletCoreInclusion d R₀ v)) :
    ∃ H : S₂ →L[ℝ] V, ‖H‖ ≤ ‖T‖ * K * ‖F‖ ∧
      ∀ f v, periodicEnergyForm d R₀ A (H f) v = periodicEnergySourceTest d R₀ f v := by
  let W := joinedDirichletEnergy test (joinedPhysicalModalTrace hab)
  let G' : Src →L[ℝ] E := W.subtypeL.comp G
  have hbound' (i : ι) (g : Src) : ‖G' g‖ ≤ K * ‖g + B i (G' g)‖ := by
    have hcl : IsClosed {f : Src | ‖G' f‖ ≤ K * ‖f + B i (G' f)‖} :=
      isClosed_le G'.continuous.norm
        (continuous_const.mul (continuous_id.add ((B i).continuous.comp G'.continuous)).norm)
    exact closure_minimal (fun f hf ↦ hbound i f hf) hcl (hDsrc g)
  have hs (i : ι) := exists_compactRegularizedSourceSolver_of_bound G' (B i) (hcompact i)
    (hbound' i)
  choose N hN hNb using hs
  let U (f : S₂) (i : ι) : V := T (G (N i (F f)))
  let P (i : ι) (v : Core) : V →L[ℝ] ℝ := (L₀ v + (F₀ v).comp (B i)).comp embed
  have hM : 0 ≤ ‖T‖ * K * ‖F‖ := by positivity
  refine exists_periodicEnergySolver_of_regularized d R₀ (l := l) A P hM U ?_ ?_ ?_
  · intro f
    exact Eventually.of_forall fun i ↦ calc
      ‖U f i‖ ≤ ‖T‖ * ‖G (N i (F f))‖ := T.le_opNorm _
      _ ≤ ‖T‖ * (K * ‖F f‖) := mul_le_mul_of_nonneg_left (hNb i _) (norm_nonneg T)
      _ = (‖T‖ * K) * ‖F f‖ := (mul_assoc ..).symm
      _ ≤ (‖T‖ * K) * (‖F‖ * ‖f‖) :=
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
      tendsto_add_comp_fixed_shiftedActual hsum (L₀ v) embed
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

/-- (5.40) and Theorem 3(i): the equivariant bounded periodic solver, with (5.40) taken in the exact
form of the conclusion of `joined_basic_B_of_integrated_wave_test`, for every smoothing index and
every dense source. The quantities `U`, `E₀`, `hx`, `Sb` of that conclusion satisfy the displayed
inequalities `‖G g‖ ≤ ρ ‖U‖`, `ε ‖U‖² ≤ E₀`, `‖hx‖ ≤ σ ‖g + B G g‖` and `Cb Sb ≤ s ‖hx‖`. For each
smoothing index and source in the dense set, assume witnesses satisfying the displayed inequalities;
no identification with the actual PDE field, source, energy, or ball pairing is asserted. -/
theorem exists_equivariant_periodicEnergySolver_of_joinedBasicB
    {ι : Type*} {l : Filter ι} [l.NeBot] (hab : a < b)
    (test : J → E →L[ℝ] ℝ) (lhs : Q → E →L[ℝ] ℝ) (rhs : Q → Src →L[ℝ] ℝ)
    (G : Src →L[ℝ] joinedDirichletEnergy test (joinedPhysicalModalTrace hab))
    (hG : ∀ f q, lhs q (G f : E) = rhs q f)
    (L₀ : Core → E →L[ℝ] ℝ) (F₀ : Core → Src →L[ℝ] ℝ)
    (combine : Core → ℕ → Q →₀ ℝ)
    (hL : ∀ v u, Tendsto (fun n ↦ (combine v n).sum fun q c ↦ c * lhs q u) atTop (𝓝 (L₀ v u)))
    (hF : ∀ v f, Tendsto (fun n ↦ (combine v n).sum fun q c ↦ c * rhs q f) atTop (𝓝 (F₀ v f)))
    (B : ι → E →L[ℝ] Src) (hcompact : ∀ i, IsCompactOperator (B i))
    {Dsrc : Set Src} (hDsrc : Dense Dsrc)
    {k Cb s ρ σ : ℝ} (hε : 0 < ε) (hk : 0 ≤ k) (hs : 0 ≤ s) (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (hbasicB : ∀ i g, g ∈ Dsrc → ∃ (U hx : Hx) (E₀ Sb : ℝ),
      ‖(G g : E)‖ ≤ ρ * ‖U‖ ∧ ε * ‖U‖ ^ 2 ≤ E₀ ∧ ‖hx‖ ≤ σ * ‖g + B i (G g)‖ ∧
      Cb * Sb ≤ s * ‖hx‖ ∧
      ε * ((Real.sqrt ε)⁻¹ * Real.sqrt E₀) ≤ (k * ‖hx‖ + Cb * Sb) / (1 / 32))
    (Pdiv : ι → Core → E →L[ℝ] ℝ) (Pdiv₀ : Core → E →L[ℝ] ℝ)
    (hdiv : ∀ v, Tendsto (fun i ↦ Pdiv i v) l (𝓝 (Pdiv₀ v)))
    (Prest : Core → E →L[ℝ] ℝ) (Adj : ι → E →L[ℝ] E) (w : Core → E)
    (hAdj : ∀ i v, (F₀ v).comp (B i) - Pdiv i v = innerSL ℝ (Adj i (w v)))
    (hPrest : ∀ v, Prest v = innerSL ℝ (w v)) {C : ℝ} (hAdjC : ∀ i, ‖Adj i‖ ≤ C)
    {D : Set E} (hD : Dense D) (hconv : ∀ u ∈ D, Tendsto (fun i ↦ Adj i u) l (𝓝 u))
    (T : joinedDirichletEnergy test (joinedPhysicalModalTrace hab) →L[ℝ] V)
    (embed : V →L[ℝ] E) (hread : ∀ u, embed (T u) = u.val)
    (F : S₂ →L[ℝ] Src) (A : PeriodicEnergyCoefficients I R₀)
    (hA : ∀ p v : Core,
      (L₀ v + (Prest v + Pdiv₀ v)) (embed (periodicDirichletCoreInclusion d R₀ p)) =
        periodicEnergyForm d R₀ A (periodicDirichletCoreInclusion d R₀ p)
          (periodicDirichletCoreInclusion d R₀ v))
    (hsource : ∀ f v, F₀ v (F f) =
      periodicEnergySourceTest d R₀ f (periodicDirichletCoreInclusion d R₀ v)) :
    let M := ‖T‖ * (ρ * (32 * (k + s) / ε) * σ) * ‖F‖
    ∃ G₀ : S₂ →L[ℝ] V, ‖G₀‖ ≤ M ∧
      (∀ f v, periodicEnergyForm d R₀ A (G₀ f) v = periodicEnergySourceTest d R₀ f v) ∧
      ∃ Gθ : OuterTorus → S₂ →L[ℝ] V, (∀ θ, ‖Gθ θ‖ ≤ M) ∧
        (∀ θ f v, periodicEnergyForm d R₀ (periodicEnergyCoefficientTranslate R₀ θ A) (Gθ θ f) v =
          periodicEnergySourceTest d R₀ f v) ∧
        ∀ θ f, Gθ θ (periodicEnergySourceTranslate R₀ θ f) =
          periodicDirichletTranslate d R₀ θ (G₀ f) := by
  dsimp only
  have hκ : 0 ≤ 32 * (k + s) / ε := by positivity
  have hbound (i : ι) (g : Src) (hg : g ∈ Dsrc) :
      ‖(G g : E)‖ ≤ ρ * (32 * (k + s) / ε) * σ * ‖g + B i (G g)‖ := by
    obtain ⟨U, hx, E₀, Sb, hGU, hE, hhx, hS, hB⟩ := hbasicB i g hg
    have hU := le_of_joinedBasicB_conclusion hε (norm_nonneg U) hE hS hB
    calc ‖(G g : E)‖ ≤ ρ * ‖U‖ := hGU
      _ ≤ ρ * (32 * (k + s) / ε * ‖hx‖) := mul_le_mul_of_nonneg_left hU hρ
      _ ≤ ρ * (32 * (k + s) / ε * (σ * ‖g + B i (G g)‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhx hκ) hρ
      _ = _ := by ring
  obtain ⟨G₀, hnorm, heq⟩ := exists_periodicEnergySolver_of_joinedCompactBound d R₀ (l := l)
    hab test lhs rhs G hG L₀ F₀ combine hL hF B hcompact (by positivity) hDsrc hbound
    Pdiv Pdiv₀ hdiv Prest Adj w hAdj hPrest hAdjC hD hconv T embed hread F A hA hsource
  choose Gθ hθ heqθ htrans using exists_periodicEnergyTranslatedSolver d R₀ A G₀ heq
  exact ⟨G₀, hnorm, heq, Gθ, fun θ ↦ (hθ θ).trans hnorm, heqθ, htrans⟩

end Transfer

end NLW
