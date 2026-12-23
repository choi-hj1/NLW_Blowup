module

public import NLW.Acoustic.FinitePhysicalSlabAgreement
public import NLW.Acoustic.BaseFamilyOuterFlux
import all NLW.Acoustic.FinitePhysicalSlabAgreement
import all NLW.Acoustic.FinitePhysicalOutgoingCap
import all NLW.Acoustic.FiniteNonlinearLocalSolution
import all NLW.Acoustic.FiniteNonlinearOverlap
import all NLW.Acoustic.FiniteNonlinearTrace

/-! # Finite propagation through the transition

Section 6.3, the layer. On the tilted graphs `κ = B(ε² r)`, `-M₁ log (1 / ε) ≤ r ≤ R₀`, the time
matrix is bounded below by a constant, so signals travel with bounded speed in the evolution
parameter `r`. Two cap evolutions with the same data and the same physical background agree on caps
which shrink with this constant speed. The principal bounds are those of
`FiniteAcousticOutgoingSlowPrincipalBounds`, read at a constant `s₀ > 0` in place of the evolution
parameter: only `s₀ / 3 ≤ A'` is used, and no lower bound by the evolution parameter, which is
negative on part of the interval. The speed is `outgoingReachSpeed K ε s₀`, in generator units. It
is of order `ε⁻¹` for `K = K₀ / ε` with fixed `K₀ ≥ max (16, 3 C)` and fixed `s₀`; the hypotheses
also allow larger `K`. The statements hold in both normalizations.
-/

public section

namespace NLW

open Set Metric
open scoped ContDiff Matrix

local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ

/-- Section 6.3: agreement of two cap evolutions on a cap which shrinks with the constant speed
`outgoingReachSpeed K ε s₀`, from the initial time `a`. -/
theorem FiniteAcousticPatchEvolution.outerExact_eq_on_constant_speed_ball
    {mode : FiniteGraphNormalization} {ε α ℓ δ γ J a s₀ K C b r ρ : ℝ}
    {Ω : ℝ × ℝ} {k : ℕ} (hε : 0 < ε) (hJ : 0 < J) (hk : 1 ≤ k)
    (hs₀ : 0 < s₀) (hC : 0 ≤ C) (hK : 16 ≤ ε * K) (hKC : 3 * C ≤ ε * K)
    (hab : a ≤ b) (hr : 0 < r) (hrρ : r < ρ) (y : UnitSphere)
    (A B : FiniteAcousticPatchEvolution mode (ne_of_gt hε) α ℓ δ γ J Ω a k)
    (hA : b ≤ A.stop) (hB : b ≤ B.stop)
    (hball : ball y (ρ / J) ⊆ A.region ∩ B.region)
    (hinit : ∀ x : X, x.2 ∈ A.region → x.2 ∈ B.region → A.initial x = B.initial x)
    (hframe : ∀ t ∈ Icc a b, ∀ x : X, x.2 ∈ A.region → x.2 ∈ B.region →
      ∀ z : Vec, ∃ O : Matrix (Fin 2) (Fin 2) ℝ, Oᵀ * O = 1 ∧
        (A.background t x, z) = finiteAcousticPointChangeFrame O (B.background t x, z))
    (hprincipal : ∀ t ∈ Ioo a b, ∀ x : X, x.2 ∈ A.region →
      FiniteAcousticOutgoingSlowPrincipalBounds mode ε α ℓ γ C s₀ (A.background t x, A.words [] t x))
    (hreach : outgoingReachSpeed K ε s₀ * (b - a) ≤ r) :
    ∀ t ∈ Icc a b, ∀ x : X,
      x.2 ∈ ball y ((r - outgoingReachSpeed K ε s₀ * (t - a)) / J) →
        A.words [] t x = B.words [] t x := by
  have hK₀ : 0 ≤ K := (pos_of_mul_pos_right ((by norm_num : (0 : ℝ) < 16).trans_le hK) hε.le).le
  set v := outgoingReachSpeed K ε s₀ with hv
  have hv₀ : 0 ≤ v := by
    rw [hv]
    unfold outgoingReachSpeed
    positivity
  have hd (t : ℝ) (ht : t ∈ Icc a b) : 0 ≤ v * (t - a) ∧ v * (t - a) ≤ r :=
    ⟨mul_nonneg hv₀ (sub_nonneg.mpr ht.1),
      (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) hv₀).trans hreach⟩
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
  have h := finiteAcousticLocalEvolution_eq_on_shrinking_physical_cap_variableSpeed
    mode (ne_of_gt hε) α ℓ δ γ J Ω hJ hab A.margin_pos hr hrad y hk hAc
    (fun j => (hBxc j).continuousOn) (fun t _ j => hBx t j) hAe hBe
    (fun t ht x hx => by
      obtain ⟨O, hO, he⟩ := hframe t ht x (hnear x hx).1 (hnear x hx).2 (B.words [] t x)
      exact finiteAcousticPoint_overlap_compatible_of_frame hO mode ε α ℓ δ γ
        ((hBe.2.2.2.2 t ht).2 x).1 he)
    (fun t => v * (t - a)) (fun _ => v) (by simp) hd
    (fun t _ => by
      simpa only [mul_one, id_eq] using ((hasDerivAt_id t).sub_const a).const_mul v)
    ?_ (fun x hx => hinit x (hnear x hx).1 (hnear x hx).2)
  · intro t ht x hx
    exact h t ht x ((chordSq_lt_iff_mem_ball y x
      (div_nonneg (sub_nonneg.mpr (hd t ht).2) hJ.le)).mpr hx)
  · intro t ht x
    dsimp only
    intro hx ξ hphase hξ z
    have htcc := Ioo_subset_Icc_self ht
    let rr := (r - v * (t - a)) / J
    have hrr : 0 ≤ rr := div_nonneg (sub_nonneg.mpr (hd t htcc).2) hJ.le
    have hrad' : 0 ≤ 2 * rr / J := div_nonneg (mul_nonneg zero_le_two hrr) hJ.le
    have hle : rr ≤ ρ / J := div_le_div_of_nonneg_right
      ((sub_le_self r (hd t htcc).1).trans hrρ.le) hJ.le
    have hxA := (hnear x (hx.trans_le ((sq_le_sq₀ hrr hρJ.le).mpr hle))).1
    let p : C(X, FiniteAcousticPoint) := (A.background t).prodMk (A.words [] t)
    have hp (y : X) : p y ∈ finiteAcousticPointDomain mode ε α ℓ γ :=
      ((hAe.2.2.2.2 t htcc).2 y).1
    obtain ⟨hA', hb, hsymm, hnonneg, hang, hT⟩ := hprincipal t ht x hxA
    let Ct := finiteAcousticSectionCoefficientsOfPoint mode (ne_of_gt hε) α ℓ δ γ p
    change 0 ≤ z ⬝ᵥ (Matrix.of ((2 * rr / J * v) • Ct.1 x +
      ∑ j, ξ j • finiteAcousticGeneratorFlux Ω Ct.2.1 j x) *ᵥ z)
    rw [section_mass_add_generator_flux mode (ne_of_gt hε) α ℓ δ γ p hp x Ω ξ hphase]
    exact finite_graph_potential_mass_add_generator_flux_nonneg_slow s₀ ε (mode.eta ε) _
      (mode.b ε (p x).speed) (2 * rr / J) C K _ _ hsymm hnonneg hang hT hs₀ hA' hε hrad' hC hb hK
      hKC z Ω ξ hphase hξ

/-- Section 6.3: agreement at a point requires only a ball about it in the physical overlap, wider
than the distance travelled since the start. -/
theorem FiniteAcousticPatchEvolution.outerExact_eq_at_of_constant_speed
    {mode : FiniteGraphNormalization} {ε α ℓ δ γ J a s₀ K C b : ℝ}
    {Ω : ℝ × ℝ} {k : ℕ} (hε : 0 < ε) (hJ : 0 < J) (hk : 1 ≤ k)
    (hs₀ : 0 < s₀) (hC : 0 ≤ C) (hK : 16 ≤ ε * K) (hKC : 3 * C ≤ ε * K)
    (A B : FiniteAcousticPatchEvolution mode (ne_of_gt hε) α ℓ δ γ J Ω a k)
    (hA : b ≤ A.stop) (hB : b ≤ B.stop)
    (hinit : ∀ x : X, x.2 ∈ A.region → x.2 ∈ B.region → A.initial x = B.initial x)
    (hframe : ∀ t ∈ Icc a b, ∀ x : X, x.2 ∈ A.region → x.2 ∈ B.region →
      ∀ z : Vec, ∃ O : Matrix (Fin 2) (Fin 2) ℝ, Oᵀ * O = 1 ∧
        (A.background t x, z) = finiteAcousticPointChangeFrame O (B.background t x, z))
    (hprincipal : ∀ t ∈ Ioo a b, ∀ x : X, x.2 ∈ A.region →
      FiniteAcousticOutgoingSlowPrincipalBounds mode ε α ℓ γ C s₀ (A.background t x, A.words [] t x))
    {t : ℝ} (ht : t ∈ Icc a b) (x : X) {ρ : ℝ}
    (hρ : outgoingReachSpeed K ε s₀ * (t - a) < ρ)
    (hball : ball x.2 (ρ / J) ⊆ A.region ∩ B.region) :
    A.words [] t x = B.words [] t x := by
  let d := outgoingReachSpeed K ε s₀ * (t - a)
  let r := (d + ρ) / 2
  have hK₀ : 0 ≤ K := (pos_of_mul_pos_right ((by norm_num : (0 : ℝ) < 16).trans_le hK) hε.le).le
  have hd : 0 ≤ d := by
    have hv : 0 ≤ outgoingReachSpeed K ε s₀ := by
      unfold outgoingReachSpeed
      positivity
    exact mul_nonneg hv (sub_nonneg.mpr ht.1)
  have hdr : d < r := by dsimp [r]; linarith only [show d < ρ from hρ]
  have hrρ : r < ρ := by dsimp [r]; linarith only [show d < ρ from hρ]
  exact A.outerExact_eq_on_constant_speed_ball hε hJ hk hs₀ hC hK hKC ht.1 (hd.trans_lt hdr)
    hrρ x.2 B (ht.2.trans hA) (ht.2.trans hB) hball hinit
    (fun s hs => hframe s ⟨hs.1, hs.2.trans ht.2⟩)
    (fun s hs => hprincipal s ⟨hs.1, hs.2.trans_le ht.2⟩) hdr.le
    t ⟨ht.1, le_rfl⟩ x (mem_ball_self (div_pos (sub_pos.mpr hdr) hJ))

end NLW
