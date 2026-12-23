module

public import NLW.Acoustic.OuterFinalRefs
public import NLW.Acoustic.OuterDampingLaterComparison
import all NLW.Acoustic.OuterExactTime
import NLW.Acoustic.OuterDampingTime
import NLW.Acoustic.OuterFinalJet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The closeness of the exact undamped graph to its references

Section 6.4, Theorem 2. A graph which is close to the comparison functions of the comparison data,
in the sense of `DampingComparisonData.Close`, is close to the references of `OuterFinalRefs`: its
mixed words of length one and two differ from those of the reference by at most `ε ^ 5`. The
reference is the transition reference up to `s = ε² R₀`, then the slow reference between the packets
and the chart references on the disks about the packets.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Cover" => Angles × ℝ × Space
local notation "MixedLetter" => AcousticMixedLetter
local notation "Phys" => AcousticPhysicalSectionPoint

/-- The words of `U - G` from those of `U - ref` and `ref - G`, with the rotations divided by `ε J`. -/
private theorem words_trans {ε J : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1 / 3000) {U ref G : Phys → ℝ} (hU : ContDiff ℝ 2 U) (href : ContDiff ℝ 2 ref)
    (hG : ContDiff ℝ 2 G) {q : List MixedLetter} (hq : q.length ≤ 2) {z : Phys}
    (h₁ : ‖dampingAmbientWord J (fun x ↦ U x - ref x) q z‖ ≤ ε ^ 37) (h₂ : ‖dampingAmbientWord J (fun x ↦ ref x - G x) q z‖ ≤ ε ^ 8) :
    ‖dampingAmbientWord (ε * J) (fun x ↦ U x - G x) q z‖ ≤ ε ^ 5 := by
  have hε₂ : ε ≤ 1 := hε₁.trans (by norm_num)
  have h₃ : ‖dampingAmbientWord J (fun x ↦ U x - G x) q z‖ ≤ 2 * ε ^ 8 := by
    rw [congrFun (dampingAmbientWord_sub J hU href q hq) z] at h₁
    rw [congrFun (dampingAmbientWord_sub J href hG q hq) z] at h₂
    rw [congrFun (dampingAmbientWord_sub J hU hG q hq) z]
    have h₄ : ε ^ 37 ≤ ε ^ 8 := pow_le_pow_of_le_one hε.le hε₂ (by norm_num)
    exact (norm_sub_le_norm_sub_add_norm_sub _ (dampingAmbientWord J ref q z) _).trans (by linarith only [h₁, h₂, h₄])
  refine (outerFinal_word_rescale_le hε hε₂ (hU.sub hG) hq h₃).trans ?_
  have h₅ : (ε ^ 2)⁻¹ * (2 * ε ^ 8) = 2 * ε * ε ^ 5 := by field_simp
  rw [h₅]
  exact mul_le_of_le_one_left (by positivity) (by linarith only [hε₁])

private theorem transition_rate {ε : ℝ} {height : Phys → ℝ} (hh : ContDiff ℝ ∞ height) (r : ℝ) (z : Angles × Space) :
    fderiv ℝ (outerExactTransitionHeight ε height) (r, z) (1, (0, 0), 0) = ε ^ 2 * fderiv ℝ height (ε ^ 2 * r, z) (1, (0, 0), 0) := by
  rw [fderiv_outerExactTransitionHeight ε hh]
  have h : ((ε ^ 2 * (1 : ℝ), ((0 : Angles), (0 : Space))) : Phys) = ε ^ 2 • ((1 : ℝ), ((0 : Angles), (0 : Space))) := by
    refine Prod.ext rfl ?_
    change ((0 : Angles), (0 : Space)) = ε ^ 2 • ((0 : Angles), (0 : Space))
    rw [show ((0 : Angles), (0 : Space)) = 0 from rfl, smul_zero]
  exact (congrArg _ h).trans (map_smul _ _ _)

/-- **The closeness of the exact undamped graph to its references.** For an index `u` with `ε ≤ 1 / 3000`, let `R` be the references `OuterFinalRefs` of order `M`, and let `Tc` be comparison data
with the same generator radius, the same height and the transition reference of the layer, for `R₀ = outerChartStart n < R₁`. Assumed are: the comparison bounds of the two comparison functions of `Tc` with the exponent `p` of `Tc` and with
residuals at most `ε ^ (4 p + 40)`; that the outgoing comparison function differs from the slow reference over the slow set, and from the chart references over the supports of the cutoffs, by at most `ε ^ 8` in the
words of length one and two; that the tangential words of the height of length one and two are at most `ε ^ (-p)`; and that the rate of the height is within `1 / 2` of `-1`. Then every graph `U` with two
derivatives which is close to `Tc` in the sense of `DampingComparisonData.Close` satisfies `OuterFinalClose`. -/
theorem SeedTaperHistory.outerFinal_close_of_data {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ} (H : SeedTaperHistory hN hΛ aStar d r)
    {T : SeedTaperTraces H.family.atlas} {J₀ n : ℕ} (D : OuterChartLayer T J₀ n) {I : H.OuterChartPackets → OuterChartInput}
    {ℓ K C₁ Rs C₀ Γ J : ℝ} {m' M q₁ : ℕ} {u : H.Index} (hu : H.family.atlas.eps u ≤ D.ε₀) (hε₁ : u.eps ≤ 1 / 3000) {height Gs : Phys → ℝ}
    {Gl : Fin (H.packet u).count → Phys → ℝ} (R : H.OuterFinalRefs D I ℓ K C₁ Rs C₀ Γ m' M q₁ u J height Gs Gl)
    {n₀ m p N₁ N₂ N₃ : ℕ} {pole : Fin n₀ → UnitSphere} {ρ : Fin n₀ → Space → UnitSphere} (hnet : OuterExactNet pole ρ)
    {A₁ A₂ μ₁ μ₂ M₁ R₁ Hg α L Kc low cb Cb A : ℝ} {Ω : Angles} {S : Cover → ℝ}
    (Tc : DampingLaterComparisonData pole ρ m p N₁ N₂ N₃ A₁ A₂ μ₁ μ₂ M₁ (outerChartStart n) R₁ Hg u.eps α L Kc low cb Cb A Ω S)
    (hTJ : Tc.J = J) (hTh : Tc.height = height) (hTr : Tc.ref₁ = H.seedInnerReference D.small D.good ⟨u, hu⟩) (hR₁ : outerChartStart n < R₁)
    {k₁ k₂ : ℕ} {B₁ B₂ lam₁ tau₁ w₁ σ₁ c₁ s₁ E₁ lam₂ tau₂ w₂ σ₂ c₂ s₂ E₂ : ℝ} {g₁ g₂ : ℝ → ℝ}
    (hcmp₁ : OuterExactComparison .transition k₁ B₁ g₁ lam₁ tau₁ w₁ p σ₁ u.eps α L J Ω (outerExactTransitionHeight u.eps height) Tc.ref₁ Tc.a R₁ c₁ s₁ E₁ pole ρ)
    (hc₁ : u.eps ^ p ≤ c₁) (hσ₁ : σ₁ ≤ u.eps ^ (4 * p + 40))
    (hcmp₂ : OuterExactComparison .outgoing k₂ B₂ g₂ lam₂ tau₂ w₂ p σ₂ u.eps α L J Ω height Tc.ref₂ (u.eps ^ 2 * outerChartStart n) (3 / 2) c₂ s₂ E₂ pole ρ)
    (hc₂ : u.eps ^ p ≤ c₂) (hσ₂ : σ₂ ≤ u.eps ^ (4 * p + 40))
    (hslow : ∀ y ∈ outerExactSlowSet (u.eps * J) (d / 6) (H.packet u).outerFinalCenter, ∀ t ∈ Icc (u.eps ^ 2 * outerChartStart n) (3 / 2), ∀ (θ : Angles)
      (v : List MixedLetter), v.length ≤ 2 → ‖dampingAmbientWord J (fun x ↦ Tc.ref₂ x - Gs x) v (height (t, (θ, (y : Space))), (θ, (y : Space)))‖ ≤ u.eps ^ 8)
    (hchart : ∀ (k : (H.packet u).OuterFinalIndex) (y : UnitSphere), (y : Space) ∈ tsupport (outerExactPartition (u.eps * J) (d / 6) (H.packet u).outerFinalCenter (some k)) →
      ∀ t ∈ Icc (u.eps ^ 2 * outerChartStart n) (3 / 2), ∀ (θ : Angles) (v : List MixedLetter), v.length ≤ 2 →
        ‖dampingAmbientWord J (fun x ↦ Tc.ref₂ x - Gl k.1 x) v (height (t, (θ, (y : Space))), (θ, (y : Space)))‖ ≤ u.eps ^ 8)
    (hword₁ : ∀ r ∈ Ioo Tc.a R₁, ∀ (θ : Angles) (y : UnitSphere) (v : List MixedLetter), OuterExactTangential v → 0 < v.length → v.length ≤ 2 →
      |dampingAmbientWord J (outerExactTransitionHeight u.eps height) v (r, (θ, (y : Space)))| ≤ (u.eps ^ p)⁻¹)
    (hword₂ : ∀ t ∈ Ioo (u.eps ^ 2 * outerChartStart n) (3 / 2), ∀ (θ : Angles) (y : UnitSphere) (v : List MixedLetter), 0 < v.length → v.length ≤ 2 →
      |dampingAmbientWord J height v (t, (θ, (y : Space)))| ≤ (u.eps ^ p)⁻¹)
    (hrate : ∀ t ∈ Ioo (u.eps ^ 2 * Tc.a) (3 / 2), ∀ (θ : Angles) (y : UnitSphere), |fderiv ℝ height (t, (θ, (y : Space))) (1, (0, 0), 0) + 1| ≤ 1 / 2)
    {U : Phys → ℝ} (hU : ContDiff ℝ 2 U) (hclose : Tc.toDampingComparisonData.Close U) :
    H.OuterFinalClose D u hu Tc.s₀ height Gs Gl U := by
  subst hTJ
  subst hTh
  have hε := u.eps_pos
  have hε₂ : u.eps ≤ 1 := hε₁.trans (by norm_num)
  have hε2 : 0 < u.eps ^ 2 := pow_pos hε 2
  have hr₀ : 0 < u.radius := zero_lt_one.trans_le (H.packet u).radius_ge_one
  have hJ : Tc.J ≠ 0 := fun h ↦ by
    have h₁ := R.radius
    rw [h, mul_zero] at h₁
    exact hr₀.ne h₁
  obtain ⟨W, ⟨G₁, G₂, V₁, V₂, R₂, b₁, b₂, j₁, j₂, hR₂, hb₁, hb₂, hj₁, hj₂, hS₁, hS₂, hP₁, hP₂, hG₁, hG₂⟩, hW⟩ := hclose
  have hanti (θ : Angles) (y : UnitSphere) : StrictAnti fun t : ℝ ↦ Tc.height (t, (θ, (y : Space))) :=
    strictAnti_damping_height R.height_smooth R.height_rate (θ, (y : Space))
  have hs₀ := Tc.slab_start
  -- The graph is the profile of the solution near the points of the graphs.
  have hnear (t : ℝ) (ht : Tc.s₀ ≤ t) (θ : Angles) (y : UnitSphere) (hκ : -(1 / 4 : ℝ) ≤ Tc.height (t, (θ, (y : Space)))) :
      ∀ᶠ q in 𝓝 ((Tc.height (t, (θ, (y : Space))), (θ, (y : Space))) : Phys), ‖q.2.2‖ = 1 → U q = W q := by
    obtain ⟨-, -, -, h⟩ := hW θ y _ hκ ((hanti θ y).antitone ht)
    exact h
  have hrate' (t : ℝ) (ht : t ∈ Ioo (u.eps ^ 2 * Tc.a) (3 / 2)) (θ : Angles) (y : UnitSphere) :
      1 / 2 ≤ |fderiv ℝ Tc.height (t, (θ, (y : Space))) (1, (0, 0), 0)| := by
    have h₁ := (abs_le.mp (hrate t ht θ y)).2
    rw [abs_of_neg (by linarith only [h₁])]
    linarith only [h₁]
  have href₁ : ContDiff ℝ ∞ Tc.ref₁ := hcmp₁.reference_smooth
  have href₂ : ContDiff ℝ 2 Tc.ref₂ := hcmp₂.reference_smooth.of_le (by simp)
  -- The jets after the transition.
  have hjet (t : ℝ) (ht : t ∈ Ioo (u.eps ^ 2 * outerChartStart n) (3 / 2)) (θ : Angles) (y : UnitSphere)
      (hκ : -(1 / 4 : ℝ) ≤ Tc.height (t, (θ, (y : Space)))) (q : List MixedLetter) (hq₀ : 0 < q.length) (hq : q.length ≤ 2) :
      ‖dampingAmbientWord Tc.J (fun z ↦ U z - Tc.ref₂ z) q (Tc.height (t, (θ, (y : Space))), (θ, (y : Space)))‖ ≤ u.eps ^ 37 := by
    have h₁ : u.eps ^ 2 * Tc.a₂ ≤ u.eps ^ 2 * outerChartStart n := mul_le_mul_of_nonneg_left Tc.exact_le hε2.le
    have h₂ : Tc.s₀ ≤ t := (hs₀.2.le.trans h₁).trans ht.1.le
    refine hS₂.outerFinal_jet_close (by omega) hb₂ hcmp₂ hnet hε hε₁ hJ hc₂ hσ₂ ht ht θ y (hG₂ t (Ioo_subset_Icc_self ht)) hP₂ hU
      (hnear t h₂ θ y hκ) ?_ (fun v _ hv₀ hv ↦ hword₂ t ht θ y v hv₀ hv) q hq₀ hq
    have h₃ := hrate' t ⟨hs₀.1.trans_le h₂, ht.2⟩ θ y
    have h₄ : u.eps ^ 2 ≤ 1 := pow_le_one₀ hε.le hε₂
    linarith only [h₃, h₄]
  refine ⟨fun θ y κ hκ hκ' ↦ ?_, fun t ht θ y hκ ↦ ?_, fun t ht θ y hy hκ ↦ ?_, fun t ht θ y k hy hκ ↦ ?_⟩
  · obtain ⟨t, ht, h, -⟩ := hW θ y κ hκ hκ'
    exact ⟨t, ht, h⟩
  · -- The transition, in the parameter `r = t / ε²`.
    rw [← hTr]
    refine ⟨(href₁.of_le (by simp)).contDiffAt, fun q hq₀ hq ↦ ?_⟩
    have hrt : u.eps ^ 2 * (t / u.eps ^ 2) = t := mul_div_cancel₀ _ hε2.ne'
    have h₁ : Tc.a < t / u.eps ^ 2 := by
      rw [lt_div_iff₀ hε2, mul_comm]
      exact hs₀.1.trans_le ht.1
    have h₂ : t / u.eps ^ 2 ≤ outerChartStart n := by
      rw [div_le_iff₀ hε2, mul_comm]
      exact ht.2
    have hrI : t / u.eps ^ 2 ∈ Ioo Tc.a R₁ := ⟨h₁, h₂.trans_lt hR₁⟩
    have hrI' : t / u.eps ^ 2 ∈ Ioo Tc.a R₂ := ⟨h₁, h₂.trans_lt hR₂⟩
    have hval (θ : Angles) (y : UnitSphere) : outerExactTransitionHeight u.eps Tc.height (t / u.eps ^ 2, (θ, (y : Space))) =
        Tc.height (t, (θ, (y : Space))) := congrArg (fun s : ℝ ↦ Tc.height (s, (θ, (y : Space)))) hrt
    have ht₃ : t < 3 / 2 := by
      by_contra! h
      have h₃ := (hanti θ y).antitone h
      have h₄ := Tc.height_stop θ y
      linarith only [h₃, h₄, hκ]
    have h₅ := hS₁.outerFinal_jet_close (graph := U) (by omega) hb₁ hcmp₁ hnet hε hε₁ hJ hc₁ hσ₁ hrI hrI' θ y (hG₁ _ (Ioo_subset_Icc_self hrI')) hP₁ hU
      (by rw [hval]; exact hnear t ht.1 θ y hκ) (by
        rw [transition_rate R.height_smooth, hrt, abs_mul, abs_of_pos hε2]
        have h₃ := mul_le_mul_of_nonneg_left (hrate' t ⟨hs₀.1.trans_le ht.1, ht₃⟩ θ y) hε2.le
        linarith only [h₃]) (hword₁ _ hrI θ y) q hq₀ hq
    rw [hval] at h₅
    rw [← R.radius]
    refine (outerFinal_word_rescale_le hε hε₂ (hU.sub (href₁.of_le (by simp))) hq h₅).trans ?_
    have h₆ : (u.eps ^ 2)⁻¹ * u.eps ^ 37 = u.eps ^ 35 := by field_simp
    rw [h₆]
    exact pow_le_pow_of_le_one hε.le hε₂ (by norm_num)
  · have hGs : ContDiff ℝ 2 Gs := R.slow.smooth.of_le (by exact_mod_cast (by omega : 2 ≤ M + 4))
    refine ⟨hGs.contDiffAt, fun q hq₀ hq ↦ ?_⟩
    rw [← R.radius]
    exact words_trans hε hε₁ hU href₂ hGs hq (hjet t ht θ y hκ q hq₀ hq) (hslow y (by rw [R.radius]; exact hy) t (Ioo_subset_Icc_self ht) θ q hq)
  · have hGl : ContDiff ℝ 2 (Gl k.1) := by
      obtain ⟨-, -, -, -, -, -, -, -, -, g, -, -, -, hg, -, -, h⟩ := R.chart k.1
      rw [h]
      exact (hg.comp (ContinuousLinearMap.contDiff _)).of_le (by simp)
    refine ⟨hGl.contDiffAt, fun q hq₀ hq ↦ ?_⟩
    have h := words_trans hε hε₁ hU href₂ hGl hq (hjet t ht θ y hκ q hq₀ hq) (hchart k y (by rw [R.radius]; exact hy) t (Ioo_subset_Icc_self ht) θ q hq)
    rwa [R.radius] at h

end NLW
