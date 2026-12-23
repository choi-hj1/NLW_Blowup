module

public import NLW.Acoustic.SeedTaperTraceMean
public import NLW.Acoustic.SeedTaperNear
import NLW.Angular.TiltStability
import NLW.Radial.CutScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The mean residual on the graphs of the shifted potential

Section 3.4, proof of Lemma 3.10. The model residual of the inward potential with the shifted
velocity has on the moving graphs, at the layer parameter zero, the angular mean `ε² κ₀` up to a
multiple of `ε³`. This holds for `d > 0`, `L₀ > 0`, `κ₀ ≥ 0`, small `ε`, a large enough stage of the
history and traces with this potential and the outgoing primitive of the history.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Plane" => Fin 3 × Fin 3

/-- Comparison of an angular mean with a constant multiple of one minus a function of
mean zero. -/
private theorem abs_mean_sub_le {K : Type*} {W : SeedTaperWindow K} {F Z : K → Lift → ℝ}
    (hF : SeedTaperReg W F) (hZ : SeedTaperReg W Z) {k : K} {q : Lift} (hq : q ∈ W.dom k)
    (hZm : seedTaperMean Z k q = 0) {a b : ℝ}
    (hpt : ∀ α : Angles, |F k (q.1, α) - a * (1 - Z k (q.1, α))| ≤ b) :
    |seedTaperMean F k q - a| ≤ b := by
  have hfc := hF.continuous_angles hq
  have hZc := hZ.continuous_angles hq
  have hgc : Continuous fun α : Angles ↦ a * (1 - Z k (q.1, α)) :=
    continuous_const.mul (continuous_const.sub hZc)
  have hgm : angularMean (fun α : Angles ↦ a * (1 - Z k (q.1, α))) = a := by
    have h4 : angularMean (fun α : Angles ↦ Z k (q.1, α)) = 0 := hZm
    rw [angularMean_const_mul, angularMean_sub continuous_const hZc, h4, angularMean_const,
      sub_zero, mul_one]
  have h1 : seedTaperMean F k q - a =
      angularMean fun α : Angles ↦ F k (q.1, α) - a * (1 - Z k (q.1, α)) := by
    rw [angularMean_sub hfc hgc, hgm]
    rfl
  rw [h1]
  refine (abs_angularMean_le (hfc.sub hgc)).trans ?_
  exact (angularMean_mono (hfc.sub hgc).abs continuous_const hpt).trans_eq (angularMean_const _)

section Bounds

variable {ι K : Type*} {S : SeedTaperAtlas ι K} {hi ε₀ : ℝ} {M : ℝ} {hM : 0 < M} {hhi : 0 < hi}
  {hε₀ : ε₀ < 1}

/-- Functions of the class on the logarithmic interval are bounded at the layer
parameter zero. -/
theorem SeedTaperClass.exists_abs_zero_le
    {F : {k // S.eps (S.base k) ≤ ε₀} → Lift → ℝ}
    (hF : SeedTaperClass (S.layer M hi ε₀ hM hhi hε₀).toSeedTaperWindow F) :
    ∃ B ≥ (0 : ℝ), ∀ k, ∀ y ∈ S.disk k.1, ∀ α : Angles, |F k ((0, y), α)| ≤ B := by
  obtain ⟨C, hC, b, h⟩ := (hF 0).exists_abs_le
  refine ⟨C * (1 + hi) ^ b, by positivity, fun k y hy α ↦ ?_⟩
  have h1 := h k ((0, y), α) ⟨⟨⟨((S.layer M hi ε₀ hM hhi hε₀).lo_lt k).trans
    (by norm_num), hhi⟩, hy⟩, mem_univ _⟩
  change _ ≤ C * (1 + hi - 0) ^ b at h1
  rwa [sub_zero] at h1

end Bounds

namespace SeedTaperGraph

variable {ι K : Type*} {A : SeedTaperAtlas ι K} {C : SeedTaperCoeff A} (g : SeedTaperGraph C)

/-- The model residual of the inward potential on the graphs is a regular function. -/
theorem model_reg (ht : SeedTaperReg A.toSeedTaperWindow g.inwardTrace) (L : ι → ℝ) :
    SeedTaperReg A.toSeedTaperWindow fun k q ↦ A.model L g.inward k (g.map k q) := by
  have hcst (c : K → ℝ) : SeedTaperReg A.toSeedTaperWindow fun k _ ↦ c k :=
    ⟨fun _ ↦ contDiffOn_const, fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩
  have hc := SeedTaperAtlas.Good.const A
  have he := SeedTaperAtlas.Good.eps A
  have key {F : K → Lift → ℝ} (hF : SeedTaperReg A.toSeedTaperWindow F) (a : Plane) :
      SeedTaperReg A.toSeedTaperWindow (A.rot a F) := by
    have hf := A.frame_class a
    exact (((hcst fun k ↦ A.eps (A.base k)).mul ((hf.1.reg.mul (hF.dir _)).add
      (hf.2.reg.mul (hF.dir _)))).add ((hcst fun _ ↦ A.shear).mul
        ((hf.1.reg.mul (hF.dir _)).add (hf.2.reg.mul (hF.dir _))))).congr fun k q _ ↦
          A.rot_eq a F k q
  have hsum : SeedTaperReg A.toSeedTaperWindow fun k q ↦
      ∑ a, A.rot a (A.rot a g.inwardTrace) k q :=
    ⟨fun k ↦ ContDiffOn.sum fun a _ ↦ (key (key ht a) a).smooth k,
      fun k z hz t s ↦ Finset.sum_congr rfl fun a _ ↦ (key (key ht a) a).per₁ k z hz t s,
      fun k z hz t s ↦ Finset.sum_congr rfl fun a _ ↦ (key (key ht a) a).per₂ k z hz t s⟩
  have hv := C.velocity_good
  have hgap : A.Good C.gap := ⟨C.gap_prop.cls, C.gap_global⟩
  have h1 : A.Good fun k q ↦ seedTaperDir (seedTaperTimeDir A.time) C.velocity k q +
      -1 * (A.eps (A.base k) * (A.eps (A.base k) * ((C.gap k q + A.eps (A.base k) * C.tilt k q) *
        (-1 + C.charge k q + A.eps (A.base k) * C.slope k q)))) +
      (1 + A.eps (A.base k) * C.velocity k q) * (C.charge k q +
        A.eps (A.base k) * C.curvature k q) +
      -(1 / 2) * (A.eps (A.base k) * (1 / 2 * ∑ a, C.transport a k q * A.rot a C.velocity k q)) :=
    ((hv.dirT.add ((hc (-1)).mul (he.mul (he.mul ((hgap.add (he.mul C.tilt_good)).mul
      (((hc (-1)).add C.charge_good).add (he.mul C.slope_good))))))).add
        (((hc 1).add (he.mul hv)).mul (C.charge_good.add (he.mul C.curvature_good)))).add
          ((hc (-(1 / 2))).mul (he.mul ((hc (1 / 2)).mul (SeedTaperAtlas.Good.sum _
            fun a _ ↦ (C.transport_good a).mul (hv.rot a)))))
  refine ((h1.reg.add ((hcst fun k ↦ 1 / (2 * A.eps (A.base k) ^ 2)).mul
    ((hcst fun _ ↦ 1 / 2).mul hsum))).add (hcst fun k ↦ 2 * L (A.base k))).congr fun k q hq ↦ ?_
  beta_reduce
  rw [g.model_inward_eq ht L hq]
  ring

end SeedTaperGraph

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- The model residual of the potential with the shifted velocity. -/
private theorem model_shifted (hℓ : 0 < seedTaperEll N Λ aStar) (κ₀ : ℝ) (L : H.Index → ℝ)
    {k : H.family.ChartIndex} {p : Lift} (hy : p.1.2 ∈ H.family.atlas.disk k)
    (hp : k.1.start < p.1.1) :
    let R := 2 * fderiv ℝ (H.shiftedPotential κ₀ k) p seedTaperNull
    H.family.atlas.model L (H.shiftedPotential κ₀) k p =
      H.family.atlas.model L H.potential k p + (1 / (R + k.1.eps ^ 2 * κ₀) - 1 / R) *
        (2 * fderiv ℝ (fun p ↦ fderiv ℝ (H.shiftedPotential κ₀ k) p seedTaperNull) p
          seedTaperNull) := by
  intro R
  let S := H.family.atlas
  let c := 1 / 2 * (k.1.eps ^ 2 * κ₀)
  have hnear : ∀ᶠ q : Lift in 𝓝 p, q.1.2 ∈ S.disk k ∧ k.1.start < q.1.1 := by
    have h1 : ContinuousAt (fun q : Lift ↦ q.1.2) p := by fun_prop
    have h2 : ContinuousAt (fun q : Lift ↦ q.1.1) p := by fun_prop
    exact (h1.eventually ((S.disk_open k).mem_nhds hy)).and (h2.eventually (Ioi_mem_nhds hp))
  have hR : (fun q ↦ 2 * fderiv ℝ (H.shiftedPotential κ₀ k) q seedTaperNull) =ᶠ[𝓝 p]
      fun q ↦ 2 * fderiv ℝ (H.potential k) q seedTaperNull - 2 * c := by
    filter_upwards [hnear] with q hq
    rw [H.fderiv_shiftedPotential hℓ κ₀ hq.1 hq.2]
    have h3 : (seedTaperNull : Lift).1.1 = 1 := rfl
    rw [h3]
    ring
  have hD : fderiv ℝ (fun q ↦ 2 * fderiv ℝ (H.shiftedPotential κ₀ k) q seedTaperNull) p =
      fderiv ℝ (fun q ↦ 2 * fderiv ℝ (H.potential k) q seedTaperNull) p := by
    rw [hR.fderiv_eq]
    exact fderiv_sub_const _
  have hrot (a : Plane) : S.rot a (S.rot a (H.shiftedPotential κ₀)) k p =
      S.rot a (S.rot a H.potential) k p := by
    have h1 : S.rot a (H.shiftedPotential κ₀) k =ᶠ[𝓝 p] S.rot a H.potential k := by
      filter_upwards [hnear] with q hq
      have h2 := H.fderiv_shiftedPotential hℓ κ₀ hq.1 hq.2 (S.rotDir a k q)
      have h3 : (S.rotDir a k q).1.1 = 0 := rfl
      rw [h3, mul_zero, sub_zero] at h2
      exact h2
    exact DFunLike.congr_fun h1.fderiv_eq (S.rotDir a k p)
  have hd : DifferentiableAt ℝ (fun q ↦ fderiv ℝ (H.shiftedPotential κ₀ k) q seedTaperNull) p :=
    (((H.shiftedPotential_contDiffAt hℓ κ₀ hy hp).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const).differentiableAt (by simp)
  have hN : 2 * fderiv ℝ (fun q ↦ fderiv ℝ (H.shiftedPotential κ₀ k) q seedTaperNull) p
      seedTaperNull = fderiv ℝ (fun q ↦ 2 * fderiv ℝ (H.potential k) q seedTaperNull) p
        seedTaperNull := by
    rw [← hD]
    exact (DFunLike.congr_fun (hd.hasFDerivAt.const_mul 2).fderiv seedTaperNull).symm
  have hval : 2 * fderiv ℝ (H.potential k) p seedTaperNull = R + k.1.eps ^ 2 * κ₀ := by
    have h1 := hR.self_of_nhds
    change R = _ - 2 * (1 / 2 * (k.1.eps ^ 2 * κ₀)) at h1
    linear_combination -h1
  have hsum : ∑ a, H.family.atlas.rot a (H.family.atlas.rot a (H.shiftedPotential κ₀)) k p =
      ∑ a, H.family.atlas.rot a (H.family.atlas.rot a H.potential) k p :=
    Finset.sum_congr rfl fun a _ ↦ hrot a
  rw [hN]
  unfold SeedTaperAtlas.model
  dsimp only
  rw [hsum, hD, hval]
  change _ / _ + (p.1.1 - 1 / R) * _ + _ + _ = _
  ring

private theorem abs_shift_error_le {e V Z s κ₀ X m m' : ℝ} (he : 0 < e) (he₁ : e ≤ 1) (hX : 1 ≤ X)
    (hV : |V| ≤ X) (hZ : |Z| ≤ X) (hs : |s| ≤ X) (hκ : |κ₀| ≤ X) (hκ₀ : 0 ≤ κ₀)
    (hR : 1 / 2 ≤ 1 + e * V) {C : ℝ} (hm : |m| ≤ C * e ^ 3)
    (h : m' = m + (1 / (1 + e * V + e ^ 2 * κ₀) - 1 / (1 + e * V)) * (-1 + Z + e * s)) :
    |m' - e ^ 2 * κ₀ * (1 - Z)| ≤ (C + 61 * X ^ 4) * e ^ 3 := by
  have hX₀ : 0 ≤ X := zero_le_one.trans hX
  let R := 1 + e * V
  let R' := R + e ^ 2 * κ₀
  have hR' : 1 / 2 ≤ R' := hR.trans (le_add_of_nonneg_right (by positivity))
  have hR₀ : R ≠ 0 := ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hR).ne'
  have hR₁ : R' ≠ 0 := ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hR').ne'
  have h1 : m' - e ^ 2 * κ₀ * (1 - Z) = m + e ^ 2 * κ₀ * ((R * R' - 1) / (R * R') *
      (-1 + Z + e * s) - e * s) := by
    rw [h]
    change m + (1 / R' - 1 / R) * _ - _ = _
    have h2 : 1 / R' - 1 / R = -(e ^ 2 * κ₀) / (R * R') := by
      field_simp
      change R - (R + e ^ 2 * κ₀) = _
      ring
    rw [h2]
    field_simp
    ring
  have h2 : |R * R' - 1| ≤ e * (5 * X ^ 2) := by
    have h3 : R * R' - 1 = e * (2 * V + e * V ^ 2 + e * κ₀ + e ^ 2 * (κ₀ * V)) := by
      change (1 + e * V) * (1 + e * V + e ^ 2 * κ₀) - 1 = _
      ring
    rw [h3, abs_mul, abs_of_pos he]
    refine mul_le_mul_of_nonneg_left ?_ he.le
    have hXX : X ≤ X ^ 2 := le_self_pow₀ hX two_ne_zero
    have a₁ : |2 * V| ≤ 2 * X := by rw [abs_mul, abs_two]; linarith only [hV]
    have a₂ : |e * V ^ 2| ≤ X ^ 2 := by
      rw [abs_mul, abs_of_pos he, abs_pow]
      exact (mul_le_of_le_one_left (by positivity) he₁).trans (pow_le_pow_left₀ (abs_nonneg _) hV 2)
    have a₃ : |e * κ₀| ≤ X := by
      rw [abs_mul, abs_of_pos he]
      exact (mul_le_of_le_one_left (abs_nonneg _) he₁).trans hκ
    have a₄ : |e ^ 2 * (κ₀ * V)| ≤ X ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (pow_pos he 2), sq X]
      exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ he.le he₁)).trans
        (mul_le_mul hκ hV (abs_nonneg _) hX₀)
    have b₁ := abs_add_le (2 * V + e * V ^ 2 + e * κ₀) (e ^ 2 * (κ₀ * V))
    have b₂ := abs_add_le (2 * V + e * V ^ 2) (e * κ₀)
    have b₃ := abs_add_le (2 * V) (e * V ^ 2)
    linarith only [a₁, a₂, a₃, a₄, b₁, b₂, b₃, hXX]
  have h3 : |(R * R' - 1) / (R * R')| ≤ e * (20 * X ^ 2) := by
    have h4 : 1 / 4 ≤ R * R' := by
      have := mul_le_mul hR hR' (by norm_num) ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans hR)
      linarith only [this]
    have h5 : 0 < R * R' := (by norm_num : (0 : ℝ) < 1 / 4).trans_le h4
    rw [abs_div, abs_of_pos h5, div_le_iff₀ h5]
    have h6 : e * (20 * X ^ 2) * (1 / 4) ≤ e * (20 * X ^ 2) * (R * R') :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    linarith only [h2, h6]
  have h4 : |-1 + Z + e * s| ≤ 3 * X := by
    have a₁ : |e * s| ≤ X := by
      rw [abs_mul, abs_of_pos he]
      exact (mul_le_of_le_one_left (abs_nonneg _) he₁).trans hs
    have a₂ := abs_add_le (-1 + Z) (e * s)
    have a₃ := abs_add_le (-1) Z
    rw [abs_neg, abs_one] at a₃
    linarith only [a₁, a₂, a₃, hZ, hX]
  have h5 : |(R * R' - 1) / (R * R') * (-1 + Z + e * s) - e * s| ≤ e * (61 * X ^ 3) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul e, abs_of_pos he]
    have a₁ := mul_le_mul h3 h4 (abs_nonneg _) (by positivity)
    have a₂ := mul_le_mul_of_nonneg_left hs he.le
    have a₃ : e * X ≤ e * X ^ 3 :=
      mul_le_mul_of_nonneg_left (le_self_pow₀ hX (by norm_num)) he.le
    linarith only [a₁, a₂, a₃]
  rw [h1]
  refine (abs_add_le _ _).trans ?_
  have h6 : |e ^ 2 * κ₀ * ((R * R' - 1) / (R * R') * (-1 + Z + e * s) - e * s)| ≤
      e ^ 2 * X * (e * (61 * X ^ 3)) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ e ^ 2 * κ₀)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hκ) (sq_nonneg e)) h5
      (abs_nonneg _) (by positivity)
  linarith only [hm, h6]

section Graph

variable {κ₀ : ℝ} {T : SeedTaperTraces H.family.atlas} {hi ε₀ M : ℝ} {hM : 0 < M} {hhi : 0 < hi}
  {hε₀ : ε₀ < 1} (h : T.Small M hi ε₀ hM hhi hε₀)

local notation "𝔸" => SeedTaperAtlas.layer H.family.atlas M hi ε₀ hM hhi hε₀

/-- The model residual of the shifted potential on the moving graphs. -/
@[expose] def graphModel (k : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀}) (q : Lift) :
    ℝ :=
  (𝔸).model (fun i ↦ i.1.eps ^ 2 * seedTaperEll N Λ aStar) h.graph.inward k (h.graph.map k q)

include h in
private theorem graph_point_mem {k : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀}}
    {q : Lift} (hq : q ∈ (𝔸).dom k) (hK : 8 < radialCut k.1.1.eps) :
    (h.graph.map k q).1.2 ∈ H.family.atlas.disk k.1 ∧ k.1.1.start < (h.graph.map k q).1.1 ∧
      (h.graph.map k q).1.1 < radialCut k.1.1.eps / 4 := by
  have hp : h.graph.map k q = ((1 + k.1.1.eps * T.inArg ε₀ k q, q.1.2), q.2) :=
    (SeedTaperTraces.graph_point_eq (T := T) k q).symm
  have hmem := H.slab_mem (h.in_mem hq)
  have h1 : (h.graph.map k q).1.1 = 1 + k.1.1.eps * T.inArg ε₀ k q :=
    congrArg (fun p : Lift ↦ p.1.1) hp
  refine ⟨hq.1.2, ?_, ?_⟩
  · rw [h1]
    exact hmem.1
  · rw [h1]
    have h5 : 1 + k.1.1.eps * T.inArg ε₀ k q ≤ 2 := hmem.2.1
    linarith only [h5, hK]

private theorem graphModel_eq (hℓ : 0 < seedTaperEll N Λ aStar)
    (hin : T.inward = H.shiftedPotential κ₀)
    {k : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀}} {q : Lift} (hq : q ∈ (𝔸).dom k)
    (hK : 8 < radialCut k.1.1.eps) : H.graphModel h k q =
      H.family.atlas.model (fun u ↦ u.eps ^ 2 * seedTaperEll N Λ aStar) H.potential k.1
        (h.graph.map k q) + (1 / (1 + k.1.1.eps * h.coeff.velocity k q + k.1.1.eps ^ 2 * κ₀) -
          1 / (1 + k.1.1.eps * h.coeff.velocity k q)) *
            (-1 + h.coeff.charge k q + k.1.1.eps * h.coeff.slope k q) := by
  obtain ⟨h1, h2, -⟩ := H.graph_point_mem h hq hK
  have h4 := H.model_shifted hℓ κ₀ (fun u ↦ u.eps ^ 2 * seedTaperEll N Λ aStar) h1 h2
  have h5 : H.graphModel h k q = H.family.atlas.model
      (fun u ↦ u.eps ^ 2 * seedTaperEll N Λ aStar) T.inward k.1 (h.graph.map k q) := rfl
  have h6 : 2 * fderiv ℝ (T.inward k.1) (h.graph.map k q) seedTaperNull =
      1 + k.1.1.eps * h.coeff.velocity k q := h.graph.velocity_eq k q hq
  have h7 : 2 * fderiv ℝ (fun p ↦ fderiv ℝ (T.inward k.1) p seedTaperNull) (h.graph.map k q)
      seedTaperNull = -1 + h.coeff.charge k q + k.1.1.eps * h.coeff.slope k q :=
    h.graph.slope_eq k q hq
  rw [hin] at h5 h6 h7
  dsimp only at h4
  rw [h6, h7] at h4
  exact h5.trans h4

/-- The error of the residual at one point of the graphs. -/
private theorem graphModel_error_le (hℓ : 0 < seedTaperEll N Λ aStar) (hκ₀ : 0 ≤ κ₀)
    (hin : T.inward = H.shiftedPotential κ₀) {C X : ℝ} (hX : 1 ≤ X) (hκ : κ₀ ≤ X)
    {k : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀}} {q : Lift} (hq : q ∈ (𝔸).dom k)
    (hK : 8 < radialCut k.1.1.eps)
    (hm : |H.family.atlas.model (fun u ↦ u.eps ^ 2 * seedTaperEll N Λ aStar) H.potential k.1
      (h.graph.map k q)| ≤ C * k.1.1.eps ^ 3) (h₁ : |h.coeff.velocity k q| ≤ X)
    (h₂ : |h.coeff.charge k q| ≤ X) (h₃ : |h.coeff.slope k q| ≤ X) :
    |H.graphModel h k q - k.1.1.eps ^ 2 * κ₀ * (1 - h.coeff.charge k q)| ≤
      (C + 61 * X ^ 4) * k.1.1.eps ^ 3 := by
  have hv : 1 / 2 ≤ 1 + k.1.1.eps * h.coeff.velocity k q := h.velocity_le k q hq
  exact abs_shift_error_le k.1.1.eps_pos (H.scales k.1.1).eps_le_one hX h₁ h₂ h₃
    ((abs_of_nonneg hκ₀).trans_le hκ) hκ₀ hv hm (H.graphModel_eq h hℓ hin hq hK)

/-- The model residual of the shifted potential on the graphs, pointwise. -/
private theorem exists_graphModel_le (hd : 0 < d) (hℓ : 0 < seedTaperEll N Λ aStar) {m : ℕ}
    (hm : 4 ≤ m) (hr : r = 2 * m - 2) (hcore : inwardCoreResidualStage 0 3 ≤ r) (hκ₀ : 0 ≤ κ₀)
    (hin : T.inward = H.shiftedPotential κ₀) :
    ∃ C ≥ (0 : ℝ), ∃ η > (0 : ℝ), ∀ k, k.1.1.eps < η → ∀ y ∈ H.family.atlas.disk k.1,
      ∀ α : Angles, |H.graphModel h k ((0, y), α) -
        k.1.1.eps ^ 2 * κ₀ * (1 - h.coeff.charge k ((0, y), α))| ≤ C * k.1.1.eps ^ 3 := by
  obtain ⟨C, hC, η, hη, hmodel⟩ := H.exists_potential_model_le hd hℓ ((by norm_num : 1 ≤ 4).trans hm)
    hr 3 (by
      have h1 : (4 : ℝ) ≤ m := by exact_mod_cast hm
      linarith only [h1]) hcore
  obtain ⟨b₁, hb₁, h₁⟩ := h.coeff.velocity_good.1.exists_abs_zero_le
  obtain ⟨b₂, hb₂, h₂⟩ := h.coeff.charge_good.1.exists_abs_zero_le
  obtain ⟨b₃, hb₃, h₃⟩ := h.coeff.slope_good.1.exists_abs_zero_le
  obtain ⟨η', hη', hcut⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (tendsto_radialCut_atTop.eventually_gt_atTop 8)
  let X := 1 + b₁ + b₂ + b₃ + κ₀
  have hXdef : X = 1 + b₁ + b₂ + b₃ + κ₀ := rfl
  refine ⟨C + 61 * X ^ 4, by positivity, min η η', lt_min hη hη', fun k hk y hy θ ↦ ?_⟩
  have hε := k.1.1.eps_pos
  have hε₁ := (H.scales k.1.1).eps_le_one
  have hK : 8 < radialCut k.1.1.eps := hcut ⟨hε, hk.trans_le (min_le_right _ _)⟩
  have hq : (((0, y), θ) : Lift) ∈ (𝔸).dom k :=
    ⟨⟨⟨((𝔸).lo_lt k).trans (by norm_num), hhi⟩, hy⟩, mem_univ _⟩
  obtain ⟨p₁, p₂, p₃⟩ := H.graph_point_mem h hq hK
  have h8 := hmodel k.1 (hk.trans_le (min_le_left _ _)) _ p₁ p₂ p₃
  have h9 : k.1.1.eps ^ (3 : ℝ) = k.1.1.eps ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast]
    norm_num
  rw [h9] at h8
  exact H.graphModel_error_le h hℓ hκ₀ hin (X := X)
    (by linarith only [hXdef, hb₁, hb₂, hb₃, hκ₀]) (by linarith only [hXdef, hb₁, hb₂, hb₃]) hq hK h8
    ((h₁ k y hy θ).trans (by linarith only [hXdef, hb₂, hb₃, hκ₀]))
    ((h₂ k y hy θ).trans (by linarith only [hXdef, hb₁, hb₃, hκ₀]))
    ((h₃ k y hy θ).trans (by linarith only [hXdef, hb₁, hb₂, hκ₀]))

theorem graphModel_reg (hℓ : 0 < seedTaperEll N Λ aStar)
    (hin : T.inward = H.shiftedPotential κ₀) (hout : T.outgoing = H.family.outgoing) :
    SeedTaperReg (𝔸).toSeedTaperWindow (H.graphModel h) :=
  h.graph.model_reg (H.exists_mean_inwardTrace h hℓ hin hout).1
    (fun i ↦ i.1.eps ^ 2 * seedTaperEll N Λ aStar)

/-- Section 3.4, proof of Lemma 3.10: the mean of the model residual of the shifted potential on the
moving graphs at the layer parameter zero. The stage of the history is large enough for the residual
estimate of order `ε³`. -/
theorem exists_mean_graphModel_le (hd : 0 < d) (hℓ : 0 < seedTaperEll N Λ aStar) {m : ℕ}
    (hm : 4 ≤ m) (hr : r = 2 * m - 2) (hcore : inwardCoreResidualStage 0 3 ≤ r) (hκ₀ : 0 ≤ κ₀)
    (hin : T.inward = H.shiftedPotential κ₀) (hout : T.outgoing = H.family.outgoing) :
    ∃ C ≥ (0 : ℝ), ∃ η > (0 : ℝ), ∀ k, k.1.1.eps < η → ∀ y ∈ H.family.atlas.disk k.1,
      ∀ α : Angles, |seedTaperMean (H.graphModel h) k ((0, y), α) - k.1.1.eps ^ 2 * κ₀| ≤
        C * k.1.1.eps ^ 3 := by
  obtain ⟨C, hC, η, hη, hpt⟩ := H.exists_graphModel_le h hd hℓ hm hr hcore hκ₀ hin
  refine ⟨C, hC, η, hη, fun k hk y hy α ↦ ?_⟩
  have hq : (((0, y), α) : Lift) ∈ (𝔸).dom k :=
    ⟨⟨⟨((𝔸).lo_lt k).trans (by norm_num), hhi⟩, hy⟩, mem_univ _⟩
  exact abs_mean_sub_le (H.graphModel_reg h hℓ hin hout) h.coeff.charge_good.1.reg hq
    (h.coeff.charge_mean k _ hq) (hpt k hk y hy)

end Graph

end SeedTaperHistory

end NLW
