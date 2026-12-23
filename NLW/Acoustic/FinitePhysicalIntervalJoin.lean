module

public import Mathlib.Analysis.Calculus.FDeriv.Extend

public section

open Filter Set
open scoped Topology

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem join_intervals {a b d : ℝ} (hab : a < b) (hbd : b < d) :
    Ico a b ∪ Icc b d = Icc a d := by
  ext x
  constructor
  · rintro (hx | hx)
    · exact ⟨hx.1, hx.2.le.trans hbd.le⟩
    · exact ⟨hab.le.trans hx.1, hx.2⟩
  · intro hx
    rcases lt_or_ge x b with h | h
    · exact Or.inl ⟨hx.1, h⟩
    · exact Or.inr ⟨h, hx.2⟩

private theorem join_nhdsWithin_le {s u : Set ℝ} {t : ℝ}
    (hu : u ∈ 𝓝[s] t) : 𝓝[s] t ≤ 𝓝[u] t := by
  change 𝓝[s] t ≤ 𝓝 t ⊓ 𝓟 u
  exact le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr hu)

private theorem join_left_mem {a b d t : ℝ} (ht : t < b) :
    Ico a b ∈ 𝓝[Icc a d] t := by
  refine Filter.mem_of_superset
    (inter_mem (self_mem_nhdsWithin : Icc a d ∈ 𝓝[Icc a d] t)
      (nhdsWithin_le_nhds (Iio_mem_nhds ht))) ?_
  intro x hx
  exact ⟨hx.1.1, hx.2⟩

private theorem join_right_mem {a b d t : ℝ} (ht : b < t) :
    Icc b d ∈ 𝓝[Icc a d] t := by
  refine Filter.mem_of_superset
    (inter_mem (self_mem_nhdsWithin : Icc a d ∈ 𝓝[Icc a d] t)
      (nhdsWithin_le_nhds (Ioi_mem_nhds ht))) ?_
  intro x hx
  exact ⟨hx.2.le, hx.1.2⟩

private theorem join_deriv_local {F : ℝ → E} {e : E} {s u : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt F e s t) (hsu : s ⊆ u)
    (hs : s ∈ 𝓝[u] t) : HasDerivWithinAt F e u t := by
  have heq : 𝓝[s] t = 𝓝[u] t :=
    le_antisymm (nhdsWithin_mono t hsu) (join_nhdsWithin_le hs)
  simpa only [HasDerivWithinAt, HasFDerivWithinAt, heq] using h

omit [NormedSpace ℝ E] in theorem continuousOn_join_Icc {f g : ℝ → E} {a b d : ℝ}
    (hab : a < b) (hbd : b < d)
    (hf : ContinuousOn f (Ico a b))
    (hlim : Tendsto f (𝓝[<] b) (𝓝 (g b)))
    (hg : ContinuousOn g (Icc b d)) :
    ContinuousOn (fun t => if t < b then f t else g t) (Icc a d) := by
  let F : ℝ → E := fun t => if t < b then f t else g t
  change ContinuousOn F (Icc a d)
  have hEqL : ∀ x ∈ Ico a b, f x = F x := by
    intro x hx
    simp [F, hx.2]
  have hEqR : ∀ x ∈ Icc b d, g x = F x := by
    intro x hx
    simp [F, not_lt_of_ge hx.1]
  have hLeft (t : ℝ) (ht : t ∈ Ico a b) :
      Tendsto F (𝓝[Ico a b] t) (𝓝 (F t)) := by
    have h : Tendsto f (𝓝[Ico a b] t) (𝓝 (f t)) := hf t ht
    rw [← hEqL t ht]
    exact h.congr' (Filter.mem_of_superset self_mem_nhdsWithin hEqL)
  have hRight (t : ℝ) (ht : t ∈ Icc b d) :
      Tendsto F (𝓝[Icc b d] t) (𝓝 (F t)) := by
    have h : Tendsto g (𝓝[Icc b d] t) (𝓝 (g t)) := hg t ht
    rw [← hEqR t ht]
    exact h.congr' (Filter.mem_of_superset self_mem_nhdsWithin hEqR)
  intro t ht
  by_cases htb : t < b
  · exact (hLeft t ⟨ht.1, htb⟩).mono_left
      (join_nhdsWithin_le (join_left_mem htb))
  · by_cases heq : t = b
    · subst t
      have hb : b ∈ Icc b d := ⟨le_rfl, hbd.le⟩
      have hL : ContinuousWithinAt F (Ico a b) b := by
        change Tendsto F (𝓝[Ico a b] b) (𝓝 (F b))
        rw [← hEqR b hb]
        exact (hlim.mono_left (nhdsWithin_mono b
          (show Ico a b ⊆ Iio b from fun _ hx => hx.2))).congr'
            (Filter.mem_of_superset self_mem_nhdsWithin hEqL)
      have hR : ContinuousWithinAt F (Icc b d) b := hRight b hb
      rw [← join_intervals hab hbd]
      exact hL.union hR
    · have hbt : b < t := lt_of_le_of_ne (le_of_not_gt htb) (Ne.symm heq)
      exact (hRight t ⟨hbt.le, ht.2⟩).mono_left
        (join_nhdsWithin_le (join_right_mem hbt))

theorem hasDerivWithinAt_join_Icc [CompleteSpace E]
    {f g v w : ℝ → E} {a b d : ℝ} (hab : a < b) (hbd : b < d)
    (hcont : ContinuousOn (fun r => if r < b then f r else g r) (Icc a d))
    (hvel : ContinuousOn (fun r => if r < b then v r else w r) (Icc a d))
    (hf : ∀ t ∈ Ico a b, HasDerivWithinAt f (v t) (Ico a b) t)
    (hg : ∀ t ∈ Icc b d, HasDerivWithinAt g (w t) (Icc b d) t) :
    ∀ t ∈ Icc a d, HasDerivWithinAt (fun r => if r < b then f r else g r)
      (if t < b then v t else w t) (Icc a d) t := by
  let F : ℝ → E := fun r => if r < b then f r else g r
  let V : ℝ → E := fun r => if r < b then v r else w r
  change ContinuousOn F (Icc a d) at hcont
  change ContinuousOn V (Icc a d) at hvel
  change ∀ t ∈ Icc a d, HasDerivWithinAt F (V t) (Icc a d) t
  have hL (t : ℝ) (ht : t ∈ Ico a b) :
      HasDerivWithinAt F (v t) (Ico a b) t := by
    refine (hf t ht).congr ?_ ?_
    · intro x hx
      simp [F, hx.2]
    · simp [F, ht.2]
  have hR (t : ℝ) (ht : t ∈ Icc b d) :
      HasDerivWithinAt F (w t) (Icc b d) t := by
    refine (hg t ht).congr ?_ ?_
    · intro x hx
      simp [F, not_lt_of_ge hx.1]
    · simp [F, not_lt_of_ge ht.1]
  intro t ht
  by_cases htb : t < b
  · have hsub : Ico a b ⊆ Icc a d :=
      fun _ hx => ⟨hx.1, hx.2.le.trans hbd.le⟩
    have h := join_deriv_local (hL t ⟨ht.1, htb⟩) hsub (join_left_mem htb)
    simpa [V, htb] using h
  · by_cases heq : t = b
    · subst t
      have hb : b ∈ Icc a d := ⟨hab.le, hbd.le⟩
      have hsub : Ioo a b ⊆ Icc a d :=
        fun _ hx => ⟨hx.1.le, hx.2.le.trans hbd.le⟩
      have hnear : Ioo a b ∈ 𝓝[<] b := by
        refine Filter.mem_of_superset
          (inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hab))
            (self_mem_nhdsWithin : Iio b ∈ 𝓝[<] b)) ?_
        intro x hx
        exact ⟨hx.1, hx.2⟩
      have hnearBig : Icc a d ∈ 𝓝[<] b := Filter.mem_of_superset hnear hsub
      have hAt (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt F (v x) x := by
        have h : HasDerivWithinAt F (v x) (Ioo a b) x :=
          (hL x ⟨hx.1.le, hx.2⟩).mono (fun _ hy => ⟨hy.1.le, hy.2⟩)
        exact h.hasDerivAt (isOpen_Ioo.mem_nhds hx)
      have hDiff : DifferentiableOn ℝ F (Ioo a b) :=
        fun x hx => (hAt x hx).differentiableAt.differentiableWithinAt
      have hLim : ContinuousWithinAt F (Ioo a b) b := (hcont b hb).mono hsub
      have hVel : Tendsto V (𝓝[Icc a d] b) (𝓝 (w b)) := by
        have h : Tendsto V (𝓝[Icc a d] b) (𝓝 (V b)) := hvel b hb
        simpa [V] using h
      have hDerivLim : Tendsto (fun x => deriv F x) (𝓝[<] b) (𝓝 (w b)) := by
        refine (hVel.mono_left (join_nhdsWithin_le hnearBig)).congr'
          (Filter.mem_of_superset hnear ?_)
        intro x hx
        change V x = deriv F x
        simpa [V, hx.2] using (hAt x hx).deriv.symm
      have hIic : HasDerivWithinAt F (w b) (Iic b) b :=
        hasDerivWithinAt_Iic_of_tendsto_deriv (s := Ioo a b)
          hDiff hLim hnear hDerivLim
      have hUnion : HasDerivWithinAt F (w b) (Iic b ∪ Icc b d) b :=
        hIic.union (hR b ⟨le_rfl, hbd.le⟩)
      have hCover : Icc a d ⊆ Iic b ∪ Icc b d := by
        intro x hx
        rcases le_or_gt x b with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h.le, hx.2⟩
      simpa [V] using hUnion.mono hCover
    · have hbt : b < t := lt_of_le_of_ne (le_of_not_gt htb) (Ne.symm heq)
      have hsub : Icc b d ⊆ Icc a d :=
        fun _ hx => ⟨hab.le.trans hx.1, hx.2⟩
      have h := join_deriv_local (hR t ⟨hbt.le, ht.2⟩) hsub (join_right_mem hbt)
      simpa [V, htb] using h

end NLW
