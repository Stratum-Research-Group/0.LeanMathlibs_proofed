import Mathlib
namespace Desingularization.FunctorialResolution.GroupoidSmoothness

universe u

lemma exists_mem_not_mem_of_span_eq_top {K V : Type u} [Field K] [AddCommGroup V]
    [Module K V] (D : AddSubgroup V) (hspan : Submodule.span K (D : Set V) = ⊤)
    (S : Submodule K V) (hS : S ≠ ⊤) : ∃ x ∈ D, x ∉ S := by
  by_contra h
  push Not at h
  apply hS
  rw [eq_top_iff, ← hspan, Submodule.span_le]
  exact fun x hx => h x hx

lemma exists_mem_not_mem_of_two_proper {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    (D : AddSubgroup V) (hspan : Submodule.span K (D : Set V) = ⊤)
    (A B : Submodule K V) (hA : A ≠ ⊤) (hB : B ≠ ⊤) : ∃ x ∈ D, x ∉ A ∧ x ∉ B := by
  obtain ⟨x, hxD, hxA⟩ := exists_mem_not_mem_of_span_eq_top D hspan A hA
  obtain ⟨y, hyD, hyB⟩ := exists_mem_not_mem_of_span_eq_top D hspan B hB
  by_cases hxB : x ∈ B
  · by_cases hyA : y ∈ A
    · refine ⟨x + y, D.add_mem hxD hyD, fun h => hxA ?_, fun h => hyB ?_⟩
      · have := A.sub_mem h hyA
        simpa using this
      · have := B.sub_mem h hxB
        simpa using this
    · exact ⟨y, hyD, hyA, hyB⟩
  · exact ⟨x, hxD, hxA, hxB⟩

lemma comap_span_range_ne_top {K V : Type u} [Field K] [AddCommGroup V] [Module K V] {l k : ℕ}
    (π : V →ₗ[K] (Fin l → K)) (hπ : Function.Surjective π) (hk : k < l)
    (w : Fin k → (Fin l → K)) :
    Submodule.comap π (Submodule.span K (Set.range w)) ≠ ⊤ := by
  intro h
  have htop : Submodule.span K (Set.range w) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨x, rfl⟩ := hπ z
    have hx : x ∈ Submodule.comap π (Submodule.span K (Set.range w)) := by
      rw [h]; exact Submodule.mem_top
    exact hx
  have h1 := finrank_range_le_card (R := K) w
  rw [Set.finrank, htop, finrank_top, Module.finrank_fin_fun] at h1
  simp at h1
  omega

lemma exists_family_linearIndependent_projections {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    (D : AddSubgroup V) (hspan : Submodule.span K (D : Set V) = ⊤) (l : ℕ)
    (πa πb : V →ₗ[K] (Fin l → K)) (ha : Function.Surjective πa)
    (hb : Function.Surjective πb) :
    ∀ k, k ≤ l → ∃ d : Fin k → V, (∀ i, d i ∈ D) ∧
      LinearIndependent K (fun i => πa (d i)) ∧ LinearIndependent K (fun i => πb (d i)) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨Fin.elim0, fun i => i.elim0, linearIndependent_empty_type,
      linearIndependent_empty_type⟩
  | succ k ih =>
    intro hk
    obtain ⟨d, hdD, hda, hdb⟩ := ih (by omega)
    obtain ⟨x, hxD, hxA, hxB⟩ := exists_mem_not_mem_of_two_proper D hspan _ _
      (comap_span_range_ne_top πa ha (by omega) (fun i => πa (d i)))
      (comap_span_range_ne_top πb hb (by omega) (fun i => πb (d i)))
    refine ⟨Fin.snoc d x, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hxD
      · simpa using hdD j
    · have e : (fun i => πa ((Fin.snoc d x : Fin (k + 1) → V) i)) =
          Fin.snoc (fun i => πa (d i)) (πa x) := Fin.comp_snoc πa d x
      rw [e, linearIndependent_finSnoc]
      exact ⟨hda, hxA⟩
    · have e : (fun i => πb ((Fin.snoc d x : Fin (k + 1) → V) i)) =
          Fin.snoc (fun i => πb (d i)) (πb x) := Fin.comp_snoc πb d x
      rw [e, linearIndependent_finSnoc]
      exact ⟨hdb, hxB⟩

end Desingularization.FunctorialResolution.GroupoidSmoothness
