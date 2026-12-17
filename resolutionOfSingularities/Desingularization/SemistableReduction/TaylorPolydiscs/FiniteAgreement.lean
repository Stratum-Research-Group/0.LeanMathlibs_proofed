import Desingularization.SemistableReduction.TaylorPolydiscs.AgreementWithinDistance
universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.FiniteFibers

section
variable {E Q : Type u} [Field E] [Field Q]

lemma finite_setOf_eqOn_subfield (K : Subfield E) [FiniteDimensional K E] (T₀ : E →+* Q) :
    {T : E →+* Q | ∀ x ∈ K, T x = T₀ x}.Finite := by
  let _ : Algebra K Q := (T₀.comp K.subtype).toAlgebra
  have := minpoly.AlgHom.fintype K E Q
  refine (Set.finite_range (fun φ : E →ₐ[K] Q => (φ : E →+* Q))).subset ?_
  intro T hT
  exact ⟨{ T with commutes' := fun r => hT _ r.2 }, rfl⟩

lemma finite_values_of_isIntegral (K : Subfield E) (a : E) (ha : IsIntegral K a) (ξ : E →+* Q) :
    {v | ∃ T : E →+* Q, (∀ x ∈ K, T x = ξ x) ∧ T a = v}.Finite := by
  classical
  have hf : (minpoly K a).map (ξ.comp K.subtype) ≠ 0 :=
    Polynomial.map_ne_zero (minpoly.ne_zero ha)
  refine (((minpoly K a).map (ξ.comp K.subtype)).roots.toFinset.finite_toSet).subset ?_
  rintro _ ⟨T, hT, rfl⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hf, Polynomial.IsRoot,
    Polynomial.eval_map]
  have h1 : ξ.comp K.subtype = T.comp K.subtype := by
    ext x
    exact (hT x x.2).symm
  rw [h1]
  calc Polynomial.eval₂ (T.comp K.subtype) (T a) (minpoly K a)
      = T (Polynomial.eval₂ K.subtype a (minpoly K a)) := (Polynomial.hom_eval₂ _ _ _ _).symm
    _ = T (Polynomial.aeval a (minpoly K a)) := rfl
    _ = 0 := by rw [minpoly.aeval, map_zero]

lemma exists_pair_eqOn_ne_of_infinite (Kh K : Subfield E) [FiniteDimensional K E] (s : Finset E)
    (hs : ∀ a ∈ s, IsIntegral Kh a) (ξ : E →+* Q) (S : Set (E →+* Q)) (hS : S.Infinite)
    (hK : ∀ T ∈ S, ∀ x ∈ Kh, T x = ξ x) :
    ∃ T ∈ S, ∃ T' ∈ S, (∀ a ∈ s, T a = T' a) ∧ ∃ x ∈ K, T x ≠ T' x := by
  by_contra hne
  push Not at hne
  apply hS
  let Φ : (E →+* Q) → (s → Q) := fun T a => T a
  have hV : (Φ '' S).Finite := by
    refine (Set.Finite.pi
      (t := fun a : s => {v | ∃ T : E →+* Q, (∀ x ∈ Kh, T x = ξ x) ∧ T a = v})
      fun a => finite_values_of_isIntegral Kh a (hs a a.2) ξ).subset ?_
    rintro _ ⟨T, hT, rfl⟩ a _
    exact ⟨T, hK T hT, rfl⟩
  have hsub : S ⊆ ⋃ v ∈ Φ '' S, S ∩ Φ ⁻¹' {v} := fun T hT =>
    Set.mem_biUnion ⟨T, hT, rfl⟩ ⟨hT, rfl⟩
  refine (hV.biUnion fun v hv => ?_).subset hsub
  obtain ⟨T₀, hT₀, rfl⟩ := hv
  refine (finite_setOf_eqOn_subfield K T₀).subset ?_
  rintro T ⟨hT, hTv⟩ x hx
  have hTv' : Φ T = Φ T₀ := hTv
  exact hne T hT T₀ hT₀ (fun a ha => congrFun hTv' ⟨a, ha⟩) x hx

end

end Desingularization.SemistableReduction.UniversalPolydiscs.FiniteFibers
