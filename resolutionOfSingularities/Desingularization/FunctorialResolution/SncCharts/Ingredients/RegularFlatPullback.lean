import Desingularization.FunctorialResolution.SncCharts.Ingredients.RegularFlatPullbackProperty
namespace Desingularization.FunctorialResolution.SncCharts.Ingredients.RegularFlatPullback
open IsLocalRing

universe u

section

section

variable {R R' : Type u} [CommRing R] [CommRing R'] (φ : R →+* R')

theorem _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.radical_map_eq_of_radical_eq {I J : Ideal R} (h : I.radical = J.radical) :
    (I.map φ).radical = (J.map φ).radical := by
  have key : ∀ I J : Ideal R, I.radical = J.radical → (I.map φ).radical ≤ (J.map φ).radical := by
    intro I J h
    refine Ideal.radical_le_radical_iff.mpr ?_
    calc I.map φ ≤ I.radical.map φ := Ideal.map_mono Ideal.le_radical
      _ = J.radical.map φ := by rw [h]
      _ ≤ (J.map φ).radical := Ideal.map_radical_le φ
  exact le_antisymm (key I J h) (key J I h.symm)

theorem _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.range_fin_append {α : Type*} {m n : ℕ} (a : Fin m → α) (b : Fin n → α) :
    Set.range (Fin.append a b) = Set.range a ∪ Set.range b := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact Or.inl ⟨j, (Fin.append_left a b j).symm⟩
    · exact Or.inr ⟨j, (Fin.append_right a b j).symm⟩
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Fin.castAdd n j, Fin.append_left a b j⟩
    · exact ⟨Fin.natAdd m j, Fin.append_right a b j⟩

end

theorem _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.isSimpleNormalCrossing_pullback : _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.SncDivisorPullsBackAlongRegularFlat := by
  intro R R' _ _ _ _ _ _ φ t _ _ hw hs
  refine hw.elim fun e he => ?_
  refine he.elim fun w hw2 => ?_
  refine hs.2.elim fun m hm => ?_
  refine hm.elim fun z hz => ?_
  refine hz.2.2.elim fun S hS => ?_
  refine hS.elim fun σ hσ => ?_
  refine ⟨inferInstance, m + e, Fin.append (φ ∘ z) w, ?_, ?_, S.map (Fin.castAddEmb e),
    fun l => l.elim0, ?_, fun l => l.elim0, fun l => l.elim0⟩
  · rw [← hw2.1, _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.range_fin_append, Ideal.span_union, Ideal.span_union, ← Ideal.map_span, Ideal.span_eq, ← hz.1,
      Ideal.map_span, Set.range_comp]
  · rw [hw2.2, hz.2.1]
    push_cast
    rfl
  · have hprod : ∏ i ∈ S.map (Fin.castAddEmb e), Fin.append (φ ∘ z) w i = φ (∏ i ∈ S, z i) := by
      rw [Finset.prod_map, map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      exact Fin.append_left (φ ∘ z) w i
    rw [hprod]
    have h1 : Ideal.span {φ t} = (Ideal.span {t}).map φ := by
      rw [Ideal.map_span, Set.image_singleton]
    have h2 : Ideal.span {φ (∏ i ∈ S, z i)} = (Ideal.span {∏ i ∈ S, z i}).map φ := by
      rw [Ideal.map_span, Set.image_singleton]
    rw [h1, h2]
    exact _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.radical_map_eq_of_radical_eq φ hσ.1

end

end Desingularization.FunctorialResolution.SncCharts.Ingredients.RegularFlatPullback
