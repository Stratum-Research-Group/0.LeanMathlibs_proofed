import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.SeparabilityAndAlgebraicity
open AlgebraicIndependent
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SeparableExchange

variable {L : Type*} [Field L]

theorem exists_algebraicIndependent_exchange {F : Type*} [Field F] [Algebra F L] {σ : Type} [Fintype σ] {e : ℕ}
    (a : σ → L) (v : Fin e → L) (ha : AlgebraicIndependent F a) (hv : AlgebraicIndependent F v)
    (hva : ∀ j, IsAlgebraic (Algebra.adjoin F (Set.range a)) (v j)) :
    ∃ (I : Set σ) (_ : Fin e ≃ (Iᶜ : Set σ)), AlgebraicIndependent (Algebra.adjoin F (a '' I)) v ∧
      ∀ i, IsAlgebraic (Algebra.adjoin F (Set.range v ∪ a '' I)) (a i) := by
  classical
  have hinjA := ha.injective
  have hinjV := hv.injective
  have hA : (matroid F L).IsBasis (Set.range a) (Set.range a ∪ Set.range v) := by
    rw [matroid_isBasis_iff]
    refine ⟨?_, Set.subset_union_left, ?_⟩
    · show AlgebraicIndependent F (fun x : Set.range a => id (x : L))
      exact (algebraicIndependent_subtype_range hinjA).mpr ha
    · rintro x (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact isAlgebraic_algebraMap (⟨a i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin F (Set.range a))
      · exact hva j
  have hVi : (matroid F L).Indep (Set.range v) := by
    show AlgebraicIndependent F (fun x : Set.range v => id (x : L))
    exact (algebraicIndependent_subtype_range hinjV).mpr hv
  obtain ⟨J0, hJ0, hvJ0⟩ := hVi.subset_isBasis_of_subset (Set.subset_union_right (s := Set.range a))
  have hcard : J0.encard = (Set.range a).encard := hJ0.encard_eq_eRk.trans hA.encard_eq_eRk.symm
  set I : Set σ := {i | a i ∈ J0 ∧ a i ∉ Set.range v} with hIdef
  have hJ0eq : J0 = Set.range v ∪ a '' I := by
    ext x; constructor
    · intro hx
      by_cases hxv : x ∈ Set.range v
      · exact Or.inl hxv
      · rcases hJ0.subset hx with ⟨i, rfl⟩ | h
        · exact Or.inr ⟨i, ⟨hx, hxv⟩, rfl⟩
        · exact absurd h hxv
    · rintro (h | ⟨i, hi, rfl⟩)
      · exact hvJ0 h
      · exact hi.1
  have hdisj : Disjoint (Set.range v) (a '' I) := by
    rw [Set.disjoint_left]; rintro x hx ⟨i, hi, rfl⟩; exact hi.2 hx
  have hnc : J0.ncard = (Set.range a).ncard := by rw [Set.ncard_def, Set.ncard_def, hcard]
  rw [hJ0eq, Set.ncard_union_eq hdisj, Set.ncard_image_of_injective _ hinjA,
    Set.ncard_range_of_injective hinjV, Set.ncard_range_of_injective hinjA] at hnc
  have hcomp := Set.ncard_add_ncard_compl I
  have hIc : Nat.card (Iᶜ : Set σ) = e := by
    rw [Nat.card_coe_set_eq]; simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hnc hcomp ⊢
    omega
  refine ⟨I, ((Finite.equivFin _).trans (finCongr hIc)).symm, ?_, ?_⟩
  · have hJind : AlgebraicIndependent F (fun x : J0 => (x : L)) := hJ0.indep
    let f : Fin e ⊕ (a '' I) → J0 :=
      Sum.elim (fun j => ⟨v j, hvJ0 ⟨j, rfl⟩⟩) (fun y => ⟨y, hJ0eq ▸ Or.inr y.2⟩)
    have hf : Function.Injective f := by
      refine Function.Injective.sumElim ?_ ?_ ?_
      · intro j j' h; exact hinjV (congrArg Subtype.val h :)
      · intro y y' h; exact Subtype.ext (congrArg Subtype.val h :)
      · intro j y h
        exact Set.disjoint_left.mp hdisj ⟨j, rfl⟩ (by rw [show v j = (y : L) from congrArg Subtype.val h]; exact y.2)
    have h2 := hJind.comp f hf
    have heq : ((fun x : J0 => (x : L)) ∘ f) = Sum.elim v (fun y : a '' I => (y : L)) := by
      funext x; cases x <;> rfl
    rw [heq] at h2
    have h3 := (sumElim_iff.mp h2).2
    rwa [Subtype.range_coe] at h3
  · intro i
    have := (matroid_isBasis_iff.mp hJ0).2.2 (a i) (Or.inl ⟨i, rfl⟩)
    rwa [hJ0eq] at this

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SeparableExchange
