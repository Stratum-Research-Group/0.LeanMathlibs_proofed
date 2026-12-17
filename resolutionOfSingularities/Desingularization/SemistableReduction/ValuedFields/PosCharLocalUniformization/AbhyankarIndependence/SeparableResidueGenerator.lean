import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.ResidueFieldFiniteType
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm

theorem exists_isSeparable_generator : SeparatingData.{u} := by
  intro k κ _ _ _ _ K _
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k K
  set e := s.equivFin.symm
  have hr : Set.range (fun i => ((e i : s) : K)) = (s : Set K) := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      exact (e i).2
    · intro hz
      exact ⟨e.symm ⟨z, hz⟩, by simp⟩
  set E' := adjoin k (s : Set K)
  haveI : Algebra.EssFiniteType E' K := Algebra.EssFiniteType.of_comp k E' K
  haveI : Algebra.IsAlgebraic E' K := Algebra.IsSeparable.isAlgebraic _ _
  haveI : FiniteDimensional E' K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  obtain ⟨α, hα⟩ := Field.exists_primitive_element E' K
  refine ⟨s.card, fun i => (e i : K), α, hs.1.comp e e.injective, ?_, fun y => ?_⟩
  · rw [hr]
    exact Algebra.IsSeparable.isSeparable E' α
  · rw [hr]
    have hy : y ∈ (E'⟮α⟯).toSubalgebra := by
      rw [hα]
      trivial
    rw [adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic α),
      Algebra.adjoin_singleton_eq_range_aeval] at hy
    obtain ⟨h, rfl⟩ := hy
    exact ⟨h, rfl⟩

theorem residue_eq_of (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω)
    (h1 : ResidueFieldFiniteType p w C) (h2 : SeparatingData.{u}) (h3 : liftResidue p w C) : residualPart p w C := by
  intro hp hS L r s hL hI
  obtain ⟨K, hK, hfg, hperf⟩ := h1 hp hS L r s hL hI
  obtain ⟨n, Wb, α, hind, hsep, hgen⟩ := h2 _ _ K
  exact h3 hp hS L r s hL hI K hK n Wb α hind hsep hgen

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation
