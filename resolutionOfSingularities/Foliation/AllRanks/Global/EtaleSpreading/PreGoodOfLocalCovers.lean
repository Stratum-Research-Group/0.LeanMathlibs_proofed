import Foliation.AllRanks.Global.EtaleSpreading.CentreIsUnionOfDataZeros
import Foliation.Curves.GlobalStep.GradedVarietyFactsOverPerfectField

universe u

namespace Foliation.AllRanks.Global.EtaleSpreading

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def etaleNeighbourhoodOfChart {K : IntermediateField k E} {V : Model k K} (A : Subalgebra k K) (hA : IsAffineChart A)
    (hAV : spec A ⊆ V) (hn : IsIntegrallyClosed (Statement.mapToExtension K A)) : InvariantIdeals.EtaleNeighborhood K V :=
  ⟨A, Statement.mapToExtension K A, hA, hAV, le_refl _, InvariantIdeals.isEtaleInclusion_refl _, hn⟩

theorem etaleNeighbourhoodOfChart_liesOver [Desingularization.PerfectBaseField k] {K : IntermediateField k E} {V : Model k K} (A : Subalgebra k K)
    (hA : IsAffineChart A) (hAV : spec A ⊆ V) (hn : IsIntegrallyClosed (Statement.mapToExtension K A)) {R : Subalgebra k K}
    (hR : R ∈ spec A) : (etaleNeighbourhoodOfChart A hA hAV hn).LiesOver R := by
  refine ⟨hR, ?_⟩
  obtain ⟨p0, hp0, rfl⟩ := hR
  have hAR : A ≤ Desingularization.LogRegularModels.localizationAt A p0 := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  obtain ⟨p, hp, hpu, -, -⟩ := (ChartProperties.subalgebraSpectrumProperties k).atPrime hAR ⟨p0, hp0, rfl⟩
  let e : A ≃ₐ[k] Statement.mapToExtension K A := Subalgebra.equivMapOfInjective A K.val Subtype.val_injective
  refine ⟨p.comap e.symm.toRingEquiv.toRingHom, Ideal.comap_isPrime _ _, fun b hb => ?_⟩
  have he : e.symm ⟨(b : E), Subalgebra.mem_map.mpr ⟨b, hb, rfl⟩⟩ = ⟨b, hb⟩ :=
    e.symm_apply_eq.mpr (Subtype.ext rfl)
  show e.symm ⟨(b : E), _⟩ ∈ p ↔ b ∈ nonUnits (Desingularization.LogRegularModels.localizationAt A p0)
  rw [he, hpu]
  exact ⟨fun h => ⟨hAR hb, h⟩, fun h => h.2⟩

variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem preGood_of_zariskiLocal_goodCover [Desingularization.PerfectBaseField k] (πW : IdealSheaf k K) (V : Model k K)
    (h : ∀ y' ∈ V, ∃ A : Subalgebra k K, IsAffineChart A ∧ y' ∈ spec A ∧ spec A ⊆ V ∧
      ∃ A' : Subalgebra k E, InvariantIdeals.IsGoodAdmissibleCover K F (Statement.mapToExtension K A) A' (InvariantIdeals.sectionsOnPiece K πW A)) :
    InvariantIdeals.IsPreGood K F πW V := by
  intro R hR
  obtain ⟨A, hA, hRA, hAV, A', hgc⟩ := h R hR
  exact ⟨etaleNeighbourhoodOfChart A hA hAV hgc.1.1, etaleNeighbourhoodOfChart_liesOver A hA hAV hgc.1.1 hRA, A', hgc⟩

def ZariskiLocalGoodCovers : Prop :=
  FoliationSetting K F X π → ∀ (P : StrongVGPoint K F X π) (V : Model k K), IsAdaptedNbhd P V →
    ∀ y' ∈ V, ∃ A : Subalgebra k K, IsAffineChart A ∧ y' ∈ spec A ∧ spec A ⊆ V ∧
      InvariantIdeals.IsGoodAdmissibleCover K F (Statement.mapToExtension K A) (InvariantIdeals.normalizationIn (Statement.mapToExtension K A) (kummerExtension K P.roots P.rootDegree)) (piGens K X π A)

theorem adaptedPreGood_of_zariskiLocalGoodCovers (h : ZariskiLocalGoodCovers K F X π) : AdaptedNbhdIsPreGood K F X π := by
  intro hS P V hV
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hloc := h hS P V hV
  refine ⟨preGood_of_zariskiLocal_goodCover K F (pullback X π) V (fun y' hy' => ?_), hloc⟩
  obtain ⟨A, hA, hyA, hAV, hgc⟩ := hloc y' hy'
  exact ⟨A, hA, hyA, hAV, _, hgc⟩

theorem adaptedPreGood_iff_zariskiLocalGoodCovers : AdaptedNbhdIsPreGood K F X π ↔ ZariskiLocalGoodCovers K F X π :=
  ⟨fun h hS P V hV => (h hS P V hV).2, adaptedPreGood_of_zariskiLocalGoodCovers K F X π⟩

end Foliation.AllRanks.Global.EtaleSpreading
