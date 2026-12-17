import Desingularization.WeakFactorization.ToricTowers.WallSideData
import Desingularization.WeakFactorization.ToricTowers.PresentationOfTest
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.SimpleNormalCrossings
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.ToricTowers
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def _root_.Desingularization.WeakFactorization.SimpleNormalCrossings.logCoordinatesOfRadicalEq {R : Subalgebra k K} {S S' : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R S) (h : _root_.Desingularization.LogRegularModels.radical R S' = _root_.Desingularization.LogRegularModels.radical R S) :
    _root_.Desingularization.LogRegularModels.LogCoordinates R S' :=
  { C with bdry := C.bdry.imp fun _ ⟨ha₀, hord, hr⟩ => ⟨ha₀, hord, h.trans hr⟩ }

theorem leading_monomial_test_one {X : ToricChart k K} (T : ToricBasis X) (R : Subalgebra k K) :
    IsLogMonomialWrtBasis T (fun S => _root_.Desingularization.LogRegularModels.spanIn S {1}) R := by
  refine ⟨fun o => Option.elim o {0} (fun _ => ∅), ?_⟩
  show _root_.Desingularization.LogRegularModels.spanIn R {1} = _
  congr 1
  ext f
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro rfl
    exact ⟨none, 0, Finset.mem_singleton_self 0, by simp⟩
  · rintro ⟨o, e, he, rfl⟩
    cases o with
    | none =>
      rw [Option.elim, Finset.mem_singleton] at he
      subst he
      simp
    | some j => simp at he

end Desingularization.WeakFactorization.SimpleNormalCrossings

namespace Desingularization.WeakFactorization.ToricTowers
universe u

theorem snc_of_toric (k : Type u) [Field k] [PerfectField k] : Desingularization.WeakFactorization.ToricTowers.SncOfToric k := by
  intro K _ _ X N sg R D π T hX hR hrad
  obtain ⟨hreg, ⟨d, zz, hzz, hnu, hdim⟩, -, -⟩ := hX.2.2 N sg R D T
  have : IsLocalRing R := inferInstance
  have : Desingularization.PerfectBaseField k := ⟨inferInstance⟩
  let w : Fin T.numCoords ⊕ T.UnitIndex ⊕ Fin d → K :=
    Sum.elim T.coordinate (Sum.elim T.unit zz)
  have hwR : ∀ x, w x ∈ R := by
    rintro (i | j | l)
    · exact (T.coordinate_nonunit i).1
    · exact (T.unit_nonzero j).1
    · exact hzz l
  let e : Fin (T.numCoords + T.UnitIndex.card + d) ≃ (Fin T.numCoords ⊕ T.UnitIndex ⊕ Fin d) :=
    (Fintype.equivFinOfCardEq (by simp; omega)).symm
  let z : Fin (T.numCoords + T.UnitIndex.card + d) → R := fun i => ⟨w (e i), hwR (e i)⟩
  let S : Finset (Fin (T.numCoords + T.UnitIndex.card + d)) :=
    Finset.univ.map ⟨fun i => e.symm (Sum.inl i), e.symm.injective.comp Sum.inl_injective⟩
  have hrange : Subtype.val '' Set.range z = Set.range T.coordinate ∪ Set.range T.unit ∪ Set.range zz := by
    ext x
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      rcases he : e i with a | b | c
      · left; left; exact ⟨a, by simp [z, w, he]⟩
      · left; right; exact ⟨b, by simp [z, w, he]⟩
      · right; exact ⟨c, by simp [z, w, he]⟩
    · rintro ((⟨a, rfl⟩ | ⟨b, rfl⟩) | ⟨c, rfl⟩)
      · exact ⟨_, ⟨e.symm (Sum.inl a), rfl⟩, by simp [z, w]⟩
      · exact ⟨_, ⟨e.symm (Sum.inr (Sum.inl b)), rfl⟩, by simp [z, w]⟩
      · exact ⟨_, ⟨e.symm (Sum.inr (Sum.inr c)), rfl⟩, by simp [z, w]⟩
  have hspan : Ideal.span (Set.range z) = IsLocalRing.maximalIdeal R := by
    have h1 := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity.nonUnits_eq_image_maximalIdeal R
    rw [hnu, ← hrange] at h1
    have h2 : Desingularization.LogRegularModels.spanIn R (Subtype.val '' Set.range z) =
        Subtype.val '' (↑(Ideal.span (Set.range z)) : Set R) := by
      unfold Desingularization.LogRegularModels.spanIn
      have := Submodule.span_image (R := R) (Algebra.linearMap R K) (s := Set.range z)
      rw [Algebra.coe_linearMap] at this
      rw [show (Subtype.val '' Set.range z : Set K) = (algebraMap R K) '' Set.range z from rfl, this,
        Submodule.map_coe]
      rfl
    rw [h2] at h1
    exact SetLike.coe_injective (Subtype.val_injective.image_injective h1.symm).symm
  have hprod : ((∏ i ∈ S, z i : R) : K) = ∏ i, T.coordinate i := by
    rw [Finset.prod_map]
    push_cast
    refine Finset.prod_congr rfl fun i _ => ?_
    show w (e (e.symm (Sum.inl i))) = _
    rw [Equiv.apply_symm_apply]
    rfl
  exact Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity.snc_of_span_eq_maximalIdeal
    (Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k)
    (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.dimensionFormulaAtPoint k)
    π R hR z S hspan hdim (hrad.trans (T.boundary.trans (by rw [hprod])))

end Desingularization.WeakFactorization.ToricTowers
