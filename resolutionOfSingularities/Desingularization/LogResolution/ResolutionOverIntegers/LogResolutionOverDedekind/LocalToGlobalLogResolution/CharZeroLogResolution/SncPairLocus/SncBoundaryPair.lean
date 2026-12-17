import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.AdmissibleSequencePropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.StalkGeneralization
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution

namespace BoundarySupport

theorem mem_boundarySupport_iff {X : Scheme.{u}} {ι : Type} (M : ι → X.IdealSheafData) (Ex : List X.IdealSheafData) (t : X) :
    t ∈ boundarySupport M Ex ↔ ∃ j : ι ⊕ Fin Ex.length, t ∈ (Sum.elim M (fun j : Fin Ex.length => Ex.get j) j).support := by
  unfold boundarySupport
  simp only [Set.mem_union, Set.mem_iUnion, SetLike.mem_coe, Sum.exists, Sum.elim_inl, Sum.elim_inr]

theorem mem_support_iff_not_isUnit_stalkSpecializes {X : Scheme.{u}} (I : X.IdealSheafData) {t x : X} (h : t ⤳ x) (g : X.presheaf.stalk x)
    (hg : stalkIdeal I x = Ideal.span {g}) : t ∈ I.support ↔ ¬ IsUnit (X.presheaf.stalkSpecializes h g) := by
  rw [Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.memSupportIffStalkIdealNeTop X I t, Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.stalkIdealGeneralizationEqMap X I t x h, hg, Ideal.map_span, Set.image_singleton, ne_eq,
    Ideal.span_singleton_eq_top]

end BoundarySupport

theorem isSimpleNormalCrossingsAtOfSncBoundary : IsSimpleNormalCrossingsAtOfSncBoundary.{u} := by
  classical
  intro X ι M Ex x h
  obtain ⟨hreg, n, z, b, a, hz, -, hH, -, -, -⟩ := h
  refine ⟨hreg, n, z, Finset.univ.filter (fun k => ∃ j, a j k ≠ 0), hz.1, hz.2.symm, ?_⟩
  intro t ht
  rw [BoundarySupport.mem_boundarySupport_iff, not_exists]
  have key : ∀ j, t ∉ (Sum.elim M (fun j : Fin Ex.length => Ex.get j) j).support ↔
      ∀ k, a j k ≠ 0 → IsUnit (X.presheaf.stalkSpecializes ht (z k)) := by
    intro j
    rw [BoundarySupport.mem_support_iff_not_isUnit_stalkSpecializes _ ht _ (hH j), not_not, map_prod, IsUnit.prod_univ_iff]
    refine forall_congr' fun k => ?_
    rw [map_pow]
    by_cases hk : a j k = 0
    · simp [hk]
    · simp [hk, isUnit_pow_iff hk]
  simp only [key]
  rw [map_prod, IsUnit.prod_iff]
  constructor
  · intro H k hk
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hk).2
    exact H j k hj
  · intro H j k hj
    exact H k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, j, hj⟩)

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
