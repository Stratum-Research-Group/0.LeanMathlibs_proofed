import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.AlgebraicIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.GroupSpan
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.TranscendenceDegree
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.MonoidAlgebraDegree
section
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.trdeg_eq_of_isLocalization (k R S : Type u) [CommRing k] [Nontrivial k] [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S] (T : Submonoid R) [IsLocalization T S]
    (hinj : Function.Injective (algebraMap R S)) (hk : Function.Injective (algebraMap k R)) :
    Algebra.trdeg k R = Algebra.trdeg k S := by
  have : FaithfulSMul k R := (faithfulSMul_iff_algebraMap_injective k R).2 hk
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).2 hinj
  have : Algebra.IsAlgebraic R S := IsLocalization.isAlgebraic S T
  have h0 : Algebra.trdeg R S = 0 := trdeg_eq_zero
  have := trdeg_add_eq k R (A := S)
  rw [h0, add_zero] at this
  exact this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.algebraMap_addMonoidAlgebra_injective (k : Type u) [CommRing k] (N : Type*) [AddCommMonoid N] :
    Function.Injective (algebraMap k (AddMonoidAlgebra k N)) := by
  intro a b h
  have h' : AddMonoidAlgebra.single (0 : N) a = AddMonoidAlgebra.single 0 b := h
  rcases AddMonoidAlgebra.single_inj.1 h' with h1 | h1
  · exact h1.2
  · rw [h1.1, h1.2]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.isDomain_and_trdeg_addMonoidAlgebra_le (k : Type u) [CommRing k] [IsDomain k] {r : ℕ} (M : AddSubmonoid (Fin r → ℤ)) (hM : M.FG) :
    IsDomain (AddMonoidAlgebra k M) ∧ Algebra.trdeg k (AddMonoidAlgebra k M) ≤ r := by
  have : AddMonoid.FG M := (AddMonoid.fg_iff_addSubmonoid_fg M).2 hM
  set n := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.groupRank M
  have : IsDomain (AddMonoidAlgebra k (Fin n →₀ ℕ)) := (inferInstance : IsDomain (MvPolynomial (Fin n) k))
  let _ : Algebra (AddMonoidAlgebra k (Fin n →₀ ℕ)) (AddMonoidAlgebra k (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.groupSpan M)) :=
    (AddMonoidAlgebra.mapDomainRingHom k (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.basisCombination M)).toAlgebra
  have : IsLocalization (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.monomials k (Fin n →₀ ℕ)) (AddMonoidAlgebra k (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.groupSpan M)) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.isLocalization_mapDomain_of_injective k (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.basisCombination M) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.basisCombination_injective M) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.exists_eq_basisCombination_sub M)
  have hmono : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.monomials k (Fin n →₀ ℕ) ≤ nonZeroDivisors (AddMonoidAlgebra k (Fin n →₀ ℕ)) := by
    rintro _ ⟨a, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (by simp)
  have : IsDomain (AddMonoidAlgebra k (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.groupSpan M)) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _ hmono
  let _ : Algebra (AddMonoidAlgebra k M) (AddMonoidAlgebra k (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.groupSpan M)) :=
    (AddMonoidAlgebra.mapDomainRingHom k (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.toGroupSpan M)).toAlgebra
  have : IsLocalization (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.monomials k M) (AddMonoidAlgebra k (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.groupSpan M)) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.isLocalization_mapDomain_of_injective k (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.toGroupSpan M) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.toGroupSpan_injective M) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.exists_eq_toGroupSpan_sub M)
  have hinjM : Function.Injective (algebraMap (AddMonoidAlgebra k M) (AddMonoidAlgebra k (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.groupSpan M))) :=
    AddMonoidAlgebra.mapDomain_injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.toGroupSpan_injective M)
  have hinjB : Function.Injective
      (algebraMap (AddMonoidAlgebra k (Fin n →₀ ℕ)) (AddMonoidAlgebra k (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.groupSpan M))) :=
    AddMonoidAlgebra.mapDomain_injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.basisCombination_injective M)
  have : IsDomain (AddMonoidAlgebra k M) := hinjM.isDomain _
  refine ⟨inferInstance, ?_⟩
  have hT1 : IsScalarTower k (AddMonoidAlgebra k M) (AddMonoidAlgebra k (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.groupSpan M)) := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    change AddMonoidAlgebra.single 0 x = AddMonoidAlgebra.mapDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.toGroupSpan M) (AddMonoidAlgebra.single 0 x)
    rw [AddMonoidAlgebra.mapDomain_single, map_zero]
  have hT0 : IsScalarTower k (AddMonoidAlgebra k (Fin n →₀ ℕ)) (AddMonoidAlgebra k (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.groupSpan M)) := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    change AddMonoidAlgebra.single 0 x = AddMonoidAlgebra.mapDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.basisCombination M) (AddMonoidAlgebra.single 0 x)
    rw [AddMonoidAlgebra.mapDomain_single, map_zero]
  have e1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.trdeg_eq_of_isLocalization k (AddMonoidAlgebra k M) (AddMonoidAlgebra k (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.groupSpan M)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.monomials k M) hinjM (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.algebraMap_addMonoidAlgebra_injective k M)
  have e0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.trdeg_eq_of_isLocalization k (AddMonoidAlgebra k (Fin n →₀ ℕ)) (AddMonoidAlgebra k (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.groupSpan M)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.monomials k (Fin n →₀ ℕ))
    hinjB (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.algebraMap_addMonoidAlgebra_injective k _)
  have e2 : Algebra.trdeg k (AddMonoidAlgebra k (Fin n →₀ ℕ)) = n := by
    have := MvPolynomial.trdeg_of_isDomain (S := k) (ι := Fin n)
    simpa using this
  have hn : n ≤ r := by
    have := Submodule.finrank_le (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.groupSpan M)
    simpa using this
  rw [e1, ← e0, e2]
  exact_mod_cast hn

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.MonoidAlgebraDegree
