import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialFreeLocalization
import Desingularization.LogResolution.LogChartAlgebra.DimensionFormula
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim
universe u

attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem trdeg_eq_of_isLocalization (κ R S : Type u) [Field κ] [CommRing R] [CommRing S] [IsDomain R] [IsDomain S] [Algebra κ R]
    [Algebra κ S] [Algebra R S] [IsScalarTower κ R S] (T : Submonoid R) [IsLocalization T S]
    (hinj : Function.Injective (algebraMap R S)) :
    Algebra.trdeg κ R = Algebra.trdeg κ S := by
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).2 hinj
  have : Algebra.IsAlgebraic R S := IsLocalization.isAlgebraic S T
  have h0 : Algebra.trdeg R S = 0 := trdeg_eq_zero
  have := trdeg_add_eq κ R (A := S)
  rw [h0, add_zero] at this
  exact this

theorem monoidPolyDomainKrullDim : MonoidPolyDomainKrullDim.{u} := by
  intro κ _ r M c hM
  have : AddMonoid.FG M := (AddMonoid.fg_iff_addSubmonoid_fg M).2 hM
  set n := groupRank M
  have : IsDomain (AddMonoidAlgebra κ (Fin n →₀ ℕ)) := (inferInstance : IsDomain (MvPolynomial (Fin n) κ))
  have : IsNoetherianRing (AddMonoidAlgebra κ (Fin n →₀ ℕ)) :=
    (inferInstance : IsNoetherianRing (MvPolynomial (Fin n) κ))
  let _ : Algebra (AddMonoidAlgebra κ (Fin n →₀ ℕ)) (AddMonoidAlgebra κ (groupSpan M)) :=
    (AddMonoidAlgebra.mapDomainRingHom κ (basisCombination M)).toAlgebra
  have : IsLocalization (monomials κ (Fin n →₀ ℕ)) (AddMonoidAlgebra κ (groupSpan M)) :=
    isLocalization_mapDomain_of_injective κ (basisCombination M) (basisCombination_injective M) (exists_eq_basisCombination_sub M)
  have hmono : monomials κ (Fin n →₀ ℕ) ≤ nonZeroDivisors (AddMonoidAlgebra κ (Fin n →₀ ℕ)) := by
    rintro _ ⟨a, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (by simp)
  have : IsDomain (AddMonoidAlgebra κ (groupSpan M)) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _ hmono
  let _ : Algebra (AddMonoidAlgebra κ M) (AddMonoidAlgebra κ (groupSpan M)) :=
    (AddMonoidAlgebra.mapDomainRingHom κ (toGroupSpan M)).toAlgebra
  have : IsLocalization (monomials κ M) (AddMonoidAlgebra κ (groupSpan M)) :=
    isLocalization_mapDomain_of_injective κ (toGroupSpan M) (toGroupSpan_injective M) (exists_eq_toGroupSpan_sub M)
  have hinjM : Function.Injective (algebraMap (AddMonoidAlgebra κ M) (AddMonoidAlgebra κ (groupSpan M))) :=
    AddMonoidAlgebra.mapDomain_injective (toGroupSpan_injective M)
  have hinjB : Function.Injective
      (algebraMap (AddMonoidAlgebra κ (Fin n →₀ ℕ)) (AddMonoidAlgebra κ (groupSpan M))) :=
    AddMonoidAlgebra.mapDomain_injective (basisCombination_injective M)
  have : IsDomain (AddMonoidAlgebra κ M) := hinjM.isDomain _
  refine ⟨inferInstance, ?_⟩
  have hT1 : IsScalarTower κ (MvPolynomial (Fin c) (AddMonoidAlgebra κ M))
      (MvPolynomial (Fin c) (AddMonoidAlgebra κ (groupSpan M))) := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    simp [AddMonoidAlgebra.coe_algebraMap]
    change _ = AddMonoidAlgebra.mapDomain (toGroupSpan M) (AddMonoidAlgebra.single 0 x)
    rw [AddMonoidAlgebra.mapDomain_single, map_zero]
  have hT0 : IsScalarTower κ (MvPolynomial (Fin c) (AddMonoidAlgebra κ (Fin n →₀ ℕ)))
      (MvPolynomial (Fin c) (AddMonoidAlgebra κ (groupSpan M))) := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    simp [AddMonoidAlgebra.coe_algebraMap]
    change _ = AddMonoidAlgebra.mapDomain (basisCombination M) (AddMonoidAlgebra.single 0 x)
    rw [AddMonoidAlgebra.mapDomain_single, map_zero]
  have e1 := trdeg_eq_of_isLocalization κ (MvPolynomial (Fin c) (AddMonoidAlgebra κ M))
    (MvPolynomial (Fin c) (AddMonoidAlgebra κ (groupSpan M))) ((monomials κ M).map (MvPolynomial.C (σ := Fin c)))
    (MvPolynomial.map_injective _ hinjM)
  have e0 := trdeg_eq_of_isLocalization κ (MvPolynomial (Fin c) (AddMonoidAlgebra κ (Fin n →₀ ℕ)))
    (MvPolynomial (Fin c) (AddMonoidAlgebra κ (groupSpan M))) ((monomials κ (Fin n →₀ ℕ)).map (MvPolynomial.C (σ := Fin c)))
    (MvPolynomial.map_injective _ hinjB)
  obtain ⟨s, hs1, hs2⟩ := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.exists_ringKrullDim_eq_and_trdeg_eq κ (MvPolynomial (Fin c) (AddMonoidAlgebra κ M))
  obtain ⟨s', hs1', hs2'⟩ := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.exists_ringKrullDim_eq_and_trdeg_eq κ
    (MvPolynomial (Fin c) (AddMonoidAlgebra κ (Fin n →₀ ℕ)))
  have hss : s = s' := by
    have := hs2.symm.trans (e1.trans (e0.symm.trans hs2'))
    exact_mod_cast this
  have hd0 : ringKrullDim (MvPolynomial (Fin c) (AddMonoidAlgebra κ (Fin n →₀ ℕ))) = (n + c : ℕ) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing]
    have : ringKrullDim (AddMonoidAlgebra κ (Fin n →₀ ℕ)) = n :=
      Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.ringKrullDim_mvPolynomial_fin κ n
    rw [this, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    norm_cast
  rw [hs1, hss, ← hs1', hd0]

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim
