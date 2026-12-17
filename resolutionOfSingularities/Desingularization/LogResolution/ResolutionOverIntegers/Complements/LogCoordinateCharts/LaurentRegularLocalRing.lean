import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LaurentPolynomialRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.Coaction
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RegularLaurentLocalization
universe u

def piFinSuccAddEquivProd (m : ℕ) : (Fin (m + 1) → ℤ) ≃+ ℤ × (Fin m → ℤ) where
  toFun f := (f 0, Fin.tail f)
  invFun p := Fin.cons p.1 p.2
  left_inv f := by simp
  right_inv p := by simp
  map_add' f g := by ext <;> simp [Fin.tail]

noncomputable def torusSuccRingEquivLaurent (R : Type u) [CommRing R] (m : ℕ) :
    AddMonoidAlgebra R (Fin (m + 1) → ℤ) ≃+* LaurentPolynomial (AddMonoidAlgebra R (Fin m → ℤ)) :=
  (AddMonoidAlgebra.domCongr R R (piFinSuccAddEquivProd m)).toRingEquiv.trans AddMonoidAlgebra.curryRingEquiv

theorem torusSuccRingEquivLaurent_algebraMap (R : Type u) [CommRing R] (m : ℕ) (r : R) :
    torusSuccRingEquivLaurent R m (algebraMap R _ r) =
      algebraMap (AddMonoidAlgebra R (Fin m → ℤ)) _ (algebraMap R (AddMonoidAlgebra R (Fin m → ℤ)) r) := by
  simp [torusSuccRingEquivLaurent, piFinSuccAddEquivProd, AddMonoidAlgebra.coe_algebraMap, LaurentPolynomial.algebraMap_apply]
  rfl

noncomputable def ringEquivTorusFinZero (R : Type u) [CommRing R] : R ≃+* AddMonoidAlgebra R (Fin 0 → ℤ) :=
  (AddMonoidAlgebra.uniqueRingEquiv (Fin 0 → ℤ)).symm

theorem ringEquivTorusFinZero_apply (R : Type u) [CommRing R] (r : R) :
    ringEquivTorusFinZero R r = algebraMap R _ r := by
  simp [ringEquivTorusFinZero, AddMonoidAlgebra.coe_algebraMap]

theorem laurent_isNoetherianRing_and_isRegularLocalRing_iff (m : ℕ) : ∀ (R : Type u) [CommRing R] [IsNoetherianRing R],
    IsNoetherianRing (AddMonoidAlgebra R (Fin m → ℤ)) ∧
    ∀ (Q : Ideal (AddMonoidAlgebra R (Fin m → ℤ))) [Q.IsPrime],
      IsRegularLocalRing (Localization.AtPrime Q) ↔
        IsRegularLocalRing (Localization.AtPrime
          (Q.comap (algebraMap R (AddMonoidAlgebra R (Fin m → ℤ))))) := by
  induction m with
  | zero =>
    intro R _ _
    refine ⟨isNoetherianRing_of_ringEquiv R (ringEquivTorusFinZero R), fun Q _ => ?_⟩
    have hc : Q.comap (ringEquivTorusFinZero R) = Q.comap (algebraMap R _) := by
      ext r; simp only [Ideal.mem_comap, ringEquivTorusFinZero_apply]
    rw [isRegularLocalRing_localization_comap_ringEquiv_iff (ringEquivTorusFinZero R) Q]
    exact ⟨Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.isRegularLocalRing_localization_of_eq hc, Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.isRegularLocalRing_localization_of_eq hc.symm⟩
  | succ m ih =>
    intro R _ _
    obtain ⟨hN, hQ⟩ := ih R
    have hL : IsNoetherianRing (LaurentPolynomial (AddMonoidAlgebra R (Fin m → ℤ))) :=
      IsLocalization.isNoetherianRing
        (Submonoid.powers (Polynomial.X : Polynomial (AddMonoidAlgebra R (Fin m → ℤ)))) _ inferInstance
    refine ⟨isNoetherianRing_of_ringEquiv _ (torusSuccRingEquivLaurent R m).symm, fun Q _ => ?_⟩
    rw [isRegularLocalRing_localization_comap_ringEquiv_iff (torusSuccRingEquivLaurent R m).symm Q, isRegularLocalRing_localization_laurentPolynomial_iff, hQ]
    have hc : ((Q.comap (torusSuccRingEquivLaurent R m).symm).comap (algebraMap _ _)).comap
        (algebraMap R (AddMonoidAlgebra R (Fin m → ℤ))) = Q.comap (algebraMap R _) := by
      ext r
      simp only [Ideal.mem_comap]
      rw [← torusSuccRingEquivLaurent_algebraMap, RingEquiv.symm_apply_apply]
    exact ⟨Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.isRegularLocalRing_localization_of_eq hc, Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.isRegularLocalRing_localization_of_eq hc.symm⟩

theorem isRegularLocalRing_localization_laurent_iff (R : Type u) [CommRing R] [IsNoetherianRing R] (m : ℕ)
    (Q : Ideal (AddMonoidAlgebra R (Fin m → ℤ))) [Q.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime Q) ↔
      IsRegularLocalRing (Localization.AtPrime (Q.comap (algebraMap R (AddMonoidAlgebra R (Fin m → ℤ))))) :=
  (laurent_isNoetherianRing_and_isRegularLocalRing_iff m R).2 Q

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.Coaction
