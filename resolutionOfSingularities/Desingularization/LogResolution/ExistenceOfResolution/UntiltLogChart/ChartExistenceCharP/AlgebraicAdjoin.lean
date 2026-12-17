import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartExistenceCharP.IndependenceOfKernel
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartExistenceCharP.AlgebraicAdjoin
section

open MvPolynomial

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartExistenceCharP.isAlgebraic_adjoin {n : ℕ} {K : Type u} [Field K] (kb : Type u) [CommRing kb] [Algebra kb K]
    (ρ : MvPolynomial (Fin n) ℤ →+* K)
    (hU : letI := ρ.toAlgebra; Algebra.FormallyUnramified (MvPolynomial (Fin n) ℤ) K)
    (hE : letI := ρ.toAlgebra; Algebra.EssFiniteType (MvPolynomial (Fin n) ℤ) K) :
    Algebra.IsAlgebraic (Algebra.adjoin kb (Set.range fun i => ρ (X i))) K := by
  set y : Fin n → K := fun i => ρ (X i) with hy
  set D := Algebra.adjoin kb (Set.range y)
  let ρD : MvPolynomial (Fin n) ℤ →+* D :=
    (aeval (R := ℤ) (fun i => (⟨y i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : D))).toRingHom
  have hρD : ∀ f, ((ρD f : D) : K) = ρ f := by
    have hcomp : (D.val.toRingHom).comp ρD = ρ := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [ρD]
      · intro i; simp [ρD, y]
    intro f
    exact congrArg (fun φ : MvPolynomial (Fin n) ℤ →+* K => φ f) hcomp
  obtain ⟨L, _, _, _⟩ : ∃ (L : Type u) (_ : Field L) (_ : Algebra D L), IsFractionRing D L :=
    ⟨FractionRing D, inferInstance, inferInstance, inferInstance⟩
  have hinj : Function.Injective (algebraMap D K) := Subtype.val_injective
  letI : Algebra L K := (IsFractionRing.lift hinj : L →+* K).toAlgebra
  have : IsScalarTower D L K := IsScalarTower.of_algebraMap_eq (fun d => by
    rw [RingHom.algebraMap_toAlgebra, IsFractionRing.lift_algebraMap])
  letI iT : Algebra (MvPolynomial (Fin n) ℤ) K := ρ.toAlgebra
  letI : Algebra (MvPolynomial (Fin n) ℤ) L := ((algebraMap D L).comp ρD).toAlgebra
  have : IsScalarTower (MvPolynomial (Fin n) ℤ) L K := IsScalarTower.of_algebraMap_eq (fun f => by
    show ρ f = IsFractionRing.lift hinj (algebraMap D L (ρD f))
    rw [IsFractionRing.lift_algebraMap]
    exact (hρD f).symm)
  have : Algebra.FormallyUnramified (MvPolynomial (Fin n) ℤ) K := hU
  have : Algebra.EssFiniteType (MvPolynomial (Fin n) ℤ) K := hE
  have : Algebra.FormallyUnramified L K :=
    Algebra.FormallyUnramified.of_restrictScalars (MvPolynomial (Fin n) ℤ) L K
  have : Algebra.EssFiniteType L K := Algebra.EssFiniteType.of_comp (MvPolynomial (Fin n) ℤ) L K
  have : Algebra.IsSeparable L K := Algebra.FormallyUnramified.isSeparable L K
  have : Algebra.IsAlgebraic L K := inferInstance
  exact IsFractionRing.comap_isAlgebraic_iff.mpr this

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartExistenceCharP.AlgebraicAdjoin
