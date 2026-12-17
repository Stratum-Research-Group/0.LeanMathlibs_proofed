import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartRefinement.EtaleNeighborhoodLifts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PolynomialChartExtension.FormallyEtaleCharts
open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped TensorProduct

universe u

section

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PolynomialChartExtension.splitVariablesEquiv (n k : ℕ) :
    MvPolynomial (Fin (n + k)) ℤ ≃ₐ[ℤ] MvPolynomial (Fin k) (MvPolynomial (Fin n) ℤ) :=
  (renameEquiv ℤ (finSumFinEquiv.symm.trans (Equiv.sumComm _ _))).trans (sumAlgEquiv ℤ (Fin k) (Fin n))

section
attribute [local instance] algebraMvPolynomial

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PolynomialChartExtension.formallyEtale_mvPolynomial_map {R : Type*} {T : Type*} [CommRing R] [CommRing T] (f : R →+* T) (hf : f.FormallyEtale)
    (σ : Type) : (MvPolynomial.map (σ := σ) f).FormallyEtale := by
  algebraize [f]
  have h1 : Algebra.FormallyEtale (MvPolynomial σ R) (MvPolynomial σ R ⊗[R] T) := inferInstance
  have h2 : Algebra.FormallyEtale (MvPolynomial σ R) (MvPolynomial σ T) :=
    Algebra.FormallyEtale.of_equiv (Algebra.IsPushout.equiv R (MvPolynomial σ R) T (MvPolynomial σ T))
  have h3 := RingHom.formallyEtale_algebraMap.2 h2
  convert h3 using 1
  rw [algebraMap_def]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PolynomialChartExtension.essFiniteType_mvPolynomial_map {R : Type*} {T : Type*} [CommRing R] [CommRing T] (f : R →+* T) (hf : f.EssFiniteType)
    (σ : Type) : (MvPolynomial.map (σ := σ) f).EssFiniteType := by
  algebraize [f]
  have h1 : Algebra.EssFiniteType (MvPolynomial σ R) (MvPolynomial σ R ⊗[R] T) := inferInstance
  have h2 : Algebra.EssFiniteType (MvPolynomial σ R) (MvPolynomial σ T) :=
    Algebra.EssFiniteType.of_surjective
      (Algebra.IsPushout.equiv R (MvPolynomial σ R) T (MvPolynomial σ T)).toAlgHom
      (Algebra.IsPushout.equiv R (MvPolynomial σ R) T (MvPolynomial σ T)).surjective
  have h3 := RingHom.essFiniteType_algebraMap.2 h2
  convert h3 using 1
  rw [algebraMap_def]
  rfl

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PolynomialChartExtension.formallyEtale_ringEquiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) :
    (e : A →+* B).FormallyEtale := by
  algebraize [(e : A →+* B)]
  exact Algebra.FormallyEtale.of_equiv (R := A) (A := A)
    { e with commutes' := fun _ => rfl }

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PolynomialChartExtension.essFiniteType_ringEquiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) :
    (e : A →+* B).EssFiniteType := by
  algebraize [(e : A →+* B)]
  exact Algebra.EssFiniteType.of_surjective (R := A) (S := A) (Algebra.ofId A B) e.surjective

section

variable {n : ℕ} {S : Type u} [CommRing S] (C0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (k : ℕ) (S'' : Type u) [CommRing S'']
  [Algebra (MvPolynomial (Fin k) S) S''] [Algebra.Etale (MvPolynomial (Fin k) S) S'']

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PolynomialChartExtension.polynomialChartMap : MvPolynomial (Fin (n + k)) ℤ →+* MvPolynomial (Fin k) S :=
  (MvPolynomial.map C0.τ).comp ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PolynomialChartExtension.splitVariablesEquiv n k).toRingEquiv : MvPolynomial (Fin (n + k)) ℤ →+* _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PolynomialChartExtension.polynomialChartMap_formallyEtale : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PolynomialChartExtension.polynomialChartMap C0 k).FormallyEtale :=
  RingHom.FormallyEtale.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PolynomialChartExtension.formallyEtale_ringEquiv _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PolynomialChartExtension.formallyEtale_mvPolynomial_map _ C0.etale _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PolynomialChartExtension.polynomialChartMap_essFiniteType : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PolynomialChartExtension.polynomialChartMap C0 k).EssFiniteType :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.essFiniteType_comp _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PolynomialChartExtension.essFiniteType_ringEquiv _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PolynomialChartExtension.essFiniteType_mvPolynomial_map _ C0.eft _)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PolynomialChartExtension.polynomialChart : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart (n + k) S'' where
  xs := C0.xs.map (Fin.castAddEmb k)
  τ := (algebraMap (MvPolynomial (Fin k) S) S'').comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PolynomialChartExtension.polynomialChartMap C0 k)
  etale := RingHom.FormallyEtale.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PolynomialChartExtension.polynomialChartMap_formallyEtale C0 k)
    (RingHom.formallyEtale_algebraMap.2 inferInstance)
  eft := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.essFiniteType_comp _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PolynomialChartExtension.polynomialChartMap_essFiniteType C0 k) (RingHom.essFiniteType_algebraMap.2 inferInstance)
  α := Fin.addCases C0.α (fun _ => 0)
  α_pos := by
    intro l hl
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hl
    simp only [Fin.coe_castAddEmb, Fin.addCases_left]
    exact C0.α_pos i hi
  α_zero := by
    intro l hl
    induction l using Fin.addCases with
    | left i =>
      simp only [Fin.addCases_left]
      exact C0.α_zero i (fun h => hl (Finset.mem_map.2 ⟨i, h, rfl⟩))
    | right a => simp only [Fin.addCases_right]
  g := algebraMap (MvPolynomial (Fin k) S) S'' (C C0.g)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PolynomialChartExtension.polynomialChart_coordinates : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PolynomialChartExtension.polynomialChart C0 k S'').xs = C0.xs.map (Fin.castAddEmb k) := rfl

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PolynomialChartExtension.FormallyEtaleCharts
