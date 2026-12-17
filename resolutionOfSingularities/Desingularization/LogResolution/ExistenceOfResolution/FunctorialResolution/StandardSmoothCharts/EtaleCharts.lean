import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Mathlib.RingTheory.RingHom.EssFiniteType
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.TensorProduct.MvPolynomial
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.EtaleCharts
open MvPolynomial

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.formallyEtale_ringEquiv {A A' : Type*} [CommRing A] [CommRing A'] (e : A ≃+* A') : (e : A →+* A').FormallyEtale := by
  let := (e : A →+* A').toAlgebra
  exact Algebra.FormallyEtale.of_equiv (AlgEquiv.ofRingEquiv (f := e) (fun _ => rfl))

attribute [local instance] MvPolynomial.algebraMvPolynomial in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.formallyEtale_mapMvPolynomial {R S : Type*} [CommRing R] [CommRing S] (τ : R →+* S) (hτ : τ.FormallyEtale) (σ : Type*) :
    (MvPolynomial.map τ : MvPolynomial σ R →+* MvPolynomial σ S).FormallyEtale := by
  algebraize [τ]
  have e := Algebra.IsPushout.equiv R (MvPolynomial σ R) S (MvPolynomial σ S)
  have : Algebra.FormallyEtale (MvPolynomial σ R) (MvPolynomial σ S) := Algebra.FormallyEtale.of_equiv e
  exact RingHom.formallyEtale_algebraMap.2 this

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.polynomialSumEquiv (n k : ℕ) : MvPolynomial (Fin (n + k)) ℤ ≃+* MvPolynomial (Fin k) (MvPolynomial (Fin n) ℤ) :=
  (MvPolynomial.renameEquiv ℤ (finSumFinEquiv.symm.trans (Equiv.sumComm _ _))).toRingEquiv.trans
    (MvPolynomial.sumRingEquiv ℤ (Fin k) (Fin n))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.polynomialSumEquiv_castAdd (n k : ℕ) (i : Fin n) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.polynomialSumEquiv n k (X (Fin.castAdd k i)) = C (X i) := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.polynomialSumEquiv, MvPolynomial.sumRingEquiv_X_inr]

section

variable {n k : ℕ} {S S₁ : Type u} [CommRing S] [CommRing S₁] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S)
  (ψ : MvPolynomial (Fin k) S →+* S₁) (hψ : ψ.Etale)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.etaleChartCoordinates : MvPolynomial (Fin (n + k)) ℤ →+* S₁ :=
  ψ.comp ((MvPolynomial.map C.τ).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.polynomialSumEquiv n k : MvPolynomial (Fin (n + k)) ℤ →+* _))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.etaleChartCoordinates_castAdd (i : Fin n) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.etaleChartCoordinates C ψ (X (Fin.castAdd k i)) = ψ (MvPolynomial.C (C.coord i)) := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.etaleChartCoordinates, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.polynomialSumEquiv_castAdd, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.coord]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.formallyEtale_etaleChartCoordinates (hψ : ψ.Etale) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.etaleChartCoordinates C ψ).FormallyEtale := by
  have h1 : ψ.FormallyEtale := by
    algebraize [ψ]
    exact RingHom.formallyEtale_algebraMap.2 inferInstance
  exact RingHom.FormallyEtale.comp (RingHom.FormallyEtale.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.formallyEtale_ringEquiv _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.formallyEtale_mapMvPolynomial _ C.etale _)) h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.essFiniteType_etaleChartCoordinates (hψ : ψ.Etale) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.etaleChartCoordinates C ψ).EssFiniteType := by
  have h1 : ψ.EssFiniteType := by
    algebraize [ψ]
    exact RingHom.essFiniteType_algebraMap.2 inferInstance
  have hC : (MvPolynomial.C : S →+* MvPolynomial (Fin k) S).EssFiniteType :=
    RingHom.FiniteType.essFiniteType (RingHom.finiteType_algebraMap.2 inferInstance)
  have hZ : (Int.castRingHom (MvPolynomial (Fin n) ℤ)).EssFiniteType := by
    rw [show Int.castRingHom (MvPolynomial (Fin n) ℤ) = algebraMap ℤ _ from RingHom.ext_int _ _]
    exact RingHom.FiniteType.essFiniteType (RingHom.finiteType_algebraMap.2 inferInstance)
  have hall : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.etaleChartCoordinates C ψ).comp (Int.castRingHom _)).EssFiniteType := by
    rw [show (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.etaleChartCoordinates C ψ).comp (Int.castRingHom _) = (ψ.comp MvPolynomial.C).comp (C.τ.comp (Int.castRingHom _)) from
      RingHom.ext_int _ _]
    exact RingHom.EssFiniteType.comp (RingHom.EssFiniteType.comp hZ C.eft) (RingHom.EssFiniteType.comp hC h1)
  exact RingHom.EssFiniteType.of_comp _ hall

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.etaleChart (hψ : ψ.Etale) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart (n + k) S₁ where
  xs := C.xs.map (Fin.castAddEmb k)
  τ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.etaleChartCoordinates C ψ
  etale := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.formallyEtale_etaleChartCoordinates C ψ hψ
  eft := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.essFiniteType_etaleChartCoordinates C ψ hψ
  α := Fin.append C.α (fun _ => 0)
  α_pos := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    simpa using C.α_pos j hj
  α_zero := by
    intro i hi
    refine Fin.addCases (fun j hj => ?_) (fun j _ => by simp) i hi
    have : j ∉ C.xs := fun h => hj (Finset.mem_map.mpr ⟨j, h, rfl⟩)
    simpa using C.α_zero j this
  g := ψ (MvPolynomial.C C.g)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.etaleChart_coordinate_castAdd (hψ : ψ.Etale) (i : Fin n) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.etaleChart C ψ hψ).coord (Fin.castAdd k i) = ψ (MvPolynomial.C (C.coord i)) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.etaleChartCoordinates_castAdd C ψ i

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.etaleChart_exponent_castAdd (hψ : ψ.Etale) (i : Fin n) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.etaleChart C ψ hψ).α (Fin.castAdd k i) = C.α i := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.etaleChart]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.etaleChart_exponent_natAdd (hψ : ψ.Etale) (j : Fin k) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.etaleChart C ψ hψ).α (Fin.natAdd n j) = 0 := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.etaleChart]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.etaleChart_unit (hψ : ψ.Etale) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.etaleChart C ψ hψ).g = ψ (MvPolynomial.C C.g) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.etaleChart_specialFiberEquation (p : ℕ) (hψ : ψ.Etale) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.etaleChart C ψ hψ).equation p = ψ (MvPolynomial.C (C.equation p)) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation, Fin.prod_univ_add]
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.etaleChart_coordinate_castAdd, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.etaleChart_exponent_castAdd, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.etaleChart_exponent_natAdd, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.etaleChart_unit, pow_zero, Finset.prod_const_one, mul_one,
    map_sub, map_mul, map_natCast, map_prod, map_pow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.etaleChart_monomial (hψ : ψ.Etale) :
    ∏ i, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.etaleChart C ψ hψ).coord i ^ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.etaleChart C ψ hψ).α i = ψ (MvPolynomial.C (∏ i, C.coord i ^ C.α i)) := by
  rw [Fin.prod_univ_add]
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.etaleChart_coordinate_castAdd, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.etaleChart_exponent_castAdd, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.etaleChart_exponent_natAdd, pow_zero, Finset.prod_const_one, mul_one, map_prod,
    map_pow]

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.EtaleCharts
