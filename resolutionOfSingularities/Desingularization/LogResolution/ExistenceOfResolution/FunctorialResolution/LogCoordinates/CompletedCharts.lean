import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.CompletedJacobian
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.JacobianDeterminant
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.CompletedCharts
open KaehlerDifferential MvPolynomial

universe u w

section

variable {n n' : ℕ} {S S' : Type w} [CommRing S] [CommRing S']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.formallyEtale_completedCoordinates (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S') (Φ : S →+* S') (e : Fin n → Fin n') (L' : Type w) [CommRing L']
    [Algebra S' L'] [Algebra.FormallyEtale S' L'] (hu : IsUnit (algebraMap S' L' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedJacobian C C' Φ e).det)) :
    ((aeval (fun k => algebraMap S' L' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedCoordinates C C' Φ e k)) : MvPolynomial (Fin n') ℤ →ₐ[ℤ] L') :
      MvPolynomial (Fin n') ℤ →+* L').FormallyEtale :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.formallyEtale_of_localization (Q := ℤ) C'.τ.toIntAlgHom C'.etale (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedCoordinates C C' Φ e) _
    (fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.det_smul_kaehlerD_mem_span C C' Φ e i) hu (RingHom.formallyEtale_algebraMap.2 inferInstance)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.essFiniteType_of_algebra (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S') (L' : Type w) [CommRing L'] [Algebra S' L'] [Algebra.EssFiniteType S' L']
    (f : MvPolynomial (Fin n') ℤ →+* L') : f.EssFiniteType := by
  letI := C'.τ.toAlgebra
  haveI : IsScalarTower ℤ (MvPolynomial (Fin n') ℤ) S' := IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)
  haveI : Algebra.EssFiniteType (MvPolynomial (Fin n') ℤ) S' := C'.eft
  haveI : Algebra.EssFiniteType ℤ S' := Algebra.EssFiniteType.comp ℤ (MvPolynomial (Fin n') ℤ) S'
  haveI : Algebra.EssFiniteType ℤ L' := Algebra.EssFiniteType.comp ℤ S' L'
  letI := f.toAlgebra
  haveI : IsScalarTower ℤ (MvPolynomial (Fin n') ℤ) L' := IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)
  exact Algebra.EssFiniteType.of_comp ℤ (MvPolynomial (Fin n') ℤ) L'

open Classical in
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedChart (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S') (Φ : S →+* S') {e : Fin n → Fin n'}
    (he : Function.Injective e) (L' : Type w) [CommRing L'] [Algebra S' L']
    (hfe : ((aeval (fun k => algebraMap S' L' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedCoordinates C C' Φ e k)) : MvPolynomial (Fin n') ℤ →ₐ[ℤ] L') :
      MvPolynomial (Fin n') ℤ →+* L').FormallyEtale) [Algebra.EssFiniteType S' L'] : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' L' where
  xs := Finset.univ.filter fun k => ∃ i ∈ C.xs, e i = k
  τ := ((aeval (fun k => algebraMap S' L' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedCoordinates C C' Φ e k)) : MvPolynomial (Fin n') ℤ →ₐ[ℤ] L') :
      MvPolynomial (Fin n') ℤ →+* L')
  etale := hfe
  eft := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.essFiniteType_of_algebra C' L' _
  α k := if h : ∃ i, e i = k then C.α h.choose else 0
  α_pos k hk := by
    obtain ⟨i, hi, rfl⟩ := (Finset.mem_filter.1 hk).2
    have h : ∃ i', e i' = e i := ⟨i, rfl⟩
    rw [dif_pos h, he h.choose_spec]
    exact C.α_pos i hi
  α_zero k hk := by
    by_cases h : ∃ i, e i = k
    · rw [dif_pos h]
      apply C.α_zero
      intro hi
      exact hk (Finset.mem_filter.2 ⟨Finset.mem_univ _, h.choose, hi, h.choose_spec⟩)
    · rw [dif_neg h]
  g := algebraMap S' L' (Φ C.g)

variable (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S') (Φ : S →+* S') {e : Fin n → Fin n'} (he : Function.Injective e)
  (L' : Type w) [CommRing L'] [Algebra S' L']
  (hfe : ((aeval (fun k => algebraMap S' L' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedCoordinates C C' Φ e k)) : MvPolynomial (Fin n') ℤ →ₐ[ℤ] L') :
      MvPolynomial (Fin n') ℤ →+* L').FormallyEtale) [Algebra.EssFiniteType S' L']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedChart_coordinate (k : Fin n') : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedChart C C' Φ he L' hfe).coord k = algebraMap S' L' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedCoordinates C C' Φ e k) := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.coord, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedChart]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedChart_coordinate_embedding (i : Fin n) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedChart C C' Φ he L' hfe).coord (e i) = algebraMap S' L' (Φ (C.coord i)) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedChart_coordinate, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedCoordinates_apply_embedding C C' Φ he]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedChart_mem_logCoordinates_iff (i : Fin n) : e i ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedChart C C' Φ he L' hfe).xs ↔ i ∈ C.xs := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedChart, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i', hi', h⟩
    rwa [← he h]
  · intro hi
    exact ⟨i, hi, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedChart_mem_logCoordinates_range (k : Fin n') (hk : k ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedChart C C' Φ he L' hfe).xs) : ∃ i, e i = k := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedChart, Finset.mem_filter, Finset.mem_univ, true_and] at hk
  obtain ⟨i, -, h⟩ := hk
  exact ⟨i, h⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedChart_exponent (i : Fin n) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedChart C C' Φ he L' hfe).α (e i) = C.α i := by
  have h : ∃ i', e i' = e i := ⟨i, rfl⟩
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedChart]
  rw [dif_pos h, he h.choose_spec]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedChart_unit : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedChart C C' Φ he L' hfe).g = algebraMap S' L' (Φ C.g) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedChart_monomial : ∏ k, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedChart C C' Φ he L' hfe).coord k ^ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedChart C C' Φ he L' hfe).α k =
    algebraMap S' L' (Φ (∏ i, C.coord i ^ C.α i)) := by
  rw [map_prod, map_prod]
  symm
  refine Fintype.prod_of_injective e he _ _ (fun k hk => ?_) (fun i => ?_)
  · rw [(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedChart C C' Φ he L' hfe).α_zero k (fun hx => hk (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedChart_mem_logCoordinates_range C C' Φ he L' hfe k hx)), pow_zero]
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedChart_coordinate_embedding, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedChart_exponent, map_pow, map_pow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedChart_specialFiberEquation (p : ℕ) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedChart C C' Φ he L' hfe).equation p = algebraMap S' L' (Φ (C.equation p)) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedChart_monomial, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedChart_unit, map_sub, map_sub, map_mul, map_mul, map_natCast, map_natCast]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.CompletedCharts
