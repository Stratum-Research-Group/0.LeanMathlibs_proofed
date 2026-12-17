import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.CoordinatesModP
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.ReductionToTorsorRing
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.ReductionToTorsorRingSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.UnitLocalizationDomain
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.UniversalShiftRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.UnitLocalizationDomainSupplement
section

section

open MvPolynomial

universe w

variable {p : ℕ} [Fact p.Prime] {n nB r' : ℕ} {S : Type w} [CommRing S]
variable (Ch : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (τL : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.LocalTorsorMap p Ch r' nB)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.unitPreimageSubmonoid_le_nonZeroDivisors [Nontrivial (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.universalRing τL.h τL.tau)] [IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.modP p S)] : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.unitPreimageSubmonoid Ch τL ≤ nonZeroDivisors (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.modPPolyRing p n r' nB S) := by
  intro m hm
  have hu : IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.polyToUniversal Ch τL m) := (IsUnit.mem_submonoid_iff _).1 (Submonoid.mem_comap.1 hm)
  refine mem_nonZeroDivisors_of_ne_zero ?_
  rintro rfl
  rw [map_zero] at hu
  exact not_isUnit_zero hu

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.isDomain_unitLocalization [Nontrivial (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.universalRing τL.h τL.tau)] [IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.modP p S)] : IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.unitLocalization Ch τL) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.unitLocalization Ch τL) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.unitPreimageSubmonoid_le_nonZeroDivisors Ch τL)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.essFiniteType_unitLocalization [Algebra (ZMod p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.modP p S)] : Algebra.EssFiniteType (ZMod p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.unitLocalization Ch τL) := by
  letI : Algebra (MvPolynomial (Fin n) ℤ) S := Ch.τ.toAlgebra
  haveI : Algebra.EssFiniteType (MvPolynomial (Fin n) ℤ) S := Ch.eft
  haveI : Algebra.EssFiniteType ℤ S := Algebra.EssFiniteType.comp ℤ (MvPolynomial (Fin n) ℤ) S
  haveI : Algebra.EssFiniteType (ZMod p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.modP p S) := Algebra.EssFiniteType.of_comp ℤ (ZMod p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.modP p S)
  haveI : Algebra.EssFiniteType (ZMod p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.modPPolyRing p n r' nB S) := Algebra.EssFiniteType.comp (ZMod p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.modP p S) _
  infer_instance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.coordInLocalization_ne_zero [Nontrivial (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.universalRing τL.h τL.tau)] [IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.modP p S)] (i : Fin n) : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.coordInLocalization Ch τL i ≠ 0 := by
  intro h
  have hinj := IsLocalization.injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.unitLocalization Ch τL) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.unitPreimageSubmonoid_le_nonZeroDivisors Ch τL)
  have h1 : (MvPolynomial.C (Ideal.Quotient.mk _ (Ch.coord i)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.modPPolyRing p n r' nB S) = 0 :=
    hinj (by rw [map_zero]; exact h)
  rw [MvPolynomial.C_eq_zero] at h1
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.coord_ne_zero_mod_p Ch i h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.monomialEquation_ne_zero [Nontrivial (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.universalRing τL.h τL.tau)] [IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.modP p S)] : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.monomialEquation Ch τL ≠ 0 := by
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.isDomain_unitLocalization Ch τL
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.monomialEquation, Finset.prod_ne_zero_iff]
  intro i _
  exact pow_ne_zero _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.coordInLocalization_ne_zero Ch τL i)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.isPrime_span_mk_coord_of_isDomain (i : Fin n) (hi : IsDomain (S ⧸ Ideal.span {(p : S), Ch.coord i})) :
    (Ideal.span {Ideal.Quotient.mk (Ideal.span {(p : S)}) (Ch.coord i)}).IsPrime := by
  have e := DoubleQuot.quotQuotEquivQuotSup (Ideal.span {(p : S)}) (Ideal.span {Ch.coord i})
  rw [Ideal.map_span, Set.image_singleton] at e
  rw [Ideal.span_insert] at hi
  rw [← Ideal.Quotient.isDomain_iff_prime]
  exact Function.Injective.isDomain e.toRingHom e.injective

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.prime_or_isUnit_coordInLocalization [Nontrivial (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.universalRing τL.h τL.tau)] [IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.modP p S)] (i : Fin n)
    (hi : IsDomain (S ⧸ Ideal.span {(p : S), Ch.coord i})) : Prime (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.coordInLocalization Ch τL i) ∨ IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.coordInLocalization Ch τL i) := by
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.isDomain_unitLocalization Ch τL
  set J := Ideal.span {Ideal.Quotient.mk (Ideal.span {(p : S)}) (Ch.coord i)}
  haveI hJ : J.IsPrime := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.isPrime_span_mk_coord_of_isDomain Ch i hi
  have hJ' : (Ideal.map (MvPolynomial.C : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.modP p S →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.modPPolyRing p n r' nB S) J).IsPrime := by
    rw [← Ideal.Quotient.isDomain_iff_prime]
    have e := (MvPolynomial.quotientEquivQuotientMvPolynomial (σ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.PolyVars n r' nB) J).symm
    exact Function.Injective.isDomain e.toRingHom e.injective
  have hmap : Ideal.map (MvPolynomial.C : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.modP p S →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.modPPolyRing p n r' nB S) J =
      Ideal.span {MvPolynomial.C (Ideal.Quotient.mk (Ideal.span {(p : S)}) (Ch.coord i))} := by
    rw [Ideal.map_span, Set.image_singleton]
  by_cases hd : Disjoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.unitPreimageSubmonoid Ch τL : Set (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.modPPolyRing p n r' nB S)) (Ideal.map (MvPolynomial.C : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.modP p S →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.modPPolyRing p n r' nB S) J)
  · left
    have hK := IsLocalization.isPrime_of_isPrime_disjoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.unitPreimageSubmonoid Ch τL) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.unitLocalization Ch τL) _ hJ' hd
    rw [hmap, Ideal.map_span, Set.image_singleton] at hK
    exact (Ideal.span_singleton_prime (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.coordInLocalization_ne_zero Ch τL i)).1 hK
  · right
    obtain ⟨m, hm, hmJ⟩ := Set.not_disjoint_iff.1 hd
    rw [hmap, SetLike.mem_coe, Ideal.mem_span_singleton'] at hmJ
    obtain ⟨c, hc⟩ := hmJ
    have hu : IsUnit (algebraMap _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.unitLocalization Ch τL) m) := IsLocalization.map_units (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.unitLocalization Ch τL) (⟨m, hm⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.unitPreimageSubmonoid Ch τL)
    rw [← hc, map_mul] at hu
    exact isUnit_of_mul_isUnit_right hu

end

end

end Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.UnitLocalizationDomainSupplement
