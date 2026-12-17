import Mathlib
import Foliation.Curves.GlobalStep.DivisorialIsIzumiDivisorial
import Foliation.Curves.GaloisCharts.WeightedOrderStatements

set_option linter.style.haveILetI false

namespace Foliation.Curves.GaloisCharts

open IsLocalRing Statement.CompleteModels Desingularization.LogRegularModels Compat.Torification

universe u

theorem trdeg_fractionRing_quotient_maximal_eq_zero {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (P : Ideal A) [hP : P.IsMaximal] :
    Algebra.trdeg k (FractionRing (A ⧸ P)) = 0 := by
  letI : Field (A ⧸ P) := Ideal.Quotient.field P
  haveI : Module.Finite k (A ⧸ P) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ P)
  haveI : Algebra.IsAlgebraic k (A ⧸ P) := Algebra.IsAlgebraic.of_finite k (A ⧸ P)
  haveI : Algebra.IsAlgebraic (A ⧸ P) (FractionRing (A ⧸ P)) :=
    IsLocalization.isAlgebraic (FractionRing (A ⧸ P)) (nonZeroDivisors (A ⧸ P))
  haveI : Algebra.IsAlgebraic k (FractionRing (A ⧸ P)) := Algebra.IsAlgebraic.trans k (A ⧸ P) _
  exact trdeg_eq_zero_iff.2 inferInstance

theorem krullDimClosedPointEqTrdeg : KrullDimClosedPointEqTrdeg.{u} := by
  intro k L _ _ _ _ A hfg hfrac P hP O hO _
  haveI := GlobalStep.perfectBaseField_of_charZero' k
  haveI : IsFractionRing A L := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isFractionRing_of_spansFractionField hfrac
  haveI : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hfg
  obtain ⟨n, hn⟩ := GlobalStep.trdeg_finite_of_fg_fractionField A hfrac hfg
  obtain ⟨h, d, hh, hd, hs⟩ := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.dimensionFormula k A n
    (by rw [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.TrdegResidueField.trdeg_fractionRing_eq A, hn]) P hP.isPrime
  have hd0 : d = 0 := by
    rw [trdeg_fractionRing_quotient_maximal_eq_zero P] at hd
    exact_mod_cast hd.symm
  have hOeq : O = localizationAt A P := by
    apply SetLike.coe_injective
    rw [hO]; ext z
    exact (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_localizationAt_iff hP.isPrime).symm
  subst hOeq
  letI : Algebra A (localizationAt A P) := (Subalgebra.inclusion (GlobalStep.le_localizationAt A P)).toRingHom.toAlgebra
  haveI := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocalizationAtPrime_localizationAt hP.isPrime (GlobalStep.le_localizationAt A P)
  refine ⟨n, ?_, hn⟩
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height P (localizationAt A P), hh]
  have : h = n := by omega
  subst this; rfl

end Foliation.Curves.GaloisCharts
