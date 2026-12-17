import Desingularization.CommutativeAlgebra.KrullDimAndTrdeg
import Desingularization.CommutativeAlgebra.KrullDimMvPolynomial
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.DimensionOverPrime.AlgebraicIndependence
import Desingularization.SemistableReduction.LogChartAlgebra.DimensionFormula
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.DimensionOverPrime.QuotientDimensionBound
section
universe u
open MvPolynomial

variable {k A : Type u} [CommRing k] [IsDomain k] [IsNoetherianRing k] [CommRing A] [IsDomain A]
  [Algebra k A] [FaithfulSMul k A]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.DimensionOverPrime.liesOver_span_of_mem (p : k) (hpm : (Ideal.span {p}).IsMaximal) (I : Ideal A) (hpI : algebraMap k A p ∈ I)
    (hI : I ≠ ⊤) : I.LiesOver (Ideal.span {p}) := by
  refine ⟨hpm.eq_of_le ?_ ?_⟩
  · intro h
    apply hI
    rw [Ideal.eq_top_iff_one]
    have : (1 : k) ∈ I.under k := by rw [h]; exact Submodule.mem_top
    rw [Ideal.under_def, Ideal.mem_comap, map_one] at this
    exact this
  · rw [Ideal.span_singleton_le_iff_mem]
    exact hpI

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.DimensionOverPrime.exists_ringKrullDim_quotient_eq_le_trdeg (p : k) (hpm : (Ideal.span {p}).IsMaximal) (hp0 : p ≠ 0) [Algebra.FiniteType k A]
    (hJ : Ideal.span {algebraMap k A p} ≠ ⊤) :
    ∃ s : ℕ, ringKrullDim (A ⧸ Ideal.span {algebraMap k A p}) = s ∧ (s : Cardinal) ≤ Algebra.trdeg k A := by
  set J := Ideal.span {algebraMap k A p} with hJdef
  have : J.LiesOver (Ideal.span {p}) := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.DimensionOverPrime.liesOver_span_of_mem p hpm J (Ideal.mem_span_singleton_self _) hJ
  have : (Ideal.span {p}).IsMaximal := hpm
  let _ := Ideal.Quotient.field (Ideal.span {p})
  have hpu : ¬ IsUnit p := fun h => hpm.ne_top (Ideal.span_singleton_eq_top.mpr h)
  have : Nontrivial (A ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ
  have : Algebra.FiniteType (k ⧸ Ideal.span {p}) (A ⧸ J) :=
    Algebra.FiniteType.of_restrictScalars_finiteType k _ _
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg (k ⧸ Ideal.span {p}) (A ⧸ J)
  let _ : Algebra (MvPolynomial (Fin s) (k ⧸ Ideal.span {p})) (A ⧸ J) := g.toRingHom.toAlgebra
  have : FaithfulSMul (MvPolynomial (Fin s) (k ⧸ Ideal.span {p})) (A ⧸ J) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have : Algebra.IsIntegral (MvPolynomial (Fin s) (k ⧸ Ideal.span {p})) (A ⧸ J) := ⟨hint⟩
  refine ⟨s, ?_, ?_⟩
  · rw [_root_.Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.ringKrullDim_eq_of_isIntegral (MvPolynomial (Fin s) (k ⧸ Ideal.span {p})) (A ⧸ J),
      _root_.Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.ringKrullDim_mvPolynomial_fin]
  · let y : Fin s → A ⧸ J := fun i => g (X i)
    have hy : AlgebraicIndependent (k ⧸ Ideal.span {p}) y := by
      rw [algebraicIndependent_iff_injective_aeval]
      have : aeval y = g := (MvPolynomial.aeval_unique g).symm
      rw [this]
      exact hinj
    let x : Fin s → A := fun i => (Ideal.Quotient.mk_surjective (y i)).choose
    have hxy : (fun i => Ideal.Quotient.mk J (x i)) = y :=
      funext fun i => (Ideal.Quotient.mk_surjective (y i)).choose_spec
    have hx : AlgebraicIndependent k x := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.DimensionOverPrime.algebraicIndependent_of_algebraicIndependent_quotient p hpu hp0 J x (hxy ▸ hy)
    have h := hx.lift_cardinalMk_le_trdeg
    simpa using h

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.DimensionOverPrime.QuotientDimensionBound
