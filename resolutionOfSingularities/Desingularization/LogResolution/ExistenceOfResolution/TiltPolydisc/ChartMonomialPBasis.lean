import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartMonomialPBasisCondition
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FrobeniusMonomialExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FrobeniusMonomialExpansionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartMonomialPBasis
section
universe w

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.chartMonomialsFormPBasis {p : ℕ} [hp : Fact p.Prime] (n : ℕ) (S : Type w) [CommRing S] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartMonomialsFormPBasis p n S := by
  intro C s c
  classical
  by_cases hu : IsUnit (p : S)
  · refine ⟨0, ?_⟩
    rw [Ideal.span_singleton_eq_top.mpr hu]
    trivial
  let := C.τ.toAlgebra
  have : Algebra.FormallyEtale (MvPolynomial (Fin n) ℤ) S := C.etale
  have : Algebra.EssFiniteType (MvPolynomial (Fin n) ℤ) S := C.eft
  let I : Ideal S := Ideal.span {(p : S)}
  have : CharP (S ⧸ I) p := CharP.quotient S p (mem_nonunits_iff.mpr hu)
  have hpB : ((p : ℕ) : S ⧸ I) = 0 := CharP.cast_eq_zero _ p
  let t : Fin n → S ⧸ I := fun i => Ideal.Quotient.mk I (C.coord i)
  have ht : ∀ i, t i = algebraMap (MvPolynomial (Fin n) ℤ) (S ⧸ I) (MvPolynomial.X i) :=
    fun i => rfl
  have hall1 : ∀ c : S ⧸ I, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FrobeniusMonomialExpansion.IsFrobeniusMonomialExpansion p 1 t c := by
    intro c
    have hc := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FrobeniusMonomialExpansion.mem_adjoin_range_pow (MvPolynomial (Fin n) ℤ) (S ⧸ I) p hpB c
    induction hc using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨y, rfl⟩ := hx
      simpa using _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FrobeniusMonomialExpansion.isFrobeniusMonomialExpansion_pow_mul_prod p t 1 y 0
    | algebraMap r => exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FrobeniusMonomialExpansion.isFrobeniusMonomialExpansion_algebraMap p t ht 1 r
    | add x y _ _ hx hy => exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FrobeniusMonomialExpansion.isFrobeniusMonomialExpansion_add p t 1 hx hy
    | mul x y _ _ hx hy => exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FrobeniusMonomialExpansion.isFrobeniusMonomialExpansion_mul p t 1 hx hy
  obtain ⟨x, hx⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FrobeniusMonomialExpansion.isFrobeniusMonomialExpansion_of_forall_one p t hall1 s (Ideal.Quotient.mk I c)
  choose y hy using fun a => Ideal.Quotient.mk_surjective (I := I) (x a)
  refine ⟨y, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hx]
  simp only [map_sum, map_mul, map_pow, map_prod]
  rw [sub_eq_zero]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  exact (congrArg (fun z => z ^ p ^ s * ∏ i, t i ^ (a i : ℕ)) (hy a)).symm

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartMonomialPBasis
