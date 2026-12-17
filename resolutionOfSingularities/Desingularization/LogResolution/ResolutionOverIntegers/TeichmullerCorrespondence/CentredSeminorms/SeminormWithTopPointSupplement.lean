import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.SeminormWithTopPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.SeminormWithTopPointSupplement
section
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltUniformizerSeminorm.untiltUniformizer_dvd_p (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) : ∃ z : D.R, (p : D.R) = D.πR * z := by
  obtain ⟨z, hz⟩ := (D.modπ 1).2 (p : D.R) ⟨D.C.g, by
    rw [map_natCast, pow_one, ← map_natCast (Ideal.Quotient.mk _)]
    refine Ideal.Quotient.eq.2 ?_
    have : (p : D.S) - (∏ i, D.C.coord i ^ D.C.α i) * D.C.g = D.C.equation p := rfl
    rw [this]; exact Ideal.mem_span_singleton_self _⟩
  exact ⟨z, by rw [hz, pow_one]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltUniformizerSeminorm.natCast_p_ne_zero [Algebra Λ (WittVector p O)] [FaithfulSMul Λ K] : (p : K) ≠ 0 := by
  intro h
  have hΛ : (p : Λ) = 0 := by
    apply FaithfulSMul.algebraMap_injective Λ K
    rw [map_natCast, map_zero]; exact h
  haveI : Nontrivial O := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).one_lt.ne'
  apply WittVector.p_nonzero p O
  rw [← map_natCast (algebraMap Λ (WittVector p O)), hΛ, map_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltUniformizerSeminorm.untiltUniformizer_ne_zero [Algebra Λ (WittVector p O)] [FaithfulSMul Λ K] (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) :
    ((D.πR : D.R) : K) ≠ 0 := by
  intro h
  obtain ⟨z, hz⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltUniformizerSeminorm.untiltUniformizer_dvd_p D
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltUniformizerSeminorm.natCast_p_ne_zero (O := O) (Λ := Λ) (K := K) (p := p)
  have := congrArg (fun x : D.R => (x : K)) hz
  simp only [Subalgebra.coe_mul, h, zero_mul] at this
  simpa using this
end

end

end Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.SeminormWithTopPointSupplement
