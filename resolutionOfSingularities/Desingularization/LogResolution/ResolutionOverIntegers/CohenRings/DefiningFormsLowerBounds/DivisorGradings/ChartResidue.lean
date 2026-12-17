import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.UntiltPointOfLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartLiftBalls
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.ChartResidue
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] (V : PerfectCompleteValuation p O)
variable {π : IdealSheaf Λ K} {U : PointSpace Λ K} (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) (j : c.S →+* WittVector p O)

noncomputable def quotientResidue : c.S ⧸ Ideal.span {c.C.definingEquation p} →+* UntiltRing V (j (c.C.definingEquation p)) :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp j) (by
    intro a ha
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    show Ideal.Quotient.mk _ (j (d * c.C.definingEquation p)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

noncomputable def residueOfChart : c.A →+* UntiltRing V (j (c.C.definingEquation p)) :=
  (quotientResidue V c j).comp c.fch.ι

theorem residueOfChart_of_toQuotient_eq (a : c.A) (s : c.S) (h : c.fch.ι a = Ideal.Quotient.mk _ s) :
    residueOfChart V c j a = Ideal.Quotient.mk _ (j s) := by
  rw [residueOfChart, RingHom.comp_apply, h]
  rfl

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.ChartResidue
