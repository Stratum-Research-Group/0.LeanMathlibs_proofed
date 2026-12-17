import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.TiltChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.NearnessRebasing
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis NNReal

universe u w

section
variable {p : ℕ} {Λ K κ Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing κ] [Field Kb] [Algebra κ Kb]

theorem tiltChart_definingEquation {n : ℕ} {S : Type w} [CommRing S] (C : StrictLogChart p n S) : (tiltChart C).definingEquation p = (p : S) := by
  simp [StrictLogChart.definingEquation, tiltChart]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart.toChartPresentation (D : DoubleChart p Λ K κ Kb) : ChartOfAffine D.C D.R (Ideal.span {D.πR}) where
  ι := D.ι
  hπ := by rw [Ideal.map_span, Set.image_singleton, D.hπ]
  modπ m := ⟨(D.modπ m).1, fun x hx => by
    obtain ⟨z, rfl⟩ := (D.modπ m).2 x hx
    rw [Ideal.span_singleton_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)⟩

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart.toTiltChartPresentation (D : DoubleChart p Λ K κ Kb) :
    ChartOfAffine (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.tiltChart D.C) D.Rb (Ideal.span {D.πRb}) where
  ι := (Ideal.quotEquivOfEq (by rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.tiltChart_definingEquation])).toRingHom.comp D.ιb
  hπ := by
    rw [Ideal.map_span, Set.image_singleton, RingHom.comp_apply, D.hπb]
    simp only [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, Ideal.quotEquivOfEq_mk]
    rfl
  modπ m := ⟨fun s => by
      obtain ⟨x, y, h⟩ := (D.modπb m).1 s
      refine ⟨x, y, ?_⟩
      have h' := congrArg (Ideal.quotEquivOfEq (I := Ideal.span {(p : D.S)})
        (J := Ideal.span {(Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.tiltChart D.C).definingEquation p}) (by rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.tiltChart_definingEquation])) h
      simp only [map_sub, map_mul, map_pow, Ideal.quotEquivOfEq_mk] at h'
      exact h',
    fun x ⟨y, hy⟩ => by
      have hy' : D.ιb x = Ideal.Quotient.mk _ (D.C.monomial ^ m * y) := by
        apply (Ideal.quotEquivOfEq (I := Ideal.span {(p : D.S)})
          (J := Ideal.span {(Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.tiltChart D.C).definingEquation p}) (by rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.tiltChart_definingEquation])).injective
        rw [Ideal.quotEquivOfEq_mk]
        exact hy
      obtain ⟨z, rfl⟩ := (D.modπb m).2 x ⟨y, hy'⟩
      rw [Ideal.span_singleton_pow]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
