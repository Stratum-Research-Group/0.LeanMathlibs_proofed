import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.WittVectorResidue
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.CoordinateUnits
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.GradedEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydisc
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GaussPointAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormRestricted
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SeminormPoint
open AddMonoidAlgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin
universe u

namespace UniformizerInverseAdjoin

theorem exists_not_mem_mul_mem_of_mem_localizationAt {k K : Type u} [CommRing k] [Field K] [Algebra k K] {A : Subalgebra k K} {𝔭 : Ideal A}
    (h𝔭 : 𝔭.IsPrime) {f : K} (hf : f ∈ localizationAt A 𝔭) : ∃ b : A, b ∉ 𝔭 ∧ f * b ∈ A := by
  have h1 : (1 : A) ∉ 𝔭 := fun h => h𝔭.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  have hmul : ∀ b b' : A, b ∉ 𝔭 → b' ∉ 𝔭 → b * b' ∉ 𝔭 := fun b b' hb hb' h =>
    (h𝔭.mem_or_mem h).elim hb hb'
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact ⟨1, h1, by simpa using hx⟩
    · refine ⟨b, hb, ?_⟩
      have hb0 : (b : K) ≠ 0 := fun h0 => hb (by rw [show b = 0 from Subtype.ext h0]; exact 𝔭.zero_mem)
      rw [inv_mul_cancel₀ hb0]
      exact A.one_mem
  | algebraMap r => exact ⟨1, h1, by simpa using A.algebraMap_mem r⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨b, hb, hxb⟩ := ihx
    obtain ⟨b', hb', hyb⟩ := ihy
    refine ⟨b * b', hmul b b' hb hb', ?_⟩
    have e : (x + y) * ((b * b' : A) : K) = (x * b) * b' + (y * b') * b := by
      rw [Subalgebra.coe_mul]; ring
    rw [e]
    exact A.add_mem (A.mul_mem hxb b'.2) (A.mul_mem hyb b.2)
  | mul x y _ _ ihx ihy =>
    obtain ⟨b, hb, hxb⟩ := ihx
    obtain ⟨b', hb', hyb⟩ := ihy
    refine ⟨b * b', hmul b b' hb hb', ?_⟩
    have e : (x * y) * ((b * b' : A) : K) = (x * b) * (y * b') := by
      rw [Subalgebra.coe_mul]; ring
    rw [e]
    exact A.mul_mem hxb hyb

end UniformizerInverseAdjoin

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc
