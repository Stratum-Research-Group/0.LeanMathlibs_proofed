import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FrobeniusMonomialExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FrobeniusRange
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FrobeniusRangeSupplement
import Mathlib
namespace Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FrobeniusMonomialExpansionSupplement
section
universe u v

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FrobeniusMonomialExpansion.mem_adjoin_range_pow (R : Type u) (B : Type v) [CommRing R] [CommRing B] [Algebra R B]
    [Algebra.FormallyUnramified R B] [Algebra.EssFiniteType R B] (p : ℕ) [hp : Fact p.Prime]
    (hpB : (p : B) = 0) (x : B) : x ∈ Algebra.adjoin R (Set.range fun y : B => y ^ p) := by
  set Ap := Algebra.adjoin R (Set.range fun y : B => y ^ p)
  have : Algebra.FormallyUnramified Ap B := Algebra.FormallyUnramified.of_restrictScalars R Ap B
  have : Algebra.EssFiniteType Ap B := Algebra.EssFiniteType.of_comp R Ap B
  have hpow : ∀ x : B, x ^ p ∈ (algebraMap Ap B).range :=
    fun x => ⟨⟨x ^ p, Algebra.subset_adjoin ⟨x, rfl⟩⟩, rfl⟩
  have : Module.Finite Ap B := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FrobeniusMonomialExpansion.finite_of_pow_mem_range Ap B p hp.out.pos hpow
  obtain ⟨a, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FrobeniusMonomialExpansion.algebraMap_surjective_of_pow_mem Ap B p hpB hpow x
  exact a.2

variable {B : Type v} [CommRing B] {n : ℕ}

variable (p : ℕ) [hp : Fact p.Prime] [CharP B p] (t : Fin n → B)

end

end Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FrobeniusMonomialExpansionSupplement
