import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.SameCenterUntiltNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PowerSeriesDistinguishedLocal
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltIdealNormGenerators
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

namespace UntiltNormLtOneIdeal
section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem mem_of_mem_spanIn {R : Subalgebra Λ K} {S : Set K} (hS : S ⊆ R) {x : K} (hx : x ∈ spanIn R S) : x ∈ R := by
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hS hy
  | zero => exact R.zero_mem
  | add y z _ _ hy hz => exact R.add_mem hy hz
  | smul r y _ hy =>
      rw [Subalgebra.smul_def, smul_eq_mul]
      exact R.mul_mem r.2 hy

theorem idealSheaf_subset_of_isCoherentIdeal (V : PointSpace Λ K) (J : IdealSheaf Λ K) (hJ : IsCoherentIdeal V J)
    (hV : ∀ R ∈ V, ∃ Ch : Subalgebra Λ K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart Ch ∧ R ∈ spec Ch ∧ spec Ch ⊆ V) : ∀ R ∈ V, J R ⊆ R := by
  intro R hR x hx
  obtain ⟨Ch, hCh, hRA, hAV⟩ := hV R hR
  obtain ⟨S, -, hSA, -, hJS⟩ := hJ Ch hCh hAV
  rw [hJS R hRA] at hx
  obtain ⟨q, -, rfl⟩ := hRA
  exact mem_of_mem_spanIn (fun s hs => Algebra.subset_adjoin (Or.inl (hSA hs))) hx
end
end UntiltNormLtOneIdeal

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
