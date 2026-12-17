import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StableBlowupDefs
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
universe u

namespace UntiltIdealNormBounds
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

lemma mem_of_mem_spanIn {R : Subalgebra Λ K} {S : Set K} (hS : S ⊆ R) {x : K} (hx : x ∈ spanIn R S) : x ∈ R := by
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hS hy
  | zero => exact R.zero_mem
  | add y z _ _ hy hz => exact R.add_mem hy hz
  | smul r y _ hy =>
      rw [Subalgebra.smul_def, smul_eq_mul]
      exact R.mul_mem r.2 hy

lemma apply_subset_of_isCoherentIdeal (V : PointSpace Λ K) (J : IdealSheaf Λ K) (hJ : IsCoherentIdeal V J)
    (hV : ∀ R ∈ V, ∃ Ch : Subalgebra Λ K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart Ch ∧ R ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec Ch ∧ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec Ch ⊆ V) : ∀ R ∈ V, J R ⊆ R := by
  intro R hR x hx
  obtain ⟨Ch, hCh, hRA, hAV⟩ := hV R hR
  obtain ⟨S, -, hSA, -, hJS⟩ := hJ Ch hCh hAV
  rw [hJS R hRA] at hx
  obtain ⟨q, -, rfl⟩ := hRA
  refine mem_of_mem_spanIn (fun s hs => ?_) hx
  exact Algebra.subset_adjoin (Or.inl (hSA hs))

end UntiltIdealNormBounds

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
