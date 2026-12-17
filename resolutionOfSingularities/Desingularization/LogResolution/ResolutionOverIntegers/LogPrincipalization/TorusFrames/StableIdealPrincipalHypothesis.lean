import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.StableIdealLocalHypothesis
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

namespace StableIdealOverOpen
namespace NormalVarietyLocalSubalgebra
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

lemma toFun_pow_of_mem (w : LocalSeminorm Λ K) {x : K} (hx : x ∈ w.R) (n : ℕ) : w.v (x ^ n) = w.v x ^ n := by
  induction n with
  | zero => simp [w.one]
  | succ n ih => rw [pow_succ, w.mul _ (pow_mem hx n) _ hx, ih, pow_succ]

lemma isLocalSubalgebra_of_mem_isNormalVariety [FaithfulSMul Λ K] (hBa : ChartAxioms Λ) {W : PointSpace Λ K} (hv : IsNormalVariety W) {R : Subalgebra Λ K}
    (hR : R ∈ W) : IsLocalSubalgebra R := by
  obtain ⟨⟨s, -, -, -, hW⟩, -⟩ := hv
  rw [hW] at hR
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, -, hRA⟩ := hR
  exact (hBa.spec_iff.1 hRA).1

end NormalVarietyLocalSubalgebra
end StableIdealOverOpen
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
