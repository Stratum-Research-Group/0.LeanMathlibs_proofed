import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.DominatingIdealTowers
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.WindowPersistence
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
universe u

namespace TowerBlowupStep

noncomputable def choiceOrDefault {α β : Type u} {P : α → Prop} {Q : α → β → Prop} (h : ∀ a, P a → ∃ b, Q a b) (d : β)
    (a : α) : β := by
  classical
  exact if ha : P a then Classical.choose (h a ha) else d

theorem choiceOrDefault_spec {α β : Type u} {P : α → Prop} {Q : α → β → Prop} (h : ∀ a, P a → ∃ b, Q a b) (d : β)
    {a : α} (ha : P a) : Q a (choiceOrDefault h d a) := by
  unfold choiceOrDefault
  rw [dif_pos ha]
  exact Classical.choose_spec (h a ha)

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem isLocalSubalgebra_of_isOpenSubspace {V W : PointSpace Λ K} (h : IsOpenSubspace V W) {R : Subalgebra Λ K} (hR : R ∈ V) : IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := h.2 R hR
  exact (NormalAffineChart.mem_spec_iff.1 hRA).1

theorem exists_dominates_of_mem_normalizedBlowup {W : PointSpace Λ K} {J : IdealSheaf Λ K} {S : Subalgebra Λ K} (h : S ∈ normalizedBlowup W J) :
    ∃ R ∈ W, Dominates S R := by
  obtain ⟨R, hR, _, _, _, _, _, _, hd⟩ := h
  exact ⟨R, hR, hd⟩

end
end TowerBlowupStep
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
