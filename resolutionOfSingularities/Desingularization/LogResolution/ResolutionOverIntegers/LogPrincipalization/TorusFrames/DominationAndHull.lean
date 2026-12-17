import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TorusFrameDescentConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.CoherentIdealSpan
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ExtensionFields.BoundaryMonoid
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
universe u

namespace SpanBounds
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem spanIn_subset_of_le {R R' : Subalgebra Λ K} (h : R ≤ R') (S : Set K) : spanIn R S ⊆ spanIn R' S := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact (Submodule.span R' S).zero_mem
  | add x y _ _ hx hy => exact (Submodule.span R' S).add_mem hx hy
  | smul r x _ hx =>
    have e : r • x = (⟨(r : K), h r.2⟩ : R') • x := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def]
    rw [e]
    exact (Submodule.span R' S).smul_mem _ hx

theorem spanIn_mono (R : Subalgebra Λ K) {S S' : Set K} (h : S ⊆ S') : spanIn R S ⊆ spanIn R S' :=
  Submodule.span_mono h

theorem subset_spanIn (R : Subalgebra Λ K) (S : Set K) : S ⊆ spanIn R S :=
  fun _ hx => Submodule.subset_span hx

theorem spanIn_subset_of_subset_spanIn (R : Subalgebra Λ K) {S S' : Set K} (h : S ⊆ spanIn R S') : spanIn R S ⊆ spanIn R S' := by
  show (Submodule.span R S : Set K) ⊆ (Submodule.span R S' : Set K)
  exact Submodule.span_le.2 h

theorem dominates_trans {A B C : Subalgebra Λ K} (hAB : Dominates A B) (hBC : Dominates B C) : Dominates A C :=
  ⟨le_trans hBC.1 hAB.1, fun _ hx => hAB.2 (hBC.2 hx)⟩

theorem pullback_subset_of_dominates (W : PointSpace Λ K) (J : IdealSheaf Λ K) {R₀ R : Subalgebra Λ K} (hd : Dominates R R₀) :
    pullback W J R₀ ⊆ pullback W J R := by
  refine le_trans (spanIn_subset_of_le hd.1 _) (spanIn_mono R ?_)
  rintro f ⟨Rx, hRx, hdx, hf⟩
  exact ⟨Rx, hRx, dominates_trans hd hdx, hf⟩

theorem exists_dominates_of_mem_normalizedBlowup {W : PointSpace Λ K} {J : IdealSheaf Λ K} {R : Subalgebra Λ K} (h : R ∈ normalizedBlowup W J) :
    ∃ R₀ ∈ W, Dominates R R₀ := by
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := h
  exact ⟨R₀, hR₀, hd⟩

theorem isOpenSubspace_self [FaithfulSMul Λ K] (hV : VarietyProperties Λ) {W : PointSpace Λ K} (hW : IsNormalVariety W) : IsOpenSubspace W W :=
  ⟨subset_rfl, fun _ hR => hV.pt hW hR⟩

end SpanBounds

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
