import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.BoundaryZariskiChart
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WindowDictionaries.ChartDistance
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WindowDictionaries.PowerMatchedWindowDictionary
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LevelWindowDefs
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.GaussNormOfMoves
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltPointLift
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SeminormPoint
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StableBlowupDefs
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.BallBounds Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator IsLocalRing

universe u

namespace SncPrincipalDomination

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem exists_dominates_of_isStrictNormalCrossingsPrincipal {j : ℕ} (F : EquivariantBoundaryVariety k K j) {R : Subalgebra k K} (hs : IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R) :
    ∃ R0 ∈ F.X, Dominates R R0 := by
  by_contra hno
  push Not at hno
  have hE : {f | ∃ R0 ∈ F.X, Dominates R R0 ∧ f ∈ F.π R0} = (∅ : Set K) := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨R0, h, hd, -⟩
    exact hno R0 h hd
  have h0 : ∀ x, x ∈ pullback F.X F.π R → x = 0 := by
    intro x hx
    change x ∈ Submodule.span R {f | ∃ R0 ∈ F.X, Dominates R R0 ∧ f ∈ F.π R0} at hx
    rw [hE, Submodule.span_empty, Submodule.mem_bot] at hx
    exact hx
  obtain ⟨⟨C, -⟩, -⟩ := hs
  obtain ⟨a₀, ha₀, -, hrad⟩ := C.bdry
  have hmem : ((∏ i, C.e i ^ a₀ i : Kˣ) : K) ∈ radicalIn R {((∏ i, C.e i ^ a₀ i : Kˣ) : K)} :=
    ⟨C.mem a₀ ha₀, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
  rw [← hrad] at hmem
  obtain ⟨-, n, hn⟩ := hmem
  have hle : Submodule.span R (pullback F.X F.π R) ≤ ⊥ :=
    Submodule.span_le.2 (fun y hy => by rw [h0 y hy]; exact (⊥ : Submodule R K).zero_mem)
  exact pow_ne_zero n (Units.ne_zero _) ((Submodule.mem_bot R).1 (hle hn))

end SncPrincipalDomination

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
