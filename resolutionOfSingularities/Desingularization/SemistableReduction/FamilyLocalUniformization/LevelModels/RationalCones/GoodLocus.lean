import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.LevelFormGood
import Desingularization.SemistableReduction.LevelModels.RationalCones.StrataComplex
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.LogChartProperties
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.GoodLocusNeighborhoods
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.RamifiedLevelTriangulation
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.CommutativeAlgebraAndCones.RationalCones
universe u

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

def goodLocus {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (s : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L V) : Desingularization.LogRegularModels.Model kk L.formField := {S | S ∈ s.𝒳 ∧ Desingularization.LogRegularModels.IsLogRegular L.uniformizerIdeal S}

theorem goodLocus_isGoodModelOver_of_hasLogCoordinatesAtLevel (p : ℕ) [Fact p.Prime] [IsAlgClosed kk] [CharP kk p] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (s : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L V)
    (hF : Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g K) (hGL : ∀ R ∈ V, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HasLogCoordinatesAtLevel L R) (hne : ∃ R ∈ V, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) :
    (∀ S ∈ s.𝒳, L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S → S ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocus s) ∧ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsGoodModelOver (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocus s) L.uniformizerIdeal (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocus s) ∧
    (∀ R ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocus s, Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.pullback (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocus s) L.uniformizerIdeal R) = Desingularization.LogRegularModels.radical R {L.formUniformizer}) ∧
    (∀ R ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocus s, L.formUniformizer ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocus s) L.uniformizerIdeal) R) := by
  have hB := Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.chartSpectrumProperties kk p
  have hVar := Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.varietyProperties kk p
  have hI := Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.idealSheafProperties kk p
  have hvert : ∀ S ∈ s.𝒳, L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S → S ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocus s := by
    intro S hS hp
    obtain ⟨R, hR, hv, rfl⟩ := s.vert S hS hp
    exact ⟨hS, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelFormGood p kk g K L R hF hv (s.lev R hR hv) (hGL R hR hv)⟩
  have hopen : Desingularization.LogRegularModels.IsOpenSubspace (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocus s) s.𝒳 := by
    refine ⟨fun S hS => hS.1, fun S hS => ?_⟩
    obtain ⟨A, hA, hSA, hAX⟩ := hVar.pt s.var hS.1
    have hpA : L.formUniformizer ∈ A := hB.mem_local.2 fun R hR => s.pin R (hAX hR)
    obtain ⟨t, -, -, hc, hSt, hall⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.GoodLocus.exists_away_nbhd_subset_good hB (Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.existsLogChartNearPoint kk p) (Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.logChartPointHasLogCoord kk p) (π := L.uniformizerIdeal) hA
      ⟨{L.formUniformizer}, Set.finite_singleton _, Set.singleton_subset_iff.2 hpA, fun _ _ => rfl⟩ hSA hS.2
    exact ⟨_, hc, hSt, fun R0 h0 => ⟨hAX (hall R0 h0).1, (hall R0 h0).2⟩⟩
  have hnon : (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocus s).Nonempty := by
    obtain ⟨R, hR, hv⟩ := hne
    exact ⟨L.comapSubalgebra R, s.sub R hR, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelFormGood p kk g K L R hF hv (s.lev R hR hv) (hGL R hR hv)⟩
  have hvar : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocus s) := hVar.openVar L.formField _ _ s.var hopen hnon
  have hidl : Desingularization.LogRegularModels.IsCoherentIdeal (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocus s) L.uniformizerIdeal := by
    intro A _ hAV
    have hpA : L.formUniformizer ∈ A := hB.mem_local.2 fun R hR => s.pin R (hAV hR).1
    exact ⟨{L.formUniformizer}, Set.finite_singleton _, Set.singleton_subset_iff.2 hpA, ⟨_, rfl, L.formUniformizer_ne_zero⟩, fun _ _ => rfl⟩
  have hpull : ∀ R ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocus s, Desingularization.LogRegularModels.pullback (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocus s) L.uniformizerIdeal R = L.uniformizerIdeal R :=
    fun R hR => hI.pull_self hvar hidl hR
  refine ⟨hvert, ⟨hvar, hidl, hvar, fun R hR => ⟨R, hR, le_rfl, fun _ h => h⟩, fun R hR => ?_⟩,
    fun R hR => ?_, fun R hR => ?_⟩
  · unfold Desingularization.LogRegularModels.IsLogRegular
    rw [hpull R hR]
    exact hR.2
  · rw [hpull R hR]
    exact Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts.rad_spanIn R {L.formUniformizer}
  · refine ⟨s.pin R hR.1, L.formUniformizer_ne_zero, ?_⟩
    rw [hpull R hR]
    intro z hz
    refine ⟨Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogBlowupPoints.spanIn_subset_of_subset R (Set.singleton_subset_iff.2 (s.pin R hR.1)) hz, 1, ?_⟩
    rw [pow_one]
    exact hz
end

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
