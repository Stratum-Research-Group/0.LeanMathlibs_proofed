import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.CoherentLevelIdeal
import Desingularization.SemistableReduction.GroundFieldChange.StrataComplex.IdealCoherence
import Desingularization.SemistableReduction.GroundFieldChange.StrataComplex.SemistableLevel

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent

def CoherenceCriterionOverAllGrounds : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb], HasCoherentLevelIdealAt g

theorem idealCoherent_of_modelIdealCoherent (hSp : ExistsModelOfCoveredByFormCharts.{u}) (hUp : ExistsIdealOfIdealForm.{u}) (hLO : IdealHasFormOnChartsOfIdealForm.{u}) (hAC : CoherenceCriterionOverAllGrounds.{u}) : IdealCoherenceOverAllGrounds.{u} := by
  intro kk _ _ _ g _ h K _ _ V hF hV hG L₂₀ L₂ n r Vc ℓ le gm cellAt idx ev c T ω L₀ L k hL2 hS hO hRam hk i
  obtain ⟨s⟩ := hSp kk g (K i) (L i) (V i) (hV i) (isCoveredByFormCharts_mono (hRam.1 i) (hS.2.1 i).1)
  obtain ⟨𝔍, h1, h2, h3⟩ :=
    hAC kk g h K V hF hV hG L₂₀ L₂ n r Vc ℓ le gm cellAt idx ev c T ω L₀ L k hL2 hS hO hRam hk i s
  obtain ⟨J, hJ1, -, hJ3, hJ4⟩ := hUp kk g (K i) (L i) (V i) s 𝔍 (hV i) h1 h2
  have heq : ∀ R ∈ V i, concaveFunctionIdeal g (L₂ i) (L i) T ω c k (cellAt i) (ev i) R = J R := by
    intro R hR
    rw [hJ4 R hR, h3 R hR]
  refine ⟨fun A hA hAV => ?_, fun A hA hAL hAV => ?_⟩
  · obtain ⟨S, hS1, hS2, hS3, hgen⟩ := hJ1 A hA hAV
    refine ⟨S, hS1, hS2, hS3, fun R hR => ?_⟩
    rw [heq R (hAV hR)]
    exact hgen R hR
  · obtain ⟨S, hS1, hS2, hgen⟩ := hLO kk g (K i) (L i) (V i) s J 𝔍 (hV i) hJ1 h1 hJ3 A hA hAL hAV
    refine ⟨S, hS1, hS2, fun R hR => ?_⟩
    rw [heq R (hAV hR)]
    exact hgen R hR

end Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
