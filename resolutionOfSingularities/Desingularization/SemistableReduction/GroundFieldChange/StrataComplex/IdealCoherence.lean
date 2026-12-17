import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.ConcaveFunctionIdealCoherence
import Desingularization.SemistableReduction.GroundFieldChange.StrataComplex.StrataConeComplexRefinement

open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent

def IdealCoherenceOverAllGrounds : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb], ConcaveFunctionIdealCoherentAt g

theorem idealOfModel_of_idealCoherent (hC : IdealCoherenceOverAllGrounds.{u}) : IdealDescriptionOverAllGrounds.{u} := by
  intro kk _ _ _ g _ h K _ _ V hF hV hG L₂₀ L₂ n r Vc ℓ le gm cellAt idx ev c T ω L₀ L hL2 hS hO hRam
  obtain ⟨k, hk⟩ := exists_nat_add_nonneg T ω
  have hI : ∀ i, IsConcaveFunctionIdeal (V i) (L₂ i) (L i) T ω c k (cellAt i) (ev i)
      (concaveFunctionIdeal g (L₂ i) (L i) T ω c k (cellAt i) (ev i)) :=
    fun i => isConcaveFunctionIdeal_concaveFunctionIdeal g (V i) (L₂ i) (L i) T ω c k (cellAt i) (ev i)
  have hJ := hC kk g h K V hF hV hG L₂₀ L₂ n r Vc ℓ le gm cellAt idx ev c T ω L₀ L k hL2 hS hO hRam hk
  refine ⟨k, fun i => concaveFunctionIdeal g (L₂ i) (L i) T ω c k (cellAt i) (ev i), hk, hI, fun i => ⟨(hJ i).1, ?_, isMonomialIdeal_of_isConcaveFunctionIdeal (hI i),
    eq_extendIdeal_of_isConcaveFunctionIdeal (hI i), isCoveredByFormCharts_mono (hRam.1 i) (hS.2.1 i).1, (hJ i).2⟩⟩
  exact isCosupportedIn_of_isConcaveFunctionIdeal g hL2 hS hO hRam hI i

end Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
