import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.SemistableRefinement
import Desingularization.SemistableReduction.GroundFieldChange.SemistableRefinement.GoodModelRefinement

open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent

def RamifiedLevelOverAllGrounds : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb], RamifiedLevelExistsAt g

def IdealDescriptionOverAllGrounds : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb], ExistsConcaveFunctionIdealAt g

def SemistableChartsOverAllGrounds : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb], ChartsSemistableAt g

def StrataComplexOverAllGrounds : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb], StrataComplexExistsAt g

def NoVerticalRefinementOverAllGrounds : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb], Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → RefineWithoutVerticalAt g

theorem semistableRefinement_of_strataConeComplex (h1 : StrataComplexOverAllGrounds.{u}) (h0 : NoVerticalRefinementOverAllGrounds.{u}) (h3 : RamifiedLevelOverAllGrounds.{u}) (h4 : IdealDescriptionOverAllGrounds.{u}) (h5 : SemistableChartsOverAllGrounds.{u}) :
    SemistableRefinementFamilyExists.{u} := by
  intro hK kk _ _ _ g _ hR h K _ _ V hF hV hG L₁
  by_cases hv : ∃ i, ∃ R ∈ V i, IsVertical g R
  · obtain ⟨L₂₀, L₂, n, r, Vc, ℓ, le, gm, cellAt, idx, ev, hL12, hL2, hS⟩ := h1 kk g h K V hF hV hG hv L₁
    obtain ⟨c, T, ω, hO⟩ := exists_isUnimodularConcaveTriangulation hK n r Vc ℓ le gm hS.1
    obtain ⟨L₀, L, hRam⟩ := h3 kk g h K L₂₀ L₂ c hL2 hO.1
    obtain ⟨k, 𝔨, hk, hI, hJ⟩ :=
      h4 kk g h K V hF hV hG L₂₀ L₂ n r Vc ℓ le gm cellAt idx ev c T ω L₀ L hL2 hS hO hRam
    have hC := h5 kk g hR h K V hF hV hG L₂₀ L₂ n r Vc ℓ le gm cellAt idx ev c T ω L₀ L k 𝔨 hL2 hS hO hRam hk hI
      (fun i => ⟨(hJ i).1, (hJ i).2.1⟩)
    exact ⟨L₀, L, 𝔨, fun i => le_trans (hL12 i) (hRam.1 i), hRam.2.1, fun i => ⟨(hJ i).1, (hJ i).2.1, (hC i).1⟩,
      fun i => (hJ i).2.2.1, fun i => (hJ i).2.2.2.1, fun i => ⟨(hJ i).2.2.2.2.1, (hJ i).2.2.2.2.2, (hC i).2.1⟩,
      fun i R hR' hv' => ⟨((hC i).2.2 R hR' hv').1, isSemistableForm_of_isSemistableAtLevel ((hC i).2.2 R hR' hv').2⟩⟩
  · obtain ⟨L₀, L, 𝔨, a1, a2, a3, a4, a5, a6, a7⟩ :=
      h0 kk g hR h K V hF hV hG (fun i R hRV hRv => hv ⟨i, R, hRV, hRv⟩) L₁
    exact ⟨L₀, L, 𝔨, a1, a2, a3, a4, a5, a6,
      fun i R hR' hv' => ⟨(a7 i R hR' hv').1, isSemistableForm_of_isSemistableAtLevel (a7 i R hR' hv').2⟩⟩

end Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
