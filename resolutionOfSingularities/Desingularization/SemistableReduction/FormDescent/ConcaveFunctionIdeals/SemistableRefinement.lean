import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.SemistableRefinement
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
import Desingularization.SemistableReduction.LevelModels.UnimodularSimplices.RationalConeSpan
import Mathlib
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

def RamifiedLevelExists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk), RamifiedLevelExistsAt g

def ExistsConcaveFunctionIdeal : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk), ExistsConcaveFunctionIdealAt g

def ChartsSemistable : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk), ChartsSemistableAt g

def StrataComplexExists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk), StrataComplexExistsAt g

def RefineWithoutVertical : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk), Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → RefineWithoutVerticalAt g

theorem semistableRefinement_of_strataComplexExists (h1 : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.StrataComplexExists.{u}) (h0 : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.RefineWithoutVertical.{u}) (h3 : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.RamifiedLevelExists.{u}) (h4 : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.ExistsConcaveFunctionIdeal.{u}) (h5 : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.ChartsSemistable.{u}) :
    SemistableRefinementOfMonomialization.{u} := by
  intro hK p _ kk _ _ _ g hR h K _ _ V hF hV hG L₁
  by_cases hv : ∃ i, ∃ R ∈ V i, IsVertical g R
  · obtain ⟨L₂₀, L₂, n, r, Vc, ℓ, le, gm, cellAt, idx, ev, hL12, hL2, hS⟩ := h1 p kk g h K V hF hV hG hv L₁
    obtain ⟨c, T, ω, hO⟩ := exists_isUnimodularConcaveTriangulation hK n r Vc ℓ le gm hS.1
    obtain ⟨L₀, L, hRam⟩ := h3 p kk g h K L₂₀ L₂ c hL2 hO.1
    obtain ⟨k, 𝔨, hk, hI, hJ⟩ :=
      h4 p kk g h K V hF hV hG L₂₀ L₂ n r Vc ℓ le gm cellAt idx ev c T ω L₀ L hL2 hS hO hRam
    have hC := h5 p kk g hR h K V hF hV hG L₂₀ L₂ n r Vc ℓ le gm cellAt idx ev c T ω L₀ L k 𝔨 hL2 hS hO hRam hk hI
      (fun i => ⟨(hJ i).1, (hJ i).2.1⟩)
    exact ⟨L₀, L, 𝔨, fun i => le_trans (hL12 i) (hRam.1 i), hRam.2.1, fun i => ⟨(hJ i).1, (hJ i).2.1, (hC i).1⟩,
      fun i => (hJ i).2.2.1, fun i => (hJ i).2.2.2.1, fun i => ⟨(hJ i).2.2.2.2.1, (hJ i).2.2.2.2.2, (hC i).2.1⟩,
      fun i R hR' hv' => ⟨((hC i).2.2 R hR' hv').1, isSemistableForm_of_isSemistableAtLevel ((hC i).2.2 R hR' hv').2⟩⟩
  · obtain ⟨L₀, L, 𝔨, a1, a2, a3, a4, a5, a6, a7⟩ :=
      h0 p kk g hR h K V hF hV hG (fun i R hRV hRv => hv ⟨i, R, hRV, hRv⟩) L₁
    exact ⟨L₀, L, 𝔨, a1, a2, a3, a4, a5, a6,
      fun i R hR' hv' => ⟨(a7 i R hR' hv').1, isSemistableForm_of_isSemistableAtLevel (a7 i R hR' hv').2⟩⟩

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
