import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.TowerInduction
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Module

theorem isHenselian_tower {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} {p : ℕ} [Fact p.Prime] [CharP k p] (_hw : trivialValuation k Ω w)
    (hHIso : HenselizationHasIsomorphicValueGroup k Ω w) (hIsoUp : IsomorphismLifts k Ω w) (hT4Facts : ValuedTowerProperties k Ω w)
    (hPGrp : LocalUniformization.IsPGroupExtension k Ω w p) (hASStep : LocalUniformization.LocalUniformizationOfArtinSchreier k Ω w p) : ValuedFieldTower k Ω w := by
  intro C F T s hC hT hF hs
  haveI := hC
  obtain ⟨M, hM⟩ : ∃ M : IntermediateField k Ω,
      M = (adjoin F (s : Set Ω)).restrictScalars k := ⟨_, rfl⟩
  have hMeq : M = F ⊔ adjoin k (s : Set Ω) := by
    rw [hM, restrictScalars_adjoin, adjoin_union, adjoin_self]
  have hBaseLe : F ≤ M := fun x hx => by
    rw [hM]
    exact (adjoin F (s : Set Ω)).algebraMap_mem (⟨x, hx⟩ : F)
  have hext : extendScalars hBaseLe = adjoin F (s : Set Ω) := by
    ext x
    rw [mem_extendScalars, hM]
    exact Iff.rfl
  haveI : FiniteDimensional F (extendScalars hBaseLe) := by
    rw [hext]
    exact finiteDimensional_adjoin fun x hx => (hs x hx).isIntegral
  have hsepM : ∀ a ∈ M, IsSeparable F a := by
    rw [hMeq]
    exact SeparableTowerInduction.isSeparable_sup_adjoin hs
  obtain ⟨T₁, hT₁, hM₁⟩ :=
    SeparableTowerInduction.tower_induction hHIso hIsoUp hT4Facts hPGrp hASStep (D := C) hBaseLe hsepM
      _ F le_rfl hBaseLe le_rfl ⟨T, hT, hF⟩
  refine ⟨T₁, hT₁, ?_⟩
  rw [← hMeq]
  exact hM₁

end Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions
