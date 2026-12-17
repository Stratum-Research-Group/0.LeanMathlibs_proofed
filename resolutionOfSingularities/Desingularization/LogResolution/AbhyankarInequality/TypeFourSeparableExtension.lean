import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.AbhyankarInequality.TypeFourExistence
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization
open Desingularization.LogResolution.LocalMonomialization Module

theorem separableExtensionTypeFourHenselization {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} {p : ℕ} [Fact p.Prime] [CharP k p] (_hw : IsTrivialOn k Ω w)
    (hHIso : HenselizationHasIsometricConjugates k Ω w) (hIsoUp : IsometricConjugatesHenselianUp k Ω w) (hT4Facts : TypeFourPointProperties k Ω w)
    (hPGrp : LocalMonomialization.ContainsArtinSchreierExtension k Ω w p) (hASStep : LocalMonomialization.ArtinSchreierTypeFourPoint k Ω w p) : SeparableExtensionTypeFourHenselization k Ω w := by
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
    exact SeparableClosureField.isSeparable_sup_adjoin hs
  obtain ⟨T₁, hT₁, hM₁⟩ :=
    SeparableClosureField.exists_isTypeFour_of_finrank_sub_le hHIso hIsoUp hT4Facts hPGrp hASStep (D := C) hBaseLe hsepM
      _ F le_rfl hBaseLe le_rfl ⟨T, hT, hF⟩
  exact ⟨T₁, hT₁, by rw [← hMeq]; exact hM₁⟩

end Desingularization.LogResolution.Henselization
