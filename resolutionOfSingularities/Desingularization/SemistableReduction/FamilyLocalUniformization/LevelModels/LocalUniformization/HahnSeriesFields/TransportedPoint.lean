import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.BasePointHom
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.EmbeddingAtZero
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LogScale
open Set IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.TransportedPoint
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA}

theorem pointOnAdjoinEmptyToRange_bijective (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) : Function.Bijective (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmptyToRange Y) := by
  refine ⟨(Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmptyToRange Y).toRingHom.injective, fun z => ?_⟩
  obtain ⟨g, hg⟩ := AlgHom.mem_fieldRange.1 z.2
  exact ⟨g, Subtype.ext (by rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.coe_pointOnAdjoinEmptyToRange]; exact hg)⟩

noncomputable def adjoinEquivPointRange (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (![] : Fin 0 → Ω) ≃ₐ[k] (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y).fieldRange :=
  AlgEquiv.ofBijective (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmptyToRange Y) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.TransportedPoint.pointOnAdjoinEmptyToRange_bijective Y)

noncomputable def transportedPoint (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (Q' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u] →ₐ[k] Ω) : (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y).fieldRange →ₐ[k] Ω :=
  (Q'.comp (IntermediateField.inclusion (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.adjoinParams_empty_le K Y.u))).comp (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.TransportedPoint.adjoinEquivPointRange Y).symm.toAlgHom

theorem transportedPoint_eq_of_eq_embedding (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (Q' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u] →ₐ[k] Ω) (z : (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y).fieldRange) (g : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u])
    (hz : (z : Ω) = Y.Q g) : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.TransportedPoint.transportedPoint Y Q' z = Q' g := by
  let g₀ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (![] : Fin 0 → Ω) := ⟨g, (le_sup_left : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u] ≤ _) g.2⟩
  have hz' : z = Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.TransportedPoint.adjoinEquivPointRange Y g₀ := Subtype.ext (by
    show (z : Ω) = ((Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmptyToRange Y g₀ : (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y).fieldRange) : Ω)
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.coe_pointOnAdjoinEmptyToRange, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty_eq_embedding Y g g₀ rfl, hz])
  show Q' (IntermediateField.inclusion (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.adjoinParams_empty_le K Y.u) ((Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.TransportedPoint.adjoinEquivPointRange Y).symm z)) = Q' g
  rw [hz', AlgEquiv.symm_apply_apply]
  congr 1

theorem transportedPoint_eq_of_eq_pointOnAdjoinEmpty (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (Q' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u] →ₐ[k] Ω) (z : (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y).fieldRange)
    (g : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (![] : Fin 0 → Ω)) (hz : (z : Ω) = Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y g) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.TransportedPoint.transportedPoint Y Q' z = Q' (IntermediateField.inclusion (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.adjoinParams_empty_le K Y.u) g) :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.TransportedPoint.transportedPoint_eq_of_eq_embedding Y Q' z _ (by rw [hz, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty_apply])

theorem coe_inclusion_adjoinParams_empty (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (g : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (![] : Fin 0 → Ω)) :
    ((IntermediateField.inclusion (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.adjoinParams_empty_le K Y.u) g : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) : Ω) = g :=
  IntermediateField.coe_inclusion _ _

theorem exists_eq_embedding_of_mem_fieldRange (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (z : (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y).fieldRange) : ∃ g : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u], (z : Ω) = Y.Q g := by
  obtain ⟨g, hg⟩ := AlgHom.mem_fieldRange.1 z.2
  exact ⟨IntermediateField.inclusion (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.adjoinParams_empty_le K Y.u) g, by rw [← hg]; rfl⟩

theorem norm_transportedPoint (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (Q' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u] →ₐ[k] Ω) (hQ' : ∀ f, ‖Q' f‖ = ‖Y.Q f‖)
    (z : (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y).fieldRange) : ‖Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.TransportedPoint.transportedPoint Y Q' z‖ = ‖(z : Ω)‖ := by
  obtain ⟨g, hg⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.TransportedPoint.exists_eq_embedding_of_mem_fieldRange Y z
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.TransportedPoint.transportedPoint_eq_of_eq_embedding Y Q' z g hg, hQ', hg]

theorem nnnorm_transportedPoint (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (Q' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u] →ₐ[k] Ω) (hQ' : ∀ f, ‖Q' f‖ = ‖Y.Q f‖)
    (z : (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y).fieldRange) : ‖Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.TransportedPoint.transportedPoint Y Q' z‖₊ = ‖(z : Ω)‖₊ := by
  rw [← NNReal.coe_inj, coe_nnnorm, coe_nnnorm]
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.TransportedPoint.norm_transportedPoint Y Q' hQ' z

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.TransportedPoint
