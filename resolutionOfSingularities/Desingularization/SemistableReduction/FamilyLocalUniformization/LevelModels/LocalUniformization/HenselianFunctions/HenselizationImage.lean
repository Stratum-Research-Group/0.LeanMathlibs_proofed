import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.SeparabilityOverCenterLocalization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselizationMaps
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.ValuedFieldPropositions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]

theorem henselization_mono {F F' : IntermediateField k Ω} (h : F ≤ F') : Desingularization.SemistableReduction.TerminalPresentations.henselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) F ⊆ Desingularization.SemistableReduction.TerminalPresentations.henselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) F' := by
  rintro x ⟨hs, hl⟩
  refine ⟨?_, fun ε hε => ?_⟩
  · letI : Algebra F F' := (IntermediateField.inclusion h).toRingHom.toAlgebra
    haveI : IsScalarTower F F' Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact hs.tower_top F'
  · obtain ⟨c, hc, h'⟩ := hl ε hε
    exact ⟨c, h hc, h'⟩

theorem image_henselization_eq_of_isometry (hHenselizationIsImmediateField : Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.HenselizationIsImmediateField k Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (L' : IntermediateField k Ω) (g : Ω ≃ₐ[k] Ω)
    (hg : ∀ z, ‖g z‖ = ‖z‖) (h1 : ∀ y ∈ L', g y ∈ Desingularization.SemistableReduction.TerminalPresentations.henselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L') (h2 : ∀ y ∈ L', g.symm y ∈ Desingularization.SemistableReduction.TerminalPresentations.henselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L') :
    g '' Desingularization.SemistableReduction.TerminalPresentations.henselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L' = Desingularization.SemistableReduction.TerminalPresentations.henselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L' := by
  have hgs : ∀ z, ‖g.symm z‖ = ‖z‖ := fun z => by
    rw [← hg (g.symm z), AlgEquiv.apply_symm_apply]
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EventuallyOnCharts.map_mem_henselization_of_mem_henselization hHenselizationIsImmediateField g hg L' L' h1 hx
  · intro x hx
    exact ⟨g.symm x, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EventuallyOnCharts.map_mem_henselization_of_mem_henselization hHenselizationIsImmediateField g.symm hgs L' L' h2 hx, by simp⟩

end

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA}

theorem mem_henselization_fieldRange_of_isPointOfHenselization (hLH : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartPointsExtendToHenselization k Ω) (hP1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsProductChart k Ω) (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (hY : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PreservesCenterAndLowersCorank Y)
    (hg1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) Y.Q.fieldRange.val (Fin.append a Y.c) 1) (hga : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K.val a 1)
    (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (hS : (S : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a)) (hSinv : ∀ f ∈ S, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω f = 1 → f⁻¹ ∈ S)
    (π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hπ : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.IsPointOfHenselization Y S π) (Qa : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a →ₐ[k] Ω)
    (hQK : ∀ f : K, Qa (IntermediateField.inclusion le_sup_left f) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y f) (hQa_a : ∀ i, Qa ⟨a i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_adjoinParams i⟩ = a i)
    (hQa : ∀ q : MvPolynomial (Fin N) K, Qa (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction.evalTupleHom le_sup_left Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_adjoinParams q) = eval₂ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y : K →+* Ω) a q)
    (z : S) : π z ∈ Desingularization.SemistableReduction.TerminalPresentations.henselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) Qa.fieldRange := by
  have hRS : ∀ w ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a, w ∈ S := fun w hw => by
    rw [← SetLike.mem_coe, hS]; exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra.mem_localHenselization hw
  have hB : ∀ (f : S), (f : Ω) ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a → π f ∈ Qa.fieldRange := fun f hf => by
    have := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.apply_eq_extension_of_isPointOfHenselization Y hY hg1 hga Qa hQK hQa_a hQa S hRS π hπ f hf
    exact ⟨_, this.symm⟩
  refine ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.isSeparable_point_apply S _ hS hSinv π Qa.fieldRange hB z, fun ε hε => ?_⟩
  obtain ⟨C', hC'R, -⟩ := hP1 K X.C₂ N a hga
  have hS' : (S : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) C'.R := by rw [hS, hC'R]
  have hle : C'.R ≤ S := fun w hw => hRS w (by rw [← hC'R]; exact hw)
  let E := Qa.fieldRange.toSubfield.topologicalClosure
  have hE := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.isCentredPoint_apply_mem_of_isClosed hLH C' S hle hS' π ⟨hπ.1.1, fun i => Fin.elim0 i⟩ E
    (Subfield.isClosed_topologicalClosure _) (fun f => Subfield.le_topologicalClosure _
      (hB _ (by rw [← hC'R]; exact f.2))) z
  obtain ⟨c, hc, hd⟩ := Metric.mem_closure_iff.1 hE ε (by exact_mod_cast hε)
  refine ⟨c, hc, ?_⟩
  rw [dist_eq_norm] at hd
  show ‖π z - c‖₊ < ε
  exact_mod_cast hd

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies
