import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.ExtensionUnderCoordinateCast
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.axis_bounds_and_flowCoeffs_of_append (hCo : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.ExpansionCoeffUniqueOnAdjoin (k := k) (Ω := Ω)) {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω}
    {N : ℕ} {a : Fin N → Ω} {n : ℕ} (St : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FlowConfiguration K₀ j T N a n) {u₀ : Ω}
    (St' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FlowConfiguration K₀ (j + 1) (Fin.append T ![u₀]) N a (n + 2)) (ι : Fin St.m → Fin St'.m) (l : Fin St.m)
    (hvar : St'.var (ι l) = Fin.castAdd 1 (St.var l)) (hfr : St'.markedTight (ι l) ↔ St.markedTight l)
    (hext : (St.Ax l).IsExtendedBy (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.adjoinParams_le_adjoinParams_append K₀ T ![u₀]) (Set.range ![u₀]) (St'.Ax (ι l)))
    (hth : (St'.Ax (ι l)).radius = (St.Ax l).radius)
    (hV : ∀ i ∈ St'.V, (∃ i₀ ∈ St.V, i = Fin.castAdd 1 i₀) ∨ i = Fin.natAdd j 0)
    {s : ℕ} {u : Fin s → Ω} (hF : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.append T ![u₀])) u = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) (Fin.append ![u₀] u))
    (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.append T ![u₀])) u)) (g : ℝ≥0) (x : Fin (j + 1 + s))
    (hz : ‖Fin.append (Fin.append T ![u₀]) u x‖₊ ≤ (St'.Ax (ι l)).cap ∧
      ‖Fin.append (Fin.append T ![u₀]) u x‖₊ < (St'.Ax (ι l)).radius * g ∧
      (St'.markedTight (ι l) → x = Fin.castAdd s (St'.var (ι l))) ∧
      ((∃ i ∈ St'.V, x = Fin.castAdd s i) ∨ ∃ i, x = Fin.natAdd (j + 1) i) ∧
      ∀ A' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.append T ![u₀])) u), (St'.Ax (ι l)).IsExtendedBy le_sup_left (Set.range u) A' →
        Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FlowCoeffsIntegral A' C (Fin.append (Fin.append T ![u₀]) u x) ∧
        (‖Fin.append (Fin.append T ![u₀]) u x‖₊ < (St'.Ax (ι l)).cap →
          Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HasUnitFlowCoeff A' C (Fin.append (Fin.append T ![u₀]) u x))) :
    ‖Fin.append T (Fin.append ![u₀] u) (Fin.cast (Nat.add_assoc j 1 s) x)‖₊ ≤ (St.Ax l).cap ∧
      ‖Fin.append T (Fin.append ![u₀] u) (Fin.cast (Nat.add_assoc j 1 s) x)‖₊ < (St.Ax l).radius * g ∧
      (St.markedTight l → Fin.cast (Nat.add_assoc j 1 s) x = Fin.castAdd (1 + s) (St.var l)) ∧
      ((∃ i ∈ St.V, Fin.cast (Nat.add_assoc j 1 s) x = Fin.castAdd (1 + s) i) ∨
        ∃ i, Fin.cast (Nat.add_assoc j 1 s) x = Fin.natAdd j i) ∧
      ∀ A' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) (Fin.append ![u₀] u)),
        (St.Ax l).IsExtendedBy le_sup_left (Set.range (Fin.append ![u₀] u)) A' →
        Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FlowCoeffsIntegral A' (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.chartCast hF C) (Fin.append T (Fin.append ![u₀] u) (Fin.cast (Nat.add_assoc j 1 s) x)) ∧
        (‖Fin.append T (Fin.append ![u₀] u) (Fin.cast (Nat.add_assoc j 1 s) x)‖₊ < (St.Ax l).cap →
          Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HasUnitFlowCoeff A' (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.chartCast hF C) (Fin.append T (Fin.append ![u₀] u) (Fin.cast (Nat.add_assoc j 1 s) x))) := by
  obtain ⟨hcap, hlt, hfrz, hVc, hring⟩ := hz
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.append_append_cast_add_assoc]
  have hcapEq : (St'.Ax (ι l)).cap = (St.Ax l).cap := hext.1
  refine ⟨hcapEq ▸ hcap, hth ▸ hlt, fun hf => ?_, ?_, fun A' hA' => ?_⟩
  · have h := hfrz (hfr.2 hf)
    rw [hvar] at h
    rw [h]; ext; simp
  · rcases hVc with ⟨i, hi, hx⟩ | ⟨i, hx⟩
    · rcases hV i hi with ⟨i₀, hi₀, rfl⟩ | rfl
      · exact Or.inl ⟨i₀, hi₀, by rw [hx]; ext; simp⟩
      · exact Or.inr ⟨Fin.castAdd s 0, by rw [hx]; ext; simp⟩
    · exact Or.inr ⟨Fin.natAdd 1 i, by rw [hx]; ext; simp; omega⟩
  · obtain ⟨hα, hβ⟩ := hring _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.isExtendedBy_axisCast_of_isExtendedBy hCo hF (St.Ax l) (St'.Ax (ι l)) hext A' hA')
    rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.axisCast_axisCast_symm hF A', Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.flowCoeffsIntegral_cast_iff, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.hasUnitFlowCoeff_cast_iff]
    exact ⟨hα, fun h => hβ (hcapEq ▸ h)⟩

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
