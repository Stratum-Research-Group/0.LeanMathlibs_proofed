import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.StabilityUnderAppend
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.append_append_cast_add_assoc {j s : ℕ} (T : Fin j → Ω) (u₀ : Ω) (u : Fin s → Ω) (x : Fin (j + 1 + s)) :
    Fin.append T (Fin.append ![u₀] u) (Fin.cast (Nat.add_assoc j 1 s) x) = Fin.append (Fin.append T ![u₀]) u x :=
  (congrFun (Fin.append_assoc T ![u₀] u) x).symm

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.isExtendedBy_axisCast_of_isExtendedBy (hCo : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.ExpansionCoeffUniqueOnAdjoin (k := k) (Ω := Ω)) {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω}
    {u₀ : Ω} {s : ℕ} {u : Fin s → Ω}
    (hF : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.append T ![u₀])) u = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) (Fin.append ![u₀] u))
    (A : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T)) (A₁ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.append T ![u₀])))
    (hA₁ : A.IsExtendedBy (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.adjoinParams_le_adjoinParams_append K₀ T ![u₀]) (Set.range ![u₀]) A₁)
    (A' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) (Fin.append ![u₀] u)))
    (hA' : A.IsExtendedBy le_sup_left (Set.range (Fin.append ![u₀] u)) A') :
    A₁.IsExtendedBy le_sup_left (Set.range u) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.axisCast hF.symm A') := by
  have hG : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.append T ![u₀]) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) ![u₀] := (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.adjoinParams_adjoinParams K₀ T ![u₀]).symm
  have hmemF : ∀ x : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.append T ![u₀])) u, (x : Ω) ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) (Fin.append ![u₀] u) :=
    fun x => by rw [← hF]; exact x.2
  have hmemG : ∀ x : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.append T ![u₀]), (x : Ω) ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) (Fin.append ![u₀] u) :=
    fun x => by rw [← hF]; exact (le_sup_left : _ ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.append T ![u₀])) u) x.2
  refine ⟨?_, fun f e => ?_, fun f hf => ?_⟩
  · rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.axisCast_radiusBound, hA'.1, hA₁.1]
  · have key := hCo (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.append T ![u₀])) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.append T ![u₀])) u)
      (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.append T ![u₀])) 1 ![u₀] hG le_sup_left le_rfl (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.axisCast hF.symm A') A₁ ?_ ?_ f e
    · rw [key, show inclusion le_rfl f = f from Subtype.ext (IntermediateField.coe_inclusion _ _)]
    · intro f e hfL
      rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.axisCast_coeff hF.symm A' e ⟨f, hmemG f⟩ (inclusion le_sup_left f) (IntermediateField.coe_inclusion le_sup_left f).symm]
      have e1 : (⟨(f : Ω), hmemG f⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) (Fin.append ![u₀] u)) =
          inclusion le_sup_left (⟨(f : Ω), hfL⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) :=
        Subtype.ext (by rw [IntermediateField.coe_inclusion])
      have e2 : inclusion le_rfl f = inclusion (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.adjoinParams_le_adjoinParams_append K₀ T ![u₀]) (⟨(f : Ω), hfL⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) :=
        Subtype.ext (by rw [IntermediateField.coe_inclusion, IntermediateField.coe_inclusion])
      rw [e1, e2, hA'.2.1 ⟨f, hfL⟩ e, hA₁.2.1 ⟨f, hfL⟩ e]
    · intro f hf
      refine ⟨?_, ?_⟩
      · rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.axisCast_toPowerSeries_eq_C_iff hF.symm A' ⟨f, hmemG f⟩ (inclusion le_sup_left f) (IntermediateField.coe_inclusion le_sup_left f).symm]
        refine hA'.2.2 _ ?_
        obtain ⟨i, hi⟩ := hf
        refine ⟨Fin.castAdd s i, ?_⟩
        rw [Fin.append_left, hi]
      · refine hA₁.2.2 _ ?_
        rw [IntermediateField.coe_inclusion]; exact hf
  · rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.axisCast_toPowerSeries_eq_C_iff hF.symm A' ⟨f, hmemF f⟩ f rfl]
    refine hA'.2.2 _ ?_
    obtain ⟨i, hi⟩ := hf
    refine ⟨Fin.natAdd 1 i, ?_⟩
    rw [Fin.append_right]; exact hi

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
