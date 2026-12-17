import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.GaussTuples.NormPreservingTorusAction
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
namespace NormPreservingTorusAction
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA}

noncomputable abbrev imageBaseField (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X) : IntermediateField k Ω :=
  (Y.Q.comp (inclusion (le_sup_left : K ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]))).fieldRange

theorem var_mem_adjoinParams (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X) : Y.u ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u] := by
  have h := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CastChart.apply_mem_adjoinParams K ![Y.u] 0
  simpa using h

theorem embedding_mem_of_mem (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X) (E : IntermediateField k Ω) (hK : ∀ f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u], (f : Ω) ∈ K → Y.Q f ∈ E)
    (hu : Y.u ∈ E) (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) : Y.Q f ∈ E := by
  let L := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]
  let S : Subfield L := E.toSubfield.comap (Y.Q : L →+* Ω)
  let T : Subfield Ω := S.map (L.val : L →+* Ω)
  let T' : IntermediateField k Ω :=
    { carrier := T, mul_mem' := fun ha hb => T.mul_mem ha hb, one_mem' := T.one_mem,
      add_mem' := fun ha hb => T.add_mem ha hb, zero_mem' := T.zero_mem,
      algebraMap_mem' := fun x => ⟨algebraMap k L x, by
        show Y.Q (algebraMap k L x) ∈ E
        rw [AlgHom.commutes]; exact E.algebraMap_mem x, rfl⟩,
      inv_mem' := fun _ hx => T.inv_mem hx }
  have hBaseLeImage : K ≤ T' := fun z hz => ⟨⟨z, (le_sup_left : K ≤ L) hz⟩, hK _ hz, rfl⟩
  have huT : adjoin k (Set.range ![Y.u]) ≤ T' := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    refine ⟨⟨Y.u, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.NormPreservingTorusAction.var_mem_adjoinParams Y⟩, ?_, rfl⟩
    show Y.Q ⟨Y.u, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.NormPreservingTorusAction.var_mem_adjoinParams Y⟩ ∈ E
    rw [Y.Q_u _ rfl]; exact hu
  obtain ⟨g, hg, hgf⟩ := (sup_le hBaseLeImage huT : L ≤ T') f.2
  have hgf' : g = f := Subtype.ext hgf
  rw [← hgf']; exact hg

theorem adjoinParams_imageBaseField_eq_fieldRange (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.NormPreservingTorusAction.imageBaseField Y) ![Y.u] = Y.Q.fieldRange := by
  apply le_antisymm
  · refine sup_le ?_ ((adjoin_le_iff).2 ?_)
    · intro z hz
      obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 hz
      exact AlgHom.mem_fieldRange.2 ⟨_, rfl⟩
    · rintro _ ⟨i, rfl⟩
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      exact AlgHom.mem_fieldRange.2 ⟨⟨Y.u, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.NormPreservingTorusAction.var_mem_adjoinParams Y⟩, Y.Q_u _ rfl⟩
  · intro z hz
    obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 hz
    refine Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.NormPreservingTorusAction.embedding_mem_of_mem Y _ (fun f hf => ?_) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CastChart.apply_mem_adjoinParams _ ![Y.u] 0) f
    refine (le_sup_left : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.NormPreservingTorusAction.imageBaseField Y ≤ _) (AlgHom.mem_fieldRange.2 ⟨⟨f, hf⟩, ?_⟩)
    rfl

theorem imageBaseField_le_fieldRange (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X) : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.NormPreservingTorusAction.imageBaseField Y ≤ Y.Q.fieldRange := by
  rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.NormPreservingTorusAction.adjoinParams_imageBaseField_eq_fieldRange]; exact le_sup_left

theorem var_mem_fieldRange (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X) : Y.u ∈ Y.Q.fieldRange := by
  rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.NormPreservingTorusAction.adjoinParams_imageBaseField_eq_fieldRange]
  have h := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CastChart.apply_mem_adjoinParams (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.NormPreservingTorusAction.imageBaseField Y) ![Y.u] 0
  simpa using h

theorem adjoinParams_adjoinParams_eq_imageBaseField_append (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X) {K₀' : IntermediateField k Ω} {m s : ℕ} {T₁ : Fin m → Ω} {b : Fin nA → Ω}
    {u'' : Fin s → Ω} (hT : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀' T₁ = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams Y.Q.fieldRange b) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀' T₁) u'' = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.NormPreservingTorusAction.imageBaseField Y) (Fin.append ![Y.u] (Fin.append b u'')) := by
  rw [hT, ← Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.NormPreservingTorusAction.adjoinParams_imageBaseField_eq_fieldRange, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CastChart.adjoinParams_adjoinParams_eq_append, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CastChart.adjoinParams_adjoinParams_eq_append]

end NormPreservingTorusAction
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction
