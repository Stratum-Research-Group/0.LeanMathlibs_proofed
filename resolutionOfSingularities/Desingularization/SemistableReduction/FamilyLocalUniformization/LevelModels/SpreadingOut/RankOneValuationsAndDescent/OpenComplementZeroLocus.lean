import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.IdealOfGenerators
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.DimensionFormula.ChartGeneratorsExtension
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ValuationVarietyAxioms
noncomputable section
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ComplementOfOpenSubspace
open Desingularization.SemistableReduction.LevelSubrings.IdealOfGenerators Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartGradings Submodule
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

def CloseUpIsIdeal (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] : Prop :=
  ∀ {K : Type u} [Field K] [Algebra k K] {V' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace vk K} {J' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf vk K}, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety V' → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf V' J' →
    ∀ W' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace vk K, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf W' (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V' J')

theorem exists_isCoherentIdealSheaf_radical_eq_of_isOpenSubspace {K : Type u} [Field K] [Algebra k K] (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hG : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.GradedSubalgebraProperties vk) (hV : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties vk) (hcu : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ComplementOfOpenSubspace.CloseUpIsIdeal.{u} vk)
    {V W : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace vk K} (hW : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety W) (hVW : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsOpenSubspace V W) (hVne : V.Nonempty)
    {s : Set (Subalgebra vk.integer K)} (hs : s.Finite) (hsc : ∀ A ∈ s, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A) (hWs : W = ⋃ A ∈ s, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A)
    (Tf : Subalgebra vk.integer K → Set K) (hTf : ∀ A ∈ s, (Tf A).Finite)
    (hT : ∀ A ∈ s, ∀ h ∈ Tf A, h ∈ A ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A h) ⊆ V)
    (hcov : ∀ A ∈ s, ∀ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, R' ∈ V → ∃ h ∈ Tf A, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R' h) :
    ∃ J, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf W J ∧ (∀ R ∈ W, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R (J R) = {f | f ∈ R ∧ ∀ R' ∈ W, R ≤ R' → R' ∉ V → f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R'}) ∧
      ∀ {j} (G : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.TorusGrading vk K j), (∀ A ∈ s, G.IsHomogeneousSubalgebra A ∧ ∀ t ∈ Tf A, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G t) → G.IsHomogeneousIdeal W J := by
  have htop : (⊤ : Subalgebra vk.integer K) ∈ V := by
    obtain ⟨R₀, hR₀⟩ := hVne
    obtain ⟨A₀, hA₀, -, hA₀V⟩ := hVW.2 R₀ hR₀
    exact hA₀V (hB.top hA₀.2.1)
  have hidl : ∀ A ∈ s, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A) (Desingularization.SemistableReduction.LevelSubrings.IdealOfGenerators.idealOfGenerators (vk := vk) (Tf A)) := fun A hA => by
    obtain ⟨h, hh, hU⟩ := hcov A hA ⊤ (hB.top (hsc A hA).2.1) htop
    exact Desingularization.SemistableReduction.LevelSubrings.IdealOfGenerators.isCoherentIdealSheaf_idealOfGenerators hB (hTf A hA) (fun x hx => (hT A hA x hx).1) ⟨h, hh, hU.2.1⟩
  obtain ⟨J, hJ, hJu, hJG⟩ := Desingularization.SemistableReduction.LevelSubrings.IdealOfGenerators.exists_isCoherentIdealSheaf_one_mem_iff_forall hB hG hV hW (fun A => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A) (Desingularization.SemistableReduction.LevelSubrings.IdealOfGenerators.idealOfGenerators (vk := vk) (Tf A))) hs
    (fun A hA => hcu (hV.spec_var (hsc A hA)) (hidl A hA) W)
  have hsW : ∀ A ∈ s, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ W := fun A hA R hR => hWs ▸ Set.mem_biUnion hA hR
  have hu : ∀ R ∈ W, (1 : K) ∈ J R ↔ R ∈ V := fun R hR => by
    rw [hJu R hR]
    constructor
    · intro h
      have hR' := hR
      rw [hWs] at hR'
      obtain ⟨A, hAs, hRA⟩ := Set.mem_iUnion₂.1 hR'
      exact (Desingularization.SemistableReduction.LevelSubrings.IdealOfGenerators.one_mem_extendFrom_idealOfGenerators_iff hB (hsc A hAs) (hT A hAs) (hcov A hAs) R).1 (h A hAs) R hRA le_rfl
    · intro hRV A hAs
      exact (Desingularization.SemistableReduction.LevelSubrings.IdealOfGenerators.one_mem_extendFrom_idealOfGenerators_iff hB (hsc A hAs) (hT A hAs) (hcov A hAs) R).2 fun R' hR'A hle =>
        Desingularization.SemistableReduction.LevelSubrings.IdealOfGenerators.mem_of_le_of_isOpenSubspace hV hW hVW hRV (hsW A hAs hR'A) hle
  refine ⟨J, hJ, fun R hR => Desingularization.SemistableReduction.LevelSubrings.IdealOfGenerators.radical_eq_setOf_nonunitsIn_of_one_mem_iff hB hG hV hW hJ hu hR, fun G hGs => hJG G fun A hA => ?_⟩
  exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ExtendByClosureProperties.isHomogeneousIdeal_extendFrom hB hG hV (hV.spec_var (hsc A hA)) (hidl A hA) W
    (fun R hR => ⟨A, hsc A hA, (hGs A hA).1, hR, subset_rfl⟩)
    (Desingularization.SemistableReduction.LevelSubrings.IdealOfGenerators.isHomogeneousIdeal_idealOfGenerators hB (fun x hx => (hT A hA x hx).1) (hGs A hA).2)

theorem complementOfOpenIsZeroLocus_of_closeUpIsIdeal (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hG : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.GradedSubalgebraProperties vk) (hV : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties vk) (hcu : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ComplementOfOpenSubspace.CloseUpIsIdeal.{u} vk) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ComplementOfOpenIsZeroLocus.{u} vk := by
  intro K _ _ V W hW hVW hVne
  refine ⟨?_, fun {j} G hGW hGV => ?_⟩
  · obtain ⟨s, hs, -, hsc, hWs⟩ := hW.1
    have hq := fun A (hA : A ∈ s) => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers.exists_finite_subset_forall_isUnitIn (vk := vk) (hsc A hA) (T := {h | h ∈ A ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A h) ⊆ V}) (fun x hx => hx.1)
    choose! Tf hTsub hTfin hTq using hq
    obtain ⟨J, hJ, hr, -⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ComplementOfOpenSubspace.exists_isCoherentIdealSheaf_radical_eq_of_isOpenSubspace hB hG hV hcu hW hVW hVne hs hsc hWs Tf hTfin (fun A hA h hh => hTsub A hA hh)
      (fun A hA R' hR'A hR'V => hTq A hA R' hR'A (by
        obtain ⟨f, hf, hfU, hsub⟩ := hV.basis hVW hR'V (hsc A hA) hR'A
        exact ⟨f, ⟨hf, hsub⟩, hfU⟩))
    exact ⟨J, hJ, hr⟩
  · obtain ⟨s, hs, hsc, hWs⟩ := hV.inv_cover hW hGW
    have hq := fun A (hA : A ∈ s) => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers.exists_finite_subset_forall_isUnitIn (vk := vk) (hsc A hA).1
      (T := {h | h ∈ A ∧ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G h ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A h) ⊆ V}) (fun x hx => hx.1)
    choose! Tf hTsub hTfin hTq using hq
    obtain ⟨J, hJ, hr, hi⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ComplementOfOpenSubspace.exists_isCoherentIdealSheaf_radical_eq_of_isOpenSubspace hB hG hV hcu hW hVW hVne hs (fun A hA => (hsc A hA).1) hWs Tf hTfin
      (fun A hA h hh => ⟨(hTsub A hA hh).1, (hTsub A hA hh).2.2⟩)
      (fun A hA R' hR'A hR'V => hTq A hA R' hR'A (by
        obtain ⟨f, hf, hfh, hfU, hsub, -⟩ := hV.basis_inv hGV hR'V (hsc A hA).1 (hsc A hA).2 hR'A
        exact ⟨f, ⟨hf, hfh, hsub⟩, hfU⟩))
    exact ⟨J, hJ, hi G fun A hA => ⟨(hsc A hA).2, fun t ht => (hTsub A hA ht).2.1⟩, hr⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ComplementOfOpenSubspace

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u
theorem complementOfOpenIsZeroLocus_valuation {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ComplementOfOpenIsZeroLocus.{u} g.vE :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.ComplementOfOpenSubspace.complementOfOpenIsZeroLocus_of_closeUpIsIdeal (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.valuation_specLocalization g) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.valuation_grading g) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.varietyProperties_valuation g)
    (fun hV' hJ' W' => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ExtendByClosureProperties.isCoherentIdealSheaf_extendFrom (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.valuation_specLocalization g) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.varietyProperties_valuation g) hV' hJ' W')
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
