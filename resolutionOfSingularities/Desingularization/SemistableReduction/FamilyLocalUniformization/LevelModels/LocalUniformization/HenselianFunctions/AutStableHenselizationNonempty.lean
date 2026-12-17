import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.AutStableHenselization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselizationSubalgebra
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.CenteredPointLocalHenselization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GroundFieldNearPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace CompatibleIsometry
open Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

variable {Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y} {g : Ω ≃ₐ[k] Ω}

theorem isGround_normValuation_of_isLargeExtension (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω) : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.IsGround k Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) := hB.ground

theorem apply_append_shiftVar_eq_of_isCompatibleIsometry (hg : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.IsCompatibleIsometry Z g) (i : Fin (N + X.e)) : g (Fin.append a Y.c i) = Fin.append a Y.c i := by
  have hm : Fin.append a Y.c i ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams Y.Q.fieldRange (Fin.append a Y.c) :=
    (le_sup_right : _ ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams Y.Q.fieldRange (Fin.append a Y.c))
      (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)
  rw [hg.2.1 _ hm]
  exact Y.Θp.map_param i

theorem isGaussTuple_append_shiftVar_over_extension (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) Z.Qb.fieldRange.val (Fin.append a Y.c) 1 := by
  have hle : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams Y.Q.fieldRange (Fin.append a Y.c) ≤
      Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange := by
    refine sup_le le_sup_right ?_
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨i, rfl⟩
    have h1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ≤
        Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange := le_sup_left
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      have h2 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) := le_sup_left
      have h3 : IntermediateField.adjoin k (Set.range a) ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a := le_sup_right
      exact h1 (h2 (h3 (IntermediateField.subset_adjoin k _ ⟨j, rfl⟩)))
    · rw [Fin.append_right]
      have h2 : IntermediateField.adjoin k (Set.range (Fin.append ![Y.u] (Fin.append Y.s' Y.c))) ≤
          Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) := le_sup_right
      exact h1 (h2 (IntermediateField.subset_adjoin k _
        ⟨Fin.natAdd 1 (Fin.natAdd X.e j), by rw [Fin.append_right, Fin.append_right]⟩))
  exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.isGaussTuple_of_le (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.fieldRange_le_adjoinParams Z.Qb Y.Q Z.Qb_Q Z.Qb_b)
    (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.isGaussTuple_adjoinParams_swap Y.gauss₁ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.isGaussTuple_of_le hle Z.gauss))

theorem map_mem_henselizationSubalgebra_of_isometry (H : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra.HenselizationSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ (Fin.append a Y.c))) (h : Ω ≃ₐ[k] Ω)
    (hn : ∀ y, ‖h y‖ = ‖y‖) (hfix : ∀ i, h (Fin.append a Y.c i) = Fin.append a Y.c i)
    (hR : ∀ f ∈ Z.R₁.R, h f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ (Fin.append a Y.c))) :
    ∀ f ∈ H.S, h f ∈ H.S := by
  have hgw : ∀ z, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (h z) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω z := fun z => by
    change ‖h z‖₊ = ‖z‖₊
    exact Subtype.ext (hn z)
  have hB0 : ∀ f ∈ Z.R₁.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range (Fin.append a Y.c)),
      h f ∈ H.S := by
    intro f hf
    have hle : Z.R₁.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range (Fin.append a Y.c)) ≤
        H.S.comap ((h : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))) := by
      refine sup_le (fun f hf => H.mem_iff.2 (hR f hf)) (Algebra.adjoin_le ?_)
      rintro _ ⟨i, rfl⟩
      show h (Fin.append a Y.c i) ∈ H.S
      rw [hfix i]
      exact H.le (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.mem_productChartRing_of_mem_sup_adjoin Z.R₁ _ (Algebra.mem_sup_right (Algebra.subset_adjoin ⟨i, rfl⟩)))
    exact hle hf
  intro f hf
  exact H.mem_iff.2 (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.isometry_mem_localHenselization_of_map_mem H h hn (fun z hz => H.map_mem_of_mem_localizationAtCenter h hgw hB0 hz)
    (H.mem_iff.1 hf))

theorem nonempty_autStableHenselization (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y)
    (g : Ω ≃ₐ[k] Ω) (hg : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.IsCompatibleIsometry Z g) : Nonempty (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization Z g) := by
  have hw := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.isGround_normValuation_of_isLargeExtension hB
  obtain ⟨C, hC, -⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.existsProductChart hw Z.Qb.fieldRange Z.R₁ _ (Fin.append a Y.c) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.isGaussTuple_append_shiftVar_over_extension Z)
  obtain ⟨⟨S, hS, hCS, hle, hinv⟩, habs⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartHenselizationIsLocalIdempotent_of_chartRingsNormal hw (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.chartRingsNormal hw)
    (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams Z.Qb.fieldRange (Fin.append a Y.c)) C
  rw [hC] at hS hCS habs
  let H : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra.HenselizationSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ (Fin.append a Y.c)) := ⟨S, hS, hle, hinv, habs⟩
  have hsub : Z.R₁.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range a) ≤
      Z.R₁.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range (Fin.append a Y.c)) :=
    sup_le_sup_left (Algebra.adjoin_mono (by
      rintro _ ⟨i, rfl⟩
      exact ⟨Fin.castAdd X.e i, Fin.append_left _ _ _⟩)) _
  have hRS : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a ≤ S := by
    rintro f ⟨p, hp, q, hq, h1, e⟩
    exact hCS ⟨p, hsub hp, q, hsub hq, h1, e⟩
  have hgS : ∀ f ∈ S, g f ∈ S :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.map_mem_henselizationSubalgebra_of_isometry H g hg.1 (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.apply_append_shiftVar_eq_of_isCompatibleIsometry hg) (fun f hf => (hg.2.2.2.1 f hf).1)
  have hgS' : ∀ f ∈ S, g.symm f ∈ S :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.map_mem_henselizationSubalgebra_of_isometry H g.symm (fun y => by rw [← hg.1 (g.symm y), g.apply_symm_apply])
      (fun i => (g.symm_apply_eq).2 (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.apply_append_shiftVar_eq_of_isCompatibleIsometry hg i).symm) (fun f hf => (hg.2.2.2.1 f hf).2)
  refine ⟨⟨S, hS, C, hC, hCS, hRS, fun f hf => ?_, fun f hf h1 => hinv f hf ?_, hgS, hgS'⟩⟩
  · have := hle f hf
    change ‖f‖₊ ≤ 1 at this
    exact_mod_cast this
  · change ‖f‖₊ = 1
    exact Subtype.ext h1

end
end CompatibleIsometry
end BallDynamics
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
