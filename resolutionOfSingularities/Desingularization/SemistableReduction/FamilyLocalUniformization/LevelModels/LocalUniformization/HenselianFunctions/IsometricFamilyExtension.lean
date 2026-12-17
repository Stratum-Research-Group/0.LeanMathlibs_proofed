import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.AutStableHenselizationNonempty
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FamilyPointsOverEtaOne
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallNormStability
namespace FamilyConjugation
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

def IsIsometricFamilyExtension (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (t : Fin n) (g₁ : Ω ≃ₐ[k] Ω) : Prop := (∀ y, ‖g₁ y‖ = ‖y‖) ∧
  (∀ f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams Y.Q.fieldRange (Fin.append a Y.c), g₁ f = (Y.FF₁ t).g f) ∧ (∀ i, g₁ (Z.b i) = Z.b i) ∧
  Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsStable Z.R₁ (Fin.append a Y.c) g₁

variable {Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y} {t : Fin n} {g₁ : Ω ≃ₐ[k] Ω}

theorem apply_append_shiftVar_eq (hg : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.IsIsometricFamilyExtension Z t g₁) (i : Fin (N + X.e)) : g₁ (Fin.append a Y.c i) = Fin.append a Y.c i := by
  have hm : Fin.append a Y.c i ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams Y.Q.fieldRange (Fin.append a Y.c) :=
    (le_sup_right : _ ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams Y.Q.fieldRange (Fin.append a Y.c)) (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)
  rw [hg.2.1 _ hm]; exact (Y.FF₁ t).map_param i

theorem norm_symm_apply_eq (hg : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.IsIsometricFamilyExtension Z t g₁) : ∀ y, ‖g₁.symm y‖ = ‖y‖ := fun y => by
  rw [← hg.1 (g₁.symm y), AlgEquiv.apply_symm_apply]

theorem nonempty_autStableHenselization (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (t : Fin n)
    (g₁ : Ω ≃ₐ[k] Ω) (hg : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.IsIsometricFamilyExtension Z t g₁) : Nonempty (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization Z g₁) := by
  have hw := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.isGround_normValuation_of_isLargeExtension hB
  obtain ⟨C, hC, -⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.existsProductChart hw Z.Qb.fieldRange Z.R₁ _ (Fin.append a Y.c) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.isGaussTuple_append_shiftVar_over_extension Z)
  obtain ⟨⟨S, hS, hCS, hle, hinv⟩, habs⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartHenselizationIsLocalIdempotent_of_chartRingsNormal hw (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.chartRingsNormal hw)
    (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams Z.Qb.fieldRange (Fin.append a Y.c)) C
  rw [hC] at hS hCS habs
  let H : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra.HenselizationSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ (Fin.append a Y.c)) := ⟨S, hS, hle, hinv, habs⟩
  have hsub : Z.R₁.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range a) ≤
      Z.R₁.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range (Fin.append a Y.c)) :=
    sup_le_sup_left (Algebra.adjoin_mono (by
      rintro _ ⟨i, rfl⟩; exact ⟨Fin.castAdd X.e i, Fin.append_left _ _ _⟩)) _
  have hRS : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a ≤ S := by
    rintro f ⟨p, hp, q, hq, h1, e⟩
    exact hCS ⟨p, hsub hp, q, hsub hq, h1, e⟩
  have hgS : ∀ f ∈ S, g₁ f ∈ S :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.map_mem_henselizationSubalgebra_of_isometry H g₁ hg.1 (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.apply_append_shiftVar_eq hg) (fun f hf => (hg.2.2.2.1 f hf).1)
  have hgS' : ∀ f ∈ S, g₁.symm f ∈ S :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.map_mem_henselizationSubalgebra_of_isometry H g₁.symm (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.norm_symm_apply_eq hg)
      (fun i => (g₁.symm_apply_eq).2 (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.apply_append_shiftVar_eq hg i).symm) (fun f hf => (hg.2.2.2.1 f hf).2)
  refine ⟨⟨S, hS, C, hC, hCS, hRS, fun f hf => ?_, fun f hf h1 => hinv f hf ?_, hgS, hgS'⟩⟩
  · have := hle f hf
    change ‖f‖₊ ≤ 1 at this
    exact_mod_cast this
  · change ‖f‖₊ = 1
    exact Subtype.ext h1

theorem movesBoundaryByUnits {g : Ω ≃ₐ[k] Ω} (hg : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.IsIsometricFamilyExtension Z t g₁) (E : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization Z g) : E.MovesBoundaryByUnits g₁ := by
  intro i
  have hx := Z.R₁.boundaryCoord_ne_zero i
  refine ⟨g₁ (Z.R₁.x i) / Z.R₁.x i, ?_, ?_, ?_⟩
  · have h := hg.2.2.2.2 i
    have : g₁ (Z.R₁.x i) / Z.R₁.x i ∈ (E.S : Set Ω) := by rw [E.hS]; exact h
    exact this
  · rw [norm_div, hg.1, div_self (norm_ne_zero_iff.2 hx)]
  · rw [mul_div_cancel₀ _ hx]

theorem movesBoundaryByUnits_symm {g : Ω ≃ₐ[k] Ω} (hg : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.IsIsometricFamilyExtension Z t g₁) (E : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization Z g) (hS' : ∀ f ∈ E.S, g₁.symm f ∈ E.S) :
    E.MovesBoundaryByUnits g₁.symm := by
  intro i
  obtain ⟨w, hw, hw1, he⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.movesBoundaryByUnits hg E i
  have hw1' : ‖g₁.symm w‖ = 1 := by rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.norm_symm_apply_eq hg]; exact hw1
  have hw0 : g₁.symm w ≠ 0 := by intro h; rw [h, norm_zero] at hw1'; exact zero_ne_one hw1'
  refine ⟨(g₁.symm w)⁻¹, E.inv _ (hS' _ hw) hw1', by rw [norm_inv, hw1', inv_one], ?_⟩
  have h2 : Z.R₁.x i = g₁.symm (Z.R₁.x i) * g₁.symm w := by
    rw [← map_mul, ← he, AlgEquiv.symm_apply_apply]
  rw [eq_mul_inv_iff_mul_eq₀ hw0]
  exact h2.symm

end
end FamilyConjugation
end BallNormStability
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
