import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.FirstChartRingHom
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

variable {A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω}

theorem exists_extensionEmbedding_mem_of_adjoin_eq (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) {A₂ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω} {G₂ : Set Ω} (hG : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) G₂ = A₂)
    (hGW : ∀ x ∈ G₂, ∃ f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b, (f : Ω) = x ∧ Z.Qb f ∈ A) :
    ∀ x ∈ A₂, ∃ f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b, (f : Ω) = x ∧ Z.Qb f ∈ A := by
  have hle : A₂ ≤ (A.comap (Z.Qb.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)))).map ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b).val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))) := by
    rw [← hG]
    refine Algebra.adjoin_le fun x hx => ?_
    obtain ⟨f, rfl, hf⟩ := hGW x hx
    exact ⟨f, hf, rfl⟩
  intro x hx
  obtain ⟨f, hf, rfl⟩ := hle hx
  exact ⟨f, rfl, hf⟩

theorem containsGenerators_of_isPointOver (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (ϑ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω)
    (hϑS : ∀ f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ϑ f ∈ S) (ψ : A →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω)
    (hinv : ∀ f : A, ‖ψ f‖ = 1 → (f : Ω)⁻¹ ∈ A)
    (hψQb : ∀ (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b) (f' : A), (f' : Ω) = Z.Qb f → ψ f' = ϑ f)
    (P₀ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ChartPoint Z) (hP₀ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.IsPointOver Z ϑ S S.val P₀) (π₂ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hπ₂ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a) X.C₂.x π₂)
    (hπ₂P : π₂.comp (Subalgebra.inclusion Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.productChartRing_firstChart_le_secondChart) = P₀.1)
    {A₂ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω} (hA₂ : (X.C₂.R : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) A₂)
    (hW : ∀ x ∈ A₂, ∃ f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b, (f : Ω) = x ∧ Z.Qb f ∈ A)
    (hnu : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y X.ν₂ / Y.u ∈ A) (hc : ∀ i, Y.c i ∈ A) : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.ContainsPushedGenerators Y A := by
  let β : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂ →+* Ω :=
    (ϑ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b →+* Ω).comp
      (((IntermediateField.inclusion (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.le_adjoinParams_adjoinParams Z)) : K →+* Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b).comp (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂).subtype)
  have hβ : ∀ r : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂, β r = π₂ ⟨((r : K) : Ω), Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.secondChart_ring_le_productChartRing X r.2⟩ := by
    refine Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.eq_isCentredPoint_of_eq_on_firstChart π₂ hπ₂ β (fun r hr => ?_)
    have e1 := hP₀.1 ⟨((r : K) : Ω), Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_adjoinParams_of_mem_secondChart Z _ r.2⟩ ⟨_, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.firstChart_ring_le_productChartRing X hr⟩ ⟨_, hϑS ⟨((r : K) : Ω), Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_adjoinParams_of_mem_secondChart Z _ r.2⟩ hr⟩ hr rfl rfl
    rw [← hπ₂P] at e1
    exact e1.symm
  refine ⟨fun r => ?_, hnu, hc⟩
  have hr : ((r : K) : Ω) ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) A₂ := by rw [← hA₂]; exact r.2
  obtain ⟨g₀, hg₀, h₀, hh₀, h1, e⟩ := hr
  obtain ⟨fg, rfl, hfg⟩ := hW g₀ hg₀
  obtain ⟨fh, rfl, hfh⟩ := hW h₀ hh₀
  have hh1 : ‖(fh : Ω)‖ = 1 := by
    have := congrArg (fun t : ℝ≥0 => (t : ℝ)) h1
    simpa [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.normValuation_apply] using this
  have hhC : (fh : Ω) ∈ X.C₂.R := by
    show (fh : Ω) ∈ (X.C₂.R : Set Ω)
    rw [hA₂]
    exact ⟨fh, hh₀, 1, one_mem _, by simp, by simp⟩
  have hψh : ψ ⟨Z.Qb fh, hfh⟩ = π₂ ⟨(fh : Ω), Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.secondChart_ring_le_productChartRing X hhC⟩ := by
    rw [hψQb fh _ rfl]
    exact hβ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.toChartSubring hhC)
  have hn : ‖ψ ⟨Z.Qb fh, hfh⟩‖ = 1 := by
    rw [hψh]
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.norm_isCentredPoint_apply_eq_one π₂ hπ₂ hhC hh1
  have hi := hinv ⟨Z.Qb fh, hfh⟩ hn
  have e2 : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y r = Z.Qb fg * (Z.Qb fh)⁻¹ := by
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom_eq_extensionEmbedding Z r, ← map_inv₀, ← map_mul]
    congr 1
    apply Subtype.ext
    show ((r : K) : Ω) = (fg : Ω) * ((fh⁻¹ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b) : Ω)
    rw [e]
    simp [div_eq_mul_inv]
  rw [e2]
  exact mul_mem hfg hi

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto
