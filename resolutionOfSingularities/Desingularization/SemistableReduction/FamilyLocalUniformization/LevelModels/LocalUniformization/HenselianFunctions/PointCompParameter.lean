import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleAppendShiftVar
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

theorem exists_isPoint_restrictPoint_eq_comp_parameter [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω) (E : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization Z g)
    (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖) (hja : ∀ i, j (a i) = a i) (P : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ChartPoint Z)
    (hP : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.LiesOver Z ((AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (j : Ω →ₐ[k] Ω)).comp (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a).val) P) (s : Fin X.e → Ω) (hs : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.IsGenericParameter Z P s) :
    ∃ σ, E.IsPoint σ ∧ E.restrictPoint σ = (AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (j : Ω →ₐ[k] Ω)).comp (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a).val ∧ ∀ i, σ (E.parameter i) = s i * P.2 0 := by
  classical
  have hRL : ∀ f ∈ Z.R₁.R, f ∈ Z.Qb.fieldRange := fun f hf => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.mem_of_mem_chart_ring Z.R₁ hf
  obtain ⟨π, hπR, hπv, hπn⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.exists_productChartRing_point_of_isometric Z.R₁ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.isGaussTuple_append_shiftVar Z) ((AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (j : Ω →ₐ[k] Ω)).comp Z.R₁.R.val)
    (fun f => hj f) (Z.Qb.fieldRange.map (j : Ω →ₐ[k] Ω))
    (fun f => (IntermediateField.mem_map _).2 ⟨f, hRL _ f.2, rfl⟩) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.isGaussTuple_append_parameter_mul_of_liesOver j hj hja P hP s hs)
  have hw : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.IsGround k Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) := hB.ground
  have hCS : E.C.R ≤ E.S := E.hC.le.trans E.TS
  have hS' : (E.S : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) E.C.R := by rw [E.hS, E.hC]
  let π0 : E.C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω := π.comp (Subalgebra.inclusion E.hC.le)
  have hpt : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint E.C.R ![] π0 := ⟨fun f => hπn _, fun i => Fin.elim0 i⟩
  obtain ⟨σ, ⟨hσ, hσc⟩, -⟩ := (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartPointsExtendToHenselization_of_isGround hw _ E.C E.S hCS hS').1 π0 hpt
  have hval : ∀ z (hz : z ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ (Fin.append a Y.c)), σ ⟨z, E.TS hz⟩ = π ⟨z, hz⟩ := by
    intro z hz
    have hz' : z ∈ E.C.R := by rw [E.hC]; exact hz
    exact DFunLike.congr_fun hσc ⟨z, hz'⟩
  have hRa : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ (Fin.append a Y.c) := by
    rintro _ ⟨g, hg, h, hh, h1, rfl⟩
    have hle : Z.R₁.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range a) ≤
        Z.R₁.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range (Fin.append a Y.c)) :=
      sup_le_sup_left (Algebra.adjoin_mono (by
        rintro _ ⟨i, rfl⟩; exact ⟨Fin.castAdd X.e i, Fin.append_left _ _ _⟩)) _
    exact ⟨g, hle hg, h, hle hh, h1, rfl⟩
  refine ⟨σ, hσ, ?_, fun i => ?_⟩
  · have H : ∀ z ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a,
        z ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.equalizerSubalgebra (π.comp (Subalgebra.inclusion hRa)) ((AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (j : Ω →ₐ[k] Ω)).comp (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a).val) := by
      refine Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_equalizerSubalgebra_of_eq_centerSubalgebra _ _ rfl (sup_le (fun f hf => ?_) (Algebra.adjoin_le ?_))
      · exact (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_equalizerSubalgebra_iff _ _).2 ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chart_ring_le_productChartRing Z hf, hπR ⟨f, hf⟩⟩
      · rintro _ ⟨i, rfl⟩
        refine (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_equalizerSubalgebra_iff _ _).2 ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.param_mem_productChartRing Z.R₁ i, ?_⟩
        show π ⟨a i, _⟩ = j (a i)
        rw [hπv (Fin.castAdd X.e i) _ (by simp), Fin.append_left, hja]
    ext f
    obtain ⟨_, e⟩ := (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_equalizerSubalgebra_iff _ _).1 (H f f.2)
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization.restrictPoint_apply, hval f (hRa f.2)]
    exact e
  · show σ ⟨Y.c i, E.TS (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.shiftVar_mem_productChartRing_append Z i)⟩ = _
    rw [hval _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.shiftVar_mem_productChartRing_append Z i), hπv (Fin.natAdd N i) _ (by simp), Fin.append_right]

end
end CompatibleIsometry
end BallDynamics
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
