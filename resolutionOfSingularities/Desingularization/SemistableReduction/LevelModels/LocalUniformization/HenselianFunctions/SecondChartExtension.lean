import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.OneParameterLetterMaps
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BoundedMonomialSums
namespace BallDynamics
namespace BallPointCompatibility
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem exists_isCentredPoint_secondChart_extending (Z : LaterGaussExtension Y) (hGa : IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b).val a 1)
    (R₀ : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b)) (hC₂ : (X.C₂.R : Set Ω) ⊆ R₀.R) (hMono : ∀ i, R₀.IsMonomial (X.C₂.x i))
    (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hS : (S : Set Ω) = localHenselization (normValuation Ω) R₀.R) (πS : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hπ : IsInUnitBall (normValuation Ω) S R₀.x πS)
    (P : ChartPoint Z) (hP1 : ∀ (f : productChartRing X.C₁ a) (z : S), (f : Ω) = z → P.1 f = πS z)
    (hPa : ∀ i (f : productChartRing X.C₁ a), (f : Ω) = a i → P.1 f = a i) :
    ∃ Ph : productChartRing X.C₂ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω, IsCentredPoint (productChartRing X.C₂ a) X.C₂.x Ph ∧ P.1 = Ph.comp (Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X)) ∧
      ∀ (b : chartSubring X.C₂) (z : S), (z : Ω) = ((b : K) : Ω) → restrictToChartRing X.C₂ (secondChart_ring_le_productChartRing X) Ph b = πS z := by
  have hRS : R₀.R ≤ S := fun f hf => by show f ∈ (S : Set Ω); rw [hS]; exact mem_localHenselization hf
  have h2S : X.C₂.R ≤ S := fun f hf => hRS (hC₂ hf)
  let φ : X.C₂.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω := πS.comp (Subalgebra.inclusion h2S)
  have hφ : ∀ f : X.C₂.R, ‖φ f - f‖ < 1 := fun f => by
    have := hπ.1 (Subalgebra.inclusion h2S f)
    rw [Subalgebra.coe_inclusion] at this
    exact normValuation_lt_one_iff.1 this
  obtain ⟨Ph, hP, hnear⟩ := exists_extension_of_isGaussTuple (mem_adjoinParams_of_mem_secondChart Z) (norm_le_one_of_mem_valuationChart_ring X.C₂) hGa φ hφ
  have hπn : ∀ f : S, ‖πS f - f‖ < 1 := fun f => normValuation_lt_one_iff.1 (hπ.1 f)
  have hπx : ∀ j, ‖πS ⟨R₀.x j, hRS (R₀.x_mem j).1⟩ - R₀.x j‖ < ‖R₀.x j‖ := fun j =>
    NNReal.coe_lt_coe.2 (hπ.2 j ⟨R₀.x j, hRS (R₀.x_mem j).1⟩ rfl)
  have hPhB : ∀ (f : productChartRing X.C₂ a) (g : Ω) (hg : g ∈ X.C₂.R), (f : Ω) = g → Ph f = πS ⟨g, h2S hg⟩ := by
    intro f g hg hf
    rw [extension_apply_eq_of_eq_base φ Ph hP f ⟨g, hg⟩ hf, AlgHom.comp_apply]
    rfl
  refine ⟨Ph, isCentredPoint_of_norm_sub_lt_one (norm_param_eq_one_of_isGaussTuple Z hGa) Ph hnear (fun i f hf => ?_), ?_, fun b z hz => ?_⟩
  · have hxR : X.C₂.x i ∈ X.C₂.R := (X.C₂.x_mem i).1
    rw [hPhB f _ hxR hf]
    exact norm_apply_eq_of_isMonomial R₀ S hRS πS hπn hπx (hMono i) (hC₂ hxR)
  · apply productChartRing_algHom_ext
    · intro b
      have hb2 : ((b : K) : Ω) ∈ X.C₂.R := firstChart_ring_subset_secondChart_ring X (coe_chartSubring_mem_ring b)
      rw [hP1 _ ⟨((b : K) : Ω), h2S hb2⟩ rfl, AlgHom.comp_apply,
        hPhB (Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X) ⟨((b : K) : Ω), firstChart_ring_le_productChartRing X (coe_chartSubring_mem_ring b)⟩) ((b : K) : Ω) hb2
          (Subalgebra.coe_inclusion _ _)]
    · intro i f hf
      rw [hPa i f hf, AlgHom.comp_apply, extension_apply_eq_of_eq_param φ Ph hP _ i ((Subalgebra.coe_inclusion _ _).trans hf)]
  · show Ph ⟨((b : K) : Ω), secondChart_ring_le_productChartRing X (coe_chartSubring_mem_ring b)⟩ = πS z
    rw [hPhB _ _ (coe_chartSubring_mem_ring b) rfl]
    exact congrArg πS (Subtype.ext hz.symm)

theorem exists_inSameUnitBall_extension_to_chart (Z : LaterGaussExtension Y) (hGb : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1) (π₁ : Z.R₁.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω)
    (hπ : IsInUnitBall (normValuation Ω) Z.R₁.R Z.R₁.x π₁) :
    ∃ ρ : productChartRing Z.R₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω, InSameUnitBall Z.R₁.x (productChartRing Z.R₁ a).val ρ ∧ ρ.comp (Subalgebra.inclusion (chart_ring_le_productChartRing Z)) = π₁ ∧
      ∀ i (f : productChartRing Z.R₁ a), (f : Ω) = a i → ρ f = a i := by
  have hφ : ∀ f : Z.R₁.R, ‖π₁ f - f‖ < 1 := fun f => normValuation_lt_one_iff.1 (hπ.1 f)
  obtain ⟨ρ, hP, hnear⟩ := exists_extension_of_isGaussTuple (fun f hf => mem_field_of_mem_ring Z.R₁ hf) (norm_le_one_of_mem_valuationChart_ring Z.R₁) hGb π₁ hφ
  refine ⟨ρ, ⟨fun f => by rw [Subalgebra.coe_val]; exact hnear f, fun i f hf => ?_⟩, AlgHom.ext fun f => ?_,
    fun i f hf => extension_apply_eq_of_eq_param π₁ ρ hP f i hf⟩
  · rw [Subalgebra.coe_val, extension_apply_eq_of_eq_base π₁ ρ hP f ⟨_, (Z.R₁.x_mem i).1⟩ hf, hf]
    exact NNReal.coe_lt_coe.2 (hπ.2 i ⟨_, (Z.R₁.x_mem i).1⟩ rfl)
  · rw [AlgHom.comp_apply]; exact extension_apply_eq_of_eq_base π₁ ρ hP _ f (Subalgebra.coe_inclusion _ f)

end
end BallPointCompatibility
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
