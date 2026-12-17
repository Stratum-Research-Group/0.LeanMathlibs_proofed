import Desingularization.SemistableReduction.StableCharts.ChartMovesAndUnitBallPoints
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows.LocalHenselizationToricRefinement Desingularization.SemistableReduction.FormalFlows.ToricRefinementExistence
namespace TowerExtensions
namespace UnitBallLifting
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem exists_secondChart_point_of_inUnitBall (Z : LaterGaussExtension Y) (hGa : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1)
    (R₀ : MonomialChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (hC₂ : (X.C₂.R : Set Ω) ⊆ R₀.R) (hMono : ∀ i, R₀.IsMonomial (X.C₂.x i))
    (S : Subalgebra k Ω) (hS : (S : Set Ω) = localHenselization (normValuation Ω) R₀.R) (πS : S →ₐ[k] Ω) (hπ : InUnitBall (normValuation Ω) S R₀.x πS)
    (P : Point Z) (hP1 : ∀ (f : productChartRing X.C₁ a) (z : S), (f : Ω) = z → P.1 f = πS z)
    (hPa : ∀ i (f : productChartRing X.C₁ a), (f : Ω) = a i → P.1 f = a i) :
    ∃ Ph : productChartRing X.C₂ a →ₐ[k] Ω, IsCentredPoint (productChartRing X.C₂ a) X.C₂.x Ph ∧ P.1 = Ph.comp (Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X)) ∧
      ∀ (b : chartSubring X.C₂) (z : S), (z : Ω) = ((b : K) : Ω) → restrictToChartRing X.C₂ (secondChart_le_productChartRing X) Ph b = πS z := by
  have hRS : R₀.R ≤ S := fun f hf => by show f ∈ (S : Set Ω); rw [hS]; exact mem_localHenselization_of_mem hf
  have h2S : X.C₂.R ≤ S := fun f hf => hRS (hC₂ hf)
  let φ : X.C₂.R →ₐ[k] Ω := πS.comp (Subalgebra.inclusion h2S)
  have hφ : ∀ f : X.C₂.R, ‖φ f - f‖ < 1 := fun f => by
    have := hπ.1 (Subalgebra.inclusion h2S f)
    rw [Subalgebra.coe_inclusion] at this
    exact normValuation_lt_one_iff.1 this
  obtain ⟨Ph, hP, hnear⟩ := exists_algHom_extend_evalMapped (mem_adjoinTuple_of_mem_secondChart Z) (norm_le_one_of_mem_localRing X.C₂) hGa φ hφ
  have hπn : ∀ f : S, ‖πS f - f‖ < 1 := fun f => normValuation_lt_one_iff.1 (hπ.1 f)
  have hπx : ∀ j, ‖πS ⟨R₀.x j, hRS (R₀.x_mem j).1⟩ - R₀.x j‖ < ‖R₀.x j‖ := fun j =>
    NNReal.coe_lt_coe.2 (hπ.2 j ⟨R₀.x j, hRS (R₀.x_mem j).1⟩ rfl)
  have hPhB : ∀ (f : productChartRing X.C₂ a) (g : Ω) (hg : g ∈ X.C₂.R), (f : Ω) = g → Ph f = πS ⟨g, h2S hg⟩ := by
    intro f g hg hf
    rw [apply_eq_algHom_of_coe_eq φ Ph hP f ⟨g, hg⟩ hf, AlgHom.comp_apply]
    rfl
  refine ⟨Ph, isCentredPoint_of_norm_sub_lt_one (norm_eq_one_of_isGaussTuple_adjoinTuple Z hGa) Ph hnear (fun i f hf => ?_), ?_, fun b z hz => ?_⟩
  · have hxR : X.C₂.x i ∈ X.C₂.R := (X.C₂.x_mem i).1
    rw [hPhB f _ hxR hf]
    exact norm_apply_monomial_eq R₀ S hRS πS hπn hπx (hMono i) (hC₂ hxR)
  · apply productChartRing_algHom_ext
    · intro b
      have hb2 : ((b : K) : Ω) ∈ X.C₂.R := firstChart_subset_secondChart X (coe_chartSubring_mem_localRing b)
      rw [hP1 _ ⟨((b : K) : Ω), h2S hb2⟩ rfl, AlgHom.comp_apply,
        hPhB (Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X) ⟨((b : K) : Ω), firstChart_le_productChartRing X (coe_chartSubring_mem_localRing b)⟩) ((b : K) : Ω) hb2
          (Subalgebra.coe_inclusion _ _)]
    · intro i f hf
      rw [hPa i f hf, AlgHom.comp_apply, apply_eq_tuple_of_coe_eq φ Ph hP _ i ((Subalgebra.coe_inclusion _ _).trans hf)]
  · show Ph ⟨((b : K) : Ω), secondChart_le_productChartRing X (coe_chartSubring_mem_localRing b)⟩ = πS z
    rw [hPhB _ _ (coe_chartSubring_mem_localRing b) rfl]
    exact congrArg πS (Subtype.ext hz.symm)

theorem exists_extension_inUnitBallOf_of_isGaussTuple (Z : LaterGaussExtension Y) (hGb : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1) (π₁ : Z.R₁.R →ₐ[k] Ω)
    (hπ : InUnitBall (normValuation Ω) Z.R₁.R Z.R₁.x π₁) :
    ∃ ρ : productChartRing Z.R₁ a →ₐ[k] Ω, InUnitBallOf Z.R₁.x (productChartRing Z.R₁ a).val ρ ∧ ρ.comp (Subalgebra.inclusion (chart_le_productChartRing Z)) = π₁ ∧
      ∀ i (f : productChartRing Z.R₁ a), (f : Ω) = a i → ρ f = a i := by
  have hφ : ∀ f : Z.R₁.R, ‖π₁ f - f‖ < 1 := fun f => normValuation_lt_one_iff.1 (hπ.1 f)
  obtain ⟨ρ, hP, hnear⟩ := exists_algHom_extend_evalMapped (fun f hf => mem_of_mem_localRing Z.R₁ hf) (norm_le_one_of_mem_localRing Z.R₁) hGb π₁ hφ
  refine ⟨ρ, ⟨fun f => by rw [Subalgebra.coe_val]; exact hnear f, fun i f hf => ?_⟩, AlgHom.ext fun f => ?_,
    fun i f hf => apply_eq_tuple_of_coe_eq π₁ ρ hP f i hf⟩
  · rw [Subalgebra.coe_val, apply_eq_algHom_of_coe_eq π₁ ρ hP f ⟨_, (Z.R₁.x_mem i).1⟩ hf, hf]
    exact NNReal.coe_lt_coe.2 (hπ.2 i ⟨_, (Z.R₁.x_mem i).1⟩ rfl)
  · rw [AlgHom.comp_apply]
    exact apply_eq_algHom_of_coe_eq π₁ ρ hP _ f (Subalgebra.coe_inclusion _ f)

end
end UnitBallLifting
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
