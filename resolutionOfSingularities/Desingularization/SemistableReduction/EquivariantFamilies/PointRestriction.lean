import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.EquivariantFamilies.CenteredPointSecondChart
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.TowerExtensions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization.GenericBallPoints Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization.GenericBallPoints.BallPointLevels
namespace LocalHenselizationBoundary
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem exists_isRestrictionOfPoint_agreeing [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.PerfectBaseField k] (hL : HenselianValuesMemHenselization k Ω) (hB : LargeField k Ω)
    (Z : LaterGaussExtension Y) (j : Fin Z.m) (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k)
    (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (hTh : IsSpecializationMap Z j c ϑ)
    (C' : MonomialChart (normValuation Ω) ϑ.fieldRange) (S : Subalgebra k Ω) (hS : (S : Set Ω) = localHenselization (normValuation Ω) C'.R)
    (hC2 : ∀ f ∈ X.C₂.R, f ∈ localHenselization (normValuation Ω) C'.R)
    (hx2 : ∀ i, ∃ e : Fin C'.r → ℤ, X.C₂.x i / ∏ l, C'.x l ^ e l ∈ localHenselization (normValuation Ω) C'.R ∧
      ‖X.C₂.x i / ∏ l, C'.x l ^ e l‖ = 1)
    (hGa : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val (Fin.append a Y.c) 1)
    (π : S →ₐ[k] Ω) (hπ : InUnitBall (normValuation Ω) S C'.x π) (P₁ : productChartRing X.C₁ a →ₐ[k] Ω)
    (hPa : ∀ i (f : productChartRing X.C₁ a), (f : Ω) = a i → ‖P₁ f - a i‖ < 1) :
    ∃ Q₁ : productChartRing X.C₁ a →ₐ[k] Ω, IsRestrictionOfPoint X Q₁ ∧ (∀ (f : productChartRing X.C₁ a) (z : S), (f : Ω) = z → Q₁ f = π z) ∧
      ∀ i (f : productChartRing X.C₁ a), (f : Ω) = a i → Q₁ f = P₁ f := by
  have hC2S : X.C₂.R ≤ S := fun f hf => mem_of_coe_eq_localHenselization C' S hS (hC2 f hf)
  have haR : ∀ i, a i ∈ productChartRing X.C₁ a := fun i =>
    MonomialElements.le_centerSubalgebra _ ((le_sup_right : Algebra.adjoin k (Set.range a) ≤ _) (Algebra.subset_adjoin ⟨i, rfl⟩))
  have hGK : IsGaussTuple (normValuation Ω) K.val a 1 := MonomialElements.isGaussTuple_of_le (base_le_adjoinTuple_gaussVariables Z) (MonomialElements.isGaussTuple_of_append_left hGa)
  obtain ⟨Q₀, hQ₀, h1, ha⟩ := exists_isCentredPoint_secondChart_extending X hGK C' S hC2S hx2 hS π hπ (fun i => P₁ ⟨a i, haR i⟩)
    (fun i => hPa i _ rfl)
  refine ⟨Q₀.comp (Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X)), ⟨productChartRing_firstChart_le_secondChart X, Q₀, hQ₀, rfl⟩,
    fun f z hfz => ?_, fun i f hf => ?_⟩
  · have hf1 : (f : Ω) ∈ X.C₁.R :=
      mem_firstChart_localRing_of_mem hL hB Z j hj c ϑ hTh C' S hS hGa f (by rw [hfz]; exact z.2)
    have h12 : X.C₁.R ≤ X.C₂.R := (X.h₂ true).le.1.1
    rw [AlgHom.comp_apply]
    have e1 : Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X) f =
        Subalgebra.inclusion (MonomialElements.localRing_le_productChartRing X.C₂ a) ⟨(f : Ω), h12 hf1⟩ := Subtype.ext rfl
    rw [e1, h1]
    exact congrArg π (Subtype.ext hfz)
  · have hf' : ((Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X) f : productChartRing X.C₂ a) : Ω) = a i := by
      rw [Subalgebra.coe_inclusion]
      exact hf
    rw [AlgHom.comp_apply, ha i _ hf']
    exact congrArg P₁ (Subtype.ext hf.symm)

end LocalHenselizationBoundary
end Desingularization.SemistableReduction.EquivariantActions
