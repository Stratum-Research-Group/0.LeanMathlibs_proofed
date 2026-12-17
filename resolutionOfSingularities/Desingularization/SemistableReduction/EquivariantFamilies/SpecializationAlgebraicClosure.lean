import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.EquivariantFamilies.AlgebraicClosureTransitivity
import Desingularization.SemistableReduction.StableCharts.HenselianValuesInLocalHenselization
import Desingularization.SemistableReduction.StableCharts.ProductChartExistence
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.TowerExtensions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization.GenericBallPoints
namespace LocalHenselizationBoundary
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem apply_mem_algebraicClosure_of_isSpecializationMap [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.PerfectBaseField k] (hL : HenselianValuesMemHenselization k Ω) (hB : LargeField k Ω)
    (Z : LaterGaussExtension Y) (j : Fin Z.m) (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k)
    (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (hTh : IsSpecializationMap Z j c ϑ)
    (x : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) : ϑ x ∈ algebraicClosure (adjoinTuple (adjoinTuple K ![Y.u]) Z.b) Ω := by
  obtain ⟨B₂, hB₂, hR₂⟩ := X.C₂.aff
  obtain ⟨C₂', A₂', hC2⟩ :=
    Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization.existsProductChart (X := X) Z hB inferInstance inferInstance inferInstance B₂ hB₂ hR₂
  have hLh := mapMemLocalHenselization_of_henselianValues hL Z j hj hB inferInstance inferInstance inferInstance
    B₂ C₂' A₂' hB₂ hR₂ hC2 c ϑ hTh
  have hA := (isAffineModel_adjoinVars hB Z).1
  obtain ⟨g, hg, h, hh, hx⟩ := (hA.2.2 x).1 x.2
  have hgF : g ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b := (hA.2.2 g).2 ⟨g, hg, 1, one_mem _, by simp⟩
  have hhF : h ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b := (hA.2.2 h).2 ⟨h, hh, 1, one_mem _, by simp⟩
  have e : x = ⟨g, hgF⟩ / ⟨h, hhF⟩ := Subtype.ext (by rw [hx]; rfl)
  rw [e, map_div₀]
  exact div_mem (mem_algebraicClosure_of_mem_localHenselization C₂' (hLh _ hg)) (mem_algebraicClosure_of_mem_localHenselization C₂' (hLh _ hh))

theorem mem_firstChart_localRing_of_mem [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.PerfectBaseField k] (hL : HenselianValuesMemHenselization k Ω) (hB : LargeField k Ω)
    (Z : LaterGaussExtension Y) (j : Fin Z.m) (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k)
    (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (hTh : IsSpecializationMap Z j c ϑ)
    (C' : MonomialChart (normValuation Ω) ϑ.fieldRange) (S : Subalgebra k Ω) (hS : (S : Set Ω) = localHenselization (normValuation Ω) C'.R)
    (hGa : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val (Fin.append a Y.c) 1)
    (f : productChartRing X.C₁ a) (hfS : (f : Ω) ∈ S) : (f : Ω) ∈ X.C₁.R := by
  have hfS' : (f : Ω) ∈ (S : Set Ω) := hfS
  rw [hS] at hfS'
  have h1 := mem_algebraicClosure_of_mem_localHenselization C' hfS'
  have h2 : (f : Ω) ∈ algebraicClosure (adjoinTuple (adjoinTuple K ![Y.u]) Z.b) Ω := by
    refine mem_algebraicClosure_trans (fun y hy => ?_) h1
    obtain ⟨x, rfl⟩ := hy
    exact apply_mem_algebraicClosure_of_isSpecializationMap hL hB Z j hj c ϑ hTh x
  exact mem_localRing_of_mem_algebraicClosure X.C₁ (base_le_adjoinTuple_gaussVariables Z) (MonomialElements.isGaussTuple_of_append_left hGa) f h2

end LocalHenselizationBoundary
end Desingularization.SemistableReduction.EquivariantActions
