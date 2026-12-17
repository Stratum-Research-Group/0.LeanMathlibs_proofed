import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.UnitOrPrimeAtDvr
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra

def SemistableUnitOrPrimeAtDvrOfChart : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (Ks : Type u) [Field Ks] [Algebra kk Ks]
    (ϖ : Ks) (S ξ : Subalgebra kk Ks) (C : Desingularization.LogRegularModels.LogCoordinates S (Desingularization.LogRegularModels.spanIn S {ϖ})) (C' : Desingularization.LogRegularModels.LogCoordinates ξ (Desingularization.LogRegularModels.spanIn ξ {ϖ}))
    (φ : (Fin C.r → ℤ) →+ (Fin C'.r → ℤ)), Desingularization.SemistableReduction.BirationalAlgebra.IsPoint ξ → IsDiscreteValuationRing ξ → S ≤ ξ →
    (∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i) → Desingularization.LogRegularModels.IsUnitIn S (ϖ * (∏ i, (C.e i : Ks))⁻¹) →
    Function.Surjective φ → C'.Q = C.Q.map φ → (∀ a ∈ C.Q, φ a = 0 ↔ Desingularization.LogRegularModels.IsUnitIn ξ (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a)) →
    (∀ a, Desingularization.LogRegularModels.IsUnitIn ξ (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e (φ a))) →
    (∀ a : Fin C.r → ℤ, Desingularization.LogRegularModels.IsUnitIn ξ (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a) → a ∈ AddSubgroup.closure {b | b ∈ C.Q ∧ Desingularization.LogRegularModels.IsUnitIn ξ (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e b)}) →
    Desingularization.LogRegularModels.IsUnitIn ξ ϖ ∨ ∃ h : ϖ ∈ ξ, Prime (⟨ϖ, h⟩ : ξ)

theorem semistableUnitOrPrimeAtDvr_of_semistableUnitOrPrimeAtDvrOfChart (hc : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SemistableUnitOrPrimeAtDvrOfChart.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SemistableUnitOrPrimeAtDvr.{u} := by
  intro p _ kk _ _ _ Ks _ _ ϖ S hS hSS ξ hξ hdvr
  have hB := Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.chartSpectrumProperties kk p
  obtain ⟨C, hQ, hu⟩ := hSS
  set π : Desingularization.LogRegularModels.IdealSheaf kk Ks := fun R => Desingularization.LogRegularModels.spanIn R {ϖ} with hπ
  have hSξ : S ≤ ξ := by
    obtain ⟨q, -, rfl⟩ := hξ
    exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have heS : ∀ i, (C.e i : Ks) ∈ Desingularization.LogRegularModels.nonUnits S := by
    intro i; rw [C.maxl]
    exact Submodule.subset_span (Or.inl ⟨Pi.single i 1, (hQ _).2 (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity.piSingle_one_nonneg i), Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity.piSingle_one_ne_zero i, (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity.laurentMonomial_single C.e i).symm⟩)
  have hprodS : (∏ i, (C.e i : Ks)) ∈ S := S.prod_mem fun i _ => (heS i).1
  have hϖS : ϖ ∈ S := by
    have h1 : ϖ = ϖ * (∏ i, (C.e i : Ks))⁻¹ * ∏ i, (C.e i : Ks) := by
      rw [mul_assoc, inv_mul_cancel₀, mul_one]
      exact Finset.prod_ne_zero_iff.2 fun i _ => (C.e i).ne_zero
    rw [h1]; exact S.mul_mem hu.1 hprodS
  obtain ⟨A, hA, hSA⟩ := hS
  obtain ⟨-, hLoc⟩ := hB.spec_iff.1 hSA
  obtain ⟨a, haA, b, hbA, hbU, hab⟩ := hLoc.2 ϖ hϖS
  have hb0 : b ≠ 0 := hbU.2.1
  obtain ⟨hA', hspA'⟩ := hB.away_chart hA hbA hb0
  have hSA' : S ∈ Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.BirationalAlgebra.away A b) := by rw [hspA']; exact ⟨hSA, hbU⟩
  have hϖA' : ϖ ∈ Desingularization.SemistableReduction.BirationalAlgebra.away A b := (hB.mem_away hbA hb0).2 ⟨1, by rw [hab, pow_one, mul_div_cancel₀ _ hb0]; exact haA⟩
  have hgen : Desingularization.SemistableReduction.BirationalAlgebra.IsGeneratedOn (Desingularization.SemistableReduction.BirationalAlgebra.away A b) π {ϖ} := ⟨Set.singleton_subset_iff.2 hϖA', fun R _ => rfl⟩
  obtain ⟨s, hsA, hsU, a₀, hLC⟩ := Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.existsLogChartNearPoint kk p Ks π (Desingularization.SemistableReduction.BirationalAlgebra.away A b) S hA' hSA' ⟨{ϖ}, Set.finite_singleton _, hgen⟩ C
  obtain ⟨hA'', hspA''⟩ := hB.away_chart hA' hsA hsU.2.1
  have hSA'' : S ∈ Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away A b) s) := by rw [hspA'']; exact ⟨hSA', hsU⟩
  have hξA : ξ ∈ Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away A b) s) := hB.trans hSA'' hξ
  have hξpt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint ξ := ⟨_, hA'', hξA⟩
  obtain ⟨C', φ, hφs, hQ', hφ0, hφu, -⟩ := Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.logChartPointHasLogCoord kk p Ks π _ _ _ _ _ _ _ _ a₀ hLC ξ hξA
  have hUnitMonomialExpMemFaceGroup := Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.unitMonomialExponentMemUnitFaceGroup kk p Ks π _ _ _ _ _ _ _ _ a₀ hLC ξ hξA
  exact hc p kk Ks ϖ S ξ C C' φ hξpt hdvr hSξ hQ hu hφs hQ' hφ0 hφu hUnitMonomialExpMemFaceGroup

theorem semistableUniformizerRadical_of_semistableUnitOrPrimeAtDvrOfChart (hc : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SemistableUnitOrPrimeAtDvrOfChart.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SemistableUniformizerRadical.{u} := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.semistableUniformizerRadical_of_semistableUnitOrPrimeAtDvr (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.semistableUnitOrPrimeAtDvr_of_semistableUnitOrPrimeAtDvrOfChart hc)

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
