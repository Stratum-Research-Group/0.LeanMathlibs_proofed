import Desingularization.WeakFactorization.StratumCharts.ChartAlgebra
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.StratumCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs Desingularization.WeakFactorization.BarycentricBlowups

universe u

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (F : BirationalAlgebraFacts k) {K : Type u} [Field K] [Algebra k K]
include F

theorem nonUnits_chartAlgebra_iff {R : Subalgebra k K} (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R) {πR : Set K} (Cd : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (hCd : Desingularization.SemistableReduction.SingularLocusIdeals.IsSncLogCoord Cd)
    (T : Finset (Fin Cd.r)) {j : Fin Cd.r} (hjT : j ∈ T) (I : Finset (Fin Cd.r)) (hjI : j ∉ I)
    {ρ : Subalgebra k K} (hρ : ρ ∈ _root_.Desingularization.LogRegularModels.spec (chartAlgebra R Cd.e T j))
    (hnuS : ∀ i ∈ T ∪ I, (Cd.e i : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits ρ) (hnuτ : ∀ i ∈ I ∩ T, (Cd.e i : K) / Cd.e j ∈ _root_.Desingularization.LogRegularModels.nonUnits ρ)
    (hrad : ∀ x ∈ _root_.Desingularization.LogRegularModels.nonUnits ρ, x ∈ _root_.Desingularization.LogRegularModels.radical ρ (chartGenerators Cd.e T (I : Set (Fin Cd.r)) j)) :
    ∀ x ∈ chartAlgebra R Cd.e T j, (x ∈ _root_.Desingularization.LogRegularModels.nonUnits ρ ↔ x ∈ chartFaceSet R Cd.e T j (T ∪ I) (I ∩ T)) := by
  classical
  have hT₁ : I ∩ T ⊆ T.erase j := fun i hi =>
    Finset.mem_erase.2 ⟨fun h => hjI (h ▸ (Finset.mem_inter.1 hi).1), (Finset.mem_inter.1 hi).2⟩
  obtain ⟨hprime, -⟩ := chartFaceSet_prime_and_le_span F hR Cd hCd T hjT (T ∪ I) (I ∩ T) Finset.subset_union_left hT₁
  have hloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra ρ := (F.subalgebra_spectrum.spec_iff.1 hρ).1
  have hBρ : chartAlgebra R Cd.e T j ≤ ρ := (F.subalgebra_spectrum.spec_iff.1 hρ).2.1
  have hQnu : chartFaceSet R Cd.e T j (T ∪ I) (I ∩ T) ⊆ _root_.Desingularization.LogRegularModels.nonUnits ρ := by
    unfold chartFaceSet
    refine (Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.spanIn_subset_nonUnits_iff F.subalgebra_spectrum hloc hBρ).2 ?_
    rintro _ (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact hnuS i hi
    · exact hnuτ i hi
  have hgQ : chartGenerators Cd.e T (I : Set (Fin Cd.r)) j ⊆ chartFaceSet R Cd.e T j (T ∪ I) (I ∩ T) := by
    intro g hg
    apply Submodule.subset_span
    rcases hg with (rfl | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
    · exact Or.inl ⟨j, Finset.mem_coe.2 (Finset.mem_union_left _ hjT), rfl⟩
    · exact Or.inl ⟨i, Finset.mem_coe.2 (Finset.mem_union_right _ hi.1), rfl⟩
    · exact Or.inr ⟨i, Finset.mem_coe.2 (Finset.mem_inter.2 ⟨hi.1, hi.2⟩), rfl⟩
  intro x hx
  refine ⟨fun hn => ?_, fun hq => hQnu hq⟩
  obtain ⟨-, n, hn'⟩ := hrad x hn
  obtain ⟨s, hs, hsu, hsx⟩ := exists_unit_mul_mem_spanIn F.subalgebra_spectrum hρ hn'
  have hsx' : s * x ^ n ∈ chartFaceSet R Cd.e T j (T ∪ I) (I ∩ T) := by
    unfold chartFaceSet at hgQ ⊢
    exact (Submodule.span_le.2 hgQ) hsx
  have hsQ : s ∉ chartFaceSet R Cd.e T j (T ∪ I) (I ∩ T) := fun h => (hQnu h).2 hsu
  have hpow : ∀ m : ℕ, x ^ m ∈ chartFaceSet R Cd.e T j (T ∪ I) (I ∩ T) → x ∈ chartFaceSet R Cd.e T j (T ∪ I) (I ∩ T) := by
    intro m
    induction m with
    | zero =>
      intro h
      rw [pow_zero] at h
      exact absurd (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.isUnit_one ρ) (hQnu h).2
    | succ m ih =>
      intro h
      rw [pow_succ] at h
      rcases hprime _ ((chartAlgebra R Cd.e T j).pow_mem hx m) x hx h with h' | h'
      · exact ih h'
      · exact h'
  rcases hprime s hs _ ((chartAlgebra R Cd.e T j).pow_mem hx n) hsx' with h | h
  · exact absurd h hsQ
  · exact hpow n h

theorem nonUnits_le_span_of_chart {R : Subalgebra k K} (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R) {πR : Set K} (Cd : _root_.Desingularization.LogRegularModels.LogCoordinates R πR)
    (hCd : Desingularization.SemistableReduction.SingularLocusIdeals.IsSncLogCoord Cd) (T : Finset (Fin Cd.r)) {j : Fin Cd.r} (hjT : j ∈ T) (I : Finset (Fin Cd.r))
    (hjI : j ∉ I) {ρ : Subalgebra k K} (hd : _root_.Desingularization.LogRegularModels.Dominates ρ R)
    (h : ∀ x ∈ chartAlgebra R Cd.e T j, (x ∈ _root_.Desingularization.LogRegularModels.nonUnits ρ ↔ x ∈ chartFaceSet R Cd.e T j (T ∪ I) (I ∩ T))) :
    _root_.Desingularization.LogRegularModels.nonUnits R ⊆ _root_.Desingularization.LogRegularModels.spanIn R ((fun i => (Cd.e i : K)) '' ((T ∪ I : Finset (Fin Cd.r)) : Set (Fin Cd.r))) := by
  have hT₁ : I ∩ T ⊆ T.erase j := fun i hi =>
    Finset.mem_erase.2 ⟨fun h => hjI (h ▸ (Finset.mem_inter.1 hi).1), (Finset.mem_inter.1 hi).2⟩
  obtain ⟨-, hcon⟩ := chartFaceSet_prime_and_le_span F hR Cd hCd T hjT (T ∪ I) (I ∩ T) Finset.subset_union_left hT₁
  intro x hx
  exact hcon x hx.1 ((h x (le_chartAlgebra R Cd.e T j hx.1)).1 (hd.2 hx))

theorem eq_of_nonUnits_chartAlgebra_iff {R : Subalgebra k K} {r : ℕ} (e : Fin r → Kˣ) (T : Finset (Fin r)) (j : Fin r)
    (S T₁ : Finset (Fin r)) {ρ ρ' : Subalgebra k K} (hρ : ρ ∈ _root_.Desingularization.LogRegularModels.spec (chartAlgebra R e T j)) (hρ' : ρ' ∈ _root_.Desingularization.LogRegularModels.spec (chartAlgebra R e T j))
    (h : ∀ x ∈ chartAlgebra R e T j, (x ∈ _root_.Desingularization.LogRegularModels.nonUnits ρ ↔ x ∈ chartFaceSet R e T j S T₁))
    (h' : ∀ x ∈ chartAlgebra R e T j, (x ∈ _root_.Desingularization.LogRegularModels.nonUnits ρ' ↔ x ∈ chartFaceSet R e T j S T₁)) : ρ = ρ' :=
  le_antisymm (Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.le_of_forall_mem_nonUnits F.subalgebra_spectrum hρ hρ' fun x hx hn => (h x hx).2 ((h' x hx).1 hn))
    (Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.le_of_forall_mem_nonUnits F.subalgebra_spectrum hρ' hρ fun x hx hn => (h' x hx).2 ((h x hx).1 hn))

end
end Desingularization.WeakFactorization.StratumCharts
