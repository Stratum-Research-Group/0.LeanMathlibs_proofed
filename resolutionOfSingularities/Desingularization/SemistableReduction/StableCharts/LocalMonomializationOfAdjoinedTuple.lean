import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.ChartTowerCommutators
import Desingularization.SemistableReduction.StableCharts.ResidueProductChart
import Desingularization.SemistableReduction.ChartsOfValuations.GaussTupleAtlasLaurentMonomial
import Desingularization.SemistableReduction.StableCharts.HenselianRoots
import Desingularization.SemistableReduction.AbhyankarInequality.HenselianValuationTheorems
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts
namespace AdjoinTupleMonomialization
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [CompleteSpace Ω]
  [IsAlgClosed Ω] [Desingularization.PerfectBaseField k]

theorem coe_image_univ_eq_range [DecidableEq Ω] {N : ℕ} (b : Fin N → Ω) : ((Finset.univ.image b : Finset Ω) : Set Ω) = Set.range b := by
  simp

theorem hasLocalMonomialization_adjoinTuple_and_essFiniteType (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) {K : IntermediateField k Ω}
    (hE : HasLocalMonomialization (normValuation Ω) K) (C : MonomialChart (normValuation Ω) K) {N : ℕ} {b : Fin N → Ω} (hG : IsGaussTuple (normValuation Ω) K.val b 1) :
    HasLocalMonomialization (normValuation Ω) (adjoinTuple K b) ∧ Algebra.EssFiniteType k (adjoinTuple K b) := by
  classical
  obtain ⟨B, hB, hR⟩ := C.exists_isAffineModel_localRing_eq
  have hb1 : ∀ z ∈ Finset.univ.image b, normValuation Ω z ≤ 1 := by
    intro z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    exact (hG.1 i).le
  have hA₀ := hB.sup_adjoin hw (Finset.univ.image b) hb1
  rw [coe_image_univ_eq_range] at hA₀
  set A₀ : Subalgebra k Ω := B ⊔ Algebra.adjoin k (Set.range b) with hA₀def
  refine ⟨(TrivialOnBase.localMonomializationSingleModel_of_isTrivialOnBase hw (adjoinTuple K b)).1 A₀ hA₀ (fun Ψ hΨ => ?_), hA₀.essFiniteType⟩
  obtain ⟨C', hCC', hC'⟩ := AdjoinChartSubalgebras.exists_isDominatedBy_eq_unit_mul_laurentMonomial hw hG hE C Ψ hΨ
  obtain ⟨D, hD, hDxy, -⟩ := existsProductChart hw K C' N b hG
  have hC'D : C'.R ≤ D.R := by rw [hD]; exact le_sup_left.trans (le_localizationAtCenterSubalgebra _)
  have hbD : Algebra.adjoin k (Set.range b) ≤ D.R := by rw [hD]; exact le_sup_right.trans (le_localizationAtCenterSubalgebra _)
  have hBC : B ≤ C.R := by rw [hR]; exact le_localizationAtCenterSubalgebra B
  have hmono : ∀ f, C'.IsMonomial f → D.IsMonomial f := by
    intro f ⟨e, he, he1, a, hfe⟩
    rw [hDxy.isMonomial_iff]
    exact ⟨e, hC'D he, he1, a, hfe⟩
  have hCR : ∀ g ∈ C.R, D.HasMonomialDenominator A₀ g := by
    intro g hg
    rw [hR] at hg
    obtain ⟨g₁, hg₁, h₁, hh₁, hh1, rfl⟩ := mem_localizationAtCenterSubalgebra.1 hg
    have hA : B ≤ A₀ := le_sup_left
    exact MonomialChart.HasMonomialDenominator.div (MonomialChart.HasMonomialDenominator.of_mem (hA hg₁)) (MonomialChart.HasMonomialDenominator.of_mem (hA hh₁))
      (D.isMonomial_of_valuation_eq_one (hC'D (hCC'.1.1 (hBC hh₁))) hh1)
  refine ⟨D, MonomialChart.hasMonomialDenominatorsOver_of_localRing_eq hD (sup_le (hBC.trans (hCC'.1.1.trans hC'D)) hbD) ?_, fun ψ hψ => ?_⟩
  · let T : Subalgebra k Ω :=
      { carrier := {g | D.HasMonomialDenominator A₀ g}
        mul_mem' := fun hf hg => MonomialChart.HasMonomialDenominator.mul hf hg
        add_mem' := fun hf hg => MonomialChart.HasMonomialDenominator.add hf hg
        algebraMap_mem' := fun c => MonomialChart.HasMonomialDenominator.of_mem (A₀.algebraMap_mem c) }
    have hT : C'.R ⊔ Algebra.adjoin k (Set.range b) ≤ T := by
      refine sup_le (fun f hf => ?_) (Algebra.adjoin_le ?_)
      · obtain ⟨b', hb', hm, hfb⟩ := hCC'.1.2 f hf
        exact MonomialChart.HasMonomialDenominator.trans hCR ⟨b', hb', hmono _ hm, hfb⟩
      · rintro _ ⟨i, rfl⟩
        exact MonomialChart.HasMonomialDenominator.of_mem ((le_sup_right : _ ≤ A₀) (Algebra.subset_adjoin ⟨i, rfl⟩))
    exact fun g hg => hT hg
  · obtain ⟨-, u, hu, hu1, m, he⟩ := hC' ψ hψ
    rw [hDxy.isMonomial_iff]
    exact ⟨u, hD ▸ hu, hu1, m, he⟩

end AdjoinTupleMonomialization
end Desingularization.SemistableReduction.FormalFlows
