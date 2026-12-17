import Desingularization.SemistableReduction.StableCharts.CorankZeroFlowStabilization
import Desingularization.SemistableReduction.StableCharts.ChartCast
import Desingularization.SemistableReduction.StableCharts.FlowStabilizationInduction
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts
namespace PushedInductionDatum
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem exists_isAffineModel_forall_hasMonomialDenominatorsOver {K : IntermediateField k Ω} {A : Subalgebra k Ω} (hA : IsAffineModel (normValuation Ω) K A) {m : ℕ}
    (B : Fin m → Subalgebra k Ω) (hB : ∀ l, IsAffineModel (normValuation Ω) K (B l)) :
    ∃ (A' : Subalgebra k Ω) (P : Finset Ω), IsAffineModel (normValuation Ω) K A' ∧ A ≤ A' ∧ (∀ l, B l ≤ A') ∧
      (∀ x ∈ P, x ∈ K ∧ x ≠ 0) ∧ ∀ {L : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) L), C.HasMonomialDenominatorsOver A' →
        (∀ x ∈ P, C.IsMonomial x) → C.HasMonomialDenominatorsOver A ∧ ∀ l, C.HasMonomialDenominatorsOver (B l) := by
  classical
  choose sB hsB using fun l => (hB l).1
  obtain ⟨sA, hsA⟩ := hA.1
  set G : Finset Ω := sA ∪ Finset.univ.biUnion sB with hGdef
  have hAG : A ≤ Algebra.adjoin k (G : Set Ω) := by
    rw [← hsA]
    exact Algebra.adjoin_mono fun x hx => Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hx))
  have hBLeAdjoin : ∀ l, B l ≤ Algebra.adjoin k (G : Set Ω) := fun l => by
    rw [← hsB l]
    exact Algebra.adjoin_mono fun x hx => Finset.mem_coe.2
      (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, Finset.mem_coe.1 hx⟩))
  have hGK : ∀ x ∈ G, x ∈ K ∧ normValuation Ω x ≤ 1 := by
    intro x hx
    rw [hGdef, Finset.mem_union, Finset.mem_biUnion] at hx
    rcases hx with hx | ⟨l, -, hx⟩
    · have h' : x ∈ A := hsA ▸ Algebra.subset_adjoin hx
      exact ⟨FlowStabilizationCorankZero.mem_of_isAffineModel hA h', hA.2.1 x h'⟩
    · have h' : x ∈ B l := hsB l ▸ Algebra.subset_adjoin hx
      exact ⟨FlowStabilizationCorankZero.mem_of_isAffineModel (hB l) h', (hB l).2.1 x h'⟩
  have hA' := FlowStabilizationCorankZero.isAffineModel_adjoin hA G hGK hAG
  choose cA hcA using fun x : G => FlowStabilizationCorankZero.exists_mul_mem_of_isAffineModel hA (hGK x.1 x.2).1
  choose cB hcB using fun (l : Fin m) (x : G) => FlowStabilizationCorankZero.exists_mul_mem_of_isAffineModel (hB l) (hGK x.1 x.2).1
  set P : Finset Ω := Finset.univ.image cA ∪ Finset.univ.biUnion (fun l => Finset.univ.image (cB l)) with hPdef
  have hcAK : ∀ x, cA x ∈ K := fun x => FlowStabilizationCorankZero.mem_of_isAffineModel hA (hcA x).1
  have hcBK : ∀ l x, cB l x ∈ K := fun l x => FlowStabilizationCorankZero.mem_of_isAffineModel (hB l) (hcB l x).1
  refine ⟨Algebra.adjoin k (G : Set Ω), P, hA', hAG, hBLeAdjoin, ?_, ?_⟩
  · intro x hx
    rw [hPdef, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion] at hx
    rcases hx with ⟨y, -, rfl⟩ | ⟨l, -, hl⟩
    · exact ⟨hcAK y, (hcA y).2.1⟩
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hl
      exact ⟨hcBK l y, (hcB l y).2.1⟩
  · intro L C hD hP
    have mA : ∀ y, cA y ∈ P := fun y => by
      rw [hPdef]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have mB : ∀ l y, cB l y ∈ P := fun l y => by
      rw [hPdef]; exact Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
    refine ⟨FlowStabilizationCorankZero.hasMonomialDenominatorsOver_of_adjoin G hD (hAG.trans hD.1) fun x hx =>
      ⟨cA ⟨x, hx⟩, (hcA ⟨x, hx⟩).1, hP _ (mA _), (hcA ⟨x, hx⟩).2.2⟩, fun l => ?_⟩
    exact FlowStabilizationCorankZero.hasMonomialDenominatorsOver_of_adjoin G hD ((hBLeAdjoin l).trans hD.1) fun x hx =>
      ⟨cB l ⟨x, hx⟩, (hcB l ⟨x, hx⟩).1, hP _ (mB l _), (hcB l ⟨x, hx⟩).2.2⟩

theorem hasMonomialDenominatorsOver_sup_trans {K K' : IntermediateField k Ω} (C₂ : MonomialChart (normValuation Ω) K) (R₀ : MonomialChart (normValuation Ω) K')
    {A₂ B D : Subalgebra k Ω} (h0 : R₀.HasMonomialDenominatorsOver (A₂ ⊔ D)) (hA₂ : A₂ ≤ C₂.R) (h2 : C₂.HasMonomialDenominatorsOver B)
    (hmono : ∀ x, C₂.IsMonomial x → R₀.IsMonomial x) (hBR : B ≤ R₀.R) : R₀.HasMonomialDenominatorsOver (B ⊔ D) := by
  have hsup : B ⊔ D ≤ R₀.R := sup_le hBR (le_sup_right.trans h0.1)
  obtain ⟨Dd, -, hDd⟩ := MonomialChart.exists_subalgebra_hasMonomialDenominator_iff R₀ (B ⊔ D)
  have hle : A₂ ⊔ D ≤ Dd := sup_le (fun g hg => by
      obtain ⟨c, hc, hcm, hgc⟩ := h2.2 g (hA₂ hg)
      exact (hDd g).2 ⟨c, (le_sup_left : B ≤ B ⊔ D) hc, hmono c hcm, (le_sup_left : B ≤ B ⊔ D) hgc⟩)
    (fun g hg => (hDd g).2 (MonomialChart.HasMonomialDenominator.of_mem ((le_sup_right : D ≤ B ⊔ D) hg)))
  exact MonomialChart.HasMonomialDenominatorsOver.of_hasMonomialDenominator h0 hsup fun g hg => (hDd g).1 (hle hg)

end PushedInductionDatum
end Desingularization.SemistableReduction.FormalFlows
