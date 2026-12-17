import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightIdealProductRange
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.TranscendentalLastCoordinate
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem mem_spanIn_one {R : Subalgebra k K} {x : K} (hx : x ∈ R) : x ∈ spanIn R {1} := by
  have h := Submodule.smul_mem (Submodule.span R ({1} : Set K)) (⟨x, hx⟩ : R)
    (Submodule.subset_span (Set.mem_singleton 1))
  rw [Subalgebra.smul_def, smul_eq_mul, mul_one] at h
  exact h

theorem exists_homogeneous_chart_containing (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hG : GradingProperties k) {j : ℕ} {G : TorusGrading k K j} {E R : Subalgebra k K}
    (hE : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart E) (hEi : G.IsHomogeneous E) (hR : R ∈ spec E) {x : K} (hxh : IsHomogeneous G x) (hxR : x ∈ R) :
    ∃ E', Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart E' ∧ G.IsHomogeneous E' ∧ R ∈ spec E' ∧ spec E' ⊆ spec E ∧ E ≤ E' ∧ x ∈ E' := by
  obtain ⟨h, hhE, ⟨d, hd⟩, hU, hhx⟩ := hG.denom (S := {1}) hEi hR
    (fun f hf => ⟨0, by rw [hf]; exact G.one⟩) hxh (mem_spanIn_one hxR)
  obtain ⟨c, hc, hce⟩ := WeightIdealPullback.mem_spanIn_singleton_iff.mp hhx
  have hxE : h * x ∈ E := by rw [hce, mul_one]; exact hc
  obtain ⟨hc', hspec⟩ := hB.away_chart hE hhE hU.2.1
  refine ⟨away E h, hc', ?_, ?_, ?_, ?_, ?_⟩
  · exact hG.adjoin hEi (S := {h⁻¹}) (fun f hf => ⟨-d, by rw [hf]; exact G.inv _ _ hd⟩)
  · rw [hspec]; exact ⟨hR, hU⟩
  · intro R' hR'; rw [hspec] at hR'; exact hR'.1
  · intro y hy; exact Algebra.subset_adjoin (Or.inl hy)
  · exact (hB.mem_away hhE hU.2.1).mpr ⟨1, by rw [pow_one]; exact hxE⟩

theorem exists_homogeneous_chart_containing_finset (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hG : GradingProperties k) {j : ℕ} {G : TorusGrading k K j} {A R : Subalgebra k K}
    (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hAi : G.IsHomogeneous A) (hR : R ∈ spec A) (X : Finset K) (hX : ∀ x ∈ X, IsHomogeneous G x ∧ x ∈ R) :
    ∃ E, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart E ∧ G.IsHomogeneous E ∧ R ∈ spec E ∧ spec E ⊆ spec A ∧ A ≤ E ∧ ∀ x ∈ X, x ∈ E := by
  classical
  induction X using Finset.induction_on with
  | empty => exact ⟨A, hA, hAi, hR, subset_rfl, le_rfl, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a X ha ih =>
    obtain ⟨E, hE, hEi, hRE, hEA, hAE, hXE⟩ := ih (fun x hx => hX x (Finset.mem_insert_of_mem hx))
    obtain ⟨E', hE', hE'i, hRE', hE'E, hEE', haE'⟩ :=
      exists_homogeneous_chart_containing hB hG hE hEi hRE (hX a (Finset.mem_insert_self _ _)).1 (hX a (Finset.mem_insert_self _ _)).2
    refine ⟨E', hE', hE'i, hRE', hE'E.trans hEA, hAE.trans hEE', fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact haE'
    · exact hEE' (hXE x hx)
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.TranscendentalLastCoordinate
