import Desingularization.SemistableReduction.SchemeModels.DominationPredicates
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDomination

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.SchemeModels
open Desingularization.SemistableReduction.BallPresentations
universe u
namespace Domination
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_prime_nonU_subset_of_mem_spec {R : Subalgebra k K} (hR : R ∈ _root_.Desingularization.LogRegularModels.spec R) :
    ∃ p : Ideal R, p.IsPrime ∧ ∀ f ∈ _root_.Desingularization.LogRegularModels.nonUnits R, ∃ h : f ∈ R, (⟨f, h⟩ : R) ∈ p := by
  obtain ⟨p, hp, he⟩ := hR
  refine ⟨p, hp, fun f hf => ⟨hf.1, ?_⟩⟩
  by_contra hn
  apply hf.2
  refine ⟨hf.1, ?_, ?_⟩
  · rintro rfl
    exact hn p.zero_mem
  · have h2 : f⁻¹ ∈ _root_.Desingularization.LogRegularModels.localizationAt R p := Algebra.subset_adjoin (Or.inr ⟨⟨f, hf.1⟩, hn, rfl⟩)
    rwa [← he] at h2

theorem one_mem_spanIn_of_dominates {R₀ R₂ : Subalgebra k K} (hd : _root_.Desingularization.LogRegularModels.Dominates R₂ R₀) (hl : R₂ ∈ _root_.Desingularization.LogRegularModels.spec R₂)
    {T : Set K} (hT : T ⊆ R₀) (h1 : (1 : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R₂ (_root_.Desingularization.LogRegularModels.spanIn R₀ T)) : (1 : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R₀ T := by
  by_contra hn
  obtain ⟨p, hp, hsub⟩ := exists_prime_nonU_subset_of_mem_spec hl
  have h0 : _root_.Desingularization.LogRegularModels.spanIn R₀ T ⊆ _root_.Desingularization.LogRegularModels.nonUnits R₀ := by
    intro f hf
    refine ⟨_root_.Desingularization.SemistableReduction.SchemeModels.Domination.spanIn_subset hT hf, fun hu => hn ?_⟩
    have e : f⁻¹ * f = 1 := inv_mul_cancel₀ hu.2.1
    rw [← e]
    have hm : (⟨f⁻¹, hu.2.2⟩ : R₀) • f ∈ Submodule.span R₀ T := Submodule.smul_mem _ _ hf
    simpa [Subalgebra.smul_def, _root_.Desingularization.LogRegularModels.spanIn] using hm
  let P : Submodule R₂ K := Submodule.map (Algebra.linearMap R₂ K) p
  have hP : Submodule.span R₂ (_root_.Desingularization.LogRegularModels.spanIn R₀ T) ≤ P := by
    rw [Submodule.span_le]
    intro f hf
    obtain ⟨h, hm⟩ := hsub f (hd.2 (h0 hf))
    exact ⟨⟨f, h⟩, hm, by simp⟩
  obtain ⟨y, hy, hy1⟩ := hP h1
  have : y = 1 := Subtype.ext (by simpa using hy1)
  exact hp.ne_top ((Ideal.eq_top_iff_one p).mpr (this ▸ hy))

theorem blowup_congr_of_eqOn {W : _root_.Desingularization.LogRegularModels.Model k K} {J J' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (h : ∀ R ∈ W, J R = J' R) : _root_.Desingularization.LogRegularModels.normalizedBlowup W J = _root_.Desingularization.LogRegularModels.normalizedBlowup W J' := by
  ext R'
  simp only [_root_.Desingularization.LogRegularModels.normalizedBlowup, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨R, hR, j, hj, hj0, A, hA, h1, h2⟩
    rw [h R hR] at hj hA
    exact ⟨R, hR, j, hj, hj0, A, hA, h1, h2⟩
  · rintro ⟨R, hR, j, hj, hj0, A, hA, h1, h2⟩
    rw [← h R hR] at hj hA
    exact ⟨R, hR, j, hj, hj0, A, hA, h1, h2⟩

end Domination
end Desingularization.SemistableReduction.SchemeModels

