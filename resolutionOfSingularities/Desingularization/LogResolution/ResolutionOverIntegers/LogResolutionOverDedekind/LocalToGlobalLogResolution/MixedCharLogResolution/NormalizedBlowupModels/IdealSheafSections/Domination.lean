import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.IdealSheafSections.NormalizedBlowupConditions
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.NormalizedBlowupModel
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u
namespace PullbackPrincipality
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem dominates_refl (R : Subalgebra k K) : Dominates R R := ⟨le_rfl, subset_rfl⟩

theorem dominates_trans {R₁ R₂ R₃ : Subalgebra k K} (h₁ : Dominates R₂ R₁) (h₂ : Dominates R₃ R₂) :
    Dominates R₃ R₁ := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

theorem spanIn_subset_spanIn_of_le {R₁ R₂ : Subalgebra k K} (h : R₁ ≤ R₂) (S : Set K) :
    spanIn R₁ S ⊆ spanIn R₂ S := by
  intro x hx
  simp only [spanIn, SetLike.mem_coe] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul r x _ hx =>
    have e : r • x = (⟨(r : K), h r.2⟩ : R₂) • x := by simp [Subalgebra.smul_def]
    rw [e]; exact Submodule.smul_mem _ _ hx

theorem spanIn_spanIn_of_le {R₁ R₂ : Subalgebra k K} (h : R₁ ≤ R₂) (S : Set K) :
    spanIn R₂ (spanIn R₁ S) = spanIn R₂ S := by
  have h1 : Submodule.span R₂ (spanIn R₁ S) = Submodule.span R₂ S := by
    refine le_antisymm ?_ (Submodule.span_mono ?_)
    · rw [Submodule.span_le]; exact spanIn_subset_spanIn_of_le h S
    · intro x hx; exact (Submodule.subset_span hx : x ∈ Submodule.span R₁ S)
  simp only [spanIn] at h1 ⊢
  rw [h1]

theorem spanIn_subset_of_subset {R : Subalgebra k K} {T : Set K} (hT : T ⊆ R) : spanIn R T ⊆ R := by
  intro x hx
  simp only [spanIn, SetLike.mem_coe] at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hT hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul r x _ hx => rw [Subalgebra.smul_def]; exact R.mul_mem r.2 hx

theorem exists_isPrime_nonUnitsIn_subset_of_mem_spec {R : Subalgebra k K} (hR : R ∈ spec R) :
    ∃ p : Ideal R, p.IsPrime ∧ ∀ f ∈ nonUnitsIn R, ∃ h : f ∈ R, (⟨f, h⟩ : R) ∈ p := by
  obtain ⟨p, hp, he⟩ := hR
  refine ⟨p, hp, fun f hf => ⟨hf.1, ?_⟩⟩
  by_contra hn
  apply hf.2
  refine ⟨hf.1, ?_, ?_⟩
  · rintro rfl; exact hn p.zero_mem
  · have h2 : f⁻¹ ∈ localizationAt R p := Algebra.subset_adjoin (Or.inr ⟨⟨f, hf.1⟩, hn, rfl⟩)
    rwa [← he] at h2

theorem one_mem_spanIn_of_dominates {R₀ R₂ : Subalgebra k K} (hd : Dominates R₂ R₀) (hl : R₂ ∈ spec R₂)
    {T : Set K} (hT : T ⊆ R₀) (h1 : (1 : K) ∈ spanIn R₂ (spanIn R₀ T)) : (1 : K) ∈ spanIn R₀ T := by
  by_contra hn
  obtain ⟨p, hp, hsub⟩ := exists_isPrime_nonUnitsIn_subset_of_mem_spec hl
  have h0 : spanIn R₀ T ⊆ nonUnitsIn R₀ := by
    intro f hf
    refine ⟨spanIn_subset_of_subset hT hf, fun hu => hn ?_⟩
    have e : f⁻¹ * f = 1 := inv_mul_cancel₀ hu.2.1
    rw [← e]
    have hm : (⟨f⁻¹, hu.2.2⟩ : R₀) • f ∈ Submodule.span R₀ T := Submodule.smul_mem _ _ hf
    simpa [Subalgebra.smul_def, spanIn] using hm
  let P : Submodule R₂ K := Submodule.map (Algebra.linearMap R₂ K) p
  have hP : Submodule.span R₂ (spanIn R₀ T) ≤ P := by
    rw [Submodule.span_le]
    intro f hf
    obtain ⟨h, hm⟩ := hsub f (hd.2 (h0 hf))
    exact ⟨⟨f, h⟩, hm, by simp⟩
  obtain ⟨y, hy, hy1⟩ := hP h1
  have : y = 1 := Subtype.ext (by simpa using hy1)
  exact hp.ne_top ((Ideal.eq_top_iff_one p).mpr (this ▸ hy))

end PullbackPrincipality
end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.NormalizedBlowupModel
