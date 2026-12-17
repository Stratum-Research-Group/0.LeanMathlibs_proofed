import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.FiniteLocalToricForm
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.LocalToricForm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

namespace FiniteLocalization

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

lemma isUnitIn_one (R : Subalgebra Λ K) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R 1 :=
  ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

lemma isUnitIn_mul {R : Subalgebra Λ K} {a b : K} (ha : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R a) (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R b) :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

lemma mem_adjoin_union_mono (B₀ : Subalgebra Λ K) {X Y : Set K} (h : X ⊆ Y) {x : K}
    (hx : x ∈ Algebra.adjoin Λ ((B₀ : Set K) ∪ X)) : x ∈ Algebra.adjoin Λ ((B₀ : Set K) ∪ Y) :=
  Algebra.adjoin_mono (Set.union_subset_union_right _ h) hx

lemma exists_finset_mem_adjoin_union (B₀ : Subalgebra Λ K) (X : Set K) {x : K} (hx : x ∈ Algebra.adjoin Λ ((B₀ : Set K) ∪ X)) :
    ∃ F : Finset K, (↑F : Set K) ⊆ X ∧ x ∈ Algebra.adjoin Λ ((B₀ : Set K) ∪ ↑F) := by
  classical
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact ⟨∅, by simp, Algebra.subset_adjoin (Or.inl hx)⟩
    · exact ⟨{x}, by simpa using hx, Algebra.subset_adjoin (Or.inr (by simp))⟩
  | algebraMap r => exact ⟨∅, by simp, Subalgebra.algebraMap_mem _ r⟩
  | add x y _ _ hx hy =>
    obtain ⟨F, hF, hxF⟩ := hx
    obtain ⟨F', hF', hyF⟩ := hy
    refine ⟨F ∪ F', by rw [Finset.coe_union]; exact Set.union_subset hF hF', add_mem ?_ ?_⟩
    · exact mem_adjoin_union_mono B₀ (by rw [Finset.coe_union]; exact Set.subset_union_left) hxF
    · exact mem_adjoin_union_mono B₀ (by rw [Finset.coe_union]; exact Set.subset_union_right) hyF
  | mul x y _ _ hx hy =>
    obtain ⟨F, hF, hxF⟩ := hx
    obtain ⟨F', hF', hyF⟩ := hy
    refine ⟨F ∪ F', by rw [Finset.coe_union]; exact Set.union_subset hF hF', mul_mem ?_ ?_⟩
    · exact mem_adjoin_union_mono B₀ (by rw [Finset.coe_union]; exact Set.subset_union_left) hxF
    · exact mem_adjoin_union_mono B₀ (by rw [Finset.coe_union]; exact Set.subset_union_right) hyF

lemma exists_div_of_mem_adjoin_union (B₀ R' C : Subalgebra Λ K) (S₀ : Set K) (hB : (B₀ : Set K) ⊆ C)
    (hS : ∀ a ∈ S₀, ∃ c ∈ C, ∃ d ∈ C, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R' d ∧ a = c / d) {x : K}
    (hx : x ∈ Algebra.adjoin Λ ((B₀ : Set K) ∪ S₀)) : ∃ c ∈ C, ∃ d ∈ C, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R' d ∧ x = c / d := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact ⟨x, hB hx, 1, C.one_mem, isUnitIn_one R', by rw [div_one]⟩
    · exact hS x hx
  | algebraMap r => exact ⟨algebraMap Λ K r, C.algebraMap_mem r, 1, C.one_mem, isUnitIn_one R', by rw [div_one]⟩
  | add x y _ _ hx hy =>
    obtain ⟨c₁, hc₁, d₁, hd₁, hu₁, rfl⟩ := hx
    obtain ⟨c₂, hc₂, d₂, hd₂, hu₂, rfl⟩ := hy
    exact ⟨c₁ * d₂ + d₁ * c₂, add_mem (C.mul_mem hc₁ hd₂) (C.mul_mem hd₁ hc₂), d₁ * d₂, C.mul_mem hd₁ hd₂,
      isUnitIn_mul hu₁ hu₂, div_add_div _ _ hu₁.2.1 hu₂.2.1⟩
  | mul x y _ _ hx hy =>
    obtain ⟨c₁, hc₁, d₁, hd₁, hu₁, rfl⟩ := hx
    obtain ⟨c₂, hc₂, d₂, hd₂, hu₂, rfl⟩ := hy
    exact ⟨c₁ * c₂, C.mul_mem hc₁ hc₂, d₁ * d₂, C.mul_mem hd₁ hd₂, isUnitIn_mul hu₁ hu₂, div_mul_div_comm _ _ _ _⟩

theorem exists_laurentMonomial_localization_of_monomialLocal {B₀ R' : Subalgebra Λ K} {G : Set K} {π' : IdealSheaf Λ K}
    (hM : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm.IsLocalToricForm B₀ G π' R') (S₀ : Finset K) (hS₀R : (↑S₀ : Set K) ⊆ R')
    (hS₀ : IsLocalizationOfAdjoin B₀ ↑S₀ R') :
    ∃ S : Finset K, (↑S ⊆ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm.laurentMonomials G ∩ (R' : Set K)) ∧ IsLocalizationOfAdjoin B₀ ↑S R' := by
  classical
  have h1 : ∀ a ∈ S₀, ∃ F : Finset K, (↑F : Set K) ⊆ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm.laurentMonomials G ∩ (R' : Set K) ∧
      ∃ s ∈ Algebra.adjoin Λ ((B₀ : Set K) ∪ ↑F), ∃ t ∈ Algebra.adjoin Λ ((B₀ : Set K) ∪ ↑F),
        Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R' t ∧ a = s / t := by
    intro a ha
    obtain ⟨s, hs, t, ht, htu, rfl⟩ := hM.1 a (hS₀R ha)
    obtain ⟨F₁, hF₁, hs1⟩ := exists_finset_mem_adjoin_union B₀ _ hs
    obtain ⟨F₂, hF₂, ht2⟩ := exists_finset_mem_adjoin_union B₀ _ ht
    refine ⟨F₁ ∪ F₂, by rw [Finset.coe_union]; exact Set.union_subset hF₁ hF₂, s, ?_, t, ?_, htu, rfl⟩
    · exact mem_adjoin_union_mono B₀ (by rw [Finset.coe_union]; exact Set.subset_union_left) hs1
    · exact mem_adjoin_union_mono B₀ (by rw [Finset.coe_union]; exact Set.subset_union_right) ht2
  choose! F hF s hs t ht htu hst using h1
  set C := Algebra.adjoin Λ ((B₀ : Set K) ∪ ↑(S₀.biUnion F)) with hC
  have hFC : ∀ a ∈ S₀, ∀ x ∈ Algebra.adjoin Λ ((B₀ : Set K) ∪ ↑(F a)), x ∈ C := fun a ha x hx =>
    mem_adjoin_union_mono B₀ (fun y hy => Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨a, ha, hy⟩)) hx
  have hfr : ∀ x ∈ Algebra.adjoin Λ ((B₀ : Set K) ∪ ↑S₀), ∃ c ∈ C, ∃ d ∈ C, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R' d ∧ x = c / d :=
    fun x hx => exists_div_of_mem_adjoin_union B₀ R' C ↑S₀ (fun y hy => Algebra.subset_adjoin (Or.inl hy))
      (fun a ha => ⟨s a, hFC a ha _ (hs a ha), t a, hFC a ha _ (ht a ha), htu a ha, hst a ha⟩) hx
  refine ⟨S₀.biUnion F, fun x hx => ?_, fun f hf => ?_⟩
  · obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hx)
    exact hF a ha hxa
  · obtain ⟨s', hs', t', ht', htu', rfl⟩ := hS₀ f hf
    obtain ⟨c₁, hc₁, d₁, hd₁, hu₁, rfl⟩ := hfr s' hs'
    obtain ⟨c₂, hc₂, d₂, hd₂, hu₂, rfl⟩ := hfr t' ht'
    have hc₂u : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R' c₂ := by
      have := isUnitIn_mul htu' hu₂
      rwa [div_mul_cancel₀ _ hu₂.2.1] at this
    exact ⟨c₁ * d₂, C.mul_mem hc₁ hd₂, d₁ * c₂, C.mul_mem hd₁ hc₂, isUnitIn_mul hu₁ hc₂u, div_div_div_eq _ _ _ _⟩

theorem exists_finset_localization_of_mem_spec_of_fg (B₀ : Subalgebra Λ K) {A R' : Subalgebra Λ K} (hA : A.FG) (hR : R' ∈ spec A) :
    ∃ S₀ : Finset K, (↑S₀ : Set K) ⊆ R' ∧ IsLocalizationOfAdjoin B₀ ↑S₀ R' := by
  obtain ⟨S₀, hS₀⟩ := hA
  obtain ⟨P, hP, rfl⟩ := hR
  have hSA : (↑S₀ : Set K) ⊆ A := by rw [← hS₀]; exact Algebra.subset_adjoin
  have hAle : A ≤ Algebra.adjoin Λ ((B₀ : Set K) ∪ ↑S₀) := by
    rw [← hS₀]; exact Algebra.adjoin_mono Set.subset_union_right
  refine ⟨S₀, fun x hx => Algebra.subset_adjoin (Or.inl (hSA hx)), fun f hf => ?_⟩
  obtain ⟨a, b, hb, rfl⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LaurentAdjoin.mem_localizationAt_iff hP).1 hf
  exact ⟨a, hAle a.2, b, hAle b.2, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LaurentAdjoin.isUnitIn_localizationAt_of_not_mem hb, rfl⟩

theorem finiteToricLocalForm_of_mem_spec_isChart {B₀ R' A : Subalgebra Λ K} {G : Set K} {π' : IdealSheaf Λ K}
    (hM : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm.IsLocalToricForm B₀ G π' R') (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hR : R' ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A) :
    IsFiniteLocalToricForm B₀ G π' R' := by
  obtain ⟨S₀, h1, h2⟩ := exists_finset_localization_of_mem_spec_of_fg B₀ hA.1 hR
  exact ⟨hM, exists_laurentMonomial_localization_of_monomialLocal hM S₀ h1 h2⟩

end
end FiniteLocalization

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.LocalToricForm
