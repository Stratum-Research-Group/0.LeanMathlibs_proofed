import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.LiesOver
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem spanIn_subset_spanIn {R : Subalgebra Λ K} {S M : Set K} (hS : S ⊆ spanIn R M) : spanIn R S ⊆ spanIn R M := by
  intro x hx
  have hle : Submodule.span R S ≤ Submodule.span R M := Submodule.span_le.2 hS
  exact hle hx

theorem subset_spanIn (R : Subalgebra Λ K) (S : Set K) : S ⊆ spanIn R S := fun _ h => Submodule.subset_span h

theorem spanIn_spanIn_of_le {R R' : Subalgebra Λ K} (h : R' ≤ R) (S : Set K) : spanIn R (spanIn R' S) = spanIn R S := by
  apply le_antisymm
  · apply spanIn_subset_spanIn
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact Submodule.zero_mem _
    | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
    | smul r a _ ha =>
      have hra : (r • a : K) = (⟨(r : K), h r.2⟩ : R) • a := rfl
      rw [hra]
      exact Submodule.smul_mem _ _ ha
  · exact spanIn_subset_spanIn (fun x hx => Submodule.subset_span (Submodule.subset_span hx))

end

section
variable {Λ K K₂ : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K₂] [Algebra Λ K₂] [Algebra K K₂]
  [IsScalarTower Λ K K₂]

theorem mem_comapBase {R : Subalgebra Λ K₂} {f : K} : f ∈ comapBase (K := K) R ↔ algebraMap K K₂ f ∈ R := Iff.rfl

theorem isUnitIn_comapBase_iff {R : Subalgebra Λ K₂} {f : K} : IsUnitIn (comapBase (K := K) R) f ↔ IsUnitIn R (algebraMap K K₂ f) := by
  constructor
  · rintro ⟨a, b, c⟩
    refine ⟨a, fun h => b ((algebraMap K K₂).injective (by rw [h, map_zero])), ?_⟩
    have hc : algebraMap K K₂ f⁻¹ ∈ R := c
    rwa [map_inv₀] at hc
  · rintro ⟨a, b, c⟩
    refine ⟨a, fun h => b (by rw [h, map_zero]), ?_⟩
    show algebraMap K K₂ f⁻¹ ∈ R
    rw [map_inv₀]
    exact c

theorem isLocalSubalgebra_comapBase {R : Subalgebra Λ K₂} (h : IsLocalSubalgebra R) : IsLocalSubalgebra (comapBase (K := K) R) := by
  intro x hx
  rcases h _ hx with h1 | h1
  · exact Or.inl (isUnitIn_comapBase_iff.2 h1)
  · refine Or.inr (isUnitIn_comapBase_iff.2 ?_)
    rwa [map_sub, map_one]

theorem dominates_comapBase {R R' : Subalgebra Λ K₂} (h : Dominates R R') :
    Dominates (comapBase (K := K) R) (comapBase (K := K) R') := by
  refine ⟨fun x hx => h.1 hx, fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := hx
  have hn : algebraMap K K₂ x ∈ nonUnitsIn R' := ⟨h1, fun hu => h2 (isUnitIn_comapBase_iff.2 hu)⟩
  obtain ⟨h3, h4⟩ := h.2 hn
  exact ⟨h3, fun hu => h4 (isUnitIn_comapBase_iff.1 hu)⟩

variable [FaithfulSMul Λ K]

theorem pullToExtension_eq_spanIn_image (hV : VarietyProperties Λ) {X : PointSpace Λ K} (hX : IsNormalVariety X) {J : IdealSheaf Λ K} {S : Subalgebra Λ K₂}
    (hS : IsLocalSubalgebra (comapBase (K := K) S)) {R₁ : Subalgebra Λ K} (hR₁ : R₁ ∈ X) (hd : Dominates (comapBase (K := K) S) R₁) :
    pullToExtension X J S = spanIn S ((algebraMap K K₂) '' J R₁) := by
  unfold pullToExtension
  congr 2
  ext f
  constructor
  · rintro ⟨R, hR, hdR, hf⟩
    rwa [hV.dom_eq hX hR hR₁ hS hdR hd] at hf
  · intro hf
    exact ⟨R₁, hR₁, hd, hf⟩

theorem spanIn_image_spanIn (S : Subalgebra Λ K₂) {R₃ : Subalgebra Λ K} (h : R₃ ≤ comapBase (K := K) S) (X : Set K) :
    spanIn S ((algebraMap K K₂) '' spanIn R₃ X) = spanIn S ((algebraMap K K₂) '' X) := by
  apply le_antisymm
  · apply spanIn_subset_spanIn
    rintro _ ⟨x, hx, rfl⟩
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul r a _ ha =>
      have hr : algebraMap K K₂ (r : K) ∈ S := h r.2
      have hra : algebraMap K K₂ (r • a) = (⟨algebraMap K K₂ (r : K), hr⟩ : S) • algebraMap K K₂ a := by
        show algebraMap K K₂ ((r : K) * a) = algebraMap K K₂ (r : K) * algebraMap K K₂ a
        rw [map_mul]
      rw [hra]
      exact Submodule.smul_mem _ _ ha
  · apply spanIn_subset_spanIn
    rintro _ ⟨x, hx, rfl⟩
    exact Submodule.subset_span ⟨x, Submodule.subset_span hx, rfl⟩

end

section
variable {Λ K K₂ : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K₂] [Algebra Λ K₂] [Algebra K K₂]
  [IsScalarTower Λ K K₂] [FaithfulSMul Λ K] [FaithfulSMul Λ K₂]

theorem pullToExtension_eq_spanIn_singleton_of_pullback (hV : VarietyProperties Λ) (hI : IdealSheafProperties Λ) {X : PointSpace Λ K} (hX : IsNormalVariety X) {J : IdealSheaf Λ K}
    {S : Subalgebra Λ K₂} (hS : IsLocalSubalgebra (comapBase (K := K) S)) {R₃ R₁ : Subalgebra Λ K} (hR₁ : R₁ ∈ X)
    (hd31 : Dominates R₃ R₁) (hloc3 : IsLocalSubalgebra R₃) (hd : Dominates (comapBase (K := K) S) R₃) {g : K}
    (hg : pullback X J R₃ = spanIn R₃ {g}) : pullToExtension X J S = spanIn S {algebraMap K K₂ g} := by
  rw [pullToExtension_eq_spanIn_image hV hX hS hR₁ (dominates_trans hd hd31), hI.pull_at hX hR₁ hloc3 hd31] at *
  rw [← spanIn_image_spanIn S hd.1, hg, spanIn_image_spanIn S hd.1, Set.image_singleton]

theorem pullToExtension_eq_spanIn_of_dominates (hV : VarietyProperties Λ) {X : PointSpace Λ K} (hX : IsNormalVariety X) {J : IdealSheaf Λ K} {S S' : Subalgebra Λ K₂}
    (hSS : Dominates S S') (hS : IsLocalSubalgebra (comapBase (K := K) S)) (hS' : IsLocalSubalgebra (comapBase (K := K) S'))
    {R₁ : Subalgebra Λ K} (hR₁ : R₁ ∈ X) (hd : Dominates (comapBase (K := K) S') R₁) :
    pullToExtension X J S = spanIn S (pullToExtension X J S') := by
  rw [pullToExtension_eq_spanIn_image hV hX hS hR₁ (dominates_trans (dominates_comapBase hSS) hd), pullToExtension_eq_spanIn_image hV hX hS' hR₁ hd, spanIn_spanIn_of_le hSS.1]

theorem isPrincipalAt_pullToExtension_of_dominates (hV : VarietyProperties Λ) {X : PointSpace Λ K} (hX : IsNormalVariety X) {J : IdealSheaf Λ K} {S S' : Subalgebra Λ K₂}
    (hSS : Dominates S S') (hS : IsLocalSubalgebra (comapBase (K := K) S)) (hS' : IsLocalSubalgebra (comapBase (K := K) S'))
    {R₁ : Subalgebra Λ K} (hR₁ : R₁ ∈ X) (hd : Dominates (comapBase (K := K) S') R₁)
    (hP : IsPrincipalAt (pullToExtension X J) S') : IsPrincipalAt (pullToExtension X J) S := by
  obtain ⟨g, hg⟩ := hP
  refine ⟨g, ?_⟩
  rw [pullToExtension_eq_spanIn_of_dominates hV hX hSS hS hS' hR₁ hd, hg, spanIn_spanIn_of_le hSS.1]

theorem pullback_pullToExtension (hV : VarietyProperties Λ) (hI : IdealSheafProperties Λ) {X : PointSpace Λ K} (hX : IsNormalVariety X) {J : IdealSheaf Λ K}
    {W : PointSpace Λ K₂} (hW : IsNormalVariety W) {R R₀ : Subalgebra Λ K₂} (hR₀ : R₀ ∈ W) (hR : IsLocalSubalgebra R)
    (hRR : Dominates R R₀) (hl : IsLocalSubalgebra (comapBase (K := K) R)) (hl₀ : IsLocalSubalgebra (comapBase (K := K) R₀))
    {R₁ : Subalgebra Λ K} (hR₁ : R₁ ∈ X) (hd : Dominates (comapBase (K := K) R₀) R₁) :
    pullback W (pullToExtension X J) R = pullToExtension X J R := by
  rw [hI.pull_at hW hR₀ hR hRR, pullToExtension_eq_spanIn_of_dominates hV hX hRR hl hl₀ hR₁ hd]

end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent
