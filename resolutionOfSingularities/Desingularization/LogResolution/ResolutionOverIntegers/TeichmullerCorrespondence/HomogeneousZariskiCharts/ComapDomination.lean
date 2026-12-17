import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DominatingUpperBound
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SurjectiveOverWithBoundaryPullback
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LaurentChartExtendedIdeal
universe u

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Field K'] [Algebra Λ K] [Algebra Λ K']

theorem isUnitIn_comap_iff (ι : K →ₐ[Λ] K') {R' : Subalgebra Λ K'} {x : K} :
    IsUnitIn (R'.comap ι) x ↔ IsUnitIn R' (ι x) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun h => h2 ((map_eq_zero_iff ι ι.toRingHom.injective).1 h), ?_⟩
    have : ι x⁻¹ ∈ R' := h3
    rwa [map_inv₀] at this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun h => h2 (by simp [h]), ?_⟩
    show ι x⁻¹ ∈ R'
    rwa [map_inv₀]

theorem mem_nonUnitsIn_comap_iff (ι : K →ₐ[Λ] K') {R' : Subalgebra Λ K'} {x : K} :
    x ∈ nonUnitsIn (R'.comap ι) ↔ ι x ∈ nonUnitsIn R' :=
  ⟨fun h => ⟨h.1, fun hu => h.2 ((isUnitIn_comap_iff ι).2 hu)⟩,
    fun h => ⟨h.1, fun hu => h.2 ((isUnitIn_comap_iff ι).1 hu)⟩⟩

theorem isLocalSubalgebra_comap (ι : K →ₐ[Λ] K') {R' : Subalgebra Λ K'} (h : IsLocalSubalgebra R') :
    IsLocalSubalgebra (R'.comap ι) := by
  intro x hx
  rcases h _ hx with h1 | h1
  · exact Or.inl ((isUnitIn_comap_iff ι).2 h1)
  · exact Or.inr ((isUnitIn_comap_iff ι).2 (by rwa [map_sub, map_one]))

theorem dominates_comap_iff (ι : K →ₐ[Λ] K') {R' : Subalgebra Λ K'} {R : Subalgebra Λ K} :
    Dominates (R'.comap ι) R ↔ (∀ x ∈ R, ι x ∈ R') ∧ ∀ x ∈ nonUnitsIn R, ι x ∈ nonUnitsIn R' :=
  ⟨fun h => ⟨fun _ hx => h.1 hx, fun _ hx => (mem_nonUnitsIn_comap_iff ι).1 (h.2 hx)⟩,
    fun h => ⟨fun x hx => h.1 x hx, fun x hx => (mem_nonUnitsIn_comap_iff ι).2 (h.2 x hx)⟩⟩

theorem dominates_comap_of_dominates (ι : K →ₐ[Λ] K') {A A' : Subalgebra Λ K'} (h : Dominates A' A) :
    Dominates (A'.comap ι) (A.comap ι) :=
  ⟨fun _ hx => h.1 hx, fun _ hx => (mem_nonUnitsIn_comap_iff ι).2 (h.2 ((mem_nonUnitsIn_comap_iff ι).1 hx))⟩

theorem spanIn_image_spanIn (ι : K →ₐ[Λ] K') {R : Subalgebra Λ K} {R' : Subalgebra Λ K'}
    (hRR : ∀ x ∈ R, ι x ∈ R') (S : Set K) :
    spanIn R' (ι '' spanIn R S) = spanIn R' (ι '' S) := by
  apply le_antisymm
  · apply Submodule.span_le.2
    rintro _ ⟨x, hx, rfl⟩
    change x ∈ Submodule.span R S at hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul r a _ ha =>
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
      have := Submodule.smul_mem _ (⟨ι r, hRR r r.2⟩ : R') ha
      rwa [Subalgebra.smul_def, smul_eq_mul] at this
  · exact Submodule.span_mono (Set.image_mono (fun x hx => Submodule.subset_span hx))
end

section
variable {Λ K K' K'' : Type u} [CommRing Λ] [Field K] [Field K'] [Field K''] [Algebra Λ K]
  [Algebra Λ K'] [Algebra Λ K'']

theorem comap_comap (ι : K →ₐ[Λ] K') (ι' : K' →ₐ[Λ] K'') (R : Subalgebra Λ K'') :
    (R.comap ι').comap ι = R.comap (ι'.comp ι) := rfl

theorem dominates_comap_comp {ι : K →ₐ[Λ] K'} {ι' : K' →ₐ[Λ] K''} {R'' : Subalgebra Λ K''}
    {R' : Subalgebra Λ K'} {R : Subalgebra Λ K} (h1 : Dominates (R''.comap ι') R')
    (h2 : Dominates (R'.comap ι) R) :
    Dominates (R''.comap (ι'.comp ι)) R :=
  ⟨h2.1.trans (dominates_comap_of_dominates ι h1).1, h2.2.trans (dominates_comap_of_dominates ι h1).2⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SurjectiveOverWithBoundaryPullback
