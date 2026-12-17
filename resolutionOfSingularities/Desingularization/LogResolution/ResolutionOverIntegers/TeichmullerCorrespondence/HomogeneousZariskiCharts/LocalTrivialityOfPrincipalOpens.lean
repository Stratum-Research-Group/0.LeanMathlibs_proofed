import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.MixedLaurentExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LocalTriviality
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Field K'] [Algebra Λ K] [Algebra K K'] [Algebra Λ K']
  [IsScalarTower Λ K K']

theorem le_adjoinInverse (A : Subalgebra Λ K) (h : K) : A ≤ adjoinInverse A h :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_adjoinInverse (A : Subalgebra Λ K) (h : K) : h⁻¹ ∈ adjoinInverse A h :=
  Algebra.subset_adjoin (Or.inr rfl)

theorem awayMixedLaurentExtension_eq_adjoin (Ach : Subalgebra Λ K) (h' : K) {e₁ e₂ : ℕ} (z : Fin (e₁ + e₂) → K') :
    awayMixedLaurentExtension Ach h' z = Algebra.adjoin Λ ((mixedLaurentExtension Ach z : Set K') ∪ {(algebraMap K K' h')⁻¹}) := by
  have hCD : mixedLaurentExtension Ach z ≤ Algebra.adjoin Λ ((mixedLaurentExtension Ach z : Set K') ∪ {(algebraMap K K' h')⁻¹}) :=
    fun x hx => Algebra.subset_adjoin (Or.inl hx)
  apply le_antisymm
  · refine Algebra.adjoin_le (Set.union_subset (Set.union_subset ?_ ?_) ?_)
    · show ((adjoinInverse Ach h').map (IsScalarTower.toAlgHom Λ K K') : Set K') ⊆ _
      intro x hx
      refine (Subalgebra.map_le.2 ?_) hx
      refine Algebra.adjoin_le (Set.union_subset (fun a ha => hCD (algebraMap_mem_mixedLaurentExtension Ach z ha)) ?_)
      rintro _ rfl
      show algebraMap K K' h'⁻¹ ∈ Algebra.adjoin Λ ((mixedLaurentExtension Ach z : Set K') ∪ {(algebraMap K K' h')⁻¹})
      rw [map_inv₀]
      exact Algebra.subset_adjoin (Or.inr rfl)
    · rintro _ ⟨i, rfl⟩
      exact hCD (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩)))
    · rintro _ ⟨i, rfl⟩
      exact hCD (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))
  · refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · refine Algebra.adjoin_le (Set.union_subset (Set.union_subset ?_ ?_) ?_)
      · intro x hx
        exact Algebra.subset_adjoin (Or.inl (Or.inl (Subalgebra.map_mono (le_adjoinInverse Ach h') hx)))
      · rintro _ ⟨i, rfl⟩
        exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
      · rintro _ ⟨i, rfl⟩
        exact Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
    · rintro _ rfl
      rw [← map_inv₀]
      exact Algebra.subset_adjoin
        (Or.inl (Or.inl (Subalgebra.mem_map.2 ⟨h'⁻¹, inv_mem_adjoinInverse Ach h', rfl⟩)))

end

theorem locallyTrivialOverEveryChartOfSome_of_hasCommonHomogeneousPrincipalOpens (Λ : Type u) [CommRing Λ] (hDP : HasCommonHomogeneousPrincipalOpens Λ) : LocallyTrivialOverEveryChartOfSome Λ := by
  intro K K' _ _ _ _ _ _ j j' G G' X X' hX _ hT R' hR' A R hA hAinv hAX hR hdom
  obtain ⟨Ach, e₁, e₂, z, hAch, hAchInv, hAchX, hz, hzg, hR'C, hCeq⟩ := hT R' hR'
  have hR'C' : R' ∈ spec (mixedLaurentExtension Ach z) := hR'C
  have hCeq' : spec (mixedLaurentExtension Ach z) = {R'' | R'' ∈ X' ∧ ∀ a ∈ Ach, algebraMap K K' a ∈ R''} := hCeq
  have hRAch : R ∈ spec Ach :=
    mem_spec_of_dominates hX hAchX (hAX hR) hdom hR'C' (fun a ha => algebraMap_mem_mixedLaurentExtension Ach z ha)
  obtain ⟨h, h', l, l', hhA, hh'A, hhl, -, h0, h'0, heq, hRh⟩ :=
    hDP K j G X A Ach R hX hA hAch hAinv hAchInv hAX hAchX hR hRAch
  have hP : awayMixedLaurentExtension A h z =
      Algebra.adjoin Λ ((mixedLaurentExtension Ach z : Set K') ∪ {(algebraMap K K' h')⁻¹}) := by
    rw [← awayMixedLaurentExtension_eq_adjoin]; unfold awayMixedLaurentExtension; rw [heq]
  have hsp := spec_adjoin_inv_eq (algebraMap_mem_mixedLaurentExtension Ach z hh'A) ((map_ne_zero (algebraMap K K')).2 h'0)
  refine ⟨h, l, e₁, e₂, z, hhA, hhl, h0, hRh, hz, hzg, ?_, ?_⟩
  · rw [hP, hsp]
    refine ⟨hR'C', ?_⟩
    have h1 : h'⁻¹ ∈ R := (mem_spec_iff_isLocalSubalgebra.1 hRh).2.1 (by rw [heq]; exact inv_mem_adjoinInverse Ach h')
    have h2 := hdom.1 h1
    change algebraMap K K' h'⁻¹ ∈ R' at h2
    rwa [map_inv₀] at h2
  · rw [hP, hsp, heq]
    ext R''
    simp only [Set.mem_ofPred_eq]
    rw [hCeq']
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun a ha => ?_⟩
      have hle : adjoinInverse Ach h' ≤ comapBase (K := K) R'' := by
        refine Algebra.adjoin_le (Set.union_subset (fun a ha => h2 a ha) ?_)
        rintro _ rfl
        show algebraMap K K' h'⁻¹ ∈ R''
        rw [map_inv₀]
        exact h3
      exact hle ha
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, fun a ha => h2 a (le_adjoinInverse Ach h' ha)⟩, ?_⟩
      rw [← map_inv₀]
      exact h2 _ (inv_mem_adjoinInverse Ach h')

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LocalTriviality
