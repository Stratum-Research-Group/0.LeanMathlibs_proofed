import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionDomination
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension
universe u

namespace ExtensionFieldIdeal
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

theorem le_comapBase_of_mapToExtensionField_le {A : Subalgebra k K} {R' : Subalgebra k K'} (h : mapToExtensionField (K' := K') A ≤ R') : A ≤ comapBase R' :=
  fun a ha => h ⟨a, ha, rfl⟩

theorem mapToExtensionField_le_of_le_comapBase {A : Subalgebra k K} {R' : Subalgebra k K'} (h : A ≤ comapBase R') : mapToExtensionField (K' := K') A ≤ R' := by
  rintro _ ⟨a, ha, rfl⟩
  exact h ha

theorem pullToExtension_eq_spanIn_image [FaithfulSMul k K] (hB : ChartAxioms k) (hV : VarietyProperties k) {X : PointSpace k K} (hX : IsNormalVariety X) {J : IdealSheaf k K}
    {A : Subalgebra k K} (hAX : spec A ⊆ X) {S : Set K} (hS : ∀ R ∈ spec A, J R = spanIn R S)
    {R' : Subalgebra k K'} (hloc : IsLocalSubalgebra R') (hle : mapToExtensionField (K' := K') A ≤ R') :
    pullToExtension X J R' = spanIn R' (algebraMap K K' '' S) := by
  have hA := le_comapBase_of_mapToExtensionField_le hle
  have hdl := isLocalSubalgebra_comapBase (K := K) hloc
  obtain ⟨R₀, ⟨hR₀A, hd₀⟩, _⟩ := hB.centre hdl hA
  have hup : ∀ a ∈ R₀, algebraMap K K' a ∈ R' := fun a ha => hd₀.1 ha
  apply Set.Subset.antisymm
  · show ((Submodule.span R' _ : Submodule R' K') : Set K') ⊆ ((Submodule.span R' _ : Submodule R' K') : Set K')
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro _ ⟨f, ⟨R, hR, hd, hf⟩, rfl⟩
    have hRe : R = R₀ := hV.dom_eq hX hR (hAX hR₀A) hdl hd hd₀
    subst hRe
    rw [hS R hR₀A] at hf
    exact algebraMap_mem_spanIn_image hup hf
  · show ((Submodule.span R' _ : Submodule R' K') : Set K') ⊆ ((Submodule.span R' _ : Submodule R' K') : Set K')
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro _ ⟨s, hs, rfl⟩
    apply Submodule.subset_span
    refine ⟨s, ⟨R₀, hAX hR₀A, hd₀, ?_⟩, rfl⟩
    rw [hS R₀ hR₀A]
    exact Submodule.subset_span hs
end ExtensionFieldIdeal

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ExtensionFieldIdeal in
theorem toricExtensionPreservesIdeals (k : Type u) [CommRing k] (hB : ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hCV : ToricExtensionIsVariety k) :
    ToricExtensionPreservesIdeals k := by
  intro K _ _ _ j F c₀ hc K' _ _ _ _ μ G' htr hadj hG' J hJ
  have : FaithfulSMul k K' := faithfulSMul_extensionField (K := K)
  obtain ⟨_, _, hch⟩ := hCV K j F c₀ hc K' μ G' htr hadj hG'
  have key : ∀ R' ∈ cube F.X F.π c₀ μ, ∃ A : Subalgebra k K, ∃ C : Subalgebra k K', IsNormalAffineChart A ∧ F.G.IsHomogeneous A ∧
      spec A ⊆ F.X ∧ IsNormalAffineChart C ∧ G'.IsHomogeneous C ∧ R' ∈ spec C ∧ ∀ R'' ∈ spec C, IsLocalSubalgebra R'' ∧ mapToExtensionField (K' := K') A ≤ R'' := by
    intro R' hR'
    obtain ⟨hloc, R, hR, hd, _⟩ := toricExtensionDominatesUnique k hB hV K j F c₀ hc K' μ htr hadj R' hR'
    obtain ⟨A, hA, hAinv, hRA, hAX, S, hSA, hS0, hSπ⟩ := F.πdeg0 R hR
    obtain ⟨hC, hCinv, hspec, _⟩ := hch A S hA hAinv hAX hSA hS0 hSπ
    refine ⟨A, _, hA, hAinv, hAX, hC, hCinv, ?_, ?_⟩
    · rw [hspec]
      exact ⟨hR', mapToExtensionField_le_of_le_comapBase (fun a ha => hd.1 (le_of_mem_spec hRA ha))⟩
    · intro R'' hR''
      refine ⟨(hB.spec_iff.1 hR'').1, ?_⟩
      rw [hspec] at hR''
      exact hR''.2
  have hupC : ∀ {A : Subalgebra k K} {C : Subalgebra k K'}, (∀ R'' ∈ spec C, IsLocalSubalgebra R'' ∧ mapToExtensionField (K' := K') A ≤ R'') →
      ∀ a ∈ A, algebraMap K K' a ∈ C := by
    intro A C hCA a ha
    exact hB.mem_local.2 fun R'' hR'' => (hCA R'' hR'').2 ⟨a, ha, rfl⟩
  refine ⟨hI.loc ?_, fun hJinv => hI.inv_loc ?_⟩
  · intro R' hR'
    obtain ⟨A, C, hA, _, hAX, hC, _, hR'C, hCA⟩ := key R' hR'
    obtain ⟨S, _, hSA, ⟨f, hfS, hf0⟩, hS⟩ := hJ A hA hAX
    refine ⟨C, algebraMap K K' '' S, hC, hR'C, ⟨?_, fun R'' hR'' => ?_⟩, ⟨_, ⟨f, hfS, rfl⟩, ?_⟩⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact hupC hCA s (hSA hs)
    · exact pullToExtension_eq_spanIn_image hB hV F.var hAX hS (hCA R'' hR'').1 (hCA R'' hR'').2
    · simpa using hf0
  · intro R' hR'
    obtain ⟨A, C, hA, hAinv, hAX, hC, hCinv, hR'C, hCA⟩ := key R' hR'
    obtain ⟨S, hSA, hSh, hS⟩ := hJinv A hA hAinv hAX
    refine ⟨C, algebraMap K K' '' S, hC, hCinv, hR'C, ⟨?_, fun R'' hR'' => ?_⟩, ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact hupC hCA s (hSA hs)
    · exact pullToExtension_eq_spanIn_image hB hV F.var hAX hS (hCA R'' hR'').1 (hCA R'' hR'').2
    · rintro _ ⟨f, hf, rfl⟩
      obtain ⟨l, hl⟩ := hSh f hf
      refine ⟨(Fin.snoc l 0 : Fin (j + 1) → ℤ), ?_⟩
      rw [hG']
      refine Submodule.mem_map.2 ⟨algebraMap K K' f, Submodule.mem_map.2 ⟨f, ?_, rfl⟩, ?_⟩
      · simpa [Fin.init_snoc] using hl
      · simp [Fin.snoc_last]

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
