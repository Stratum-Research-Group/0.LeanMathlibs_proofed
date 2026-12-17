import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.CubeHomogeneousCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.HomogeneousCubeCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem spanIn_subset_of_subset_spanIn {R : Subalgebra k K} {S T : Set K} (h : S ⊆ spanIn R T) : spanIn R S ⊆ spanIn R T := by
  intro x hx
  exact (Submodule.span_le.2 h : Submodule.span R S ≤ Submodule.span R T) hx

theorem mem_spanIn_of_mem {R : Subalgebra k K} {S : Set K} {x : K} (h : x ∈ S) : x ∈ spanIn R S :=
  Submodule.subset_span h

theorem le_of_mem_spec {A R : Subalgebra k K} (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) [FaithfulSMul k K] (h : R ∈ spec A) : A ≤ R :=
  (hB.spec_iff.1 h).2.1

theorem isCoveredByHomogeneousCharts_setOf_isPrincipalAt (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hI : IdealSheafProperties k) [FaithfulSMul k K] {j : ℕ} {G : TorusGrading k K j}
    {W : PointSpace k K} (hGW : G.IsCoveredByHomogeneousCharts W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J) (hJi : G.IsHomogeneousIdeal W J) :
    G.IsCoveredByHomogeneousCharts {R | R ∈ W ∧ IsPrincipalAt J R} := by
  rintro R ⟨hRW, g, hg⟩
  obtain ⟨A, hA, hAi, hRA, hAW⟩ := hGW R hRW
  obtain ⟨S, -, ⟨hSA, hgen⟩, hhom, hS0, ⟨t, htS⟩⟩ := hI.inv_fin hJ hJi hA hAi hAW
  have hloc : IsLocalSubalgebra R := (hB.spec_iff.1 hRA).1
  have hJR : J R = spanIn R S := hgen R hRA
  have hg0 : g ≠ 0 := by
    rintro rfl
    have ht : t ∈ spanIn R {(0 : K)} := by rw [← hg, hJR]; exact mem_spanIn_of_mem htS
    have : t ∈ (⊥ : Submodule R K) := by
      have e : Submodule.span R {(0 : K)} = ⊥ := Submodule.span_zero_singleton R
      rw [← e]; exact ht
    exact hS0 t htS ((Submodule.mem_bot R).1 this)
  obtain ⟨s, hsS, hs0, hs⟩ := hB.gen_of_princ hloc hg0 (by rw [← hJR]; exact hg)
  have hsA : s ∈ A := hSA hsS
  have hsub : ∀ {A' : Subalgebra k K}, spec A' ⊆ spec A → s ∈ A' := by
    intro A' h
    exact hB.mem_local.2 fun R' hR' => le_of_mem_spec hB (h hR') hsA
  let Is : IdealSheaf k K := fun R' => spanIn R' {s}
  have hJA : IsCoherentIdeal (spec A) J := fun A' hA' h => hJ A' hA' (h.trans hAW)
  have hIsA : IsCoherentIdeal (spec A) Is := fun A' _ h =>
    ⟨{s}, Set.finite_singleton s, Set.singleton_subset_iff.2 (hsub h), ⟨s, rfl, hs0⟩, fun _ _ => rfl⟩
  have hJiA : G.IsHomogeneousIdeal (spec A) J := fun A' hA' hA'i h => hJi A' hA' hA'i (h.trans hAW)
  have hIsiA : G.IsHomogeneousIdeal (spec A) Is := fun A' _ _ h =>
    ⟨{s}, Set.singleton_subset_iff.2 (hsub h), fun f hf => by rw [hf]; exact hhom s hsS, fun _ _ => rfl⟩
  have hop : IsOpenSubspace (spec A) (spec A) := ⟨subset_rfl, fun R' hR' => ⟨A, hA, hR', subset_rfl⟩⟩
  have hinvA : G.IsCoveredByHomogeneousCharts (spec A) := fun R' hR' => ⟨A, hA, hAi, hR', subset_rfl⟩
  have hL := (hI.le_open hop hJA hIsA).2 G hinvA hJiA hIsiA
  have hRin : R ∈ {R' ∈ spec A | J R' ⊆ Is R'} := ⟨hRA, by rw [hJR, hs]⟩
  obtain ⟨A', hA', hA'i, hRA', hA's⟩ := hL R hRin
  refine ⟨A', hA', hA'i, hRA', fun R' hR' => ?_⟩
  obtain ⟨hR'A, hle⟩ := hA's hR'
  refine ⟨hAW hR'A, s, Set.Subset.antisymm hle ?_⟩
  rw [hgen R' hR'A]
  exact spanIn_subset_of_subset_spanIn (Set.singleton_subset_iff.2 (mem_spanIn_of_mem hsS))

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.HomogeneousCubeCharts
