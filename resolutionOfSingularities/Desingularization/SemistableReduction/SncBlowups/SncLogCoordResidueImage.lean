import Desingularization.SemistableReduction.SncBlowups.ResidueBasisSeparable
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ConsequencesOfCut
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SingularLocusIdeals.ExistsSncLogCoordOfResidue
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {R ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'}

theorem orderEmbOfFin_mem {n : ℕ} (s : Finset (Fin n)) (j : Fin s.card) : s.orderEmbOfFin rfl j ∈ s :=
  Finset.orderEmbOfFin_mem s rfl j

theorem exists_sncLogCoord_residueImage (hS : SncLogCoordProperties k) {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR) (hR : IsEssentiallyFiniteType R) (hsnc : IsSncLogCoord C)
    (hξ : ξ ∈ Desingularization.LogRegularModels.spec R) (hρ : IsResidueMap ξ ρ) (A : Finset (Fin C.r)) (B : Finset (Fin C.c))
    (hcl : closureIdeal ξ R = Desingularization.LogRegularModels.spanIn R ((fun i => (C.e i : K)) '' ↑A ∪ C.y '' ↑B))
    (hAu : ∀ i, i ∉ A → Desingularization.LogRegularModels.IsUnitIn ξ (C.e i)) (π' : Set K') (u : Fin C.r → ξ) (hu : ∀ i, (u i : K) = C.e i)
    (hrad : Desingularization.LogRegularModels.radical (residueImage ρ R) π' = Desingularization.LogRegularModels.radical (residueImage ρ R) {∏ i ∈ Aᶜ, ρ (u i)}) :
    Algebra.trdeg k K = (A.card + B.card : ℕ) + Algebra.trdeg k K' ∧
    ∃ (C' : Desingularization.LogRegularModels.LogCoordinates (residueImage ρ R) π') (σ : Fin C'.r → Fin C.r), IsSncLogCoord C' ∧ Function.Injective σ ∧
      Set.range σ = ↑Aᶜ ∧ ∀ j, (C'.e j : K') = ρ (u (σ j)) := by
  have hRξ : R ≤ ξ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hξ
  have hRl : IsLocalSubalgebra R := isLocal_of_isEssentialPoint hR
  obtain ⟨he, hy, hW, hmax, -⟩ := hS.mem C hR hsnc
  obtain ⟨ξ₀, hξ₀, hcl₀, -, -, htr⟩ := hS.face C hR hsnc A B
  have heq : ξ = ξ₀ := eq_of_closureIdeal_eq hξ hξ₀ (hcl₀.trans hcl.symm)
  subst heq
  have htr' := htr K' ρ hρ
  refine ⟨htr', ?_⟩
  have hdimK := C.dim
  obtain ⟨-, hK'⟩ := le_and_eq_natCast_sub_of_natCast_eq_add (n := C.r + C.c + C.d) (m := A.card + B.card) (x := Algebra.trdeg k K')
    (by rw [← hdimK]; exact htr')
  have hAc : A.card ≤ C.r := by simpa using A.card_le_univ
  have hBc : B.card ≤ C.c := by simpa using B.card_le_univ
  let eR : Fin C.r → R := fun i => ⟨C.e i, (he i).1⟩
  let yR : Fin C.c → R := fun l => ⟨C.y l, (hy l).1⟩
  let WR : Fin C.d → R := fun m => ⟨C.W m, hW m⟩
  have hρe : ∀ i, restrictTo ρ hRξ (eR i) = ρ (u i) := fun i => by
    rw [restrictTo_apply]; congr 1; exact Subtype.ext (hu i).symm
  have hne : ∀ j, ρ (u (Aᶜ.orderEmbOfFin rfl j)) ≠ 0 := fun j =>
    residueMap_ne_zero_of_isUnit hρ _ (by rw [hu]; exact hAu _ (Finset.mem_compl.1 (orderEmbOfFin_mem Aᶜ j)))
  let e' : Fin Aᶜ.card → K'ˣ := fun j => Units.mk0 _ (hne j)
  let y' : Fin Bᶜ.card → K' := fun l => restrictTo ρ hRξ (yR (Bᶜ.orderEmbOfFin rfl l))
  obtain ⟨hresS, hsepS⟩ := isResidueBasis_residueImage_and_separable (ρ := ρ) hRl hρ hRξ WR C.res C.sep
  have hmaxS : Desingularization.LogRegularModels.nonUnits (residueImage ρ R) = Desingularization.LogRegularModels.spanIn (residueImage ρ R) (Set.range (fun j => (e' j : K')) ∪ Set.range y') := by
    apply Set.Subset.antisymm
    · intro z hz
      obtain ⟨g, rfl⟩ := (mem_residueImage_iff hRξ).1 hz.1
      have hg := mem_nonUnits_of_restrictTo_mem_nonUnits hρ hRξ g hz
      rw [hmax] at hg
      have hT : Set.range (fun i => (C.e i : K)) ∪ Set.range C.y ⊆ R := by
        rintro _ (⟨i, rfl⟩ | ⟨l, rfl⟩)
        exacts [(he i).1, (hy l).1]
      refine (restrictedResidueMap_mem_span_of_mem_span (ρ := ρ) hRξ _ hT (Set.range (fun j => (e' j : K')) ∪ Set.range y') ?_ _ hg).2
      · rintro t ht (⟨i, rfl⟩ | ⟨l, rfl⟩)
        · by_cases hi : i ∈ A
          · have hc : (C.e i : K) ∈ closureIdeal ξ R := by
              rw [hcl]; exact Submodule.subset_span (Or.inl ⟨i, hi, rfl⟩)
            have : restrictTo ρ hRξ ⟨C.e i, ht⟩ = 0 := (restrictTo_eq_zero_iff hρ hRξ _).2 ((mem_closureIdeal_iff hRξ).1 hc).2
            rw [this]; exact Submodule.zero_mem _
          · obtain ⟨j, hj⟩ := exists_orderEmbOfFin_eq Aᶜ i (Finset.mem_compl.2 hi)
            apply Submodule.subset_span; left; refine ⟨j, ?_⟩
            show ρ (u (Aᶜ.orderEmbOfFin rfl j)) = _
            rw [hj, ← hρe]
        · by_cases hl : l ∈ B
          · have hc : C.y l ∈ closureIdeal ξ R := by
              rw [hcl]; exact Submodule.subset_span (Or.inr ⟨l, hl, rfl⟩)
            have : restrictTo ρ hRξ ⟨C.y l, ht⟩ = 0 := (restrictTo_eq_zero_iff hρ hRξ _).2 ((mem_closureIdeal_iff hRξ).1 hc).2
            rw [this]; exact Submodule.zero_mem _
          · obtain ⟨j, hj⟩ := exists_orderEmbOfFin_eq Bᶜ l (Finset.mem_compl.2 hl)
            apply Submodule.subset_span; right; refine ⟨j, ?_⟩
            show restrictTo ρ hRξ (yR (Bᶜ.orderEmbOfFin rfl j)) = _
            simp only [yR, hj]
    · apply span_subset_nonunits (isLocal_residueImage hRl hρ hRξ)
      rintro _ (⟨j, rfl⟩ | ⟨l, rfl⟩)
      · show ρ (u (Aᶜ.orderEmbOfFin rfl j)) ∈ _
        rw [← hρe]; exact restrictTo_mem_nonUnits hRl hρ hRξ _ (he _)
      · exact restrictTo_mem_nonUnits hRl hρ hRξ _ (hy _)
  have hdimS : Algebra.trdeg k K' = (Aᶜ.card + Bᶜ.card + C.d : ℕ) := by
    rw [hK', Finset.card_compl, Finset.card_compl, Fintype.card_fin, Fintype.card_fin]
    congr 1; omega
  have hradS : Desingularization.LogRegularModels.radical (residueImage ρ R) π' = Desingularization.LogRegularModels.radical (residueImage ρ R) {∏ j, (e' j : K')} := by
    rw [hrad]; congr 2
    simp only [e', Units.val_mk0]
    rw [prod_orderEmbOfFin Aᶜ (fun i => ρ (u i))]
  obtain ⟨C', hC', h1, h2, hCe, -⟩ := exists_isSncLogCoord_of_regularParameters (R := residueImage ρ R) e' y' (fun m => restrictTo ρ hRξ (WR m)) hmaxS hresS hsepS
    hdimS hradS
  refine ⟨C', fun j => Aᶜ.orderEmbOfFin rfl (Fin.cast h1 j), hC', ?_, ?_, ?_⟩
  · intro a b hab
    exact Fin.cast_injective h1 ((Aᶜ.orderEmbOfFin rfl).injective hab)
  · ext i; constructor
    · rintro ⟨j, rfl⟩; exact orderEmbOfFin_mem Aᶜ _
    · intro hi
      obtain ⟨j, hj⟩ := exists_orderEmbOfFin_eq Aᶜ i hi
      exact ⟨Fin.cast h1.symm j, by simp [hj]⟩
  · intro j; rw [hCe j]; rfl
end Desingularization.SemistableReduction.SingularLocusIdeals.ConsequencesOfCut
