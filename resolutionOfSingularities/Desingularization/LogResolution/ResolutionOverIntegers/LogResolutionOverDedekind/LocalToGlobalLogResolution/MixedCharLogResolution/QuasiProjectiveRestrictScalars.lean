import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FiniteLocalBaseChange
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.FiniteBaseChange

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

namespace SegreEmbedding

open Classical

variable {Λ Λ'' K : Type u} [CommRing Λ] [CommRing Λ''] [Field K] [Algebra Λ K] [Algebra Λ'' Λ] [Algebra Λ'' K]
  [IsScalarTower Λ'' Λ K]

noncomputable def moduleGeneratorsWithOne (g : Finset Λ) : Finset K :=
  insert 1 ((g.image (algebraMap Λ K)).filter (· ≠ 0))

theorem one_mem_moduleGeneratorsWithOne (g : Finset Λ) : (1 : K) ∈ moduleGeneratorsWithOne (K := K) g := Finset.mem_insert_self _ _

theorem ne_zero_of_mem_moduleGeneratorsWithOne {g : Finset Λ} {t : K} (ht : t ∈ moduleGeneratorsWithOne g) : t ≠ 0 := by
  simp only [moduleGeneratorsWithOne, Finset.mem_insert, Finset.mem_filter, Finset.mem_image] at ht
  rcases ht with rfl | ⟨_, h⟩
  · exact one_ne_zero
  · exact h

theorem eq_one_or_exists_algebraMap_of_mem_moduleGeneratorsWithOne {g : Finset Λ} {t : K} (ht : t ∈ moduleGeneratorsWithOne g) : t = 1 ∨ ∃ c : Λ, algebraMap Λ K c = t := by
  simp only [moduleGeneratorsWithOne, Finset.mem_insert, Finset.mem_filter, Finset.mem_image] at ht
  rcases ht with rfl | ⟨⟨c, -, rfl⟩, -⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨c, rfl⟩

theorem algebraMap_mem_moduleGeneratorsWithOne {g : Finset Λ} {b : Λ} (hb : b ∈ g) (h0 : algebraMap Λ K b ≠ 0) :
    algebraMap Λ K b ∈ moduleGeneratorsWithOne g := by
  simp only [moduleGeneratorsWithOne, Finset.mem_insert, Finset.mem_filter, Finset.mem_image]
  exact Or.inr ⟨⟨b, hb, rfl⟩, h0⟩

theorem card_fin_prod_generators (g : Finset Λ) (N : ℕ) :
    Fintype.card (Fin (N + 1) × {x // x ∈ moduleGeneratorsWithOne (K := K) g}) = ((N + 1) * (moduleGeneratorsWithOne (K := K) g).card - 1) + 1 := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
  have h1 : 0 < (moduleGeneratorsWithOne (K := K) g).card := Finset.card_pos.2 ⟨1, one_mem_moduleGeneratorsWithOne g⟩
  have h2 : 0 < (N + 1) * (moduleGeneratorsWithOne (K := K) g).card := Nat.mul_pos (Nat.succ_pos _) h1
  omega

noncomputable def segreIndexEquiv (g : Finset Λ) (N : ℕ) :
    Fin (N + 1) × {x // x ∈ moduleGeneratorsWithOne (K := K) g} ≃ Fin ((N + 1) * (moduleGeneratorsWithOne (K := K) g).card - 1 + 1) :=
  Fintype.equivFinOfCardEq (card_fin_prod_generators g N)

noncomputable def segreCoordinates (g : Finset Λ) (N : ℕ) (s : Fin (N + 1) → K) :
    Fin ((N + 1) * (moduleGeneratorsWithOne (K := K) g).card - 1 + 1) → K :=
  fun j => s ((segreIndexEquiv g N).symm j).1 * (((segreIndexEquiv g N).symm j).2 : K)

theorem segreCoordinates_ne_zero (g : Finset Λ) (N : ℕ) (s : Fin (N + 1) → K) (hs : ∀ a, s a ≠ 0) (j) : segreCoordinates g N s j ≠ 0 :=
  mul_ne_zero (hs _) (ne_zero_of_mem_moduleGeneratorsWithOne ((segreIndexEquiv g N).symm j).2.2)

theorem segreCoordinates_segreIndexEquiv (g : Finset Λ) (N : ℕ) (s : Fin (N + 1) → K) (b : Fin (N + 1)) (t : {x // x ∈ moduleGeneratorsWithOne (K := K) g}) :
    segreCoordinates g N s (segreIndexEquiv g N (b, t)) = s b * (t : K) := by
  simp only [segreCoordinates, Equiv.symm_apply_apply]

theorem projectiveChart_segreCoordinates_eq {g : Finset Λ}
    (hfin : ∀ c : Λ, algebraMap Λ K c ∈ Submodule.span Λ'' ((fun b => algebraMap Λ K b) '' (g : Set Λ)))
    {N : ℕ} (s : Fin (N + 1) → K) (hs : ∀ a, s a ≠ 0) (a : Fin (N + 1)) :
    projectiveChart (k := Λ'') (segreCoordinates g N s) (segreIndexEquiv g N (a, ⟨1, one_mem_moduleGeneratorsWithOne g⟩)) = restrictSubalgebra (Λ'' := Λ'') (projectiveChart (k := Λ) s a) := by
  apply le_antisymm
  · unfold projectiveChart
    refine Algebra.adjoin_le ?_
    rintro _ ⟨j, rfl⟩
    obtain ⟨⟨b, t⟩, rfl⟩ := (segreIndexEquiv g N).surjective j
    simp only [segreCoordinates_segreIndexEquiv]
    rw [mul_one, mul_div_right_comm]
    show s b / s a * (t : K) ∈ Algebra.adjoin Λ (Set.range fun i => s i / s a)
    refine Subalgebra.mul_mem _ (Algebra.subset_adjoin ⟨b, rfl⟩) ?_
    rcases eq_one_or_exists_algebraMap_of_mem_moduleGeneratorsWithOne t.2 with h | ⟨c, h⟩
    · rw [h]; exact Subalgebra.one_mem _
    · rw [← h]; exact Subalgebra.algebraMap_mem _ c
  · intro x hx
    rw [Subalgebra.mem_restrictScalars] at hx
    set B'' := projectiveChart (k := Λ'') (segreCoordinates g N s) (segreIndexEquiv g N (a, ⟨1, one_mem_moduleGeneratorsWithOne g⟩)) with hB''
    have hgen : ∀ (b : Fin (N + 1)) (t : {x // x ∈ moduleGeneratorsWithOne (K := K) g}), s b * (t : K) / s a ∈ B'' := by
      intro b t
      have : s b * (t : K) / s a =
          segreCoordinates g N s (segreIndexEquiv g N (b, t)) / segreCoordinates g N s (segreIndexEquiv g N (a, ⟨1, one_mem_moduleGeneratorsWithOne g⟩)) := by
        simp only [segreCoordinates_segreIndexEquiv, mul_one]
      rw [this]
      exact Algebra.subset_adjoin ⟨_, rfl⟩
    have hΛ : ∀ c : Λ, algebraMap Λ K c ∈ B'' := by
      intro c
      have hle : Submodule.span Λ'' ((fun b => algebraMap Λ K b) '' (g : Set Λ)) ≤ Subalgebra.toSubmodule B'' := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨b, hb, rfl⟩
        by_cases h0 : algebraMap Λ K b = 0
        · show algebraMap Λ K b ∈ B''
          rw [h0]; exact Subalgebra.zero_mem _
        · have h1 := hgen a ⟨_, algebraMap_mem_moduleGeneratorsWithOne hb h0⟩
          rwa [mul_div_right_comm, div_self (hs a), one_mul] at h1
      exact hle (hfin c)
    let B : Subalgebra Λ K := { B''.toSubsemiring with algebraMap_mem' := hΛ }
    have hle : Algebra.adjoin Λ (Set.range fun i => s i / s a) ≤ B := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨b, rfl⟩
      have h1 := hgen b ⟨1, one_mem_moduleGeneratorsWithOne g⟩
      rw [mul_one] at h1
      exact h1
    exact hle hx

end SegreEmbedding

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.FiniteBaseChange.SegreEmbedding in
theorem quasiProjectiveRestrictScalars_of_chartsRestrictScalars (hC : ChartsRestrictScalars.{u}) (_hS : SpaceNotionsRestrictScalars.{u}) : QuasiProjectiveRestrictScalars.{u} := by
  intro Λ Λ'' K _ _ _ _ _ _ _ hB X _hX hQP
  obtain ⟨g, hg⟩ := hB.fin
  obtain ⟨N, s, hs, hsub, hopen⟩ := hQP
  obtain ⟨-, -, hch, hspec, -⟩ := hC Λ Λ'' K hB
  refine ⟨_, segreCoordinates g N s, segreCoordinates_ne_zero g N s hs, ?_, ?_⟩
  · intro R'' hR''
    obtain ⟨R, hR, rfl⟩ := hR''
    have ha := hsub hR
    simp only [projectiveClosure, Set.mem_iUnion] at ha
    obtain ⟨a, ha⟩ := ha
    simp only [projectiveClosure, Set.mem_iUnion]
    refine ⟨segreIndexEquiv g N (a, ⟨1, one_mem_moduleGeneratorsWithOne g⟩), ?_⟩
    rw [projectiveChart_segreCoordinates_eq hg s hs a, hspec]
    exact ⟨R, ha, rfl⟩
  · intro R'' hR''
    obtain ⟨R, hR, rfl⟩ := hR''
    obtain ⟨A, hA, hRA, hAX⟩ := hopen R hR
    refine ⟨restrictSubalgebra A, (hch A).1 hA, ?_, ?_⟩
    · rw [hspec]; exact ⟨R, hRA, rfl⟩
    · rw [hspec]; exact Set.image_mono hAX

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.FiniteBaseChange
