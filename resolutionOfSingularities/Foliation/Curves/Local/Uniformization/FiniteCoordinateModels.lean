import Foliation.Curves.Local.Uniformization.ProjectiveModelNormalisation

universe u

namespace Foliation.Curves.Local.Uniformization

open Statement.RankOne

section Coords

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

noncomputable def coordsWithZero (Y : Finset F) : Fin (Y.card + 1) → F :=
  Fin.cons 0 (fun i => (Y.equivFin.symm i : F))

theorem coordsWithZero_eq_zero_or_mem (Y : Finset F) (i : Fin (Y.card + 1)) : coordsWithZero Y i = 0 ∨ coordsWithZero Y i ∈ Y := by
  refine Fin.cases (Or.inl rfl) (fun j => Or.inr ?_) i
  simp [coordsWithZero]

theorem exists_coordsWithZero_eq (Y : Finset F) {z : F} (hz : z ∈ Y) : ∃ i, coordsWithZero Y i = z :=
  ⟨(Y.equivFin ⟨z, hz⟩).succ, by simp [coordsWithZero]⟩

theorem exists_coordsWithZero_eq_zero (Y : Finset F) : ∃ i, coordsWithZero Y i = 0 := ⟨0, rfl⟩

theorem affinePiece_coordsWithZero (Y : Finset F) (i : Fin (Y.card + 1)) :
    affinePiece k (coordsWithZero Y) i = affinePieceOfSet k (Y : Set F) (coordsWithZero Y i) := by
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨j, rfl⟩
    rcases coordsWithZero_eq_zero_or_mem Y j with h | h
    · simp only; rw [h, zero_div]; exact (affinePieceOfSet k (Y : Set F) _).zero_mem
    · exact div_mem_affinePieceOfSet (Finset.mem_coe.2 h)
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨j, rfl⟩ := exists_coordsWithZero_eq Y (Finset.mem_coe.1 hz)
    exact Algebra.subset_adjoin ⟨j, rfl⟩

theorem isProjectiveModel_coordsWithZero {Y : Finset F} {y0 : F} (hy0 : y0 ∈ Y) (h0 : y0 ≠ 0)
    (hfrac : ∀ f : F, ∃ a ∈ affinePieceOfSet k (Y : Set F) y0, ∃ b ∈ affinePieceOfSet k (Y : Set F) y0, b ≠ 0 ∧
      f = a / b) : IsProjectiveModel k (coordsWithZero Y) := by
  obtain ⟨i0, hi0⟩ := exists_coordsWithZero_eq Y hy0
  refine ⟨⟨i0, by rw [hi0]; exact h0⟩, fun i hi => ?_⟩
  rw [eq_top_iff]
  intro f _
  set E := IntermediateField.adjoin k (Set.range fun j => coordsWithZero Y j / coordsWithZero Y i)
  have hP : affinePieceOfSet k (Y : Set F) y0 ≤ E.toSubalgebra := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨j, rfl⟩ := exists_coordsWithZero_eq Y (Finset.mem_coe.1 hz)
    have e : coordsWithZero Y j / y0 = (coordsWithZero Y j / coordsWithZero Y i) / (coordsWithZero Y i0 / coordsWithZero Y i) := by
      rw [hi0, div_div_div_cancel_right₀ hi]
    show coordsWithZero Y j / y0 ∈ E
    rw [e]
    exact E.div_mem (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩)
      (IntermediateField.subset_adjoin _ _ ⟨i0, rfl⟩)
  obtain ⟨a, ha, b, hb, -, rfl⟩ := hfrac f
  exact E.div_mem (hP ha) (hP hb)

theorem isCentreChartIndex_coordsWithZero_iff {Y : Finset F} {V : Subring F} {i : Fin (Y.card + 1)} :
    IsCentreChartIndex (coordsWithZero Y) V i ↔ coordsWithZero Y i ≠ 0 ∧ ∀ z ∈ Y, z / coordsWithZero Y i ∈ V := by
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun z hz => ?_⟩
    obtain ⟨j, rfl⟩ := exists_coordsWithZero_eq Y hz
    exact h j
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun j => ?_⟩
    rcases coordsWithZero_eq_zero_or_mem Y j with hj | hj
    · rw [hj, zero_div]; exact V.zero_mem
    · exact h _ hj

theorem eq_locAtUnits_of_dominatedBySubring {Y : Finset F} {V : Subring F} {R : Subalgebra k F}
    (hR : IsLocalRingOfModel k (coordsWithZero Y) R) (hD : DominatedBySubring V (R : Set F)) {y : F} (hy : y ∈ Y)
    (h0 : y ≠ 0) (hmin : ∀ z ∈ Y, z / y ∈ V) : R = locAtUnits (affinePieceOfSet k (Y : Set F) y) V := by
  obtain ⟨j, hj, rfl⟩ := exists_eq_locAtUnits_of_dominatedBySubring hR hD
  obtain ⟨i, rfl⟩ := exists_coordsWithZero_eq Y hy
  rw [locAtUnits_affinePiece_eq hj (isCentreChartIndex_coordsWithZero_iff.2 ⟨h0, hmin⟩), affinePiece_coordsWithZero]

theorem locAtUnits_affinePieceOfSet_isLocalRingOfModel {Y : Finset F} (V : ValuationSubring F)
    (hk : ∀ c : k, algebraMap k F c ∈ V) {y : F} (hy : y ∈ Y) (h0 : y ≠ 0)
    (hmin : ∀ z ∈ Y, z / y ∈ V) :
    IsLocalRingOfModel k (coordsWithZero Y) (locAtUnits (affinePieceOfSet k (Y : Set F) y) V.toSubring) := by
  obtain ⟨i, rfl⟩ := exists_coordsWithZero_eq Y hy
  have := locAtUnits_isLocalRingOfModel V hk (isCentreChartIndex_coordsWithZero_iff.2 ⟨h0, hmin⟩)
  rwa [affinePiece_coordsWithZero] at this

theorem exists_centre_coord {Y : Finset F} (V : ValuationSubring F) (hne : ∃ y ∈ Y, y ≠ 0) :
    ∃ y ∈ Y, y ≠ 0 ∧ ∀ z ∈ Y, z / y ∈ V := by
  obtain ⟨y, hy, h0⟩ := hne
  obtain ⟨i0, hi0⟩ := exists_coordsWithZero_eq Y hy
  obtain ⟨i, hi⟩ := exists_isCentreChartIndex V (coordsWithZero Y) ⟨i0, by rw [hi0]; exact h0⟩
  obtain ⟨h0', hmin⟩ := isCentreChartIndex_coordsWithZero_iff.1 hi
  rcases coordsWithZero_eq_zero_or_mem Y i with h | h
  · exact absurd h h0'
  · exact ⟨_, h, h0', hmin⟩

theorem isNormalModel_coordsWithZero {Y : Finset F}
    (hN : ∀ V : ValuationSubring F, (∀ c : k, algebraMap k F c ∈ V) →
      ∃ y ∈ Y, y ≠ 0 ∧ (∀ z ∈ Y, z / y ∈ V) ∧
        (∀ x, IsIntegral (affinePieceOfSet k (Y : Set F) y) x → x ∈ affinePieceOfSet k (Y : Set F) y) ∧
        ∀ f : F, ∃ a ∈ affinePieceOfSet k (Y : Set F) y, ∃ b ∈ affinePieceOfSet k (Y : Set F) y, b ≠ 0 ∧ f = a / b) :
    IsNormalModel k (coordsWithZero Y) := by
  intro R hR
  obtain ⟨V, hk, hD⟩ := exists_valuationSubring_dominatedBySubring hR
  obtain ⟨y, hy, h0, hmin, hic, hfr⟩ := hN V hk
  rw [eq_locAtUnits_of_dominatedBySubring hR hD hy h0 hmin]
  exact isIntegrallyClosed_locAtUnits V.toSubring hic hfr

theorem isGaloisStableModel_coordsWithZero {K : Type*} [Field K] [Algebra K F] {Y : Finset F}
    (toK : (F ≃ₐ[K] F) → (F ≃ₐ[k] F)) (hto : ∀ σ x, toK σ x = σ x)
    (hY : ∀ σ : F ≃ₐ[K] F, ∀ y ∈ Y, σ y ∈ Y) : IsGaloisStableModel k K (coordsWithZero Y) := by
  classical
  intro σ R hR
  have himg : ∀ y ∈ Y, ∃ y' ∈ Y, σ y' = y := by
    have hsub : Y.image σ ⊆ Y := fun z hz => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz; exact hY σ y hy
    have heq := Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_image_of_injective _ σ.injective])
    intro y hy
    rw [← heq] at hy
    obtain ⟨y', hy', e⟩ := Finset.mem_image.1 hy
    exact ⟨y', hy', e⟩
  obtain ⟨R', h1, h2⟩ := exists_image_isLocalRingOfModel (toK σ) (y := coordsWithZero Y)
    (fun j => by
      rcases coordsWithZero_eq_zero_or_mem Y j with h | h
      · refine ⟨0, ?_⟩; rw [h, map_zero]; rfl
      · obtain ⟨j', hj'⟩ := exists_coordsWithZero_eq Y (hY σ _ h)
        exact ⟨j', by rw [hto, hj']⟩)
    (fun j' => by
      rcases coordsWithZero_eq_zero_or_mem Y j' with h | h
      · exact ⟨0, by rw [h, show coordsWithZero Y 0 = 0 from rfl, map_zero]⟩
      · obtain ⟨y', hy', e⟩ := himg _ h
        obtain ⟨j, hj⟩ := exists_coordsWithZero_eq Y hy'
        exact ⟨j, by rw [hto, hj, e]⟩) hR
  refine ⟨R', h1, ?_⟩
  rw [h2]
  ext z
  simp only [Set.mem_image, hto]

end Coords

end Foliation.Curves.Local.Uniformization
