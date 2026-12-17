import Desingularization.SemistableReduction.LevelModels.RationalCones.Tropicalization
import Desingularization.SemistableReduction.StrictSemistability.KnudsenMumfordWaterman
open scoped BigOperators
namespace Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.CommutativeAlgebraAndCones.RationalCones Desingularization.SemistableReduction.KnudsenMumfordWaterman
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

open Classical in
noncomputable def faceGenerators {V : Desingularization.LogRegularModels.Model k K} {π : Desingularization.LogRegularModels.IdealSheaf k K} {η : Subalgebra k K} [Fintype (components V π η)] {r : ℕ}
    (w : components V π η → Fin r → ℤ) (η' : Subalgebra k K) : Finset (Fin r → ℤ) :=
  (Finset.univ.filter (fun ξ : components V π η => η' ≤ ξ.1)).image w

theorem mem_faceGenerators {V : Desingularization.LogRegularModels.Model k K} {π : Desingularization.LogRegularModels.IdealSheaf k K} {η : Subalgebra k K} [Fintype (components V π η)] {r : ℕ}
    (w : components V π η → Fin r → ℤ) (η' : Subalgebra k K) (v : Fin r → ℤ) :
    v ∈ faceGenerators w η' ↔ ∃ ξ : components V π η, η' ≤ ξ.1 ∧ w ξ = v := by
  classical
  simp only [faceGenerators, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

theorem isFaceOf_faceGenerators (hT : LocalToricStructure k) {X : Desingularization.LogRegularModels.Model k K} {π₀ : Desingularization.LogRegularModels.IdealSheaf k K} {V : Desingularization.LogRegularModels.Model k K} (hG : IsGoodModelOver X π₀ V)
    {η η' : Subalgebra k K} (hη : η ∈ V) (hη' : η' ∈ V) (hle : η ≤ η')
    [Fintype (components V (Desingularization.LogRegularModels.pullback X π₀) η)] {r : ℕ} (ev : K → ((Fin r → ℤ) →+ ℤ))
    (w : components V (Desingularization.LogRegularModels.pullback X π₀) η → Fin r → ℤ)
    (h1 : ∀ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) η, ∀ ξ, ev m (w ξ) = ord (Desingularization.LogRegularModels.pullback X π₀) ξ.1 m)
    (h4 : ∀ φ, (∀ ξ, 0 ≤ φ (w ξ)) ↔ ∃ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) η, ev m = φ) :
    IsFaceOf (faceGenerators w η') (Finset.univ.image w) := by
  classical
  obtain ⟨⟨m, hm, -, hz⟩, -⟩ := hT.gen K X π₀ V hG η hη η' hη' hle
  refine ⟨ev m, ?_, ?_⟩
  · intro v hv
    obtain ⟨ξ, -, rfl⟩ := Finset.mem_image.1 hv
    exact (h4 (ev m)).2 ⟨m, hm, rfl⟩ ξ
  · intro v
    rw [mem_faceGenerators, Finset.mem_image]
    constructor
    · rintro ⟨ξ, hξ, rfl⟩
      exact ⟨⟨ξ, Finset.mem_univ _, rfl⟩, by rw [h1 m hm ξ]; exact (hz ξ.1 ξ.2).1 hξ⟩
    · rintro ⟨⟨ξ, -, rfl⟩, h0⟩
      exact ⟨ξ, (hz ξ.1 ξ.2).2 (by rw [← h1 m hm ξ]; exact h0), rfl⟩

theorem exists_isStratumPoint_faceGenerators_eq_of_isFaceOf (hT : LocalToricStructure k) {X : Desingularization.LogRegularModels.Model k K} {π₀ : Desingularization.LogRegularModels.IdealSheaf k K} {V : Desingularization.LogRegularModels.Model k K} (hG : IsGoodModelOver X π₀ V)
    {η : Subalgebra k K} (hη : η ∈ V)
    [Fintype (components V (Desingularization.LogRegularModels.pullback X π₀) η)] {r : ℕ} (ev : K → ((Fin r → ℤ) →+ ℤ))
    (w : components V (Desingularization.LogRegularModels.pullback X π₀) η → Fin r → ℤ)
    (h1 : ∀ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) η, ∀ ξ, ev m (w ξ) = ord (Desingularization.LogRegularModels.pullback X π₀) ξ.1 m)
    (h4 : ∀ φ, (∀ ξ, 0 ≤ φ (w ξ)) ↔ ∃ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) η, ev m = φ)
    (F : Finset (Fin r → ℤ)) (hF : IsFaceOf F (Finset.univ.image w)) :
    ∃ η' ∈ V, η ≤ η' ∧ IsStratumPoint (Desingularization.LogRegularModels.pullback X π₀) η' ∧ faceGenerators w η' = F := by
  classical
  obtain ⟨u, hu0, huF⟩ := hF
  obtain ⟨m, hm, hmu⟩ := (h4 u).1 fun ξ => hu0 _ (Finset.mem_image_of_mem w (Finset.mem_univ ξ))
  obtain ⟨η', hη', hle, hs, -, hz⟩ := hT.face K X π₀ V hG η hη m hm
  refine ⟨η', hη', hle, hs, ?_⟩
  ext v
  rw [huF v, mem_faceGenerators, Finset.mem_image]
  constructor
  · rintro ⟨ξ, hξ, rfl⟩
    exact ⟨⟨ξ, Finset.mem_univ _, rfl⟩, by rw [← hmu, h1 m hm ξ]; exact (hz ξ.1 ξ.2).1 hξ⟩
  · rintro ⟨⟨ξ, -, rfl⟩, h0⟩
    exact ⟨ξ, (hz ξ.1 ξ.2).2 (by rw [← h1 m hm ξ, hmu]; exact h0), rfl⟩

theorem components_subset_of_faceGenerators_subset (hT : LocalToricStructure k) {X : Desingularization.LogRegularModels.Model k K} {π₀ : Desingularization.LogRegularModels.IdealSheaf k K} {V : Desingularization.LogRegularModels.Model k K} (hG : IsGoodModelOver X π₀ V)
    {η η' η'' : Subalgebra k K} (hη : η ∈ V) (hη'' : η'' ∈ V) (hle' : η ≤ η') (hle'' : η ≤ η'')
    [Fintype (components V (Desingularization.LogRegularModels.pullback X π₀) η)] {r : ℕ} (ev : K → ((Fin r → ℤ) →+ ℤ))
    (w : components V (Desingularization.LogRegularModels.pullback X π₀) η → Fin r → ℤ)
    (h1 : ∀ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) η, ∀ ξ, ev m (w ξ) = ord (Desingularization.LogRegularModels.pullback X π₀) ξ.1 m)
    (he : faceGenerators w η' ⊆ faceGenerators w η'') : components V (Desingularization.LogRegularModels.pullback X π₀) η' ⊆ components V (Desingularization.LogRegularModels.pullback X π₀) η'' := by
  obtain ⟨⟨m, hm, -, hz⟩, -⟩ := hT.gen K X π₀ V hG η hη η'' hη'' hle''
  intro ξ hξ
  have hξη : ξ ∈ components V (Desingularization.LogRegularModels.pullback X π₀) η := ⟨hξ.1, le_trans hle' hξ.2.1, hξ.2.2⟩
  obtain ⟨ξ', hξ', hw⟩ := (mem_faceGenerators w η'' _).1 (he ((mem_faceGenerators w η' _).2 ⟨⟨ξ, hξη⟩, hξ.2.1, rfl⟩))
  have h0 : ord (Desingularization.LogRegularModels.pullback X π₀) ξ m = 0 := by
    have := h1 m hm ⟨ξ, hξη⟩
    rw [← hw, h1 m hm ξ'] at this
    rw [← this]; exact (hz ξ'.1 ξ'.2).1 hξ'
  exact ⟨hξ.1, (hz ξ hξη).2 h0, hξ.2.2⟩

theorem eq_of_faceGenerators_eq (hT : LocalToricStructure k) {X : Desingularization.LogRegularModels.Model k K} {π₀ : Desingularization.LogRegularModels.IdealSheaf k K} {V : Desingularization.LogRegularModels.Model k K} (hG : IsGoodModelOver X π₀ V)
    {η η' η'' : Subalgebra k K} (hη : η ∈ V) (hη' : η' ∈ V) (hη'' : η'' ∈ V) (hle' : η ≤ η') (hle'' : η ≤ η'')
    (hs' : IsStratumPoint (Desingularization.LogRegularModels.pullback X π₀) η') (hs'' : IsStratumPoint (Desingularization.LogRegularModels.pullback X π₀) η'')
    [Fintype (components V (Desingularization.LogRegularModels.pullback X π₀) η)] {r : ℕ} (ev : K → ((Fin r → ℤ) →+ ℤ))
    (w : components V (Desingularization.LogRegularModels.pullback X π₀) η → Fin r → ℤ)
    (h1 : ∀ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) η, ∀ ξ, ev m (w ξ) = ord (Desingularization.LogRegularModels.pullback X π₀) ξ.1 m)
    (he : faceGenerators w η' = faceGenerators w η'') : η' = η'' :=
  hT.uniq K X π₀ V hG η hη η' hη' η'' hη'' hle' hle'' hs' hs''
    (Set.Subset.antisymm (components_subset_of_faceGenerators_subset hT hG hη hη'' hle' hle'' ev w h1 he.le)
      (components_subset_of_faceGenerators_subset hT hG hη hη' hle'' hle' ev w h1 he.ge))

theorem faceGenerators_eq_image {V : Desingularization.LogRegularModels.Model k K} {π : Desingularization.LogRegularModels.IdealSheaf k K} {η η' : Subalgebra k K} (hle : η ≤ η')
    [Fintype (components V π η)] [Fintype (components V π η')] {r : ℕ} (w : components V π η → Fin r → ℤ) :
    faceGenerators w η' = Finset.univ.image
      (fun ξ : components V π η' => w ⟨ξ.1, ξ.2.1, le_trans hle ξ.2.2.1, ξ.2.2.2⟩) := by
  classical
  ext v
  rw [mem_faceGenerators, Finset.mem_image]
  constructor
  · rintro ⟨ξ, hξ, rfl⟩
    exact ⟨⟨ξ.1, ξ.2.1, hξ, ξ.2.2.2⟩, Finset.mem_univ _, rfl⟩
  · rintro ⟨ξ, -, rfl⟩
    exact ⟨_, ξ.2.2.1, rfl⟩

end

end Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata
