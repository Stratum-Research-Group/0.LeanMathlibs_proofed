import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ToricVerticalPoints.OrdTropicalization
import Desingularization.SemistableReduction.StrictSemistability.KnudsenMumfordWaterman
open scoped BigOperators
namespace Desingularization.SemistableReduction.CellComplexes.StrataCells
open Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata Desingularization.SemistableReduction.KnudsenMumfordWaterman
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

open Classical in
noncomputable def cellFaceGenerators {V : ModelSpace vk K} {π : IdealSheaf vk K} {η : Subalgebra vk.integer K} [Fintype (componentsThrough V π η)] {r : ℕ}
    (w : componentsThrough V π η → Fin r → ℤ) (η' : Subalgebra vk.integer K) : Finset (Fin r → ℤ) :=
  (Finset.univ.filter (fun ξ : componentsThrough V π η => η' ≤ ξ.1)).image w

theorem mem_cellFaceGenerators {V : ModelSpace vk K} {π : IdealSheaf vk K} {η : Subalgebra vk.integer K} [Fintype (componentsThrough V π η)] {r : ℕ}
    (w : componentsThrough V π η → Fin r → ℤ) (η' : Subalgebra vk.integer K) (v : Fin r → ℤ) :
    v ∈ cellFaceGenerators w η' ↔ ∃ ξ : componentsThrough V π η, η' ≤ ξ.1 ∧ w ξ = v := by
  classical
  simp only [cellFaceGenerators, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

theorem isFaceOf_cellFaceGenerators (hT : PullbackMonomialsLocallyToric vk) {X : ModelSpace vk K} {π₀ : IdealSheaf vk K} {V : ModelSpace vk K} (hG : IsGoodAtVerticalPoints X π₀ V)
    {η η' : Subalgebra vk.integer K} (hη : η ∈ V) (hη' : η' ∈ V) (hle : η ≤ η')
    [Fintype (componentsThrough V (pullback X π₀) η)] {r : ℕ} (ev : K → ((Fin r → ℤ) →+ ℤ))
    (w : componentsThrough V (pullback X π₀) η → Fin r → ℤ)
    (h1 : ∀ m ∈ monomials (pullback X π₀) η, ∀ ξ, ev m (w ξ) = ord (pullback X π₀) ξ.1 m)
    (h4 : ∀ φ, (∀ ξ, 0 ≤ φ (w ξ)) ↔ ∃ m ∈ monomials (pullback X π₀) η, ev m = φ) :
    IsFaceOf (cellFaceGenerators w η') (Finset.univ.image w) := by
  classical
  obtain ⟨⟨m, hm, -, hz⟩, -⟩ := hT.gen K X π₀ V hG η hη η' hη' hle
  refine ⟨ev m, ?_, ?_⟩
  · intro v hv
    obtain ⟨ξ, -, rfl⟩ := Finset.mem_image.1 hv
    exact (h4 (ev m)).2 ⟨m, hm, rfl⟩ ξ
  · intro v
    rw [mem_cellFaceGenerators, Finset.mem_image]
    constructor
    · rintro ⟨ξ, hξ, rfl⟩
      exact ⟨⟨ξ, Finset.mem_univ _, rfl⟩, by rw [h1 m hm ξ]; exact (hz ξ.1 ξ.2).1 hξ⟩
    · rintro ⟨⟨ξ, -, rfl⟩, h0⟩
      exact ⟨ξ, (hz ξ.1 ξ.2).2 (by rw [← h1 m hm ξ]; exact h0), rfl⟩

theorem exists_isStratum_cellFaceGenerators_eq_of_isFaceOf (hT : PullbackMonomialsLocallyToric vk) {X : ModelSpace vk K} {π₀ : IdealSheaf vk K} {V : ModelSpace vk K} (hG : IsGoodAtVerticalPoints X π₀ V)
    {η : Subalgebra vk.integer K} (hη : η ∈ V)
    [Fintype (componentsThrough V (pullback X π₀) η)] {r : ℕ} (ev : K → ((Fin r → ℤ) →+ ℤ))
    (w : componentsThrough V (pullback X π₀) η → Fin r → ℤ)
    (h1 : ∀ m ∈ monomials (pullback X π₀) η, ∀ ξ, ev m (w ξ) = ord (pullback X π₀) ξ.1 m)
    (h4 : ∀ φ, (∀ ξ, 0 ≤ φ (w ξ)) ↔ ∃ m ∈ monomials (pullback X π₀) η, ev m = φ)
    (F : Finset (Fin r → ℤ)) (hne : F.Nonempty) (hF : IsFaceOf F (Finset.univ.image w)) :
    ∃ η' ∈ V, η ≤ η' ∧ IsStratum (pullback X π₀) η' ∧ cellFaceGenerators w η' = F := by
  classical
  obtain ⟨u, hu0, huF⟩ := hF
  obtain ⟨m, hm, hmu⟩ := (h4 u).1 fun ξ => hu0 _ (Finset.mem_image_of_mem w (Finset.mem_univ ξ))
  have hex : ∃ ξ ∈ componentsThrough V (pullback X π₀) η, ord (pullback X π₀) ξ m = 0 := by
    obtain ⟨v₀, hv₀⟩ := hne
    obtain ⟨hv₁, hv₂⟩ := (huF v₀).1 hv₀
    obtain ⟨ξ, -, rfl⟩ := Finset.mem_image.1 hv₁
    exact ⟨ξ.1, ξ.2, by rw [← h1 m hm ξ, hmu]; exact hv₂⟩
  obtain ⟨η', hη', hle, hs, -, hz⟩ := hT.face K X π₀ V hG η hη m hm hex
  refine ⟨η', hη', hle, hs, ?_⟩
  ext v
  rw [huF v, mem_cellFaceGenerators, Finset.mem_image]
  constructor
  · rintro ⟨ξ, hξ, rfl⟩
    exact ⟨⟨ξ, Finset.mem_univ _, rfl⟩, by rw [← hmu, h1 m hm ξ]; exact (hz ξ.1 ξ.2).1 hξ⟩
  · rintro ⟨⟨ξ, -, rfl⟩, h0⟩
    exact ⟨ξ, (hz ξ.1 ξ.2).2 (by rw [← h1 m hm ξ, hmu]; exact h0), rfl⟩

theorem componentsThrough_subset_of_cellFaceGenerators_subset (hT : PullbackMonomialsLocallyToric vk) {X : ModelSpace vk K} {π₀ : IdealSheaf vk K} {V : ModelSpace vk K} (hG : IsGoodAtVerticalPoints X π₀ V)
    {η η' η'' : Subalgebra vk.integer K} (hη : η ∈ V) (hη'' : η'' ∈ V) (hle' : η ≤ η') (hle'' : η ≤ η'')
    [Fintype (componentsThrough V (pullback X π₀) η)] {r : ℕ} (ev : K → ((Fin r → ℤ) →+ ℤ))
    (w : componentsThrough V (pullback X π₀) η → Fin r → ℤ)
    (h1 : ∀ m ∈ monomials (pullback X π₀) η, ∀ ξ, ev m (w ξ) = ord (pullback X π₀) ξ.1 m)
    (he : cellFaceGenerators w η' ⊆ cellFaceGenerators w η'') : componentsThrough V (pullback X π₀) η' ⊆ componentsThrough V (pullback X π₀) η'' := by
  obtain ⟨⟨m, hm, -, hz⟩, -⟩ := hT.gen K X π₀ V hG η hη η'' hη'' hle''
  intro ξ hξ
  have hξη : ξ ∈ componentsThrough V (pullback X π₀) η := ⟨hξ.1, le_trans hle' hξ.2.1, hξ.2.2⟩
  obtain ⟨ξ', hξ', hw⟩ := (mem_cellFaceGenerators w η'' _).1 (he ((mem_cellFaceGenerators w η' _).2 ⟨⟨ξ, hξη⟩, hξ.2.1, rfl⟩))
  have h0 : ord (pullback X π₀) ξ m = 0 := by
    have := h1 m hm ⟨ξ, hξη⟩
    rw [← hw, h1 m hm ξ'] at this
    rw [← this]; exact (hz ξ'.1 ξ'.2).1 hξ'
  exact ⟨hξ.1, (hz ξ hξη).2 h0, hξ.2.2⟩

theorem eq_of_cellFaceGenerators_eq (hT : PullbackMonomialsLocallyToric vk) {X : ModelSpace vk K} {π₀ : IdealSheaf vk K} {V : ModelSpace vk K} (hG : IsGoodAtVerticalPoints X π₀ V)
    {η η' η'' : Subalgebra vk.integer K} (hη : η ∈ V) (hη' : η' ∈ V) (hη'' : η'' ∈ V) (hle' : η ≤ η') (hle'' : η ≤ η'')
    (hs' : IsStratum (pullback X π₀) η') (hs'' : IsStratum (pullback X π₀) η'')
    [Fintype (componentsThrough V (pullback X π₀) η)] {r : ℕ} (ev : K → ((Fin r → ℤ) →+ ℤ))
    (w : componentsThrough V (pullback X π₀) η → Fin r → ℤ)
    (h1 : ∀ m ∈ monomials (pullback X π₀) η, ∀ ξ, ev m (w ξ) = ord (pullback X π₀) ξ.1 m)
    (he : cellFaceGenerators w η' = cellFaceGenerators w η'') : η' = η'' :=
  hT.uniq K X π₀ V hG η hη η' hη' η'' hη'' hle' hle'' hs' hs''
    (Set.Subset.antisymm (componentsThrough_subset_of_cellFaceGenerators_subset hT hG hη hη'' hle' hle'' ev w h1 he.le)
      (componentsThrough_subset_of_cellFaceGenerators_subset hT hG hη hη' hle'' hle' ev w h1 he.ge))

theorem cellFaceGenerators_eq_image {V : ModelSpace vk K} {π : IdealSheaf vk K} {η η' : Subalgebra vk.integer K} (hle : η ≤ η')
    [Fintype (componentsThrough V π η)] [Fintype (componentsThrough V π η')] {r : ℕ} (w : componentsThrough V π η → Fin r → ℤ) :
    cellFaceGenerators w η' = Finset.univ.image
      (fun ξ : componentsThrough V π η' => w ⟨ξ.1, ξ.2.1, le_trans hle ξ.2.2.1, ξ.2.2.2⟩) := by
  classical
  ext v
  rw [mem_cellFaceGenerators, Finset.mem_image]
  constructor
  · rintro ⟨ξ, hξ, rfl⟩
    exact ⟨⟨ξ.1, ξ.2.1, hξ, ξ.2.2.2⟩, Finset.mem_univ _, rfl⟩
  · rintro ⟨ξ, -, rfl⟩
    exact ⟨_, ξ.2.2.1, rfl⟩

end

end Desingularization.SemistableReduction.CellComplexes.StrataCells
