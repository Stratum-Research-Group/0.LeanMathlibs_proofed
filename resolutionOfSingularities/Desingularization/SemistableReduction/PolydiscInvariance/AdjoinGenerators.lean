import Desingularization.SemistableReduction.PolydiscInvariance.CoefficientSubalgebra
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.CoefficientSubalgebra
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.LocalMonomialization
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

noncomputable def generatorsAdjoin (R : Subalgebra k K) (σ : Type) (θ : MvPowerSeries σ K) : Set (MvPowerSeries σ K) :=
  (fun f => (MvPowerSeries.C f : MvPowerSeries σ K)) '' (R : Set K) ∪ Set.range X ∪ {θ}

theorem polynomialSubalgebra_sup_adjoin_eq (R : Subalgebra k K) (θ : MvPowerSeries σ K) :
    polynomialSubalgebra R σ ⊔ Algebra.adjoin k {θ} = Algebra.adjoin k (generatorsAdjoin R σ θ) := by
  simp only [polynomialSubalgebra, generatorsAdjoin, Algebra.adjoin_union]

theorem adjoin_generatorsAdjoin_le_coeffSubalgebra (R : Subalgebra k K) {θ : MvPowerSeries σ K} (hθ : HasCoeffsIn (R : Set K) θ) :
    Algebra.adjoin k (generatorsAdjoin R σ θ) ≤ coeffSubalgebra R σ := by
  rw [← polynomialSubalgebra_sup_adjoin_eq]
  exact sup_le (polynomialSubalgebra_le_coeffSubalgebra R) (Algebra.adjoin_le (Set.singleton_subset_iff.2 hθ))

theorem adjoin_generatorsAdjoin_le_boundedAlgebraicSeriesAlgebra {η : Desingularization.LogRegularModels.SeminormPoint k K} (hR : η.R = ⊤) (R : Subalgebra k K) {θ : MvPowerSeries σ K}
    (hθ : θ ∈ boundedAlgebraicSeriesAlgebra η σ) : Algebra.adjoin k (generatorsAdjoin R σ θ) ≤ boundedAlgebraicSeriesAlgebra η σ := by
  refine Algebra.adjoin_le ?_
  rintro F ((⟨c, -, rfl⟩ | ⟨j, rfl⟩) | rfl)
  · exact C_mem_boundedAlgebraicSeriesAlgebra hR c
  · exact X_mem_boundedAlgebraicSeriesAlgebra hR j
  · exact hθ

theorem rename_mem_adjoin_generatorsAdjoin {n N : ℕ} (e : Fin n ↪ Fin N) {S R : Subalgebra k K} (hSR : S ≤ R)
    {θ F : MvPowerSeries (Fin n) K} (hF : F ∈ polynomialSubalgebra S (Fin n) ⊔ Algebra.adjoin k {θ}) :
    rename e F ∈ Algebra.adjoin k (generatorsAdjoin R (Fin N) (rename e θ)) := by
  rw [polynomialSubalgebra_sup_adjoin_eq] at hF
  have h : (Algebra.adjoin k (generatorsAdjoin S (Fin n) θ)).map (renameAlgHom (k := k) e) ≤
      Algebra.adjoin k (generatorsAdjoin R (Fin N) (rename e θ)) := by
    rw [AlgHom.map_adjoin]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨G, ((⟨c, hc, rfl⟩ | ⟨j, rfl⟩) | rfl), rfl⟩
    · rw [renameAlgHom_apply, rename_C]
      exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨c, hSR hc, rfl⟩))
    · rw [renameAlgHom_apply, rename_X]
      exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨e j, rfl⟩))
    · exact Algebra.subset_adjoin (Or.inr rfl)
  exact h ⟨F, hF, rfl⟩

section
theorem mem_sup_left {A : Type*} [Semiring A] [Algebra k A] {X Y : Subalgebra k A} {x : A} (h : x ∈ X) :
    x ∈ X ⊔ Y :=
  (le_sup_left : X ≤ X ⊔ Y) h
theorem mem_sup_right {A : Type*} [Semiring A] [Algebra k A] {X Y : Subalgebra k A} {x : A} (h : x ∈ Y) :
    x ∈ X ⊔ Y :=
  (le_sup_right : Y ≤ X ⊔ Y) h
variable {Ω : Type u} [NormedField Ω] [Algebra k Ω] {η : Desingularization.LogRegularModels.SeminormPoint k K} {N : ℕ}

theorem map_adjoin_generatorsAdjoin_eq_sup (P : K →ₐ[k] Ω) (a : Fin N → Ω) (ι : boundedAlgebraicSeriesAlgebra η (Fin N) →ₐ[k] Ω) (hι : IsIsometricEvaluation η P a ι)
    (R : Subalgebra k K) (R' : Subalgebra k Ω) (hRR : (R' : Set Ω) = P '' (R : Set K))
    {θ : MvPowerSeries (Fin N) K} (hθ : θ ∈ boundedAlgebraicSeriesAlgebra η (Fin N))
    (hle : Algebra.adjoin k (generatorsAdjoin R (Fin N) θ) ≤ boundedAlgebraicSeriesAlgebra η (Fin N)) :
    (∀ Y (hY : Y ∈ Algebra.adjoin k (generatorsAdjoin R (Fin N) θ)),
      ι ⟨Y, hle hY⟩ ∈ R' ⊔ Algebra.adjoin k (Set.range a) ⊔ Algebra.adjoin k {ι ⟨θ, hθ⟩}) ∧
    (∀ y ∈ R' ⊔ Algebra.adjoin k (Set.range a) ⊔ Algebra.adjoin k {ι ⟨θ, hθ⟩},
      ∃ Y, ∃ hY : Y ∈ Algebra.adjoin k (generatorsAdjoin R (Fin N) θ), ι ⟨Y, hle hY⟩ = y) := by
  constructor
  · intro Y hY
    induction hY using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with (⟨c, hc, rfl⟩ | ⟨j, rfl⟩) | rfl
      · rw [hι.1 c]
        have : P c ∈ (R' : Set Ω) := by rw [hRR]; exact ⟨c, hc, rfl⟩
        exact mem_sup_left (mem_sup_left this)
      · rw [hι.2.1 j]
        exact mem_sup_left (mem_sup_right (Algebra.subset_adjoin ⟨j, rfl⟩))
      · exact mem_sup_right (Algebra.subset_adjoin rfl)
    | algebraMap r =>
      have : (⟨algebraMap k _ r, hle (Subalgebra.algebraMap_mem _ r)⟩ : boundedAlgebraicSeriesAlgebra η (Fin N)) =
          algebraMap k (boundedAlgebraicSeriesAlgebra η (Fin N)) r := rfl
      rw [this, ι.commutes]
      exact Subalgebra.algebraMap_mem _ r
    | add x y hx hy ihx ihy =>
      have : (⟨x + y, hle (add_mem hx hy)⟩ : boundedAlgebraicSeriesAlgebra η (Fin N)) = ⟨x, hle hx⟩ + ⟨y, hle hy⟩ := rfl
      rw [this, map_add]
      exact add_mem ihx ihy
    | mul x y hx hy ihx ihy =>
      have : (⟨x * y, hle (mul_mem hx hy)⟩ : boundedAlgebraicSeriesAlgebra η (Fin N)) = ⟨x, hle hx⟩ * ⟨y, hle hy⟩ := rfl
      rw [this, map_mul]
      exact mul_mem ihx ihy
  · let φ : Algebra.adjoin k (generatorsAdjoin R (Fin N) θ) →ₐ[k] Ω := ι.comp (Subalgebra.inclusion hle)
    have hle' : R' ⊔ Algebra.adjoin k (Set.range a) ⊔ Algebra.adjoin k {ι ⟨θ, hθ⟩} ≤ φ.range := by
      refine sup_le (sup_le ?_ ?_) ?_
      · intro z hz
        have : z ∈ (R' : Set Ω) := hz
        rw [hRR] at this
        obtain ⟨c, hc, rfl⟩ := this
        exact ⟨⟨_, Algebra.subset_adjoin (Or.inl (Or.inl ⟨c, hc, rfl⟩))⟩, hι.1 c _⟩
      · refine Algebra.adjoin_le ?_
        rintro _ ⟨j, rfl⟩
        exact ⟨⟨_, Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩))⟩, hι.2.1 j _⟩
      · refine Algebra.adjoin_le (Set.singleton_subset_iff.2 ?_)
        exact ⟨⟨θ, Algebra.subset_adjoin (Or.inr rfl)⟩, rfl⟩
    intro y hy
    obtain ⟨⟨Y, hY⟩, hYy⟩ := hle' hy
    exact ⟨Y, hY, hYy⟩

end
end Desingularization.SemistableReduction.CubeTranslations.CoefficientSubalgebra
