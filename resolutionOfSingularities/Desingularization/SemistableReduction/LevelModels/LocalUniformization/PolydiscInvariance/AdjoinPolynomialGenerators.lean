import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CoeffSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CoeffSubalgebra
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}

def polyAdjoinGenerators (R : Subalgebra vk.integer K) (σ : Type) (θ : MvPowerSeries σ K) : Set (MvPowerSeries σ K) :=
  (fun f => (MvPowerSeries.C f : MvPowerSeries σ K)) '' (R : Set K) ∪ Set.range X ∪ {θ}

theorem polynomialSubalgebra_sup_adjoin_eq (R : Subalgebra vk.integer K) (θ : MvPowerSeries σ K) :
    polynomialSubalgebra R σ ⊔ Algebra.adjoin vk.integer {θ} = Algebra.adjoin vk.integer (polyAdjoinGenerators R σ θ) := by
  simp only [polynomialSubalgebra, polyAdjoinGenerators, Algebra.adjoin_union]

theorem adjoin_polyAdjoinGenerators_le_coeffSubalgebra (R : Subalgebra vk.integer K) {θ : MvPowerSeries σ K} (hθ : HasCoeffsIn (R : Set K) θ) :
    Algebra.adjoin vk.integer (polyAdjoinGenerators R σ θ) ≤ coeffSubalgebra R σ := by
  rw [← polynomialSubalgebra_sup_adjoin_eq]
  exact sup_le (polynomialSubalgebra_le_coeffSubalgebra R) (Algebra.adjoin_le (Set.singleton_subset_iff.2 hθ))

theorem adjoin_polyAdjoinGenerators_le_boundedAlgebraicSeriesAlgebra {η : SeminormPoint vk K} (hR : η.R = ⊤) (R : Subalgebra vk.integer K) {θ : MvPowerSeries σ K}
    (hθ : θ ∈ boundedAlgebraicSeriesAlgebra η σ) : ∀ ⦃F : MvPowerSeries σ K⦄, F ∈ Algebra.adjoin vk.integer (polyAdjoinGenerators R σ θ) → F ∈ boundedAlgebraicSeriesAlgebra η σ := by
  have h : Algebra.adjoin vk.integer (polyAdjoinGenerators R σ θ) ≤ (boundedAlgebraicSeriesAlgebra η σ).restrictScalars vk.integer := by
    refine Algebra.adjoin_le ?_
    rintro F ((⟨c, -, rfl⟩ | ⟨j, rfl⟩) | rfl)
    · exact C_mem_boundedAlgebraicSeriesAlgebra hR c
    · exact X_mem_boundedAlgebraicSeriesAlgebra hR j
    · exact hθ
  exact fun F hF => (Subalgebra.mem_restrictScalars vk.integer).1 (h hF)

theorem rename_mem_adjoin_polyAdjoinGenerators {n N : ℕ} (e : Fin n ↪ Fin N) {S R : Subalgebra vk.integer K} (hSR : S ≤ R)
    {θ F : MvPowerSeries (Fin n) K} (hF : F ∈ polynomialSubalgebra S (Fin n) ⊔ Algebra.adjoin vk.integer {θ}) :
    rename e F ∈ Algebra.adjoin vk.integer (polyAdjoinGenerators R (Fin N) (rename e θ)) := by
  rw [polynomialSubalgebra_sup_adjoin_eq] at hF
  have h : (Algebra.adjoin vk.integer (polyAdjoinGenerators S (Fin n) θ)).map ((renameAlgHom (k := k) e).restrictScalars vk.integer) ≤ Algebra.adjoin vk.integer (polyAdjoinGenerators R (Fin N) (rename e θ)) := by
    rw [AlgHom.map_adjoin]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨G, ((⟨c, hc, rfl⟩ | ⟨j, rfl⟩) | rfl), rfl⟩
    · show rename e (C c : MvPowerSeries (Fin n) K) ∈ Algebra.adjoin vk.integer (polyAdjoinGenerators R (Fin N) (rename e θ))
      rw [rename_C]; exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨c, hSR hc, rfl⟩))
    · show rename e (X j : MvPowerSeries (Fin n) K) ∈ Algebra.adjoin vk.integer (polyAdjoinGenerators R (Fin N) (rename e θ))
      rw [rename_X]; exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨e j, rfl⟩))
    · exact Algebra.subset_adjoin (Or.inr rfl)
  exact h ⟨F, hF, rfl⟩

section
theorem mem_sup_left {R₁ A : Type*} [CommSemiring R₁] [Semiring A] [Algebra R₁ A] {X Y : Subalgebra R₁ A} {x : A} (h : x ∈ X) : x ∈ X ⊔ Y :=
  (le_sup_left : X ≤ X ⊔ Y) h
theorem mem_sup_right {R₁ A : Type*} [CommSemiring R₁] [Semiring A] [Algebra R₁ A] {X Y : Subalgebra R₁ A} {x : A} (h : x ∈ Y) : x ∈ X ⊔ Y :=
  (le_sup_right : Y ≤ X ⊔ Y) h
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] {η : SeminormPoint vk K} {N : ℕ}

theorem mem_groundValuationRing_iff_mem_integer (hcomp : ∀ c : k, ‖algebraMap k Ω c‖ = vk c) (c : k) : c ∈ groundValuationRing k (normValuation Ω) ↔ c ∈ vk.integer := by
  rw [Valuation.mem_integer_iff, Valuation.mem_integer_iff, Valuation.comap_apply, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LocalHenselianPoints.normValuation_le_one_iff, hcomp]
  exact NNReal.coe_le_one

theorem algHom_algebraMap_eq {σ : Type} (ι : boundedAlgebraicSeriesAlgebra η σ →ₐ[k] Ω) (r : vk.integer)
    (h : algebraMap vk.integer (MvPowerSeries σ K) r ∈ boundedAlgebraicSeriesAlgebra η σ) : ι ⟨_, h⟩ = algebraMap k Ω (r : k) := by
  have : (⟨_, h⟩ : boundedAlgebraicSeriesAlgebra η σ) = algebraMap k (boundedAlgebraicSeriesAlgebra η σ) (r : k) :=
    Subtype.ext (IsScalarTower.algebraMap_apply vk.integer k (MvPowerSeries σ K) r)
  rw [this, ι.commutes]

theorem evaluation_adjoin_polyAdjoinGenerators_eq_sup (hcomp : ∀ c : k, ‖algebraMap k Ω c‖ = vk c) (P : K →ₐ[k] Ω) (a : Fin N → Ω) (ι : boundedAlgebraicSeriesAlgebra η (Fin N) →ₐ[k] Ω)
    (hι : IsIsometricEvaluation η P a ι)
    (R : Subalgebra vk.integer K) (R' : Subalgebra (groundValuationRing k (normValuation Ω)) Ω) (hRR : (R' : Set Ω) = P '' (R : Set K))
    {θ : MvPowerSeries (Fin N) K} (hθ : θ ∈ boundedAlgebraicSeriesAlgebra η (Fin N))
    (hle : ∀ ⦃F : MvPowerSeries (Fin N) K⦄, F ∈ Algebra.adjoin vk.integer (polyAdjoinGenerators R (Fin N) θ) → F ∈ boundedAlgebraicSeriesAlgebra η (Fin N)) :
    (∀ Y (hY : Y ∈ Algebra.adjoin vk.integer (polyAdjoinGenerators R (Fin N) θ)),
      ι ⟨Y, hle hY⟩ ∈ R' ⊔ Algebra.adjoin (groundValuationRing k (normValuation Ω)) (Set.range a) ⊔ Algebra.adjoin (groundValuationRing k (normValuation Ω)) {ι ⟨θ, hθ⟩}) ∧
    (∀ y ∈ R' ⊔ Algebra.adjoin (groundValuationRing k (normValuation Ω)) (Set.range a) ⊔ Algebra.adjoin (groundValuationRing k (normValuation Ω)) {ι ⟨θ, hθ⟩},
      ∃ Y, ∃ hY : Y ∈ Algebra.adjoin vk.integer (polyAdjoinGenerators R (Fin N) θ), ι ⟨Y, hle hY⟩ = y) := by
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
      rw [algHom_algebraMap_eq ι r]
      exact Subalgebra.algebraMap_mem _ (⟨(r : k), (mem_groundValuationRing_iff_mem_integer hcomp _).2 r.2⟩ : groundValuationRing k (normValuation Ω))
    | add x y hx hy ihx ihy =>
      have : (⟨x + y, hle (add_mem hx hy)⟩ : boundedAlgebraicSeriesAlgebra η (Fin N)) = ⟨x, hle hx⟩ + ⟨y, hle hy⟩ := rfl
      rw [this, map_add]; exact add_mem ihx ihy
    | mul x y hx hy ihx ihy =>
      have : (⟨x * y, hle (mul_mem hx hy)⟩ : boundedAlgebraicSeriesAlgebra η (Fin N)) = ⟨x, hle hx⟩ * ⟨y, hle hy⟩ := rfl
      rw [this, map_mul]; exact mul_mem ihx ihy
  · let Bφ : Subalgebra (groundValuationRing k (normValuation Ω)) Ω :=
      { carrier := {y | ∃ Y, ∃ hY : Y ∈ Algebra.adjoin vk.integer (polyAdjoinGenerators R (Fin N) θ), ι ⟨Y, hle hY⟩ = y}
        mul_mem' := by
          rintro _ _ ⟨Y₁, h₁, rfl⟩ ⟨Y₂, h₂, rfl⟩
          exact ⟨Y₁ * Y₂, mul_mem h₁ h₂, map_mul ι ⟨Y₁, hle h₁⟩ ⟨Y₂, hle h₂⟩⟩
        add_mem' := by
          rintro _ _ ⟨Y₁, h₁, rfl⟩ ⟨Y₂, h₂, rfl⟩
          exact ⟨Y₁ + Y₂, add_mem h₁ h₂, map_add ι ⟨Y₁, hle h₁⟩ ⟨Y₂, hle h₂⟩⟩
        algebraMap_mem' := fun c =>
          ⟨algebraMap vk.integer _ (⟨(c : k), (mem_groundValuationRing_iff_mem_integer hcomp _).1 c.2⟩ : vk.integer), Subalgebra.algebraMap_mem _ _,
            algHom_algebraMap_eq ι _ _⟩ }
    have hle' : R' ⊔ Algebra.adjoin (groundValuationRing k (normValuation Ω)) (Set.range a) ⊔ Algebra.adjoin (groundValuationRing k (normValuation Ω)) {ι ⟨θ, hθ⟩} ≤ Bφ := by
      refine sup_le (sup_le ?_ ?_) ?_
      · intro z hz
        have : z ∈ (R' : Set Ω) := hz
        rw [hRR] at this
        obtain ⟨c, hc, rfl⟩ := this
        exact ⟨_, Algebra.subset_adjoin (Or.inl (Or.inl ⟨c, hc, rfl⟩)), hι.1 c _⟩
      · refine Algebra.adjoin_le ?_
        rintro _ ⟨j, rfl⟩
        exact ⟨_, Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩)), hι.2.1 j _⟩
      · refine Algebra.adjoin_le (Set.singleton_subset_iff.2 ?_)
        exact ⟨θ, Algebra.subset_adjoin (Or.inr rfl), rfl⟩
    intro y hy
    exact hle' hy

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CoeffSubalgebra
