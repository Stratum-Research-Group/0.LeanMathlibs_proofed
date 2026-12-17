import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ValuationSubalgebras
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem exists_finite_subset_span_eq_of_fg : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra vk.integer K} {S : Set K},
    (∃ T' : Set K, T'.Finite ∧ span A T' = span A S) → S ⊆ A →
    ∃ T ⊆ S, T.Finite ∧ span A T = span A S := by
  intro K _ _ A S ⟨T', hT'f, hT'⟩ _
  classical
  have e : Submodule.span A T' = Submodule.span A S := SetLike.coe_injective hT'
  have hmem : ∀ t ∈ T', ∃ U : Set K, U ⊆ S ∧ U.Finite ∧ t ∈ Submodule.span A U := by
    intro t ht
    have h : t ∈ Submodule.span A S := e ▸ Submodule.subset_span ht
    obtain ⟨U, hU, hUt⟩ := Submodule.mem_span_finite_of_mem_span h
    exact ⟨U, hU, U.finite_toSet, hUt⟩
  choose! U hUS hUf hUt using hmem
  refine ⟨⋃ t ∈ T', U t, Set.iUnion₂_subset hUS, hT'f.biUnion hUf, ?_⟩
  have h1 : Submodule.span A (⋃ t ∈ T', U t) ≤ Submodule.span A S :=
    Submodule.span_mono (Set.iUnion₂_subset hUS)
  have h2 : Submodule.span A S ≤ Submodule.span A (⋃ t ∈ T', U t) := by
    rw [← e, Submodule.span_le]
    intro t ht
    exact Submodule.span_mono (Set.subset_biUnion_of_mem (u := U) ht) (hUt t ht)
  exact congrArg (fun M : Submodule A K => (M : Set K)) (le_antisymm h1 h2)

theorem exists_isValuationSubalgebra_dominates : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K}, IsLocalSubalgebra R → ∃ O, IsValuationSubalgebra O ∧ Dominates O R :=
  fun h => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers.exists_isValuationSubalgebra_dominates h

theorem local_normal_principal_of_isValuationSubalgebra : ∀ {K : Type u} [Field K] [Algebra k K] {O : Subalgebra vk.integer K}, IsValuationSubalgebra O → IsLocalSubalgebra O ∧ IsNormal O ∧
    ∀ T : Set K, T.Finite → T.Nonempty → ∃ g ∈ T, span O T = span O {g} :=
  fun h => ⟨UniformizerPowers.isLocalSubalgebra_of_isValuationSubalgebra h, UniformizerPowers.isNormal_of_isValuationSubalgebra h, UniformizerPowers.exists_span_eq_span_singleton_of_isValuationSubalgebra h⟩

theorem isIntegral_iff_forall_isValuationSubalgebra : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra vk.integer K} {x : K},
    IsIntegral A x ↔ ∀ O, IsValuationSubalgebra O → A ≤ O → x ∈ O :=
  UniformizerPowers.isIntegral_iff_forall_isValuationSubalgebra_mem

theorem exists_generator_mem_of_span_eq_singleton : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} {T : Set K} {g : K}, IsLocalSubalgebra R →
    g ≠ 0 → span R T = span R {g} → ∃ t ∈ T, t ≠ 0 ∧ span R T = span R {t} :=
  fun h1 h2 h3 => UniformizerPowers.exists_mem_span_eq_span_singleton_of_eq_singleton h1 h2 h3

theorem exists_eq_span_singleton_of_mul_eq_span_singleton : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} {I J : Submodule R K} {g : K},
    IsLocalSubalgebra R → g ≠ 0 → I * J = Submodule.span R {g} → ∃ a, a ≠ 0 ∧ I = Submodule.span R {a} :=
  fun h1 h2 h3 => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers.exists_eq_span_singleton_of_mul_eq_span_singleton h1 h2 h3

theorem mem_away : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra vk.integer K} {f x : K}, f ∈ A → f ≠ 0 →
    (x ∈ away A f ↔ ∃ n : ℕ, f ^ n * x ∈ A) :=
  fun h1 h2 => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers.mem_away h1 h2

theorem isAffineChart_away : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra vk.integer K} {f : K}, IsAffineChart A → f ∈ A → f ≠ 0 →
    IsAffineChart (away A f) ∧ spec (away A f) = {R ∈ spec A | IsUnitIn R f} :=
  fun h1 h2 h3 => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers.isAffineChart_away h1 h2 h3

theorem mem_span_away_iff : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra vk.integer K} {S : Set K} {f x : K}, f ∈ A →
    f ≠ 0 → (x ∈ span (away A f) S ↔ ∃ n : ℕ, f ^ n * x ∈ span A S) :=
  fun h1 h2 => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers.mem_span_away_iff h1 h2

theorem exists_subset_away_of_finite : ∀ {K : Type u} [Field K] [Algebra k K] {A R : Subalgebra vk.integer K} {T : Set K}, R ∈ spec A → T.Finite →
    T ⊆ R → ∃ f ∈ A, IsUnitIn R f ∧ T ⊆ away A f :=
  fun h1 h2 h3 => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers.exists_subset_away_of_finite h1 h2 h3

theorem exists_away_eq_away : ∀ {K : Type u} [Field K] [Algebra k K] {A B R : Subalgebra vk.integer K}, IsAffineChart A → IsAffineChart B →
    R ∈ spec A → R ∈ spec B → ∃ f ∈ A, ∃ g ∈ B, IsUnitIn R f ∧ IsUnitIn R g ∧ away A f = away B g :=
  fun h1 h2 h3 h4 => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers.exists_away_eq_away h1 h2 h3 h4

theorem exists_finite_subset_isUnitIn_cover : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra vk.integer K} {T : Set K}, IsAffineChart A → T ⊆ A →
    ∃ T' ⊆ T, T'.Finite ∧ ∀ R ∈ spec A, (∃ f ∈ T, IsUnitIn R f) → ∃ f ∈ T', IsUnitIn R f :=
  fun h1 h2 => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers.exists_finite_subset_isUnitIn_cover h1 h2

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras
