import Desingularization.SemistableReduction.LogChartAlgebra.ValuationSubalgebras
namespace Desingularization.SemistableReduction.BirationalAlgebra.Localizations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
variable (k : Type u) [Field k]

theorem exists_finite_subset_spanIn_eq : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {S : Set K}, IsNoetherianRing A →
    S ⊆ A → ∃ T ⊆ S, T.Finite ∧ Desingularization.LogRegularModels.spanIn A T = Desingularization.LogRegularModels.spanIn A S :=
  fun h1 h2 => Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.exists_finite_subset_spanIn_eq h1 h2
theorem exists_isValuationSubalgebra_dominates : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K}, IsLocalSubalgebra R → ∃ O, IsValuationSubalgebra O ∧ Desingularization.LogRegularModels.Dominates O R :=
  fun h => Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.exists_isValuationSubalgebra_dominates h
theorem isLocal_isNormal_spanIn_principal_of_isValuation : ∀ {K : Type u} [Field K] [Algebra k K] {O : Subalgebra k K}, IsValuationSubalgebra O → IsLocalSubalgebra O ∧ IsNormal O ∧
    ∀ T : Set K, T.Finite → T.Nonempty → ∃ g ∈ T, Desingularization.LogRegularModels.spanIn O T = Desingularization.LogRegularModels.spanIn O {g} :=
  fun h => ⟨AwaySubalgebras.isLocalSubalgebra_of_isValuationSubalgebra h, AwaySubalgebras.isNormal_of_isValuationSubalgebra h, AwaySubalgebras.exists_spanIn_eq_singleton_of_isValuationSubalgebra h⟩
theorem isIntegral_iff_forall_isValuationSubalgebra : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {x : K},
    IsIntegral A x ↔ ∀ O, IsValuationSubalgebra O → A ≤ O → x ∈ O :=
  Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isIntegral_iff_forall_isValuationSubalgebra
theorem exists_generator_mem_of_spanIn_eq_singleton : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {T : Set K} {g : K}, IsLocalSubalgebra R →
    g ≠ 0 → Desingularization.LogRegularModels.spanIn R T = Desingularization.LogRegularModels.spanIn R {g} → ∃ t ∈ T, t ≠ 0 ∧ Desingularization.LogRegularModels.spanIn R T = Desingularization.LogRegularModels.spanIn R {t} :=
  fun h1 h2 h3 => Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.exists_generator_mem_of_spanIn_eq_singleton h1 h2 h3
theorem exists_eq_span_singleton_of_mul_eq_span_singleton : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {I J : Submodule R K} {g : K},
    IsLocalSubalgebra R → g ≠ 0 → I * J = Submodule.span R {g} → ∃ a, a ≠ 0 ∧ I = Submodule.span R {a} :=
  fun h1 h2 h3 => Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.exists_eq_span_singleton_of_mul_eq_span_singleton h1 h2 h3
theorem mem_away_iff : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {f x : K}, f ∈ A → f ≠ 0 →
    (x ∈ away A f ↔ ∃ n : ℕ, f ^ n * x ∈ A) :=
  fun h1 h2 => Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.mem_away_iff h1 h2
theorem isChart_away_and_spec_away_eq : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {f : K}, Desingularization.LogRegularModels.IsAffineChart A → f ∈ A → f ≠ 0 →
    Desingularization.LogRegularModels.IsAffineChart (away A f) ∧ Desingularization.LogRegularModels.spec (away A f) = {R ∈ Desingularization.LogRegularModels.spec A | IsUnitIn R f} :=
  fun h1 h2 h3 => Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isChart_away_and_spec_away_eq h1 h2 h3
theorem mem_spanIn_away_iff : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {S : Set K} {f x : K}, f ∈ A →
    f ≠ 0 → (x ∈ Desingularization.LogRegularModels.spanIn (away A f) S ↔ ∃ n : ℕ, f ^ n * x ∈ Desingularization.LogRegularModels.spanIn A S) :=
  fun h1 h2 => Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.mem_spanIn_away_iff h1 h2
theorem exists_isUnitIn_subset_away : ∀ {K : Type u} [Field K] [Algebra k K] {A R : Subalgebra k K} {T : Set K}, R ∈ Desingularization.LogRegularModels.spec A → T.Finite →
    T ⊆ R → ∃ f ∈ A, Desingularization.LogRegularModels.IsUnitIn R f ∧ T ⊆ away A f :=
  fun h1 h2 h3 => Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.exists_isUnitIn_subset_away h1 h2 h3
theorem exists_away_eq_away_of_mem_spec : ∀ {K : Type u} [Field K] [Algebra k K] {A B R : Subalgebra k K}, Desingularization.LogRegularModels.IsAffineChart A → Desingularization.LogRegularModels.IsAffineChart B →
    R ∈ Desingularization.LogRegularModels.spec A → R ∈ Desingularization.LogRegularModels.spec B → ∃ f ∈ A, ∃ g ∈ B, Desingularization.LogRegularModels.IsUnitIn R f ∧ Desingularization.LogRegularModels.IsUnitIn R g ∧ away A f = away B g :=
  fun h1 h2 h3 h4 => Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.exists_away_eq_away_of_mem_spec h1 h2 h3 h4
theorem exists_finite_subset_covering_spec : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {T : Set K}, Desingularization.LogRegularModels.IsAffineChart A → T ⊆ A →
    ∃ T' ⊆ T, T'.Finite ∧ ∀ R ∈ Desingularization.LogRegularModels.spec A, (∃ f ∈ T, Desingularization.LogRegularModels.IsUnitIn R f) → ∃ f ∈ T', Desingularization.LogRegularModels.IsUnitIn R f :=
  fun h1 h2 => Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.exists_finite_subset_covering_spec h1 h2
end Desingularization.SemistableReduction.BirationalAlgebra.Localizations
