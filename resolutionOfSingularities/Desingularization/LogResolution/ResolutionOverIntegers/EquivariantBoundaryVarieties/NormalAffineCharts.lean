import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ValuationSubalgebras
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable (k : Type u) [CommRing k]

theorem exists_finite_subset_spanIn_eq : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {A : Subalgebra k K} {S : Set K}, IsNoetherianRing A →
    S ⊆ A → ∃ T ⊆ S, T.Finite ∧ spanIn A T = spanIn A S :=
  fun h1 h2 => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.exists_finite_subset_spanIn_eq h1 h2

theorem exists_isValuationSubalgebra_dominates : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {R : Subalgebra k K}, IsLocalSubalgebra R → ∃ O, IsValuationSubalgebra O ∧ Dominates O R :=
  fun h => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.exists_isValuationSubalgebra_dominates h

theorem isLocalSubalgebra_and_isNormal_of_isValuationSubalgebra : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {O : Subalgebra k K}, IsValuationSubalgebra O → IsLocalSubalgebra O ∧ IsNormal O ∧
    ∀ T : Set K, T.Finite → T.Nonempty → ∃ g ∈ T, spanIn O T = spanIn O {g} :=
  fun h => ⟨AwayLocalization.isLocalSubalgebra_of_isValuationSubalgebra h, AwayLocalization.isNormal_of_isValuationSubalgebra h, AwayLocalization.exists_spanIn_eq_singleton_of_isValuationSubalgebra h⟩

theorem isIntegral_iff_forall_isValuationSubalgebra : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {A : Subalgebra k K} {x : K},
    IsIntegral A x ↔ ∀ O, IsValuationSubalgebra O → A ≤ O → x ∈ O :=
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isIntegral_iff_forall_isValuationSubalgebra

theorem exists_generator_mem_of_spanIn_eq_singleton : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {R : Subalgebra k K} {T : Set K} {g : K}, IsLocalSubalgebra R →
    g ≠ 0 → spanIn R T = spanIn R {g} → ∃ t ∈ T, t ≠ 0 ∧ spanIn R T = spanIn R {t} :=
  fun h1 h2 h3 => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.exists_generator_mem_of_spanIn_eq_singleton h1 h2 h3

theorem exists_eq_span_singleton_of_mul_eq_span_singleton : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {R : Subalgebra k K} {I J : Submodule R K} {g : K},
    IsLocalSubalgebra R → g ≠ 0 → I * J = Submodule.span R {g} → ∃ a, a ≠ 0 ∧ I = Submodule.span R {a} :=
  fun h1 h2 h3 => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.exists_eq_span_singleton_of_mul_eq_span_singleton h1 h2 h3

theorem mem_away_iff : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {A : Subalgebra k K} {f x : K}, f ∈ A → f ≠ 0 →
    (x ∈ away A f ↔ ∃ n : ℕ, f ^ n * x ∈ A) :=
  fun h1 h2 => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_away_iff h1 h2

theorem isNormalAffineChart_away : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {A : Subalgebra k K} {f : K}, IsNormalAffineChart A → f ∈ A → f ≠ 0 →
    IsNormalAffineChart (away A f) ∧ spec (away A f) = {R ∈ spec A | IsUnitIn R f} :=
  fun h1 h2 h3 => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isNormalAffineChart_away h1 h2 h3

theorem mem_spanIn_away_iff : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {A : Subalgebra k K} {S : Set K} {f x : K}, f ∈ A →
    f ≠ 0 → (x ∈ spanIn (away A f) S ↔ ∃ n : ℕ, f ^ n * x ∈ spanIn A S) :=
  fun h1 h2 => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_spanIn_away_iff h1 h2

theorem exists_isUnitIn_subset_away : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {A R : Subalgebra k K} {T : Set K}, R ∈ spec A → T.Finite →
    T ⊆ R → ∃ f ∈ A, IsUnitIn R f ∧ T ⊆ away A f :=
  fun h1 h2 h3 => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.exists_isUnitIn_subset_away h1 h2 h3

theorem exists_away_eq_away_of_mem_spec : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {A B R : Subalgebra k K}, IsNormalAffineChart A → IsNormalAffineChart B →
    R ∈ spec A → R ∈ spec B → ∃ f ∈ A, ∃ g ∈ B, IsUnitIn R f ∧ IsUnitIn R g ∧ away A f = away B g :=
  fun h1 h2 h3 h4 => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.exists_away_eq_away_of_mem_spec h1 h2 h3 h4

theorem exists_finite_subcover_isUnitIn [IsNoetherianRing k] : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {A : Subalgebra k K} {T : Set K}, IsNormalAffineChart A → T ⊆ A →
    ∃ T' ⊆ T, T'.Finite ∧ ∀ R ∈ spec A, (∃ f ∈ T, IsUnitIn R f) → ∃ f ∈ T', IsUnitIn R f :=
  fun h1 h2 => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.exists_finite_subcover_isUnitIn h1 h2

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart
