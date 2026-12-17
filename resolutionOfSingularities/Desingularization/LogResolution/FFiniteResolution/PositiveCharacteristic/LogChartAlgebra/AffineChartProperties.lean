import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ValuationSubalgebraDomination
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable (k : Type u) [Field k]

theorem exists_finite_spanIn_eq : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {S : Set K}, IsNoetherianRing A →
    S ⊆ A → ∃ T ⊆ S, T.Finite ∧ spanIn A T = spanIn A S :=
  fun h1 h2 => Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization.exists_finite_spanIn_eq h1 h2

theorem exists_isValuationSubalgebra_dominates : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K}, IsLocalSubalgebra R → ∃ O, IsValuationSubalgebra O ∧ Dominates O R :=
  fun h => Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization.exists_isValuationSubalgebra_dominates h

theorem isLocalSubalgebra_and_isNormal_of_isValuationSubalgebra : ∀ {K : Type u} [Field K] [Algebra k K] {O : Subalgebra k K}, IsValuationSubalgebra O → IsLocalSubalgebra O ∧ IsNormal O ∧
    ∀ T : Set K, T.Finite → T.Nonempty → ∃ g ∈ T, spanIn O T = spanIn O {g} :=
  fun h => ⟨AffineChartLocalization.isLocalSubalgebra_of_isValuationSubalgebra h, AffineChartLocalization.isNormal_of_isValuationSubalgebra h, AffineChartLocalization.exists_spanIn_eq_singleton_of_isValuationSubalgebra h⟩

theorem isIntegral_iff_forall_isValuationSubalgebra : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {x : K},
    IsIntegral A x ↔ ∀ O, IsValuationSubalgebra O → A ≤ O → x ∈ O :=
  Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization.isIntegral_iff_forall_isValuationSubalgebra

theorem exists_generator_of_spanIn_eq_singleton : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {T : Set K} {g : K}, IsLocalSubalgebra R →
    g ≠ 0 → spanIn R T = spanIn R {g} → ∃ t ∈ T, t ≠ 0 ∧ spanIn R T = spanIn R {t} :=
  fun h1 h2 h3 => Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization.exists_generator_of_spanIn_eq_singleton h1 h2 h3

theorem exists_eq_span_singleton_of_mul_eq_span_singleton : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {I J : Submodule R K} {g : K},
    IsLocalSubalgebra R → g ≠ 0 → I * J = Submodule.span R {g} → ∃ a, a ≠ 0 ∧ I = Submodule.span R {a} :=
  fun h1 h2 h3 => Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization.exists_eq_span_singleton_of_mul_eq_span_singleton h1 h2 h3

theorem mem_localizationAway_iff : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {f x : K}, f ∈ A → f ≠ 0 →
    (x ∈ localizationAway A f ↔ ∃ n : ℕ, f ^ n * x ∈ A) :=
  fun h1 h2 => Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization.mem_localizationAway_iff h1 h2

theorem isAffineChart_localizationAway_and_spec_eq : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {f : K}, IsAffineChart A → f ∈ A → f ≠ 0 →
    IsAffineChart (localizationAway A f) ∧ spec (localizationAway A f) = {R ∈ spec A | IsUnitIn R f} :=
  fun h1 h2 h3 => Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization.isAffineChart_localizationAway_and_spec_eq h1 h2 h3

theorem mem_spanIn_localizationAway_iff : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {S : Set K} {f x : K}, f ∈ A →
    f ≠ 0 → (x ∈ spanIn (localizationAway A f) S ↔ ∃ n : ℕ, f ^ n * x ∈ spanIn A S) :=
  fun h1 h2 => Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization.mem_spanIn_localizationAway_iff h1 h2

theorem exists_subset_localizationAway_of_finite : ∀ {K : Type u} [Field K] [Algebra k K] {A R : Subalgebra k K} {T : Set K}, R ∈ spec A → T.Finite →
    T ⊆ R → ∃ f ∈ A, IsUnitIn R f ∧ T ⊆ localizationAway A f :=
  fun h1 h2 h3 => Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization.exists_subset_localizationAway_of_finite h1 h2 h3

theorem exists_localizationAway_eq_of_mem_spec : ∀ {K : Type u} [Field K] [Algebra k K] {A B R : Subalgebra k K}, IsAffineChart A → IsAffineChart B →
    R ∈ spec A → R ∈ spec B → ∃ f ∈ A, ∃ g ∈ B, IsUnitIn R f ∧ IsUnitIn R g ∧ localizationAway A f = localizationAway B g :=
  fun h1 h2 h3 h4 => Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization.exists_localizationAway_eq_of_mem_spec h1 h2 h3 h4

theorem exists_finite_subcover_isUnitIn : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {T : Set K}, IsAffineChart A → T ⊆ A →
    ∃ T' ⊆ T, T'.Finite ∧ ∀ R ∈ spec A, (∃ f ∈ T, IsUnitIn R f) → ∃ f ∈ T', IsUnitIn R f :=
  fun h1 h2 => Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization.exists_finite_subcover_isUnitIn h1 h2

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras
