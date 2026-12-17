import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.ValuationSubalgebras
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses
universe u
variable (k : Type u) [CommRing k]

theorem exists_finite_subset_spanIn_eq : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {S : Set K}, IsNoetherianRing A →
    S ⊆ A → ∃ T ⊆ S, T.Finite ∧ spanIn A T = spanIn A S :=
  fun hA hS => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ChartLocalizationAway.exists_finite_subset_spanIn_eq hA hS

theorem exists_isValuationSubalgebra_dominates : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K}, IsLocalSubalgebra R → ∃ O, IsValuationSubalgebra O ∧ Dominates O R :=
  fun hR => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ChartLocalizationAway.exists_isValuationSubalgebra_dominates hR

theorem isLocalSubalgebra_and_isNormal_of_isValuationSubalgebra : ∀ {K : Type u} [Field K] [Algebra k K] {O : Subalgebra k K}, IsValuationSubalgebra O → IsLocalSubalgebra O ∧ IsNormal O ∧
    ∀ T : Set K, T.Finite → T.Nonempty → ∃ g ∈ T, spanIn O T = spanIn O {g} :=
  fun hO => ⟨ChartLocalizationAway.isLocalSubalgebra_of_isValuationSubalgebra hO, ChartLocalizationAway.isNormal_of_isValuationSubalgebra hO, ChartLocalizationAway.exists_spanIn_eq_singleton_of_isValuationSubalgebra hO⟩

theorem isIntegral_iff_forall_isValuationSubalgebra : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {x : K},
    IsIntegral A x ↔ ∀ O, IsValuationSubalgebra O → A ≤ O → x ∈ O :=
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ChartLocalizationAway.isIntegral_iff_forall_isValuationSubalgebra

theorem exists_generator_mem_of_spanIn_eq_singleton : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {T : Set K} {g : K}, IsLocalSubalgebra R →
    g ≠ 0 → spanIn R T = spanIn R {g} → ∃ t ∈ T, t ≠ 0 ∧ spanIn R T = spanIn R {t} :=
  fun hR hg hT => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ChartLocalizationAway.exists_generator_mem_of_spanIn_eq_singleton hR hg hT

theorem exists_eq_span_singleton_of_mul_eq_span_singleton : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {I J : Submodule R K} {g : K},
    IsLocalSubalgebra R → g ≠ 0 → I * J = Submodule.span R {g} → ∃ a, a ≠ 0 ∧ I = Submodule.span R {a} :=
  fun hR hg hMulEqSpan => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ChartLocalizationAway.exists_eq_span_singleton_of_mul_eq_span_singleton hR hg hMulEqSpan

theorem mem_away_iff : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {f x : K}, f ∈ A → f ≠ 0 →
    (x ∈ away A f ↔ ∃ n : ℕ, f ^ n * x ∈ A) :=
  fun hf hf0 => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ChartLocalizationAway.mem_away_iff hf hf0

theorem isNormalAffineChart_away_and_spec_away : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {f : K}, IsNormalAffineChart A → f ∈ A → f ≠ 0 →
    IsNormalAffineChart (away A f) ∧ spec (away A f) = {R ∈ spec A | IsUnitIn R f} :=
  fun hA hf hf0 => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ChartLocalizationAway.isNormalAffineChart_away_and_spec_away hA hf hf0

theorem mem_spanIn_away_iff : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {S : Set K} {f x : K}, f ∈ A →
    f ≠ 0 → (x ∈ spanIn (away A f) S ↔ ∃ n : ℕ, f ^ n * x ∈ spanIn A S) :=
  fun hf hf0 => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ChartLocalizationAway.mem_spanIn_away_iff hf hf0

theorem exists_isUnitIn_subset_away_of_finite : ∀ {K : Type u} [Field K] [Algebra k K] {A R : Subalgebra k K} {T : Set K}, R ∈ spec A → T.Finite →
    T ⊆ R → ∃ f ∈ A, IsUnitIn R f ∧ T ⊆ away A f :=
  fun hR hT hTR => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ChartLocalizationAway.exists_isUnitIn_subset_away_of_finite hR hT hTR

theorem exists_away_eq_away_of_mem_spec : ∀ {K : Type u} [Field K] [Algebra k K] {A B R : Subalgebra k K}, IsNormalAffineChart A → IsNormalAffineChart B →
    R ∈ spec A → R ∈ spec B → ∃ f ∈ A, ∃ g ∈ B, IsUnitIn R f ∧ IsUnitIn R g ∧ away A f = away B g :=
  fun hA hB hRA hRB => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ChartLocalizationAway.exists_away_eq_away_of_mem_spec hA hB hRA hRB

theorem exists_finite_subcover_isUnitIn [IsNoetherianRing k] : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {T : Set K}, IsNormalAffineChart A → T ⊆ A →
    ∃ T' ⊆ T, T'.Finite ∧ ∀ R ∈ spec A, (∃ f ∈ T, IsUnitIn R f) → ∃ f ∈ T', IsUnitIn R f :=
  fun hA hT => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ChartLocalizationAway.exists_finite_subcover_isUnitIn hA hT

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra
