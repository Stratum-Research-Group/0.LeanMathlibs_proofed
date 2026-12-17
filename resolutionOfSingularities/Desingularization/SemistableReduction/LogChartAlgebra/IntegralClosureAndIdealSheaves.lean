import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrumAxioms
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
def IsRpow (w w' : Desingularization.LogRegularModels.SeminormPoint k K) (t : ℝ) : Prop := w'.R = w.R ∧ ∀ x, w'.v x = w.v x ^ t
def oneIdeal : Desingularization.LogRegularModels.IdealSheaf k K := fun R => (R : Set K)
end
variable (k : Type u) [Field k]

structure CoherentIdealProperties : Prop where
  loc : ∀ {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K},
    (∀ R ∈ W, ∃ A S, Desingularization.LogRegularModels.IsAffineChart A ∧ R ∈ Desingularization.LogRegularModels.spec A ∧ IsGeneratedOn A J S ∧ ∃ f ∈ S, f ≠ 0) → Desingularization.LogRegularModels.IsCoherentIdeal W J
  sec_gen : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {S}, IsGeneratedOn A J S →
    sections A J = Desingularization.LogRegularModels.spanIn A S ∧ IsGeneratedOn A J (sections A J)
  at_pt : ∀ {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {R}, Desingularization.LogRegularModels.IsOpenSubspace W W → Desingularization.LogRegularModels.IsCoherentIdeal W J → R ∈ W →
    J R ⊆ R ∧ Desingularization.LogRegularModels.spanIn R (J R) = J R ∧ ∃ T : Set K, T.Finite ∧ (∃ f ∈ T, f ≠ 0) ∧ J R = Desingularization.LogRegularModels.spanIn R T
  inv_loc : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : Desingularization.LogRegularModels.TorusGrading k K j} {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K},
    (∀ R ∈ W, ∃ A S, Desingularization.LogRegularModels.IsAffineChart A ∧ G.IsInvariant A ∧ R ∈ Desingularization.LogRegularModels.spec A ∧ IsGeneratedOn A J S ∧ ∀ f ∈ S, IsHomogeneous G f) → G.IsInvariantIdeal W J
  inv_fin : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : Desingularization.LogRegularModels.TorusGrading k K j} {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {A},
    Desingularization.LogRegularModels.IsCoherentIdeal W J → G.IsInvariantIdeal W J → Desingularization.LogRegularModels.IsAffineChart A → G.IsInvariant A → Desingularization.LogRegularModels.spec A ⊆ W →
    ∃ S : Set K, S.Finite ∧ IsGeneratedOn A J S ∧ (∀ f ∈ S, IsHomogeneous G f) ∧ (∀ f ∈ S, f ≠ 0) ∧ S.Nonempty
  gen : ∀ {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {R R'}, Desingularization.LogRegularModels.IsNormalVariety W → Desingularization.LogRegularModels.IsCoherentIdeal W J →
    R ∈ W → R' ∈ W → R ≤ R' → J R' = Desingularization.LogRegularModels.spanIn R' (J R)
  pull_at : ∀ {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {R S}, Desingularization.LogRegularModels.IsNormalVariety W → R ∈ W → IsLocalSubalgebra S →
    Desingularization.LogRegularModels.Dominates S R → Desingularization.LogRegularModels.pullback W J S = Desingularization.LogRegularModels.spanIn S (J R)
  pull_self : ∀ {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {R}, Desingularization.LogRegularModels.IsNormalVariety W → Desingularization.LogRegularModels.IsCoherentIdeal W J → R ∈ W →
    Desingularization.LogRegularModels.pullback W J R = J R
  pull_pull : ∀ {K : Type u} [Field K] [Algebra k K] {W W' : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {S}, Desingularization.LogRegularModels.IsNormalVariety W → Desingularization.LogRegularModels.IsNormalVariety W' →
    LiesOver W' W → IsLocalSubalgebra S → (∃ R' ∈ W', Desingularization.LogRegularModels.Dominates S R') → Desingularization.LogRegularModels.pullback W' (Desingularization.LogRegularModels.pullback W J) S = Desingularization.LogRegularModels.pullback W J S
  pull_idl : ∀ {K : Type u} [Field K] [Algebra k K] {W W' : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K}, Desingularization.LogRegularModels.IsNormalVariety W → Desingularization.LogRegularModels.IsOpenSubspace W' W' →
    LiesOver W' W → Desingularization.LogRegularModels.IsCoherentIdeal W J → Desingularization.LogRegularModels.IsCoherentIdeal W' (Desingularization.LogRegularModels.pullback W J) ∧ (∀ π, Desingularization.LogRegularModels.IsCosupportedIn W J π → Desingularization.LogRegularModels.IsCosupportedIn W' (Desingularization.LogRegularModels.pullback W J) (Desingularization.LogRegularModels.pullback W π)) ∧
    ∀ {j} (G : Desingularization.LogRegularModels.TorusGrading k K j), G.IsCoveredByInvariantCharts W → G.IsCoveredByInvariantCharts W' → G.IsInvariantIdeal W J → G.IsInvariantIdeal W' (Desingularization.LogRegularModels.pullback W J)
  pull_ops : ∀ {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} {I J : Desingularization.LogRegularModels.IdealSheaf k K} {S}, Desingularization.LogRegularModels.IsNormalVariety W → IsLocalSubalgebra S →
    (∃ R ∈ W, Desingularization.LogRegularModels.Dominates S R) → Desingularization.LogRegularModels.pullback W (mulIdeal I J) S = mulIdeal (Desingularization.LogRegularModels.pullback W I) (Desingularization.LogRegularModels.pullback W J) S ∧
    Desingularization.LogRegularModels.pullback W (addIdeal I J) S = addIdeal (Desingularization.LogRegularModels.pullback W I) (Desingularization.LogRegularModels.pullback W J) S ∧ ∀ n, Desingularization.LogRegularModels.pullback W (powIdeal I n) S = powIdeal (Desingularization.LogRegularModels.pullback W I) n S
  ops : ∀ {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} {I J : Desingularization.LogRegularModels.IdealSheaf k K}, Desingularization.LogRegularModels.IsCoherentIdeal W I → Desingularization.LogRegularModels.IsCoherentIdeal W J →
    Desingularization.LogRegularModels.IsCoherentIdeal W (mulIdeal I J) ∧ Desingularization.LogRegularModels.IsCoherentIdeal W (addIdeal I J) ∧ (∀ n, Desingularization.LogRegularModels.IsCoherentIdeal W (powIdeal I n)) ∧ Desingularization.LogRegularModels.IsCoherentIdeal W (radicalIdeal I) ∧ Desingularization.LogRegularModels.IsCoherentIdeal W oneIdeal
  ops_inv : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : Desingularization.LogRegularModels.TorusGrading k K j} {W : Desingularization.LogRegularModels.Model k K} {I J : Desingularization.LogRegularModels.IdealSheaf k K},
    Desingularization.LogRegularModels.IsCoherentIdeal W I → G.IsInvariantIdeal W I → G.IsInvariantIdeal W J → G.IsInvariantIdeal W (mulIdeal I J) ∧ G.IsInvariantIdeal W (addIdeal I J) ∧ (∀ n, G.IsInvariantIdeal W (powIdeal I n)) ∧
    G.IsInvariantIdeal W (radicalIdeal I) ∧ G.IsInvariantIdeal W oneIdeal
  ops_cos : ∀ {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} {I J π : Desingularization.LogRegularModels.IdealSheaf k K}, Desingularization.LogRegularModels.IsOpenSubspace W W → Desingularization.LogRegularModels.IsCoherentIdeal W I → Desingularization.LogRegularModels.IsCoherentIdeal W J →
    Desingularization.LogRegularModels.IsCosupportedIn W I π → (Desingularization.LogRegularModels.IsCosupportedIn W J π → Desingularization.LogRegularModels.IsCosupportedIn W (mulIdeal I J) π) ∧ Desingularization.LogRegularModels.IsCosupportedIn W (addIdeal I J) π ∧ Desingularization.LogRegularModels.IsCosupportedIn W (addIdeal J I) π ∧
    (∀ n, Desingularization.LogRegularModels.IsCosupportedIn W (powIdeal I n) π) ∧ Desingularization.LogRegularModels.IsCosupportedIn W (radicalIdeal I) π ∧ Desingularization.LogRegularModels.IsCosupportedIn W I I
  pow_le : ∀ {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} {J π : Desingularization.LogRegularModels.IdealSheaf k K}, Desingularization.LogRegularModels.IsNormalVariety W → Desingularization.LogRegularModels.IsCoherentIdeal W J → Desingularization.LogRegularModels.IsCoherentIdeal W π →
    Desingularization.LogRegularModels.IsCosupportedIn W J π → ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ R ∈ W, powIdeal π M R ⊆ J R
  unit_open : ∀ {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K}, Desingularization.LogRegularModels.IsOpenSubspace W W → Desingularization.LogRegularModels.IsCoherentIdeal W J →
    Desingularization.LogRegularModels.IsOpenSubspace {R ∈ W | (1 : K) ∈ J R} W ∧ Desingularization.LogRegularModels.IsOpenSubspace {R ∈ W | IsPrincipalAt J R} W ∧
    ∀ {j} (G : Desingularization.LogRegularModels.TorusGrading k K j), G.IsCoveredByInvariantCharts W → G.IsInvariantIdeal W J → G.IsCoveredByInvariantCharts {R ∈ W | (1 : K) ∈ J R}
  le_open : ∀ {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} {I J : Desingularization.LogRegularModels.IdealSheaf k K}, Desingularization.LogRegularModels.IsOpenSubspace W W → Desingularization.LogRegularModels.IsCoherentIdeal W I → Desingularization.LogRegularModels.IsCoherentIdeal W J →
    Desingularization.LogRegularModels.IsOpenSubspace {R ∈ W | I R ⊆ J R} W ∧
    ∀ {j} (G : Desingularization.LogRegularModels.TorusGrading k K j), G.IsCoveredByInvariantCharts W → G.IsInvariantIdeal W I → G.IsInvariantIdeal W J → G.IsCoveredByInvariantCharts {R ∈ W | I R ⊆ J R}
  compl : ∀ {K : Type u} [Field K] [Algebra k K] {V W : Desingularization.LogRegularModels.Model k K}, Desingularization.LogRegularModels.IsNormalVariety W → Desingularization.LogRegularModels.IsOpenSubspace V W → V.Nonempty →
    let I : Desingularization.LogRegularModels.IdealSheaf k K := fun R => {f | f ∈ R ∧ ∀ R' ∈ W, R ≤ R' → R' ∉ V → f ∈ Desingularization.LogRegularModels.nonUnits R'}
    Desingularization.LogRegularModels.IsCoherentIdeal W I ∧ (∀ R ∈ W, (1 : K) ∈ I R ↔ R ∈ V) ∧
    ∀ {j} (G : Desingularization.LogRegularModels.TorusGrading k K j), G.IsCoveredByInvariantCharts W → G.IsCoveredByInvariantCharts V → G.IsInvariantIdeal W I
  closure : ∀ {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} {ξ}, Desingularization.LogRegularModels.IsNormalVariety W → ξ ∈ W → ξ ≠ ⊤ →
    Desingularization.LogRegularModels.IsCoherentIdeal W (fun R => {f | f ∈ R ∧ (R ≤ ξ → f ∈ Desingularization.LogRegularModels.nonUnits ξ)}) ∧ Desingularization.LogRegularModels.IsOpenSubspace {R ∈ W | ¬ R ≤ ξ} W

structure IntegralClosureProperties : Prop where
  val : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {I : Set K} {f : K},
    f ∈ Desingularization.LogRegularModels.integralClosureIdeal R I ↔ ∀ O, IsValuationSubalgebra O → R ≤ O → f ∈ Desingularization.LogRegularModels.spanIn O I
  val_dom : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {I : Set K} {f : K}, IsLocalSubalgebra R →
    (f ∈ Desingularization.LogRegularModels.integralClosureIdeal R I ↔ ∀ O, IsValuationSubalgebra O → Desingularization.LogRegularModels.Dominates O R → f ∈ Desingularization.LogRegularModels.spanIn O I)
  span : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {I : Set K},
    Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.integralClosureIdeal R I) = Desingularization.LogRegularModels.integralClosureIdeal R I ∧ Desingularization.LogRegularModels.integralClosureIdeal R (Desingularization.LogRegularModels.spanIn R I) = Desingularization.LogRegularModels.integralClosureIdeal R I ∧ Desingularization.LogRegularModels.spanIn R I ⊆ Desingularization.LogRegularModels.integralClosureIdeal R I ∧ Desingularization.LogRegularModels.integralClosureIdeal R (Desingularization.LogRegularModels.integralClosureIdeal R I) = Desingularization.LogRegularModels.integralClosureIdeal R I
  mono : ∀ {K : Type u} [Field K] [Algebra k K] {R R' : Subalgebra k K} {I I' : Set K}, R ≤ R' → I ⊆ Desingularization.LogRegularModels.integralClosureIdeal R' I' →
    Desingularization.LogRegularModels.integralClosureIdeal R I ⊆ Desingularization.LogRegularModels.integralClosureIdeal R' I'
  mul : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {I J : Set K} {f g : K}, f ∈ Desingularization.LogRegularModels.integralClosureIdeal R I → g ∈ Desingularization.LogRegularModels.integralClosureIdeal R J →
    f * g ∈ Desingularization.LogRegularModels.integralClosureIdeal R ((Submodule.span R I * Submodule.span R J : Submodule R K) : Set K)
  pow : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {I : Set K} {f : K} {n : ℕ}, 0 < n →
    (f ^ n ∈ Desingularization.LogRegularModels.integralClosureIdeal R ((Submodule.span R I ^ n : Submodule R K) : Set K) ↔ f ∈ Desingularization.LogRegularModels.integralClosureIdeal R I)
  princ : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {g : K}, IsNormal R → Desingularization.LogRegularModels.integralClosureIdeal R {g} = Desingularization.LogRegularModels.spanIn R {g}
  sub : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {I : Set K}, IsNormal R → I ⊆ R →
    Desingularization.LogRegularModels.integralClosureIdeal R I ⊆ Desingularization.LogRegularModels.radical R I
  loc : ∀ {K : Type u} [Field K] [Algebra k K] {A R : Subalgebra k K} {I : Set K}, IsLocalizationOf A R →
    Desingularization.LogRegularModels.integralClosureIdeal R I = Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.integralClosureIdeal A I)
  idl : ∀ {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K}, Desingularization.LogRegularModels.IsCoherentIdeal W J → Desingularization.LogRegularModels.IsCoherentIdeal W (integralClosureIdeal J)
  norm : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {I : Set K} {f : K} {w : Desingularization.LogRegularModels.SeminormPoint k K} {t : ℝ},
    w.HasCenter R → I ⊆ w.R → f ∈ w.R → f ∈ Desingularization.LogRegularModels.integralClosureIdeal R I → 0 ≤ t → (∀ g ∈ I, w.v g ≤ t) → w.v f ≤ t
def IntegralClosureInvariant : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : Desingularization.LogRegularModels.TorusGrading k K j} {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K},
  Desingularization.LogRegularModels.IsCoherentIdeal W J → G.IsInvariantIdeal W J → G.IsInvariantIdeal W (integralClosureIdeal J)

structure ValuativeCriterion : Prop where
  dvr : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K}, IsPoint R → R ≠ ⊤ →
    ∃ O, IsValuationSubalgebra O ∧ IsDiscreteValuationRing O ∧ Desingularization.LogRegularModels.Dominates O R
  ofDvr : ∀ {K : Type u} [Field K] [Algebra k K] {O : Subalgebra k K}, IsValuationSubalgebra O → IsDiscreteValuationRing O →
    ∃ w : Desingularization.LogRegularModels.SeminormPoint k K, w.R = ⊤ ∧ w.HasCenter O ∧ ∀ x, x ∈ O ↔ w.v x ≤ 1
  ex : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K}, IsPoint R → ∃ w : Desingularization.LogRegularModels.SeminormPoint k K, w.R = ⊤ ∧ w.HasCenter R
  test : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {T : Set K} {f : K}, IsPoint R → T.Finite →
    (∃ g ∈ T, g ≠ 0) → (f ∈ Desingularization.LogRegularModels.integralClosureIdeal R T ↔ ∀ w : Desingularization.LogRegularModels.SeminormPoint k K, w.R = ⊤ → w.HasCenter R → ∃ g ∈ T, w.v f ≤ w.v g)
  mem : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {f : K}, IsPoint R →
    (f ∈ R ↔ ∀ w : Desingularization.LogRegularModels.SeminormPoint k K, w.R = ⊤ → w.HasCenter R → w.v f ≤ 1)

structure NormalizedBlowupChartDescription : Prop where
  blc_chart : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {S : Set K} {s}, Desingularization.LogRegularModels.IsAffineChart A → S.Finite →
    Desingularization.LogRegularModels.IsAffineChart (normalizedBlowupChart A S s) ∧ ∀ {j} (G : Desingularization.LogRegularModels.TorusGrading k K j), G.IsInvariant A → (∀ f ∈ S, IsHomogeneous G f) → IsHomogeneous G s → G.IsInvariant (normalizedBlowupChart A S s)
  charts : ∀ {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {A S R'}, Desingularization.LogRegularModels.IsNormalVariety W → Desingularization.LogRegularModels.spec A ⊆ W →
    IsGeneratedOn A J S → ((R' ∈ Desingularization.LogRegularModels.normalizedBlowup W J ∧ A ≤ R') ↔ ∃ s ∈ S, s ≠ 0 ∧ R' ∈ Desingularization.LogRegularModels.spec (normalizedBlowupChart A S s))
  at_pt : ∀ {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {R R'} {S : Set K}, Desingularization.LogRegularModels.IsNormalVariety W → Desingularization.LogRegularModels.IsCoherentIdeal W J →
    R ∈ W → J R = Desingularization.LogRegularModels.spanIn R S → ((R' ∈ Desingularization.LogRegularModels.normalizedBlowup W J ∧ R ≤ R') ↔ ∃ s ∈ S, s ≠ 0 ∧ R' ∈ Desingularization.LogRegularModels.spec (normalizedBlowupChart R S s))
  var : ∀ {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K}, Desingularization.LogRegularModels.IsNormalVariety W → Desingularization.LogRegularModels.IsCoherentIdeal W J →
    Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup W J) ∧ IsProperBirational (Desingularization.LogRegularModels.normalizedBlowup W J) W ∧ (∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup W J, IsPrincipalAt (Desingularization.LogRegularModels.pullback W J) R) ∧
    ∀ {j} (G : Desingularization.LogRegularModels.TorusGrading k K j), G.IsCoveredByInvariantCharts W → G.IsInvariantIdeal W J → G.IsCoveredByInvariantCharts (Desingularization.LogRegularModels.normalizedBlowup W J)
  up : ∀ {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {R S}, Desingularization.LogRegularModels.IsNormalVariety W → Desingularization.LogRegularModels.IsCoherentIdeal W J → R ∈ W →
    IsLocalSubalgebra S → IsNormal S → Desingularization.LogRegularModels.Dominates S R → (∃ g, Desingularization.LogRegularModels.spanIn S (J R) = Desingularization.LogRegularModels.spanIn S {g}) → ∃ R' ∈ Desingularization.LogRegularModels.normalizedBlowup W J, Desingularization.LogRegularModels.Dominates S R'
  of_princ : ∀ {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {R}, Desingularization.LogRegularModels.IsNormalVariety W → Desingularization.LogRegularModels.IsCoherentIdeal W J → R ∈ W →
    (R ∈ Desingularization.LogRegularModels.normalizedBlowup W J ↔ IsPrincipalAt J R)
  res : ∀ {K : Type u} [Field K] [Algebra k K] {V W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K}, Desingularization.LogRegularModels.IsNormalVariety W → Desingularization.LogRegularModels.IsCoherentIdeal W J → Desingularization.LogRegularModels.IsOpenSubspace V W →
    Desingularization.LogRegularModels.normalizedBlowup V J = {R' ∈ Desingularization.LogRegularModels.normalizedBlowup W J | ∃ R ∈ V, Desingularization.LogRegularModels.Dominates R' R} ∧ Desingularization.LogRegularModels.IsOpenSubspace (Desingularization.LogRegularModels.normalizedBlowup V J) (Desingularization.LogRegularModels.normalizedBlowup W J)
  congr : ∀ {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} {I J : Desingularization.LogRegularModels.IdealSheaf k K}, (∀ R ∈ W, I R = J R) → Desingularization.LogRegularModels.normalizedBlowup W I = Desingularization.LogRegularModels.normalizedBlowup W J

structure NormalizedBlowupProperties : Prop where
  eq_of : ∀ {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} {I J : Desingularization.LogRegularModels.IdealSheaf k K}, Desingularization.LogRegularModels.IsNormalVariety W → Desingularization.LogRegularModels.IsCoherentIdeal W I → Desingularization.LogRegularModels.IsCoherentIdeal W J →
    (∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup W J, IsPrincipalAt (Desingularization.LogRegularModels.pullback W I) R) → (∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup W I, IsPrincipalAt (Desingularization.LogRegularModels.pullback W J) R) → Desingularization.LogRegularModels.normalizedBlowup W I = Desingularization.LogRegularModels.normalizedBlowup W J
  over_iff : ∀ {K : Type u} [Field K] [Algebra k K] {W W' : Desingularization.LogRegularModels.Model k K} {I : Desingularization.LogRegularModels.IdealSheaf k K}, Desingularization.LogRegularModels.IsNormalVariety W → Desingularization.LogRegularModels.IsCoherentIdeal W I →
    (∀ R ∈ W', IsPoint R) → LiesOver W' W → ((∀ R ∈ W', IsPrincipalAt (Desingularization.LogRegularModels.pullback W I) R) ↔ LiesOver W' (Desingularization.LogRegularModels.normalizedBlowup W I))
  mul : ∀ {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} {I J : Desingularization.LogRegularModels.IdealSheaf k K}, Desingularization.LogRegularModels.IsNormalVariety W → Desingularization.LogRegularModels.IsCoherentIdeal W I → Desingularization.LogRegularModels.IsCoherentIdeal W J →
    Desingularization.LogRegularModels.normalizedBlowup W (mulIdeal I J) = Desingularization.LogRegularModels.normalizedBlowup (Desingularization.LogRegularModels.normalizedBlowup W I) (Desingularization.LogRegularModels.pullback W J) ∧ Desingularization.LogRegularModels.normalizedBlowup W (mulIdeal I J) = Desingularization.LogRegularModels.normalizedBlowup W (mulIdeal J I)
  icl : ∀ {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} {I J : Desingularization.LogRegularModels.IdealSheaf k K}, Desingularization.LogRegularModels.IsNormalVariety W → Desingularization.LogRegularModels.IsCoherentIdeal W I → Desingularization.LogRegularModels.IsCoherentIdeal W J →
    (∀ R ∈ W, Desingularization.LogRegularModels.integralClosureIdeal R (I R) = Desingularization.LogRegularModels.integralClosureIdeal R (J R)) → Desingularization.LogRegularModels.normalizedBlowup W I = Desingularization.LogRegularModels.normalizedBlowup W J
  pow : ∀ {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} {I : Desingularization.LogRegularModels.IdealSheaf k K} {n : ℕ}, Desingularization.LogRegularModels.IsNormalVariety W → Desingularization.LogRegularModels.IsCoherentIdeal W I → 0 < n →
    Desingularization.LogRegularModels.normalizedBlowup W (powIdeal I n) = Desingularization.LogRegularModels.normalizedBlowup W I
  modif_trans : ∀ {K : Type u} [Field K] [Algebra k K] {W W' W'' : Desingularization.LogRegularModels.Model k K}, Desingularization.LogRegularModels.IsNormalVariety W → Desingularization.LogRegularModels.IsNormalVariety W' →
    IsProperBirational W' W → IsProperBirational W'' W' → IsProperBirational W'' W
  icl_test : ∀ {K : Type u} [Field K] [Algebra k K] {W W' : Desingularization.LogRegularModels.Model k K} {R} {I : Set K} {f : K}, Desingularization.LogRegularModels.IsNormalVariety W → IsProperBirational W' W →
    (∀ R' ∈ W', IsLocalSubalgebra R') → R ∈ W → (f ∈ Desingularization.LogRegularModels.integralClosureIdeal R I ↔ ∀ R' ∈ W', Desingularization.LogRegularModels.Dominates R' R → f ∈ Desingularization.LogRegularModels.integralClosureIdeal R' I)
  surj : ∀ {K : Type u} [Field K] [Algebra k K] {W W' : Desingularization.LogRegularModels.Model k K} {R}, Desingularization.LogRegularModels.IsNormalVariety W → IsProperBirational W' W → (∀ R' ∈ W', IsLocalSubalgebra R') →
    R ∈ W → ∃ R' ∈ W', Desingularization.LogRegularModels.Dominates R' R
  isVariety : NormalizedBlowupIsVariety k

def ClosureExtensionProperties : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {V W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K}, Desingularization.LogRegularModels.IsNormalVariety W → Desingularization.LogRegularModels.IsNormalVariety V →
  Desingularization.LogRegularModels.IsCoherentIdeal V J → Desingularization.LogRegularModels.IsCoherentIdeal W (Desingularization.LogRegularModels.extendByClosure V J) ∧ (∀ R ∈ V, Desingularization.LogRegularModels.extendByClosure V J R = J R) ∧
  (∀ π, Desingularization.LogRegularModels.IsCoherentIdeal W π → Desingularization.LogRegularModels.IsCosupportedIn V J (Desingularization.LogRegularModels.pullback W π) → Desingularization.LogRegularModels.IsCosupportedIn W (Desingularization.LogRegularModels.extendByClosure V J) π) ∧
  ∀ {j} (G : Desingularization.LogRegularModels.TorusGrading k K j), G.IsCoveredByInvariantCharts W → G.IsCoveredByInvariantCharts V → G.IsInvariantIdeal V J → G.IsInvariantIdeal W (Desingularization.LogRegularModels.extendByClosure V J)
def NormalizedBlowupComp : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {X : Desingularization.LogRegularModels.Model k K} {J J' : Desingularization.LogRegularModels.IdealSheaf k K}, Desingularization.LogRegularModels.IsNormalVariety X → Desingularization.LogRegularModels.IsCoherentIdeal X J →
  Desingularization.LogRegularModels.IsCoherentIdeal (Desingularization.LogRegularModels.normalizedBlowup X J) J' → ∃ d₀ : ℕ, ∀ d ≥ d₀,
    (∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup X J, Desingularization.LogRegularModels.pullback X (Desingularization.LogRegularModels.extendByClosure (Desingularization.LogRegularModels.normalizedBlowup X J) (mulIdeal (powIdeal (Desingularization.LogRegularModels.pullback X J) d) J')) R = mulIdeal (powIdeal (Desingularization.LogRegularModels.pullback X J) d) J' R) ∧
    Desingularization.LogRegularModels.normalizedBlowup X (Desingularization.LogRegularModels.extendByClosure (Desingularization.LogRegularModels.normalizedBlowup X J) (mulIdeal (powIdeal (Desingularization.LogRegularModels.pullback X J) d) J')) = Desingularization.LogRegularModels.normalizedBlowup (Desingularization.LogRegularModels.normalizedBlowup X J) J'

structure SeminormPointProperties : Prop where
  loc : ∀ {K : Type u} [Field K] [Algebra k K] (w : Desingularization.LogRegularModels.SeminormPoint k K), IsLocalSubalgebra w.R
  cen_loc : ∀ {K : Type u} [Field K] [Algebra k K] {w : Desingularization.LogRegularModels.SeminormPoint k K} {R}, w.HasCenter R → IsLocalSubalgebra R
  cen_ex : ∀ {K : Type u} [Field K] [Algebra k K] {w : Desingularization.LogRegularModels.SeminormPoint k K} {A : Subalgebra k K}, A ≤ w.R → (∀ f ∈ A, w.v f ≤ 1) →
    ∃ R ∈ Desingularization.LogRegularModels.spec A, w.HasCenter R
  cen_val : ∀ {K : Type u} [Field K] [Algebra k K] (w : Desingularization.LogRegularModels.SeminormPoint k K), ∃ O, IsValuationSubalgebra O ∧ ∀ R, w.HasCenter R → Desingularization.LogRegularModels.Dominates O R
  cen_uniq : ∀ {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} {w : Desingularization.LogRegularModels.SeminormPoint k K} {R R'}, Desingularization.LogRegularModels.IsNormalVariety W → R ∈ W → R' ∈ W →
    w.HasCenter R → w.HasCenter R' → R = R'
  norm : ∀ {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {w : Desingularization.LogRegularModels.SeminormPoint k K} {R} {T : Set K}, Desingularization.LogRegularModels.IsNormalVariety W →
    R ∈ W → w.HasCenter R → T.Finite → T.Nonempty → T ⊆ R → J R = Desingularization.LogRegularModels.spanIn R T →
    (∃ g ∈ T, Desingularization.LogRegularModels.idealNorm W J w = w.v g) ∧ ∀ f ∈ J R, w.v f ≤ Desingularization.LogRegularModels.idealNorm W J w
  norm_ops : ∀ {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} {I J : Desingularization.LogRegularModels.IdealSheaf k K} {w : Desingularization.LogRegularModels.SeminormPoint k K}, Desingularization.LogRegularModels.IsNormalVariety W → Desingularization.LogRegularModels.IsCoherentIdeal W I →
    Desingularization.LogRegularModels.IsCoherentIdeal W J → (∃ R ∈ W, w.HasCenter R) → Desingularization.LogRegularModels.idealNorm W (mulIdeal I J) w = Desingularization.LogRegularModels.idealNorm W I w * Desingularization.LogRegularModels.idealNorm W J w ∧
    Desingularization.LogRegularModels.idealNorm W (addIdeal I J) w = max (Desingularization.LogRegularModels.idealNorm W I w) (Desingularization.LogRegularModels.idealNorm W J w) ∧ (∀ n, Desingularization.LogRegularModels.idealNorm W (powIdeal I n) w = Desingularization.LogRegularModels.idealNorm W I w ^ n) ∧
    Desingularization.LogRegularModels.idealNorm W (integralClosureIdeal I) w = Desingularization.LogRegularModels.idealNorm W I w ∧ 0 ≤ Desingularization.LogRegularModels.idealNorm W I w ∧ Desingularization.LogRegularModels.idealNorm W I w ≤ 1 ∧
    ∀ R ∈ W, w.HasCenter R → (Desingularization.LogRegularModels.idealNorm W I w = 1 ↔ (1 : K) ∈ I R)
  norm_pull : ∀ {K : Type u} [Field K] [Algebra k K] {W W' : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {w : Desingularization.LogRegularModels.SeminormPoint k K}, Desingularization.LogRegularModels.IsNormalVariety W →
    Desingularization.LogRegularModels.IsNormalVariety W' → LiesOver W' W → Desingularization.LogRegularModels.IsCoherentIdeal W J → (∃ R ∈ W', w.HasCenter R) → Desingularization.LogRegularModels.idealNorm W' (Desingularization.LogRegularModels.pullback W J) w = Desingularization.LogRegularModels.idealNorm W J w
  norm_res : ∀ {K : Type u} [Field K] [Algebra k K] {V W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {w : Desingularization.LogRegularModels.SeminormPoint k K}, Desingularization.LogRegularModels.IsNormalVariety W → V ⊆ W →
    (∃ R ∈ V, w.HasCenter R) → Desingularization.LogRegularModels.idealNorm V J w = Desingularization.LogRegularModels.idealNorm W J w
  pow : ∀ {K : Type u} [Field K] [Algebra k K] (w : Desingularization.LogRegularModels.SeminormPoint k K) (t : ℝ), 0 < t → ∃ w', IsRpow w w' t ∧
    (∀ R, w'.HasCenter R ↔ w.HasCenter R) ∧ ∀ W J, Desingularization.LogRegularModels.IsNormalVariety W → Desingularization.LogRegularModels.IsCoherentIdeal W J → Desingularization.LogRegularModels.idealNorm W J w' = Desingularization.LogRegularModels.idealNorm W J w ^ t
  ext : ∀ {K : Type u} [Field K] [Algebra k K] {w w' : Desingularization.LogRegularModels.SeminormPoint k K} {A : Subalgebra k K}, w.R ∈ Desingularization.LogRegularModels.spec A → w'.R ∈ Desingularization.LogRegularModels.spec A →
    (∀ f ∈ A, w.v f = w'.v f) → w = w'

structure NormalizedBlowupModelProperties : Prop where
  var : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {W}, F.IsNormalizedBlowupModel W → Desingularization.LogRegularModels.IsNormalVariety W ∧ F.G.IsCoveredByInvariantCharts W ∧
    IsProperBirational W F.X ∧ F.IsAdmissibleIdeal W (Desingularization.LogRegularModels.pullback F.X F.π) ∧ F.tube W = F.tube F.X ∧
    ∀ R, (R ∈ W ∧ (1 : K) ∈ Desingularization.LogRegularModels.pullback F.X F.π R) ↔ (R ∈ F.X ∧ (1 : K) ∈ F.π R)
  self : ∀ {K : Type u} [Field K] [Algebra k K] {j} (F : Desingularization.LogRegularModels.TorusInvariantPair k K j), F.IsNormalizedBlowupModel F.X ∧ F.IsAdmissibleIdeal F.X F.π
  isModel_blowup : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {W J}, F.IsNormalizedBlowupModel W → F.IsAdmissibleIdeal W J → F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup W J)
  centre : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {W w}, F.IsNormalizedBlowupModel W → w ∈ F.tube F.X →
    ∃! R, R ∈ W ∧ w.HasCenter R
  surj : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {W R}, F.IsNormalizedBlowupModel W → R ∈ W →
    (∃ w ∈ F.tube F.X, w.R = ⊤ ∧ w.HasCenter R) ∧ ((1 : K) ∉ Desingularization.LogRegularModels.pullback F.X F.π R → ∃ w ∈ F.link, w.R = ⊤ ∧ w.HasCenter R)
  pos : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {W V J w}, F.IsNormalizedBlowupModel W → Desingularization.LogRegularModels.IsOpenSubspace V W → Desingularization.LogRegularModels.IsCoherentIdeal V J →
    Desingularization.LogRegularModels.IsCosupportedIn V J (Desingularization.LogRegularModels.pullback F.X F.π) → w ∈ F.tube V → 0 < Desingularization.LogRegularModels.idealNorm V J w
  qops : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {W V I J}, F.IsNormalizedBlowupModel W → Desingularization.LogRegularModels.IsOpenSubspace V W → F.IsAdmissibleIdeal V I →
    F.IsAdmissibleIdeal V J → F.IsAdmissibleIdeal V (mulIdeal I J) ∧ F.IsAdmissibleIdeal V (addIdeal I J) ∧ (∀ n, F.IsAdmissibleIdeal V (powIdeal I n)) ∧ F.IsAdmissibleIdeal V (integralClosureIdeal I) ∧
      F.IsAdmissibleIdeal V (radicalIdeal I)
  join : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {W W'}, F.IsNormalizedBlowupModel W → F.IsNormalizedBlowupModel W' →
    ∃ W'', F.IsNormalizedBlowupModel W'' ∧ IsProperBirational W'' W ∧ IsProperBirational W'' W'
  pullbackIdealQuasiCoherent : PullbackIsQuasiCoherent k
  piPow : ExistsPowIdealLe k
  closeUp : ClosureExtendsIdeal k
  blowupOfBlowup : BlowupComposition k
end Desingularization.SemistableReduction.BirationalAlgebra
