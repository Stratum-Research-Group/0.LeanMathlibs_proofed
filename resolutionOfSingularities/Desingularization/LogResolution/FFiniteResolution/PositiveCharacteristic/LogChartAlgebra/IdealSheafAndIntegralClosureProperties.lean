import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.SubalgebraSpecProperties
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
def IsRpow (w w' : SeminormPoint k K) (t : ℝ) : Prop := w'.R = w.R ∧ ∀ x, w'.v x = w.v x ^ t
def unitIdeal : IdealSheaf k K := fun R => (R : Set K)
end
variable (k : Type u) [Field k]

structure IdealSheafProperties : Prop where
  loc : ∀ {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} {J : IdealSheaf k K},
    (∀ R ∈ W, ∃ A S, IsAffineChart A ∧ R ∈ spec A ∧ IsGeneratedOn A J S ∧ ∃ f ∈ S, f ≠ 0) → IsCoherentIdeal W J
  sec_gen : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {J : IdealSheaf k K} {S}, IsGeneratedOn A J S →
    sectionsOnChart A J = spanIn A S ∧ IsGeneratedOn A J (sectionsOnChart A J)
  at_pt : ∀ {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} {J : IdealSheaf k K} {R}, IsOpenIn W W → IsCoherentIdeal W J → R ∈ W →
    J R ⊆ R ∧ spanIn R (J R) = J R ∧ ∃ T : Set K, T.Finite ∧ (∃ f ∈ T, f ≠ 0) ∧ J R = spanIn R T
  inv_loc : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading k K j} {W : BirationalSpace k K} {J : IdealSheaf k K},
    (∀ R ∈ W, ∃ A S, IsAffineChart A ∧ G.IsGradedSubalgebra A ∧ R ∈ spec A ∧ IsGeneratedOn A J S ∧ ∀ f ∈ S, IsHomogeneous G f) → G.IsHomogeneousIdeal W J
  inv_fin : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading k K j} {W : BirationalSpace k K} {J : IdealSheaf k K} {A},
    IsCoherentIdeal W J → G.IsHomogeneousIdeal W J → IsAffineChart A → G.IsGradedSubalgebra A → spec A ⊆ W →
    ∃ S : Set K, S.Finite ∧ IsGeneratedOn A J S ∧ (∀ f ∈ S, IsHomogeneous G f) ∧ (∀ f ∈ S, f ≠ 0) ∧ S.Nonempty
  gen : ∀ {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} {J : IdealSheaf k K} {R R'}, IsNormalSeparatedVariety W → IsCoherentIdeal W J →
    R ∈ W → R' ∈ W → R ≤ R' → J R' = spanIn R' (J R)
  pull_at : ∀ {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} {J : IdealSheaf k K} {R S}, IsNormalSeparatedVariety W → R ∈ W → IsLocalSubalgebra S →
    Dominates S R → pullback W J S = spanIn S (J R)
  pull_self : ∀ {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} {J : IdealSheaf k K} {R}, IsNormalSeparatedVariety W → IsCoherentIdeal W J → R ∈ W →
    pullback W J R = J R
  pull_pull : ∀ {K : Type u} [Field K] [Algebra k K] {W W' : BirationalSpace k K} {J : IdealSheaf k K} {S}, IsNormalSeparatedVariety W → IsNormalSeparatedVariety W' →
    LiesOver W' W → IsLocalSubalgebra S → (∃ R' ∈ W', Dominates S R') → pullback W' (pullback W J) S = pullback W J S
  pull_idl : ∀ {K : Type u} [Field K] [Algebra k K] {W W' : BirationalSpace k K} {J : IdealSheaf k K}, IsNormalSeparatedVariety W → IsOpenIn W' W' →
    LiesOver W' W → IsCoherentIdeal W J → IsCoherentIdeal W' (pullback W J) ∧ (∀ π, IsCosupportedIn W J π → IsCosupportedIn W' (pullback W J) (pullback W π)) ∧
    ∀ {j} (G : TorusGrading k K j), G.IsCoveredByGradedCharts W → G.IsCoveredByGradedCharts W' → G.IsHomogeneousIdeal W J → G.IsHomogeneousIdeal W' (pullback W J)
  pull_ops : ∀ {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} {I J : IdealSheaf k K} {S}, IsNormalSeparatedVariety W → IsLocalSubalgebra S →
    (∃ R ∈ W, Dominates S R) → pullback W (mulIdeal I J) S = mulIdeal (pullback W I) (pullback W J) S ∧
    pullback W (addIdeal I J) S = addIdeal (pullback W I) (pullback W J) S ∧ ∀ n, pullback W (powIdeal I n) S = powIdeal (pullback W I) n S
  ops : ∀ {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} {I J : IdealSheaf k K}, IsCoherentIdeal W I → IsCoherentIdeal W J →
    IsCoherentIdeal W (mulIdeal I J) ∧ IsCoherentIdeal W (addIdeal I J) ∧ (∀ n, IsCoherentIdeal W (powIdeal I n)) ∧ IsCoherentIdeal W (radicalIdeal I) ∧ IsCoherentIdeal W unitIdeal
  ops_inv : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading k K j} {W : BirationalSpace k K} {I J : IdealSheaf k K},
    IsCoherentIdeal W I → G.IsHomogeneousIdeal W I → G.IsHomogeneousIdeal W J → G.IsHomogeneousIdeal W (mulIdeal I J) ∧ G.IsHomogeneousIdeal W (addIdeal I J) ∧ (∀ n, G.IsHomogeneousIdeal W (powIdeal I n)) ∧
    G.IsHomogeneousIdeal W (radicalIdeal I) ∧ G.IsHomogeneousIdeal W unitIdeal
  ops_cos : ∀ {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} {I J π : IdealSheaf k K}, IsOpenIn W W → IsCoherentIdeal W I → IsCoherentIdeal W J →
    IsCosupportedIn W I π → (IsCosupportedIn W J π → IsCosupportedIn W (mulIdeal I J) π) ∧ IsCosupportedIn W (addIdeal I J) π ∧ IsCosupportedIn W (addIdeal J I) π ∧
    (∀ n, IsCosupportedIn W (powIdeal I n) π) ∧ IsCosupportedIn W (radicalIdeal I) π ∧ IsCosupportedIn W I I
  pow_le : ∀ {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} {J π : IdealSheaf k K}, IsNormalSeparatedVariety W → IsCoherentIdeal W J → IsCoherentIdeal W π →
    IsCosupportedIn W J π → ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ R ∈ W, powIdeal π M R ⊆ J R
  unit_open : ∀ {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} {J : IdealSheaf k K}, IsOpenIn W W → IsCoherentIdeal W J →
    IsOpenIn {R ∈ W | (1 : K) ∈ J R} W ∧ IsOpenIn {R ∈ W | IsPrincipalAt J R} W ∧
    ∀ {j} (G : TorusGrading k K j), G.IsCoveredByGradedCharts W → G.IsHomogeneousIdeal W J → G.IsCoveredByGradedCharts {R ∈ W | (1 : K) ∈ J R}
  le_open : ∀ {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} {I J : IdealSheaf k K}, IsOpenIn W W → IsCoherentIdeal W I → IsCoherentIdeal W J →
    IsOpenIn {R ∈ W | I R ⊆ J R} W ∧
    ∀ {j} (G : TorusGrading k K j), G.IsCoveredByGradedCharts W → G.IsHomogeneousIdeal W I → G.IsHomogeneousIdeal W J → G.IsCoveredByGradedCharts {R ∈ W | I R ⊆ J R}
  compl : ∀ {K : Type u} [Field K] [Algebra k K] {V W : BirationalSpace k K}, IsNormalSeparatedVariety W → IsOpenIn V W → V.Nonempty →
    let I : IdealSheaf k K := fun R => {f | f ∈ R ∧ ∀ R' ∈ W, R ≤ R' → R' ∉ V → f ∈ nonUnitsIn R'}
    IsCoherentIdeal W I ∧ (∀ R ∈ W, (1 : K) ∈ I R ↔ R ∈ V) ∧
    ∀ {j} (G : TorusGrading k K j), G.IsCoveredByGradedCharts W → G.IsCoveredByGradedCharts V → G.IsHomogeneousIdeal W I
  closure : ∀ {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} {ξ}, IsNormalSeparatedVariety W → ξ ∈ W → ξ ≠ ⊤ →
    IsCoherentIdeal W (fun R => {f | f ∈ R ∧ (R ≤ ξ → f ∈ nonUnitsIn ξ)}) ∧ IsOpenIn {R ∈ W | ¬ R ≤ ξ} W

structure IntegralClosureProperties : Prop where
  val : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {I : Set K} {f : K},
    f ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I ↔ ∀ O, IsValuationSubalgebra O → R ≤ O → f ∈ spanIn O I
  val_dom : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {I : Set K} {f : K}, IsLocalSubalgebra R →
    (f ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I ↔ ∀ O, IsValuationSubalgebra O → Dominates O R → f ∈ spanIn O I)
  span : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {I : Set K},
    spanIn R (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I ∧ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (spanIn R I) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I ∧ spanIn R I ⊆ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I ∧ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I
  mono : ∀ {K : Type u} [Field K] [Algebra k K] {R R' : Subalgebra k K} {I I' : Set K}, R ≤ R' → I ⊆ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R' I' →
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I ⊆ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R' I'
  mul : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {I J : Set K} {f g : K}, f ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I → g ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R J →
    f * g ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R ((Submodule.span R I * Submodule.span R J : Submodule R K) : Set K)
  pow : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {I : Set K} {f : K} {n : ℕ}, 0 < n →
    (f ^ n ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R ((Submodule.span R I ^ n : Submodule R K) : Set K) ↔ f ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I)
  princ : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {g : K}, IsNormal R → Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R {g} = spanIn R {g}
  sub : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {I : Set K}, IsNormal R → I ⊆ R →
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I ⊆ radicalIn R I
  loc : ∀ {K : Type u} [Field K] [Algebra k K] {A R : Subalgebra k K} {I : Set K}, IsLocalizationOf A R →
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I = spanIn R (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal A I)
  idl : ∀ {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} {J : IdealSheaf k K}, IsCoherentIdeal W J → IsCoherentIdeal W (integralClosureIdeal J)
  norm : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {I : Set K} {f : K} {w : SeminormPoint k K} {t : ℝ},
    w.HasCenterOn R → I ⊆ w.R → f ∈ w.R → f ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I → 0 ≤ t → (∀ g ∈ I, w.v g ≤ t) → w.v f ≤ t
def IntegralClosurePreservesInvariance : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading k K j} {W : BirationalSpace k K} {J : IdealSheaf k K},
  IsCoherentIdeal W J → G.IsHomogeneousIdeal W J → G.IsHomogeneousIdeal W (integralClosureIdeal J)

structure ValuativeCriterion : Prop where
  dvr : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K}, IsPoint R → R ≠ ⊤ →
    ∃ O, IsValuationSubalgebra O ∧ IsDiscreteValuationRing O ∧ Dominates O R
  ofDvr : ∀ {K : Type u} [Field K] [Algebra k K] {O : Subalgebra k K}, IsValuationSubalgebra O → IsDiscreteValuationRing O →
    ∃ w : SeminormPoint k K, w.R = ⊤ ∧ w.HasCenterOn O ∧ ∀ x, x ∈ O ↔ w.v x ≤ 1
  ex : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K}, IsPoint R → ∃ w : SeminormPoint k K, w.R = ⊤ ∧ w.HasCenterOn R
  test : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {T : Set K} {f : K}, IsPoint R → T.Finite →
    (∃ g ∈ T, g ≠ 0) → (f ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R T ↔ ∀ w : SeminormPoint k K, w.R = ⊤ → w.HasCenterOn R → ∃ g ∈ T, w.v f ≤ w.v g)
  mem : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {f : K}, IsPoint R →
    (f ∈ R ↔ ∀ w : SeminormPoint k K, w.R = ⊤ → w.HasCenterOn R → w.v f ≤ 1)

structure NormalizedBlowupProperties : Prop where
  blc_chart : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {S : Set K} {s}, IsAffineChart A → S.Finite →
    IsAffineChart (normalizedBlowupChart A S s) ∧ ∀ {j} (G : TorusGrading k K j), G.IsGradedSubalgebra A → (∀ f ∈ S, IsHomogeneous G f) → IsHomogeneous G s → G.IsGradedSubalgebra (normalizedBlowupChart A S s)
  charts : ∀ {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} {J : IdealSheaf k K} {A S R'}, IsNormalSeparatedVariety W → spec A ⊆ W →
    IsGeneratedOn A J S → ((R' ∈ normalizedBlowup W J ∧ A ≤ R') ↔ ∃ s ∈ S, s ≠ 0 ∧ R' ∈ spec (normalizedBlowupChart A S s))
  at_pt : ∀ {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} {J : IdealSheaf k K} {R R'} {S : Set K}, IsNormalSeparatedVariety W → IsCoherentIdeal W J →
    R ∈ W → J R = spanIn R S → ((R' ∈ normalizedBlowup W J ∧ R ≤ R') ↔ ∃ s ∈ S, s ≠ 0 ∧ R' ∈ spec (normalizedBlowupChart R S s))
  var : ∀ {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} {J : IdealSheaf k K}, IsNormalSeparatedVariety W → IsCoherentIdeal W J →
    IsNormalSeparatedVariety (normalizedBlowup W J) ∧ IsModification (normalizedBlowup W J) W ∧ (∀ R ∈ normalizedBlowup W J, IsPrincipalAt (pullback W J) R) ∧
    ∀ {j} (G : TorusGrading k K j), G.IsCoveredByGradedCharts W → G.IsHomogeneousIdeal W J → G.IsCoveredByGradedCharts (normalizedBlowup W J)
  up : ∀ {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} {J : IdealSheaf k K} {R S}, IsNormalSeparatedVariety W → IsCoherentIdeal W J → R ∈ W →
    IsLocalSubalgebra S → IsNormal S → Dominates S R → (∃ g, spanIn S (J R) = spanIn S {g}) → ∃ R' ∈ normalizedBlowup W J, Dominates S R'
  of_princ : ∀ {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} {J : IdealSheaf k K} {R}, IsNormalSeparatedVariety W → IsCoherentIdeal W J → R ∈ W →
    (R ∈ normalizedBlowup W J ↔ IsPrincipalAt J R)
  res : ∀ {K : Type u} [Field K] [Algebra k K] {V W : BirationalSpace k K} {J : IdealSheaf k K}, IsNormalSeparatedVariety W → IsCoherentIdeal W J → IsOpenIn V W →
    normalizedBlowup V J = {R' ∈ normalizedBlowup W J | ∃ R ∈ V, Dominates R' R} ∧ IsOpenIn (normalizedBlowup V J) (normalizedBlowup W J)
  congr : ∀ {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} {I J : IdealSheaf k K}, (∀ R ∈ W, I R = J R) → normalizedBlowup W I = normalizedBlowup W J

structure NormalizedBlowupUniversalProperties : Prop where
  eq_of : ∀ {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} {I J : IdealSheaf k K}, IsNormalSeparatedVariety W → IsCoherentIdeal W I → IsCoherentIdeal W J →
    (∀ R ∈ normalizedBlowup W J, IsPrincipalAt (pullback W I) R) → (∀ R ∈ normalizedBlowup W I, IsPrincipalAt (pullback W J) R) → normalizedBlowup W I = normalizedBlowup W J
  over_iff : ∀ {K : Type u} [Field K] [Algebra k K] {W W' : BirationalSpace k K} {I : IdealSheaf k K}, IsNormalSeparatedVariety W → IsCoherentIdeal W I →
    (∀ R ∈ W', IsPoint R) → LiesOver W' W → ((∀ R ∈ W', IsPrincipalAt (pullback W I) R) ↔ LiesOver W' (normalizedBlowup W I))
  mul : ∀ {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} {I J : IdealSheaf k K}, IsNormalSeparatedVariety W → IsCoherentIdeal W I → IsCoherentIdeal W J →
    normalizedBlowup W (mulIdeal I J) = normalizedBlowup (normalizedBlowup W I) (pullback W J) ∧ normalizedBlowup W (mulIdeal I J) = normalizedBlowup W (mulIdeal J I)
  icl : ∀ {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} {I J : IdealSheaf k K}, IsNormalSeparatedVariety W → IsCoherentIdeal W I → IsCoherentIdeal W J →
    (∀ R ∈ W, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (I R) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (J R)) → normalizedBlowup W I = normalizedBlowup W J
  pow : ∀ {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} {I : IdealSheaf k K} {n : ℕ}, IsNormalSeparatedVariety W → IsCoherentIdeal W I → 0 < n →
    normalizedBlowup W (powIdeal I n) = normalizedBlowup W I
  modif_trans : ∀ {K : Type u} [Field K] [Algebra k K] {W W' W'' : BirationalSpace k K}, IsNormalSeparatedVariety W → IsNormalSeparatedVariety W' →
    IsModification W' W → IsModification W'' W' → IsModification W'' W
  icl_test : ∀ {K : Type u} [Field K] [Algebra k K] {W W' : BirationalSpace k K} {R} {I : Set K} {f : K}, IsNormalSeparatedVariety W → IsModification W' W →
    (∀ R' ∈ W', IsLocalSubalgebra R') → R ∈ W → (f ∈ GlobalPresentations.integralClosureIdeal R I ↔ ∀ R' ∈ W', Dominates R' R → f ∈ GlobalPresentations.integralClosureIdeal R' I)
  surj : ∀ {K : Type u} [Field K] [Algebra k K] {W W' : BirationalSpace k K} {R}, IsNormalSeparatedVariety W → IsModification W' W → (∀ R' ∈ W', IsLocalSubalgebra R') →
    R ∈ W → ∃ R' ∈ W', Dominates R' R
  normalizedBlowupVariety : NormalizedBlowupIsVariety k

def ClosureExtensionOfIdeal : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {V W : BirationalSpace k K} {J : IdealSheaf k K}, IsNormalSeparatedVariety W → IsNormalSeparatedVariety V →
  IsCoherentIdeal V J → IsCoherentIdeal W (extendFromOpen V J) ∧ (∀ R ∈ V, extendFromOpen V J R = J R) ∧
  (∀ π, IsCoherentIdeal W π → IsCosupportedIn V J (pullback W π) → IsCosupportedIn W (extendFromOpen V J) π) ∧
  ∀ {j} (G : TorusGrading k K j), G.IsCoveredByGradedCharts W → G.IsCoveredByGradedCharts V → G.IsHomogeneousIdeal V J → G.IsHomogeneousIdeal W (extendFromOpen V J)
def NormalizedBlowupCompEqBlowupMul : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {X : BirationalSpace k K} {J J' : IdealSheaf k K}, IsNormalSeparatedVariety X → IsCoherentIdeal X J →
  IsCoherentIdeal (normalizedBlowup X J) J' → ∃ d₀ : ℕ, ∀ d ≥ d₀,
    (∀ R ∈ normalizedBlowup X J, pullback X (extendFromOpen (normalizedBlowup X J) (mulIdeal (powIdeal (pullback X J) d) J')) R = mulIdeal (powIdeal (pullback X J) d) J' R) ∧
    normalizedBlowup X (extendFromOpen (normalizedBlowup X J) (mulIdeal (powIdeal (pullback X J) d) J')) = normalizedBlowup (normalizedBlowup X J) J'

structure ValuativePointProperties : Prop where
  loc : ∀ {K : Type u} [Field K] [Algebra k K] (w : SeminormPoint k K), IsLocalSubalgebra w.R
  cen_loc : ∀ {K : Type u} [Field K] [Algebra k K] {w : SeminormPoint k K} {R}, w.HasCenterOn R → IsLocalSubalgebra R
  cen_ex : ∀ {K : Type u} [Field K] [Algebra k K] {w : SeminormPoint k K} {A : Subalgebra k K}, A ≤ w.R → (∀ f ∈ A, w.v f ≤ 1) →
    ∃ R ∈ spec A, w.HasCenterOn R
  cen_val : ∀ {K : Type u} [Field K] [Algebra k K] (w : SeminormPoint k K), ∃ O, IsValuationSubalgebra O ∧ ∀ R, w.HasCenterOn R → Dominates O R
  cen_uniq : ∀ {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} {w : SeminormPoint k K} {R R'}, IsNormalSeparatedVariety W → R ∈ W → R' ∈ W →
    w.HasCenterOn R → w.HasCenterOn R' → R = R'
  norm : ∀ {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} {J : IdealSheaf k K} {w : SeminormPoint k K} {R} {T : Set K}, IsNormalSeparatedVariety W →
    R ∈ W → w.HasCenterOn R → T.Finite → T.Nonempty → T ⊆ R → J R = spanIn R T →
    (∃ g ∈ T, idealNorm W J w = w.v g) ∧ ∀ f ∈ J R, w.v f ≤ idealNorm W J w
  norm_ops : ∀ {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} {I J : IdealSheaf k K} {w : SeminormPoint k K}, IsNormalSeparatedVariety W → IsCoherentIdeal W I →
    IsCoherentIdeal W J → (∃ R ∈ W, w.HasCenterOn R) → idealNorm W (mulIdeal I J) w = idealNorm W I w * idealNorm W J w ∧
    idealNorm W (addIdeal I J) w = max (idealNorm W I w) (idealNorm W J w) ∧ (∀ n, idealNorm W (powIdeal I n) w = idealNorm W I w ^ n) ∧
    idealNorm W (integralClosureIdeal I) w = idealNorm W I w ∧ 0 ≤ idealNorm W I w ∧ idealNorm W I w ≤ 1 ∧
    ∀ R ∈ W, w.HasCenterOn R → (idealNorm W I w = 1 ↔ (1 : K) ∈ I R)
  norm_pull : ∀ {K : Type u} [Field K] [Algebra k K] {W W' : BirationalSpace k K} {J : IdealSheaf k K} {w : SeminormPoint k K}, IsNormalSeparatedVariety W →
    IsNormalSeparatedVariety W' → LiesOver W' W → IsCoherentIdeal W J → (∃ R ∈ W', w.HasCenterOn R) → idealNorm W' (pullback W J) w = idealNorm W J w
  norm_res : ∀ {K : Type u} [Field K] [Algebra k K] {V W : BirationalSpace k K} {J : IdealSheaf k K} {w : SeminormPoint k K}, IsNormalSeparatedVariety W → V ⊆ W →
    (∃ R ∈ V, w.HasCenterOn R) → idealNorm V J w = idealNorm W J w
  pow : ∀ {K : Type u} [Field K] [Algebra k K] (w : SeminormPoint k K) (t : ℝ), 0 < t → ∃ w', IsRpow w w' t ∧
    (∀ R, w'.HasCenterOn R ↔ w.HasCenterOn R) ∧ ∀ W J, IsNormalSeparatedVariety W → IsCoherentIdeal W J → idealNorm W J w' = idealNorm W J w ^ t
  ext : ∀ {K : Type u} [Field K] [Algebra k K] {w w' : SeminormPoint k K} {A : Subalgebra k K}, w.R ∈ spec A → w'.R ∈ spec A →
    (∀ f ∈ A, w.v f = w'.v f) → w = w'

structure ModelProperties : Prop where
  var : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {W}, F.IsNormalizedBlowup W → IsNormalSeparatedVariety W ∧ F.G.IsCoveredByGradedCharts W ∧
    IsModification W F.X ∧ F.IsAdmissibleIdeal W (pullback F.X F.π) ∧ F.tube W = F.tube F.X ∧
    ∀ R, (R ∈ W ∧ (1 : K) ∈ pullback F.X F.π R) ↔ (R ∈ F.X ∧ (1 : K) ∈ F.π R)
  self : ∀ {K : Type u} [Field K] [Algebra k K] {j} (F : TorusVarietyWithBoundary k K j), F.IsNormalizedBlowup F.X ∧ F.IsAdmissibleIdeal F.X F.π
  isModel_normalizedBlowup : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {W J}, F.IsNormalizedBlowup W → F.IsAdmissibleIdeal W J → F.IsNormalizedBlowup (normalizedBlowup W J)
  centre : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {W w}, F.IsNormalizedBlowup W → w ∈ F.tube F.X →
    ∃! R, R ∈ W ∧ w.HasCenterOn R
  surj : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {W R}, F.IsNormalizedBlowup W → R ∈ W →
    (∃ w ∈ F.tube F.X, w.R = ⊤ ∧ w.HasCenterOn R) ∧ ((1 : K) ∉ pullback F.X F.π R → ∃ w ∈ F.normalizedTube, w.R = ⊤ ∧ w.HasCenterOn R)
  pos : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {W V J w}, F.IsNormalizedBlowup W → IsOpenIn V W → IsCoherentIdeal V J →
    IsCosupportedIn V J (pullback F.X F.π) → w ∈ F.tube V → 0 < idealNorm V J w
  qops : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {W V I J}, F.IsNormalizedBlowup W → IsOpenIn V W → F.IsAdmissibleIdeal V I →
    F.IsAdmissibleIdeal V J → F.IsAdmissibleIdeal V (mulIdeal I J) ∧ F.IsAdmissibleIdeal V (addIdeal I J) ∧ (∀ n, F.IsAdmissibleIdeal V (powIdeal I n)) ∧ F.IsAdmissibleIdeal V (integralClosureIdeal I) ∧
      F.IsAdmissibleIdeal V (radicalIdeal I)
  join : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {W W'}, F.IsNormalizedBlowup W → F.IsNormalizedBlowup W' →
    ∃ W'', F.IsNormalizedBlowup W'' ∧ IsModification W'' W ∧ IsModification W'' W'
  pullbackIdealQuasiCoherent : PullbackIsAdmissible k
  piPow : BoundaryPowSubsetIdeal k
  closeUp : CloseUpExtendsIdeal k
  normalizedBlowupComp : BlowupCompExists k
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
