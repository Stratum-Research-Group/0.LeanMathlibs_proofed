import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]
def IsRpow (w w' : LocalSeminorm k K) (t : ℝ) : Prop := w'.R = w.R ∧ ∀ x, w'.v x = w.v x ^ t
def unitIdeal : IdealSheaf k K := fun R => (R : Set K)
end
variable (k : Type u) [CommRing k]

structure IdealSheafProperties : Prop where
  loc : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {W : PointSpace k K} {J : IdealSheaf k K},
    (∀ R ∈ W, ∃ A S, IsNormalAffineChart A ∧ R ∈ spec A ∧ IsGeneratedOn A J S ∧ ∃ f ∈ S, f ≠ 0) → IsCoherentIdeal W J
  sec_gen : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {A : Subalgebra k K} {J : IdealSheaf k K} {S}, IsGeneratedOn A J S →
    sections A J = spanIn A S ∧ IsGeneratedOn A J (sections A J)
  at_pt : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {W : PointSpace k K} {J : IdealSheaf k K} {R}, IsOpenSubspace W W → IsCoherentIdeal W J → R ∈ W →
    J R ⊆ R ∧ spanIn R (J R) = J R ∧ ∃ T : Set K, T.Finite ∧ (∃ f ∈ T, f ≠ 0) ∧ J R = spanIn R T
  inv_loc : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {j} {G : TorusGrading k K j} {W : PointSpace k K} {J : IdealSheaf k K},
    (∀ R ∈ W, ∃ A S, IsNormalAffineChart A ∧ G.IsHomogeneous A ∧ R ∈ spec A ∧ IsGeneratedOn A J S ∧ ∀ f ∈ S, IsHomogeneous G f) → G.IsHomogeneousIdeal W J
  inv_fin : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {j} {G : TorusGrading k K j} {W : PointSpace k K} {J : IdealSheaf k K} {A},
    IsCoherentIdeal W J → G.IsHomogeneousIdeal W J → IsNormalAffineChart A → G.IsHomogeneous A → spec A ⊆ W →
    ∃ S : Set K, S.Finite ∧ IsGeneratedOn A J S ∧ (∀ f ∈ S, IsHomogeneous G f) ∧ (∀ f ∈ S, f ≠ 0) ∧ S.Nonempty
  gen : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {W : PointSpace k K} {J : IdealSheaf k K} {R R'}, IsNormalVariety W → IsCoherentIdeal W J →
    R ∈ W → R' ∈ W → R ≤ R' → J R' = spanIn R' (J R)
  pull_at : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {W : PointSpace k K} {J : IdealSheaf k K} {R S}, IsNormalVariety W → R ∈ W → IsLocalSubalgebra S →
    Dominates S R → pullback W J S = spanIn S (J R)
  pull_self : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {W : PointSpace k K} {J : IdealSheaf k K} {R}, IsNormalVariety W → IsCoherentIdeal W J → R ∈ W →
    pullback W J R = J R
  pull_pull : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {W W' : PointSpace k K} {J : IdealSheaf k K} {S}, IsNormalVariety W → IsNormalVariety W' →
    LiesOver W' W → IsLocalSubalgebra S → (∃ R' ∈ W', Dominates S R') → pullback W' (pullback W J) S = pullback W J S
  pull_idl : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {W W' : PointSpace k K} {J : IdealSheaf k K}, IsNormalVariety W → IsOpenSubspace W' W' →
    LiesOver W' W → IsCoherentIdeal W J → IsCoherentIdeal W' (pullback W J) ∧ (∀ π, IsCosupportedIn W J π → IsCosupportedIn W' (pullback W J) (pullback W π)) ∧
    ∀ {j} (G : TorusGrading k K j), G.IsCoveredByHomogeneousCharts W → G.IsCoveredByHomogeneousCharts W' → G.IsHomogeneousIdeal W J → G.IsHomogeneousIdeal W' (pullback W J)
  pull_ops : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {W : PointSpace k K} {I J : IdealSheaf k K} {S}, IsNormalVariety W → IsLocalSubalgebra S →
    (∃ R ∈ W, Dominates S R) → pullback W (idealMul I J) S = idealMul (pullback W I) (pullback W J) S ∧
    pullback W (idealAdd I J) S = idealAdd (pullback W I) (pullback W J) S ∧ ∀ n, pullback W (idealPow I n) S = idealPow (pullback W I) n S
  ops : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {W : PointSpace k K} {I J : IdealSheaf k K}, IsCoherentIdeal W I → IsCoherentIdeal W J →
    IsCoherentIdeal W (idealMul I J) ∧ IsCoherentIdeal W (idealAdd I J) ∧ (∀ n, IsCoherentIdeal W (idealPow I n)) ∧ IsCoherentIdeal W (radicalIdeal I) ∧ IsCoherentIdeal W unitIdeal
  ops_inv : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {j} {G : TorusGrading k K j} {W : PointSpace k K} {I J : IdealSheaf k K},
    IsCoherentIdeal W I → G.IsHomogeneousIdeal W I → G.IsHomogeneousIdeal W J → G.IsHomogeneousIdeal W (idealMul I J) ∧ G.IsHomogeneousIdeal W (idealAdd I J) ∧ (∀ n, G.IsHomogeneousIdeal W (idealPow I n)) ∧
    G.IsHomogeneousIdeal W (radicalIdeal I) ∧ G.IsHomogeneousIdeal W unitIdeal
  ops_cos : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {W : PointSpace k K} {I J π : IdealSheaf k K}, IsOpenSubspace W W → IsCoherentIdeal W I → IsCoherentIdeal W J →
    IsCosupportedIn W I π → (IsCosupportedIn W J π → IsCosupportedIn W (idealMul I J) π) ∧ IsCosupportedIn W (idealAdd I J) π ∧ IsCosupportedIn W (idealAdd J I) π ∧
    (∀ n, IsCosupportedIn W (idealPow I n) π) ∧ IsCosupportedIn W (radicalIdeal I) π ∧ IsCosupportedIn W I I
  pow_le : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {W : PointSpace k K} {J π : IdealSheaf k K}, IsNormalVariety W → IsCoherentIdeal W J → IsCoherentIdeal W π →
    IsCosupportedIn W J π → ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ R ∈ W, idealPow π M R ⊆ J R
  unit_open : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {W : PointSpace k K} {J : IdealSheaf k K}, IsOpenSubspace W W → IsCoherentIdeal W J →
    IsOpenSubspace {R ∈ W | (1 : K) ∈ J R} W ∧ IsOpenSubspace {R ∈ W | IsPrincipalAt J R} W ∧
    ∀ {j} (G : TorusGrading k K j), G.IsCoveredByHomogeneousCharts W → G.IsHomogeneousIdeal W J → G.IsCoveredByHomogeneousCharts {R ∈ W | (1 : K) ∈ J R}
  le_open : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {W : PointSpace k K} {I J : IdealSheaf k K}, IsOpenSubspace W W → IsCoherentIdeal W I → IsCoherentIdeal W J →
    IsOpenSubspace {R ∈ W | I R ⊆ J R} W ∧
    ∀ {j} (G : TorusGrading k K j), G.IsCoveredByHomogeneousCharts W → G.IsHomogeneousIdeal W I → G.IsHomogeneousIdeal W J → G.IsCoveredByHomogeneousCharts {R ∈ W | I R ⊆ J R}
  compl : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {V W : PointSpace k K}, IsNormalVariety W → IsOpenSubspace V W → V.Nonempty →
    let I : IdealSheaf k K := fun R => {f | f ∈ R ∧ ∀ R' ∈ W, R ≤ R' → R' ∉ V → f ∈ nonUnitsIn R'}
    IsCoherentIdeal W I ∧ (∀ R ∈ W, (1 : K) ∈ I R ↔ R ∈ V) ∧
    ∀ {j} (G : TorusGrading k K j), G.IsCoveredByHomogeneousCharts W → G.IsCoveredByHomogeneousCharts V → G.IsHomogeneousIdeal W I
  closure : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {W : PointSpace k K} {ξ}, IsNormalVariety W → ξ ∈ W → ξ ≠ ⊤ →
    IsCoherentIdeal W (fun R => {f | f ∈ R ∧ (R ≤ ξ → f ∈ nonUnitsIn ξ)}) ∧ IsOpenSubspace {R ∈ W | ¬ R ≤ ξ} W

structure IntegralClosureProperties : Prop where
  val : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {R : Subalgebra k K} {I : Set K} {f : K},
    f ∈ idealIntegralClosure R I ↔ ∀ O, IsValuationSubalgebra O → R ≤ O → f ∈ spanIn O I
  val_dom : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {R : Subalgebra k K} {I : Set K} {f : K}, IsLocalSubalgebra R →
    (f ∈ idealIntegralClosure R I ↔ ∀ O, IsValuationSubalgebra O → Dominates O R → f ∈ spanIn O I)
  span : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {R : Subalgebra k K} {I : Set K},
    spanIn R (idealIntegralClosure R I) = idealIntegralClosure R I ∧ idealIntegralClosure R (spanIn R I) = idealIntegralClosure R I ∧ spanIn R I ⊆ idealIntegralClosure R I ∧ idealIntegralClosure R (idealIntegralClosure R I) = idealIntegralClosure R I
  mono : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {R R' : Subalgebra k K} {I I' : Set K}, R ≤ R' → I ⊆ idealIntegralClosure R' I' →
    idealIntegralClosure R I ⊆ idealIntegralClosure R' I'
  mul : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {R : Subalgebra k K} {I J : Set K} {f g : K}, f ∈ idealIntegralClosure R I → g ∈ idealIntegralClosure R J →
    f * g ∈ idealIntegralClosure R ((Submodule.span R I * Submodule.span R J : Submodule R K) : Set K)
  pow : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {R : Subalgebra k K} {I : Set K} {f : K} {n : ℕ}, 0 < n →
    (f ^ n ∈ idealIntegralClosure R ((Submodule.span R I ^ n : Submodule R K) : Set K) ↔ f ∈ idealIntegralClosure R I)
  princ : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {R : Subalgebra k K} {g : K}, IsNormal R → idealIntegralClosure R {g} = spanIn R {g}
  sub : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {R : Subalgebra k K} {I : Set K}, IsNormal R → I ⊆ R →
    idealIntegralClosure R I ⊆ radicalIn R I
  loc : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {A R : Subalgebra k K} {I : Set K}, IsLocalizationOf A R →
    idealIntegralClosure R I = spanIn R (idealIntegralClosure A I)
  idl : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {W : PointSpace k K} {J : IdealSheaf k K}, IsCoherentIdeal W J → IsCoherentIdeal W (integralClosureIdeal J)
  norm : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {R : Subalgebra k K} {I : Set K} {f : K} {w : LocalSeminorm k K} {t : ℝ},
    w.IsCentredAt R → I ⊆ w.R → f ∈ w.R → f ∈ idealIntegralClosure R I → 0 ≤ t → (∀ g ∈ I, w.v g ≤ t) → w.v f ≤ t
def IntegralClosureInvariant : Prop := ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {j} {G : TorusGrading k K j} {W : PointSpace k K} {J : IdealSheaf k K},
  IsCoherentIdeal W J → G.IsHomogeneousIdeal W J → G.IsHomogeneousIdeal W (integralClosureIdeal J)

structure ValuativeCriterion : Prop where
  dvr : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {R : Subalgebra k K}, IsChartPoint R → R ≠ ⊤ →
    ∃ O, IsValuationSubalgebra O ∧ IsDiscreteValuationRing O ∧ Dominates O R
  ofDvr : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {O : Subalgebra k K}, IsValuationSubalgebra O → IsDiscreteValuationRing O →
    ∃ w : LocalSeminorm k K, w.R = ⊤ ∧ w.IsCentredAt O ∧ ∀ x, x ∈ O ↔ w.v x ≤ 1
  ex : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {R : Subalgebra k K}, IsChartPoint R → ∃ w : LocalSeminorm k K, w.R = ⊤ ∧ w.IsCentredAt R
  test : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {R : Subalgebra k K} {T : Set K} {f : K}, IsChartPoint R → T.Finite →
    (∃ g ∈ T, g ≠ 0) → (f ∈ idealIntegralClosure R T ↔ ∀ w : LocalSeminorm k K, w.R = ⊤ → w.IsCentredAt R → ∃ g ∈ T, w.v f ≤ w.v g)
  mem : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {R : Subalgebra k K} {f : K}, IsChartPoint R →
    (f ∈ R ↔ ∀ w : LocalSeminorm k K, w.R = ⊤ → w.IsCentredAt R → w.v f ≤ 1)

structure NormalizedBlowupProperties : Prop where
  blc_chart : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {A : Subalgebra k K} {S : Set K} {s}, IsNormalAffineChart A → S.Finite →
    IsNormalAffineChart (normalizedBlowupChart A S s) ∧ ∀ {j} (G : TorusGrading k K j), G.IsHomogeneous A → (∀ f ∈ S, IsHomogeneous G f) → IsHomogeneous G s → G.IsHomogeneous (normalizedBlowupChart A S s)
  charts : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {W : PointSpace k K} {J : IdealSheaf k K} {A S R'}, IsNormalVariety W → spec A ⊆ W →
    IsGeneratedOn A J S → ((R' ∈ normalizedBlowup W J ∧ A ≤ R') ↔ ∃ s ∈ S, s ≠ 0 ∧ R' ∈ spec (normalizedBlowupChart A S s))
  at_pt : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {W : PointSpace k K} {J : IdealSheaf k K} {R R'} {S : Set K}, IsNormalVariety W → IsCoherentIdeal W J →
    R ∈ W → J R = spanIn R S → ((R' ∈ normalizedBlowup W J ∧ R ≤ R') ↔ ∃ s ∈ S, s ≠ 0 ∧ R' ∈ spec (normalizedBlowupChart R S s))
  var : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {W : PointSpace k K} {J : IdealSheaf k K}, IsNormalVariety W → IsCoherentIdeal W J →
    IsNormalVariety (normalizedBlowup W J) ∧ IsModification (normalizedBlowup W J) W ∧ (∀ R ∈ normalizedBlowup W J, IsPrincipalAt (pullback W J) R) ∧
    ∀ {j} (G : TorusGrading k K j), G.IsCoveredByHomogeneousCharts W → G.IsHomogeneousIdeal W J → G.IsCoveredByHomogeneousCharts (normalizedBlowup W J)
  up : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {W : PointSpace k K} {J : IdealSheaf k K} {R S}, IsNormalVariety W → IsCoherentIdeal W J → R ∈ W →
    IsLocalSubalgebra S → IsNormal S → Dominates S R → (∃ g, spanIn S (J R) = spanIn S {g}) → ∃ R' ∈ normalizedBlowup W J, Dominates S R'
  of_princ : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {W : PointSpace k K} {J : IdealSheaf k K} {R}, IsNormalVariety W → IsCoherentIdeal W J → R ∈ W →
    (R ∈ normalizedBlowup W J ↔ IsPrincipalAt J R)
  res : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {V W : PointSpace k K} {J : IdealSheaf k K}, IsNormalVariety W → IsCoherentIdeal W J → IsOpenSubspace V W →
    normalizedBlowup V J = {R' ∈ normalizedBlowup W J | ∃ R ∈ V, Dominates R' R} ∧ IsOpenSubspace (normalizedBlowup V J) (normalizedBlowup W J)
  congr : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {W : PointSpace k K} {I J : IdealSheaf k K}, (∀ R ∈ W, I R = J R) → normalizedBlowup W I = normalizedBlowup W J

structure NormalizedBlowupCalculus : Prop where
  eq_of : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {W : PointSpace k K} {I J : IdealSheaf k K}, IsNormalVariety W → IsCoherentIdeal W I → IsCoherentIdeal W J →
    (∀ R ∈ normalizedBlowup W J, IsPrincipalAt (pullback W I) R) → (∀ R ∈ normalizedBlowup W I, IsPrincipalAt (pullback W J) R) → normalizedBlowup W I = normalizedBlowup W J
  over_iff : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {W W' : PointSpace k K} {I : IdealSheaf k K}, IsNormalVariety W → IsCoherentIdeal W I →
    (∀ R ∈ W', IsChartPoint R) → LiesOver W' W → ((∀ R ∈ W', IsPrincipalAt (pullback W I) R) ↔ LiesOver W' (normalizedBlowup W I))
  mul : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {W : PointSpace k K} {I J : IdealSheaf k K}, IsNormalVariety W → IsCoherentIdeal W I → IsCoherentIdeal W J →
    normalizedBlowup W (idealMul I J) = normalizedBlowup (normalizedBlowup W I) (pullback W J) ∧ normalizedBlowup W (idealMul I J) = normalizedBlowup W (idealMul J I)
  icl : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {W : PointSpace k K} {I J : IdealSheaf k K}, IsNormalVariety W → IsCoherentIdeal W I → IsCoherentIdeal W J →
    (∀ R ∈ W, idealIntegralClosure R (I R) = idealIntegralClosure R (J R)) → normalizedBlowup W I = normalizedBlowup W J
  pow : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {W : PointSpace k K} {I : IdealSheaf k K} {n : ℕ}, IsNormalVariety W → IsCoherentIdeal W I → 0 < n →
    normalizedBlowup W (idealPow I n) = normalizedBlowup W I
  modif_trans : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {W W' W'' : PointSpace k K}, IsNormalVariety W → IsNormalVariety W' →
    IsModification W' W → IsModification W'' W' → IsModification W'' W
  icl_test : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {W W' : PointSpace k K} {R} {I : Set K} {f : K}, IsNormalVariety W → IsModification W' W →
    (∀ R' ∈ W', IsLocalSubalgebra R') → R ∈ W → (f ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure R I ↔ ∀ R' ∈ W', Dominates R' R → f ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure R' I)
  surj : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {W W' : PointSpace k K} {R}, IsNormalVariety W → IsModification W' W → (∀ R' ∈ W', IsLocalSubalgebra R') →
    R ∈ W → ∃ R' ∈ W', Dominates R' R
  isVariety_normalizedBlowup : NormalizedBlowupIsVariety k

def ExtensionByClosure : Prop := ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {V W : PointSpace k K} {J : IdealSheaf k K}, IsNormalVariety W → IsNormalVariety V →
  IsCoherentIdeal V J → IsCoherentIdeal W (extendByClosure V J) ∧ (∀ R ∈ V, extendByClosure V J R = J R) ∧
  (∀ π, IsCoherentIdeal W π → IsCosupportedIn V J (pullback W π) → IsCosupportedIn W (extendByClosure V J) π) ∧
  ∀ {j} (G : TorusGrading k K j), G.IsCoveredByHomogeneousCharts W → G.IsCoveredByHomogeneousCharts V → G.IsHomogeneousIdeal V J → G.IsHomogeneousIdeal W (extendByClosure V J)
def BlowupBlowupEqBlowupMul : Prop := ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {X : PointSpace k K} {J J' : IdealSheaf k K}, IsNormalVariety X → IsCoherentIdeal X J →
  IsCoherentIdeal (normalizedBlowup X J) J' → ∃ d₀ : ℕ, ∀ d ≥ d₀,
    (∀ R ∈ normalizedBlowup X J, pullback X (extendByClosure (normalizedBlowup X J) (idealMul (idealPow (pullback X J) d) J')) R = idealMul (idealPow (pullback X J) d) J' R) ∧
    normalizedBlowup X (extendByClosure (normalizedBlowup X J) (idealMul (idealPow (pullback X J) d) J')) = normalizedBlowup (normalizedBlowup X J) J'

structure ValuativePointProperties : Prop where
  loc : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] (w : LocalSeminorm k K), IsLocalSubalgebra w.R
  cen_loc : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {w : LocalSeminorm k K} {R}, w.IsCentredAt R → IsLocalSubalgebra R
  cen_ex : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {w : LocalSeminorm k K} {A : Subalgebra k K}, A ≤ w.R → (∀ f ∈ A, w.v f ≤ 1) →
    ∃ R ∈ spec A, w.IsCentredAt R
  cen_val : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] (w : LocalSeminorm k K), ∃ O, IsValuationSubalgebra O ∧ ∀ R, w.IsCentredAt R → Dominates O R
  cen_uniq : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {W : PointSpace k K} {w : LocalSeminorm k K} {R R'}, IsNormalVariety W → R ∈ W → R' ∈ W →
    w.IsCentredAt R → w.IsCentredAt R' → R = R'
  norm : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {W : PointSpace k K} {J : IdealSheaf k K} {w : LocalSeminorm k K} {R} {T : Set K}, IsNormalVariety W →
    R ∈ W → w.IsCentredAt R → T.Finite → T.Nonempty → T ⊆ R → J R = spanIn R T →
    (∃ g ∈ T, idealNorm W J w = w.v g) ∧ ∀ f ∈ J R, w.v f ≤ idealNorm W J w
  norm_ops : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {W : PointSpace k K} {I J : IdealSheaf k K} {w : LocalSeminorm k K}, IsNormalVariety W → IsCoherentIdeal W I →
    IsCoherentIdeal W J → (∃ R ∈ W, w.IsCentredAt R) → idealNorm W (idealMul I J) w = idealNorm W I w * idealNorm W J w ∧
    idealNorm W (idealAdd I J) w = max (idealNorm W I w) (idealNorm W J w) ∧ (∀ n, idealNorm W (idealPow I n) w = idealNorm W I w ^ n) ∧
    idealNorm W (integralClosureIdeal I) w = idealNorm W I w ∧ 0 ≤ idealNorm W I w ∧ idealNorm W I w ≤ 1 ∧
    ∀ R ∈ W, w.IsCentredAt R → (idealNorm W I w = 1 ↔ (1 : K) ∈ I R)
  norm_pull : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {W W' : PointSpace k K} {J : IdealSheaf k K} {w : LocalSeminorm k K}, IsNormalVariety W →
    IsNormalVariety W' → LiesOver W' W → IsCoherentIdeal W J → (∃ R ∈ W', w.IsCentredAt R) → idealNorm W' (pullback W J) w = idealNorm W J w
  norm_res : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {V W : PointSpace k K} {J : IdealSheaf k K} {w : LocalSeminorm k K}, IsNormalVariety W → V ⊆ W →
    (∃ R ∈ V, w.IsCentredAt R) → idealNorm V J w = idealNorm W J w
  pow : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] (w : LocalSeminorm k K) (t : ℝ), 0 < t → ∃ w', IsRpow w w' t ∧
    (∀ R, w'.IsCentredAt R ↔ w.IsCentredAt R) ∧ ∀ W J, IsNormalVariety W → IsCoherentIdeal W J → idealNorm W J w' = idealNorm W J w ^ t
  ext : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {w w' : LocalSeminorm k K} {A : Subalgebra k K}, w.R ∈ spec A → w'.R ∈ spec A →
    (∀ f ∈ A, w.v f = w'.v f) → w = w'

structure ModelProperties : Prop where
  var : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {j} {F : EquivariantBoundaryVariety k K j} {W}, F.IsBlowupModel W → IsNormalVariety W ∧ F.G.IsCoveredByHomogeneousCharts W ∧
    IsModification W F.X ∧ F.IsAdmissibleIdeal W (pullback F.X F.π) ∧ F.tube W = F.tube F.X ∧
    ∀ R, (R ∈ W ∧ (1 : K) ∈ pullback F.X F.π R) ↔ (R ∈ F.X ∧ (1 : K) ∈ F.π R)
  self : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {j} (F : EquivariantBoundaryVariety k K j), F.IsBlowupModel F.X ∧ F.IsAdmissibleIdeal F.X F.π
  isModel_blowup : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {j} {F : EquivariantBoundaryVariety k K j} {W J}, F.IsBlowupModel W → F.IsAdmissibleIdeal W J → F.IsBlowupModel (normalizedBlowup W J)
  centre : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {j} {F : EquivariantBoundaryVariety k K j} {W w}, F.IsBlowupModel W → w ∈ F.tube F.X →
    ∃! R, R ∈ W ∧ w.IsCentredAt R
  surj : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {j} {F : EquivariantBoundaryVariety k K j} {W R}, F.IsBlowupModel W → R ∈ W →
    (∃ w ∈ F.tube F.X, w.R = ⊤ ∧ w.IsCentredAt R) ∧ ((1 : K) ∉ pullback F.X F.π R → ∃ w ∈ F.normSphere, w.R = ⊤ ∧ w.IsCentredAt R)
  pos : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {j} {F : EquivariantBoundaryVariety k K j} {W V J w}, F.IsBlowupModel W → IsOpenSubspace V W → IsCoherentIdeal V J →
    IsCosupportedIn V J (pullback F.X F.π) → w ∈ F.tube V → 0 < idealNorm V J w
  qops : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {j} {F : EquivariantBoundaryVariety k K j} {W V I J}, F.IsBlowupModel W → IsOpenSubspace V W → F.IsAdmissibleIdeal V I →
    F.IsAdmissibleIdeal V J → F.IsAdmissibleIdeal V (idealMul I J) ∧ F.IsAdmissibleIdeal V (idealAdd I J) ∧ (∀ n, F.IsAdmissibleIdeal V (idealPow I n)) ∧ F.IsAdmissibleIdeal V (integralClosureIdeal I) ∧
      F.IsAdmissibleIdeal V (radicalIdeal I)
  join : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {j} {F : EquivariantBoundaryVariety k K j} {W W'}, F.IsBlowupModel W → F.IsBlowupModel W' →
    ∃ W'', F.IsBlowupModel W'' ∧ IsModification W'' W ∧ IsModification W'' W'
  pullbackIdealQuasiCoherent : PullbackIsAdmissibleIdeal k
  piPow : BoundaryPowSubset k
  closeUp : ExtendByClosureIsQIdeal k
  blowupBlowup : IteratedBlowupIsBlowup k
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
