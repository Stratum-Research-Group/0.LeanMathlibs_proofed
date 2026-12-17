import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SpecLocalizationAxioms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]
def IsRpow (w w' : SeminormPoint vk K) (t : ℝ) : Prop := w'.R = w.R ∧ ∀ x, w'.v x = w.v x ^ t
def oneIdeal : IdealSheaf vk K := fun R => (R : Set K)
end
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

structure IdealSheafProperties : Prop where
  loc : ∀ {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} {J : IdealSheaf vk K},
    (∀ R ∈ W, ∃ A S, IsAffineChart A ∧ R ∈ spec A ∧ S.Finite ∧ IsGeneratedOn A J S ∧ ∃ f ∈ S, f ≠ 0) → IsCoherentIdealSheaf W J
  sec_gen : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra vk.integer K} {J : IdealSheaf vk K} {S}, IsGeneratedOn A J S →
    sections A J = span A S ∧ IsGeneratedOn A J (sections A J)
  at_pt : ∀ {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} {J : IdealSheaf vk K} {R}, IsOpenSubspace W W → IsCoherentIdealSheaf W J → R ∈ W →
    J R ⊆ R ∧ span R (J R) = J R ∧ ∃ T : Set K, T.Finite ∧ (∃ f ∈ T, f ≠ 0) ∧ J R = span R T
  inv_loc : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading vk K j} {W : ModelSpace vk K} {J : IdealSheaf vk K},
    (∀ R ∈ W, ∃ A S, IsAffineChart A ∧ G.IsHomogeneousSubalgebra A ∧ R ∈ spec A ∧ IsGeneratedOn A J S ∧ ∀ f ∈ S, IsHomogeneous G f) → G.IsHomogeneousIdeal W J
  inv_fin : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading vk K j} {W : ModelSpace vk K} {J : IdealSheaf vk K} {A},
    IsCoherentIdealSheaf W J → G.IsHomogeneousIdeal W J → IsAffineChart A → G.IsHomogeneousSubalgebra A → spec A ⊆ W →
    ∃ S : Set K, S.Finite ∧ IsGeneratedOn A J S ∧ (∀ f ∈ S, IsHomogeneous G f) ∧ (∀ f ∈ S, f ≠ 0) ∧ S.Nonempty
  gen : ∀ {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} {J : IdealSheaf vk K} {R R'}, IsSeparatedVariety W → IsCoherentIdealSheaf W J →
    R ∈ W → R' ∈ W → R ≤ R' → J R' = span R' (J R)
  pull_at : ∀ {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} {J : IdealSheaf vk K} {R S}, IsSeparatedVariety W → R ∈ W → IsLocalSubalgebra S →
    Dominates S R → pullback W J S = span S (J R)
  pull_self : ∀ {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} {J : IdealSheaf vk K} {R}, IsSeparatedVariety W → IsCoherentIdealSheaf W J → R ∈ W →
    pullback W J R = J R
  pull_pull : ∀ {K : Type u} [Field K] [Algebra k K] {W W' : ModelSpace vk K} {J : IdealSheaf vk K} {S}, IsSeparatedVariety W → IsSeparatedVariety W' →
    IsOver W' W → IsLocalSubalgebra S → (∃ R' ∈ W', Dominates S R') → pullback W' (pullback W J) S = pullback W J S
  pull_idl : ∀ {K : Type u} [Field K] [Algebra k K] {W W' : ModelSpace vk K} {J : IdealSheaf vk K}, IsSeparatedVariety W → IsOpenSubspace W' W' →
    IsOver W' W → IsCoherentIdealSheaf W J → IsCoherentIdealSheaf W' (pullback W J) ∧ (∀ π, IsCosupportedIn W J π → IsCosupportedIn W' (pullback W J) (pullback W π)) ∧
    ∀ {j} (G : TorusGrading vk K j), G.IsCoveredByHomogeneousCharts W → G.IsCoveredByHomogeneousCharts W' → G.IsHomogeneousIdeal W J → G.IsHomogeneousIdeal W' (pullback W J)
  pull_ops : ∀ {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} {I J : IdealSheaf vk K} {S}, IsSeparatedVariety W → IsLocalSubalgebra S →
    (∃ R ∈ W, Dominates S R) → pullback W (idealMul I J) S = idealMul (pullback W I) (pullback W J) S ∧
    pullback W (idealAdd I J) S = idealAdd (pullback W I) (pullback W J) S ∧ ∀ n, pullback W (idealPow I n) S = idealPow (pullback W I) n S
  ops : ∀ {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} {I J : IdealSheaf vk K}, IsCoherentIdealSheaf W I → IsCoherentIdealSheaf W J →
    IsCoherentIdealSheaf W (idealMul I J) ∧ IsCoherentIdealSheaf W (idealAdd I J) ∧ (∀ n, IsCoherentIdealSheaf W (idealPow I n)) ∧ (∀ R ∈ W, radical R (radicalIdeal I R) = radicalIdeal I R) ∧ IsCoherentIdealSheaf W oneIdeal
  ops_inv : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading vk K j} {W : ModelSpace vk K} {I J : IdealSheaf vk K},
    IsCoherentIdealSheaf W I → G.IsHomogeneousIdeal W I → G.IsHomogeneousIdeal W J → G.IsHomogeneousIdeal W (idealMul I J) ∧ G.IsHomogeneousIdeal W (idealAdd I J) ∧ (∀ n, G.IsHomogeneousIdeal W (idealPow I n)) ∧
    G.IsHomogeneousIdeal W (radicalIdeal I) ∧ G.IsHomogeneousIdeal W oneIdeal
  ops_cos : ∀ {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} {I J π : IdealSheaf vk K}, IsOpenSubspace W W → IsCoherentIdealSheaf W I → IsCoherentIdealSheaf W J →
    IsCosupportedIn W I π → (IsCosupportedIn W J π → IsCosupportedIn W (idealMul I J) π) ∧ IsCosupportedIn W (idealAdd I J) π ∧ IsCosupportedIn W (idealAdd J I) π ∧
    (∀ n, IsCosupportedIn W (idealPow I n) π) ∧ IsCosupportedIn W (radicalIdeal I) π ∧ IsCosupportedIn W I I
  pow_le : ∀ {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} {J π : IdealSheaf vk K}, IsSeparatedVariety W → IsCoherentIdealSheaf W J → IsCoherentIdealSheaf W π →
    IsCosupportedIn W J π → ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ R ∈ W, idealPow π M R ⊆ J R
  unit_open : ∀ {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} {J : IdealSheaf vk K}, IsOpenSubspace W W → IsCoherentIdealSheaf W J →
    IsOpenSubspace {R ∈ W | (1 : K) ∈ J R} W ∧ IsOpenSubspace {R ∈ W | IsPrincipalAt J R} W ∧
    ∀ {j} (G : TorusGrading vk K j), G.IsCoveredByHomogeneousCharts W → G.IsHomogeneousIdeal W J → G.IsCoveredByHomogeneousCharts {R ∈ W | (1 : K) ∈ J R}
  le_open : ∀ {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} {I J : IdealSheaf vk K}, IsOpenSubspace W W → IsCoherentIdealSheaf W I → IsCoherentIdealSheaf W J →
    IsOpenSubspace {R ∈ W | I R ⊆ J R} W ∧
    ∀ {j} (G : TorusGrading vk K j), G.IsCoveredByHomogeneousCharts W → G.IsHomogeneousIdeal W I → G.IsHomogeneousIdeal W J → G.IsCoveredByHomogeneousCharts {R ∈ W | I R ⊆ J R}
  compl : ∀ {K : Type u} [Field K] [Algebra k K] {V W : ModelSpace vk K}, IsSeparatedVariety W → IsOpenSubspace V W → V.Nonempty →
    let I : IdealSheaf vk K := fun R => {f | f ∈ R ∧ ∀ R' ∈ W, R ≤ R' → R' ∉ V → f ∈ nonunitsIn R'}
    (∃ J, IsCoherentIdealSheaf W J ∧ ∀ R ∈ W, radical R (J R) = I R) ∧ (∀ R ∈ W, (1 : K) ∈ I R ↔ R ∈ V) ∧
    ∀ {j} (G : TorusGrading vk K j), G.IsCoveredByHomogeneousCharts W → G.IsCoveredByHomogeneousCharts V → G.IsHomogeneousIdeal W I ∧
      ∃ J, IsCoherentIdealSheaf W J ∧ G.IsHomogeneousIdeal W J ∧ ∀ R ∈ W, radical R (J R) = I R
  closure : ∀ {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} {ξ}, IsSeparatedVariety W → ξ ∈ W → ξ ≠ ⊤ →
    (∃ J, IsCoherentIdealSheaf W J ∧ ∀ R ∈ W, radical R (J R) = {f | f ∈ R ∧ (R ≤ ξ → f ∈ nonunitsIn ξ)}) ∧ IsOpenSubspace {R ∈ W | ¬ R ≤ ξ} W

structure IntegralClosureOfIdealProperties : Prop where
  val : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} {I : Set K} {f : K},
    f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I ↔ ∀ O, IsValuationSubalgebra O → R ≤ O → f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span O I
  val_dom : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} {I : Set K} {f : K}, IsLocalSubalgebra R →
    (f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I ↔ ∀ O, IsValuationSubalgebra O → Dominates O R → f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span O I)
  span : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} {I : Set K},
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R I) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R I ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I
  mono : ∀ {K : Type u} [Field K] [Algebra k K] {R R' : Subalgebra vk.integer K} {I I' : Set K}, R ≤ R' → I ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R' I' →
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R' I'
  mul : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} {I J : Set K} {f g : K}, f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I → g ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R J →
    f * g ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R ((Submodule.span R I * Submodule.span R J : Submodule R K) : Set K)
  pow : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} {I : Set K} {f : K} {n : ℕ}, 0 < n →
    (f ^ n ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R ((Submodule.span R I ^ n : Submodule R K) : Set K) ↔ f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I)
  princ : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} {g : K}, IsNormal R → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R {g} = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {g}
  sub : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} {I : Set K}, IsNormal R → I ⊆ R →
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I ⊆ radical R I
  loc : ∀ {K : Type u} [Field K] [Algebra k K] {A R : Subalgebra vk.integer K} {I : Set K}, IsLocalizationOf A R →
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal A I)
  idl : ∀ {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} {J : IdealSheaf vk K}, IsCoherentIdealSheaf W J → IsCoherentIdealSheaf W (integralClosureIdeal J)
  norm : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} {I : Set K} {f : K} {w : SeminormPoint vk K} {t : ℝ},
    w.HasCenter R → I ⊆ w.R → f ∈ w.R → f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I → 0 ≤ t → (∀ g ∈ I, w.v g ≤ t) → w.v f ≤ t
def IntegralClosureIdealInvariant : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading vk K j} {W : ModelSpace vk K} {J : IdealSheaf vk K},
  IsCoherentIdealSheaf W J → G.IsHomogeneousIdeal W J → G.IsHomogeneousIdeal W (integralClosureIdeal J)

structure ValuativeTest : Prop where
  dvr : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K}, IsPoint R → R ≠ ⊤ →
    ∃ O, IsValuationSubalgebra O ∧ IsRankOneValuation O ∧ Dominates O R
  ofDvr : ∀ {K : Type u} [Field K] [Algebra k K] {O : Subalgebra vk.integer K}, IsValuationSubalgebra O → IsRankOneValuation O →
    ∃ w : SeminormPoint vk K, w.R = ⊤ ∧ w.HasCenter O ∧ ∀ x, x ∈ O ↔ w.v x ≤ 1
  ex : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K}, IsPoint R → ∃ w : SeminormPoint vk K, w.R = ⊤ ∧ w.HasCenter R
  test : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} {T : Set K} {f : K}, IsPoint R → T.Finite →
    (∃ g ∈ T, g ≠ 0) → (f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R T ↔ ∀ w : SeminormPoint vk K, w.R = ⊤ → w.HasCenter R → ∃ g ∈ T, w.v f ≤ w.v g)
  mem : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} {f : K}, IsPoint R →
    (f ∈ R ↔ ∀ w : SeminormPoint vk K, w.R = ⊤ → w.HasCenter R → w.v f ≤ 1)

structure NormalizedBlowupProperties : Prop where
  blc_chart : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra vk.integer K} {S : Set K} {s}, IsAffineChart A → S.Finite →
    IsAffineChart (normalizedBlowupChart A S s) ∧ ∀ {j} (G : TorusGrading vk K j), G.IsHomogeneousSubalgebra A → (∀ f ∈ S, IsHomogeneous G f) → IsHomogeneous G s → G.IsHomogeneousSubalgebra (normalizedBlowupChart A S s)
  charts : ∀ {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} {J : IdealSheaf vk K} {A S R'}, IsSeparatedVariety W → spec A ⊆ W →
    IsGeneratedOn A J S → ((R' ∈ normalizedBlowup W J ∧ A ≤ R') ↔ ∃ s ∈ S, s ≠ 0 ∧ R' ∈ spec (normalizedBlowupChart A S s))
  at_pt : ∀ {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} {J : IdealSheaf vk K} {R R'} {S : Set K}, IsSeparatedVariety W → IsCoherentIdealSheaf W J →
    R ∈ W → J R = span R S → ((R' ∈ normalizedBlowup W J ∧ R ≤ R') ↔ ∃ s ∈ S, s ≠ 0 ∧ R' ∈ spec (normalizedBlowupChart R S s))
  var : ∀ {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} {J : IdealSheaf vk K}, IsSeparatedVariety W → IsCoherentIdealSheaf W J →
    IsSeparatedVariety (normalizedBlowup W J) ∧ IsModification (normalizedBlowup W J) W ∧ (∀ R ∈ normalizedBlowup W J, IsPrincipalAt (pullback W J) R) ∧
    ∀ {j} (G : TorusGrading vk K j), G.IsCoveredByHomogeneousCharts W → G.IsHomogeneousIdeal W J → G.IsCoveredByHomogeneousCharts (normalizedBlowup W J)
  up : ∀ {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} {J : IdealSheaf vk K} {R S}, IsSeparatedVariety W → IsCoherentIdealSheaf W J → R ∈ W →
    IsLocalSubalgebra S → IsNormal S → Dominates S R → (∃ g, span S (J R) = span S {g}) → ∃ R' ∈ normalizedBlowup W J, Dominates S R'
  of_princ : ∀ {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} {J : IdealSheaf vk K} {R}, IsSeparatedVariety W → IsCoherentIdealSheaf W J → R ∈ W →
    (R ∈ normalizedBlowup W J ↔ IsPrincipalAt J R)
  res : ∀ {K : Type u} [Field K] [Algebra k K] {V W : ModelSpace vk K} {J : IdealSheaf vk K}, IsSeparatedVariety W → IsCoherentIdealSheaf W J → IsOpenSubspace V W →
    normalizedBlowup V J = {R' ∈ normalizedBlowup W J | ∃ R ∈ V, Dominates R' R} ∧ IsOpenSubspace (normalizedBlowup V J) (normalizedBlowup W J)
  congr : ∀ {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} {I J : IdealSheaf vk K}, (∀ R ∈ W, I R = J R) → normalizedBlowup W I = normalizedBlowup W J

structure NormalizedBlowupUniversalProperty : Prop where
  eq_of : ∀ {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} {I J : IdealSheaf vk K}, IsSeparatedVariety W → IsCoherentIdealSheaf W I → IsCoherentIdealSheaf W J →
    (∀ R ∈ normalizedBlowup W J, IsPrincipalAt (pullback W I) R) → (∀ R ∈ normalizedBlowup W I, IsPrincipalAt (pullback W J) R) → normalizedBlowup W I = normalizedBlowup W J
  over_iff : ∀ {K : Type u} [Field K] [Algebra k K] {W W' : ModelSpace vk K} {I : IdealSheaf vk K}, IsSeparatedVariety W → IsCoherentIdealSheaf W I →
    (∀ R ∈ W', IsPoint R) → IsOver W' W → ((∀ R ∈ W', IsPrincipalAt (pullback W I) R) ↔ IsOver W' (normalizedBlowup W I))
  mul : ∀ {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} {I J : IdealSheaf vk K}, IsSeparatedVariety W → IsCoherentIdealSheaf W I → IsCoherentIdealSheaf W J →
    normalizedBlowup W (idealMul I J) = normalizedBlowup (normalizedBlowup W I) (pullback W J) ∧ normalizedBlowup W (idealMul I J) = normalizedBlowup W (idealMul J I)
  icl : ∀ {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} {I J : IdealSheaf vk K}, IsSeparatedVariety W → IsCoherentIdealSheaf W I → IsCoherentIdealSheaf W J →
    (∀ R ∈ W, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (I R) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (J R)) → normalizedBlowup W I = normalizedBlowup W J
  pow : ∀ {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} {I : IdealSheaf vk K} {n : ℕ}, IsSeparatedVariety W → IsCoherentIdealSheaf W I → 0 < n →
    normalizedBlowup W (idealPow I n) = normalizedBlowup W I
  modif_trans : ∀ {K : Type u} [Field K] [Algebra k K] {W W' W'' : ModelSpace vk K}, IsSeparatedVariety W → IsSeparatedVariety W' →
    IsModification W' W → IsModification W'' W' → IsModification W'' W
  icl_test : ∀ {K : Type u} [Field K] [Algebra k K] {W W' : ModelSpace vk K} {R} {I : Set K} {f : K}, IsSeparatedVariety W → IsModification W' W →
    (∀ R' ∈ W', IsLocalSubalgebra R') → R ∈ W → (f ∈ GlobalPrincipalization.integralClosureIdeal R I ↔ ∀ R' ∈ W', Dominates R' R → f ∈ GlobalPrincipalization.integralClosureIdeal R' I)
  surj : ∀ {K : Type u} [Field K] [Algebra k K] {W W' : ModelSpace vk K} {R}, IsSeparatedVariety W → IsModification W' W → (∀ R' ∈ W', IsLocalSubalgebra R') →
    R ∈ W → ∃ R' ∈ W', Dominates R' R
  normalizedBlowupVariety : BlowupOfVarietyIsVariety vk

def ExtendByClosureProperties : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {V W : ModelSpace vk K} {J : IdealSheaf vk K}, IsSeparatedVariety W → IsSeparatedVariety V →
  IsCoherentIdealSheaf V J → IsCoherentIdealSheaf W (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J) ∧ (∀ R ∈ V, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J R = J R) ∧
  (∀ π, IsCoherentIdealSheaf W π → IsCosupportedIn V J (pullback W π) → IsCosupportedIn W (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J) π) ∧
  ∀ {j} (G : TorusGrading vk K j), G.IsCoveredByHomogeneousCharts W → G.IsCoveredByHomogeneousCharts V → G.IsHomogeneousIdeal V J → G.IsHomogeneousIdeal W (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J)
def NormalizedBlowupCompEq : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {X : ModelSpace vk K} {J J' : IdealSheaf vk K}, IsSeparatedVariety X → IsCoherentIdealSheaf X J →
  IsCoherentIdealSheaf (normalizedBlowup X J) J' → ∃ d₀ : ℕ, ∀ d ≥ d₀,
    (∀ R ∈ normalizedBlowup X J, pullback X (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom (normalizedBlowup X J) (idealMul (idealPow (pullback X J) d) J')) R = idealMul (idealPow (pullback X J) d) J' R) ∧
    normalizedBlowup X (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom (normalizedBlowup X J) (idealMul (idealPow (pullback X J) d) J')) = normalizedBlowup (normalizedBlowup X J) J'

structure ValuationPointProperties : Prop where
  loc : ∀ {K : Type u} [Field K] [Algebra k K] (w : SeminormPoint vk K), IsLocalSubalgebra w.R
  cen_loc : ∀ {K : Type u} [Field K] [Algebra k K] {w : SeminormPoint vk K} {R}, w.HasCenter R → IsLocalSubalgebra R
  cen_ex : ∀ {K : Type u} [Field K] [Algebra k K] {w : SeminormPoint vk K} {A : Subalgebra vk.integer K}, A ≤ w.R → (∀ f ∈ A, w.v f ≤ 1) →
    ∃ R ∈ spec A, w.HasCenter R
  cen_val : ∀ {K : Type u} [Field K] [Algebra k K] (w : SeminormPoint vk K), ∃ O, IsValuationSubalgebra O ∧ ∀ R, w.HasCenter R → Dominates O R
  cen_uniq : ∀ {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} {w : SeminormPoint vk K} {R R'}, IsSeparatedVariety W → R ∈ W → R' ∈ W →
    w.HasCenter R → w.HasCenter R' → R = R'
  norm : ∀ {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} {J : IdealSheaf vk K} {w : SeminormPoint vk K} {R} {T : Set K}, IsSeparatedVariety W →
    R ∈ W → w.HasCenter R → T.Finite → T.Nonempty → T ⊆ R → J R = span R T →
    (∃ g ∈ T, idealNorm W J w = w.v g) ∧ ∀ f ∈ J R, w.v f ≤ idealNorm W J w
  norm_ops : ∀ {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} {I J : IdealSheaf vk K} {w : SeminormPoint vk K}, IsSeparatedVariety W → IsCoherentIdealSheaf W I →
    IsCoherentIdealSheaf W J → (∃ R ∈ W, w.HasCenter R) → idealNorm W (idealMul I J) w = idealNorm W I w * idealNorm W J w ∧
    idealNorm W (idealAdd I J) w = max (idealNorm W I w) (idealNorm W J w) ∧ (∀ n, idealNorm W (idealPow I n) w = idealNorm W I w ^ n) ∧
    idealNorm W (integralClosureIdeal I) w = idealNorm W I w ∧ 0 ≤ idealNorm W I w ∧ idealNorm W I w ≤ 1 ∧
    ∀ R ∈ W, w.HasCenter R → (idealNorm W I w = 1 ↔ (1 : K) ∈ I R)
  norm_pull : ∀ {K : Type u} [Field K] [Algebra k K] {W W' : ModelSpace vk K} {J : IdealSheaf vk K} {w : SeminormPoint vk K}, IsSeparatedVariety W →
    IsSeparatedVariety W' → IsOver W' W → IsCoherentIdealSheaf W J → (∃ R ∈ W', w.HasCenter R) → idealNorm W' (pullback W J) w = idealNorm W J w
  norm_res : ∀ {K : Type u} [Field K] [Algebra k K] {V W : ModelSpace vk K} {J : IdealSheaf vk K} {w : SeminormPoint vk K}, IsSeparatedVariety W → V ⊆ W →
    (∃ R ∈ V, w.HasCenter R) → idealNorm V J w = idealNorm W J w
  pow : ∀ {K : Type u} [Field K] [Algebra k K] (w : SeminormPoint vk K) (t : ℝ), (∀ c : k, c ≠ 0 → w.v (algebraMap k K c) = 1) →
    0 < t → ∃ w', IsRpow w w' t ∧
    (∀ R, w'.HasCenter R ↔ w.HasCenter R) ∧ ∀ W J, IsSeparatedVariety W → IsCoherentIdealSheaf W J → idealNorm W J w' = idealNorm W J w ^ t
  ext : ∀ {K : Type u} [Field K] [Algebra k K] {w w' : SeminormPoint vk K} {A : Subalgebra vk.integer K}, w.R ∈ spec A → w'.R ∈ spec A →
    (∀ f ∈ A, w.v f = w'.v f) → w = w'

structure ModelProperties : Prop where
  var : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {W}, F.IsAdmissibleBlowup W → IsSeparatedVariety W ∧ F.G.IsCoveredByHomogeneousCharts W ∧
    IsModification W F.X ∧ F.IsAdmissibleIdeal W (pullback F.X F.π) ∧ F.tube W = F.tube F.X ∧
    ∀ R, (R ∈ W ∧ (1 : K) ∈ pullback F.X F.π R) ↔ (R ∈ F.X ∧ (1 : K) ∈ F.π R)
  self : ∀ {K : Type u} [Field K] [Algebra k K] {j} (F : EquivariantVarietyWithBoundary vk K j), F.IsAdmissibleBlowup F.X ∧ F.IsAdmissibleIdeal F.X F.π
  isModel_normalizedBlowup : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {W J}, F.IsAdmissibleBlowup W → F.IsAdmissibleIdeal W J → F.IsAdmissibleBlowup (normalizedBlowup W J)
  centre : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {W w}, F.IsAdmissibleBlowup W → w ∈ F.tube F.X →
    ∃! R, R ∈ W ∧ w.HasCenter R
  surj : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {W R}, F.IsAdmissibleBlowup W → R ∈ W →
    (∃ w ∈ F.tube F.X, w.R = ⊤ ∧ w.HasCenter R) ∧ ((1 : K) ∉ pullback F.X F.π R → ∃ w ∈ F.normalizedTube, w.R = ⊤ ∧ w.HasCenter R)
  pos : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {W V J w}, F.IsAdmissibleBlowup W → IsOpenSubspace V W → IsCoherentIdealSheaf V J →
    IsCosupportedIn V J (pullback F.X F.π) → w ∈ F.tube V → 0 < idealNorm V J w
  qops : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {W V I J}, F.IsAdmissibleBlowup W → IsOpenSubspace V W → F.IsAdmissibleIdeal V I →
    F.IsAdmissibleIdeal V J → F.IsAdmissibleIdeal V (idealMul I J) ∧ F.IsAdmissibleIdeal V (idealAdd I J) ∧ (∀ n, F.IsAdmissibleIdeal V (idealPow I n)) ∧ F.IsAdmissibleIdeal V (integralClosureIdeal I)
  join : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {W W'}, F.IsAdmissibleBlowup W → F.IsAdmissibleBlowup W' →
    ∃ W'', F.IsAdmissibleBlowup W'' ∧ IsModification W'' W ∧ IsModification W'' W'
  pullbackIdealQuasiCoherent : PullbackIsAdmissibleIdeal vk
  piPow : BoundaryIdealPowLE vk
  closeUp : ClosureExtendsIdeal vk
  normalizedBlowupNormalizedBlowup : BlowupOfBlowupIsBlowup vk
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
