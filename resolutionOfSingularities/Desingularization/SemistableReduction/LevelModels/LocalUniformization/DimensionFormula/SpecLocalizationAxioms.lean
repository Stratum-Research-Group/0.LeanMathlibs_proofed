import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.StandingHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]
def IsLocalSubalgebra (R : Subalgebra vk.integer K) : Prop := ∀ x ∈ R, IsUnitIn R x ∨ IsUnitIn R (1 - x)
def IsLocalizationOf (A R : Subalgebra vk.integer K) : Prop := A ≤ R ∧ ∀ x ∈ R, ∃ a ∈ A, ∃ b ∈ A, IsUnitIn R b ∧ x = a / b
def IsPoint (R : Subalgebra vk.integer K) : Prop := ∃ A, IsAffineChart A ∧ R ∈ spec A
def IsValuationSubalgebra (O : Subalgebra vk.integer K) : Prop := ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O
def IsRankOneValuation (O : Subalgebra vk.integer K) : Prop := IsValuationSubalgebra O ∧ O ≠ ⊤ ∧ ∀ O' : Subalgebra vk.integer K, IsValuationSubalgebra O' → O ≤ O' → O' = O ∨ O' = ⊤
def IsNormal (S : Subalgebra vk.integer K) : Prop := ∀ x : K, IsIntegral S x → x ∈ S
def IsFractionSubalgebra (A : Subalgebra vk.integer K) : Prop := ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b
def away (A : Subalgebra vk.integer K) (f : K) : Subalgebra vk.integer K := Algebra.adjoin vk.integer ((A : Set K) ∪ {f⁻¹})
def sections (A : Subalgebra vk.integer K) (J : IdealSheaf vk K) : Set K := {f | f ∈ A ∧ ∀ R ∈ spec A, f ∈ J R}
def normalizedBlowupChart (A : Subalgebra vk.integer K) (S : Set K) (s : K) : Subalgebra vk.integer K :=
  GlobalPrincipalization.normalization (Algebra.adjoin vk.integer ((A : Set K) ∪ (fun f => f / s) '' S))
def IsHomogeneous {j} (G : TorusGrading vk K j) (f : K) : Prop := ∃ l, f ∈ G.pc l
def IsGeneratedOn (A : Subalgebra vk.integer K) (J : IdealSheaf vk K) (S : Set K) : Prop := S ⊆ A ∧ ∀ R ∈ spec A, J R = span R S
def IsOver (W' W : ModelSpace vk K) : Prop := ∀ R' ∈ W', ∃ R ∈ W, Dominates R' R
def IsModification (W' W : ModelSpace vk K) : Prop :=
  IsOver W' W ∧ ∀ O, IsValuationSubalgebra O → (∃ R ∈ W, Dominates O R) → ∃ R' ∈ W', Dominates O R'
def integralClosureIdeal (J : IdealSheaf vk K) : IdealSheaf vk K := fun R => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (J R)
def radicalIdeal (J : IdealSheaf vk K) : IdealSheaf vk K := fun R => radical R (J R)
end
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

structure SpecLocalizationProperties : Prop where
  spec_iff : ∀ {K : Type u} [Field K] [Algebra k K] {A R : Subalgebra vk.integer K}, R ∈ spec A ↔ IsLocalSubalgebra R ∧ IsLocalizationOf A R
  loc_iff : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K}, IsLocalSubalgebra R ↔ IsLocalRing R
  isU_iff : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} (x : R), IsUnitIn R (x : K) ↔ IsUnit x
  nonU_add : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K}, IsLocalSubalgebra R →
    span R (nonunitsIn R) = nonunitsIn R
  atPrime : ∀ {K : Type u} [Field K] [Algebra k K] {A R : Subalgebra vk.integer K} (h : A ≤ R), R ∈ spec A →
    ∃ (p : Ideal A) (_ : p.IsPrime), (∀ a : A, a ∈ p ↔ ¬ IsUnitIn R a) ∧ R = localizationAt A p ∧
      @IsLocalization.AtPrime A _ R _ (Subalgebra.inclusion h).toRingHom.toAlgebra p _
  centre : ∀ {K : Type u} [Field K] [Algebra k K] {A S : Subalgebra vk.integer K}, IsLocalSubalgebra S → A ≤ S →
    ∃! R, R ∈ spec A ∧ Dominates S R
  self : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K}, IsLocalSubalgebra R → R ∈ spec R
  trans : ∀ {K : Type u} [Field K] [Algebra k K] {A R R' : Subalgebra vk.integer K}, R ∈ spec A → R' ∈ spec R → R' ∈ spec A
  mid : ∀ {K : Type u} [Field K] [Algebra k K] {A B R : Subalgebra vk.integer K}, R ∈ spec A → A ≤ B → B ≤ R → R ∈ spec B
  top : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra vk.integer K}, IsFractionSubalgebra A → ⊤ ∈ spec A
  span_local : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra vk.integer K} {S : Set K} {x : K},
    x ∈ span A S ↔ ∀ R ∈ spec A, x ∈ span R S
  mem_local : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra vk.integer K} {x : K}, x ∈ A ↔ ∀ R ∈ spec A, x ∈ R
  span_loc : ∀ {K : Type u} [Field K] [Algebra k K] {A R : Subalgebra vk.integer K} {S : Set K} {x : K}, IsLocalizationOf A R →
    (x ∈ span R S ↔ ∃ b ∈ A, IsUnitIn R b ∧ b * x ∈ span A S)
  chart : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra vk.integer K}, IsAffineChart A →
    (∀ I J : Ideal A, I.FG → J.FG → (I ⊓ J).FG ∧ (I.colon J).FG) ∧ IsFractionRing A K ∧ IsIntegrallyClosed A ∧
      Algebra.FiniteType vk.integer A
  pt : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K}, IsPoint R → IsLocalSubalgebra R ∧ IsNormal R ∧ IsFractionSubalgebra R ∧
    (∀ I J : Ideal R, I.FG → J.FG → (I ⊓ J).FG ∧ (I.colon J).FG) ∧ IsFractionRing R K ∧ IsIntegrallyClosed R ∧
      Algebra.EssFiniteType vk.integer R
  fin_span : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra vk.integer K} {S : Set K},
    (∃ T' : Set K, T'.Finite ∧ span A T' = span A S) → S ⊆ A →
    ∃ T ⊆ S, T.Finite ∧ span A T = span A S
  val_ex : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K}, IsLocalSubalgebra R → ∃ O, IsValuationSubalgebra O ∧ Dominates O R
  val : ∀ {K : Type u} [Field K] [Algebra k K] {O : Subalgebra vk.integer K}, IsValuationSubalgebra O → IsLocalSubalgebra O ∧ IsNormal O ∧
    ∀ T : Set K, T.Finite → T.Nonempty → ∃ g ∈ T, span O T = span O {g}
  normal_val : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra vk.integer K} {x : K},
    IsIntegral A x ↔ ∀ O, IsValuationSubalgebra O → A ≤ O → x ∈ O
  gen_of_princ : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} {T : Set K} {g : K}, IsLocalSubalgebra R → g ≠ 0 →
    span R T = span R {g} → ∃ t ∈ T, t ≠ 0 ∧ span R T = span R {t}
  princ_factor : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} {I J : Submodule R K} {g : K}, IsLocalSubalgebra R →
    g ≠ 0 → I * J = Submodule.span R {g} → ∃ a, a ≠ 0 ∧ I = Submodule.span R {a}
  mem_away : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra vk.integer K} {f x : K}, f ∈ A → f ≠ 0 →
    (x ∈ away A f ↔ ∃ n : ℕ, f ^ n * x ∈ A)
  away_chart : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra vk.integer K} {f : K}, IsAffineChart A → f ∈ A → f ≠ 0 →
    IsAffineChart (away A f) ∧ spec (away A f) = {R ∈ spec A | IsUnitIn R f}
  span_away : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra vk.integer K} {S : Set K} {f x : K}, f ∈ A → f ≠ 0 →
    (x ∈ span (away A f) S ↔ ∃ n : ℕ, f ^ n * x ∈ span A S)
  spread : ∀ {K : Type u} [Field K] [Algebra k K] {A R : Subalgebra vk.integer K} {T : Set K}, R ∈ spec A → T.Finite → T ⊆ R →
    ∃ f ∈ A, IsUnitIn R f ∧ T ⊆ away A f
  refine : ∀ {K : Type u} [Field K] [Algebra k K] {A B R : Subalgebra vk.integer K}, IsAffineChart A → IsAffineChart B →
    R ∈ spec A → R ∈ spec B → ∃ f ∈ A, ∃ g ∈ B, IsUnitIn R f ∧ IsUnitIn R g ∧ away A f = away B g
  qc : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra vk.integer K} {T : Set K}, IsAffineChart A → T ⊆ A →
    ∃ T' ⊆ T, T'.Finite ∧ ∀ R ∈ spec A, (∃ f ∈ T, IsUnitIn R f) → ∃ f ∈ T', IsUnitIn R f

structure GradedSubalgebraProperties : Prop where
  decomp : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading vk K j} {A : Subalgebra vk.integer K} {x : K}, G.IsHomogeneousSubalgebra A → x ∈ A →
    ∃ (s : Finset (Fin j → ℤ)) (c : (Fin j → ℤ) → K), (∀ l, c l ∈ G.pc l ∧ c l ∈ A) ∧ x = ∑ l ∈ s, c l
  comp : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading vk K j} {A : Subalgebra vk.integer K} {S : Set K}
    (s : Finset (Fin j → ℤ)) (c : (Fin j → ℤ) → K), G.IsHomogeneousSubalgebra A → (∀ f ∈ S, IsHomogeneous G f) → (∀ l, c l ∈ G.pc l) →
    (∑ l ∈ s, c l) ∈ span A S → ∀ l ∈ s, c l ∈ span A S
  gens : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading vk K j} {A : Subalgebra vk.integer K}, G.IsHomogeneousSubalgebra A → A.FG →
    ∃ T : Set K, T.Finite ∧ (∀ f ∈ T, IsHomogeneous G f) ∧ A = Algebra.adjoin vk.integer T
  adjoin : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading vk K j} {A : Subalgebra vk.integer K} {S : Set K}, G.IsHomogeneousSubalgebra A →
    (∀ f ∈ S, IsHomogeneous G f) → G.IsHomogeneousSubalgebra (Algebra.adjoin vk.integer ((A : Set K) ∪ S))
  denom : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading vk K j} {A R : Subalgebra vk.integer K} {S : Set K} {x : K},
    G.IsHomogeneousSubalgebra A → R ∈ spec A → (∀ f ∈ S, IsHomogeneous G f) → IsHomogeneous G x → x ∈ span R S →
    ∃ h ∈ A, IsHomogeneous G h ∧ IsUnitIn R h ∧ h * x ∈ span A S
  refine : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading vk K j} {A B R : Subalgebra vk.integer K}, IsAffineChart A → IsAffineChart B →
    G.IsHomogeneousSubalgebra A → G.IsHomogeneousSubalgebra B → R ∈ spec A → R ∈ spec B →
    ∃ f ∈ A, ∃ g ∈ B, IsHomogeneous G f ∧ IsHomogeneous G g ∧ IsUnitIn R f ∧ IsUnitIn R g ∧ away A f = away B g ∧ G.IsHomogeneousSubalgebra (away A f)
  spread : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading vk K j} {A B R : Subalgebra vk.integer K}, G.IsHomogeneousSubalgebra A → G.IsHomogeneousSubalgebra B →
    B.FG → R ∈ spec A → B ≤ R → ∃ f ∈ A, IsHomogeneous G f ∧ IsUnitIn R f ∧ B ≤ away A f
  interInv : InterIsCoveredByHomogeneousCharts vk

def NormalizationFinite : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra vk.integer K}, A.FG → IsFractionSubalgebra A →
  IsAffineChart (GlobalPrincipalization.normalization A) ∧ ∃ T : Set K, T.Finite ∧ (GlobalPrincipalization.normalization A : Set K) = span A T
def NormalizationGradingInvariant : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading vk K j} {A : Subalgebra vk.integer K},
  G.IsHomogeneousSubalgebra A → A.FG → IsFractionSubalgebra A → G.IsHomogeneousSubalgebra (GlobalPrincipalization.normalization A)

structure VarietyProperties : Prop where
  pt : ∀ {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} {R}, IsSeparatedVariety W → R ∈ W →
    ∃ A, IsAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ W
  dom_eq : ∀ {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} {R R' S}, IsSeparatedVariety W → R ∈ W → R' ∈ W → IsLocalSubalgebra S →
    Dominates S R → Dominates S R' → R = R'
  gen : ∀ {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} {R R'}, IsSeparatedVariety W → R ∈ W →
    (R' ∈ spec R ↔ R' ∈ W ∧ R ≤ R')
  chart_mem : ∀ {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} {A R}, IsSeparatedVariety W → spec A ⊆ W → R ∈ W → A ≤ R →
    R ∈ spec A
  top : ∀ {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K}, IsSeparatedVariety W → ⊤ ∈ W
  spec_var : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra vk.integer K}, IsAffineChart A → IsSeparatedVariety (spec A)
  basis : ∀ {K : Type u} [Field K] [Algebra k K] {V W : ModelSpace vk K} {A R}, IsOpenSubspace V W → R ∈ V → IsAffineChart A → R ∈ spec A →
    ∃ f ∈ A, IsUnitIn R f ∧ spec (away A f) ⊆ V
  basis_inv : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading vk K j} {V : ModelSpace vk K} {A R}, G.IsCoveredByHomogeneousCharts V → R ∈ V →
    IsAffineChart A → G.IsHomogeneousSubalgebra A → R ∈ spec A → ∃ f ∈ A, IsHomogeneous G f ∧ IsUnitIn R f ∧ spec (away A f) ⊆ V ∧ G.IsHomogeneousSubalgebra (away A f)
  inter : ∀ {K : Type u} [Field K] [Algebra k K] {V V' W W' : ModelSpace vk K}, IsOpenSubspace V W → IsOpenSubspace V' W' →
    IsOpenSubspace (V ∩ V') W
  subcover : ∀ {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} {ι : Type u} (U : ι → ModelSpace vk K), IsSeparatedVariety W →
    (∀ i, IsOpenSubspace (U i) W) → ∃ s : Set ι, s.Finite ∧ ⋃ i, U i = ⋃ i ∈ s, U i
  openVar : OpenSubspaceIsVariety vk
  inv_cover : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading vk K j} {W : ModelSpace vk K}, IsSeparatedVariety W → G.IsCoveredByHomogeneousCharts W →
    ∃ s : Set (Subalgebra vk.integer K), s.Finite ∧ (∀ A ∈ s, IsAffineChart A ∧ G.IsHomogeneousSubalgebra A) ∧ W = ⋃ A ∈ s, spec A
  above : ∀ {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} {A : Subalgebra vk.integer K}, IsSeparatedVariety W → A.FG →
    IsOpenSubspace {R ∈ W | A ≤ R} W ∧ ∀ {j} (G : TorusGrading vk K j), G.IsCoveredByHomogeneousCharts W → G.IsHomogeneousSubalgebra A → G.IsCoveredByHomogeneousCharts {R ∈ W | A ≤ R}
  preim : ∀ {K : Type u} [Field K] [Algebra k K] {W' V W : ModelSpace vk K}, IsSeparatedVariety W' → IsSeparatedVariety W → IsOver W' W →
    IsOpenSubspace V W → IsOpenSubspace {R' ∈ W' | ∃ R ∈ V, Dominates R' R} W' ∧ ∀ {j} (G : TorusGrading vk K j), G.IsCoveredByHomogeneousCharts W' →
      G.IsCoveredByHomogeneousCharts V → G.IsCoveredByHomogeneousCharts {R' ∈ W' | ∃ R ∈ V, Dominates R' R}
  noeth : ∀ {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K}, IsSeparatedVariety W →
    WellFounded (fun V V' : {V // IsOpenSubspace V W} => V'.1 ⊂ V.1)
  eq_of_over : ∀ {K : Type u} [Field K] [Algebra k K] {W W' : ModelSpace vk K}, IsSeparatedVariety W → IsSeparatedVariety W' →
    IsOver W W' → IsOver W' W → W = W'
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
