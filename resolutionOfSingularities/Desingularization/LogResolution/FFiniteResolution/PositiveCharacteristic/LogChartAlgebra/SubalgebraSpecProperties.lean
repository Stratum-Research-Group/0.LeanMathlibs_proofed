import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.LocalResolutionHypotheses
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
def IsLocalSubalgebra (R : Subalgebra k K) : Prop := ∀ x ∈ R, IsUnitIn R x ∨ IsUnitIn R (1 - x)
def IsLocalizationOf (A R : Subalgebra k K) : Prop := A ≤ R ∧ ∀ x ∈ R, ∃ a ∈ A, ∃ b ∈ A, IsUnitIn R b ∧ x = a / b
def IsPoint (R : Subalgebra k K) : Prop := ∃ A, IsAffineChart A ∧ R ∈ spec A
def IsValuationSubalgebra (O : Subalgebra k K) : Prop := ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O
def IsNormal (S : Subalgebra k K) : Prop := ∀ x : K, IsIntegral S x → x ∈ S
def IsFractionSubalgebra (A : Subalgebra k K) : Prop := ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b
def localizationAway (A : Subalgebra k K) (f : K) : Subalgebra k K := Algebra.adjoin k ((A : Set K) ∪ {f⁻¹})
def sectionsOnChart (A : Subalgebra k K) (J : IdealSheaf k K) : Set K := {f | f ∈ A ∧ ∀ R ∈ spec A, f ∈ J R}
def normalizedBlowupChart (A : Subalgebra k K) (S : Set K) (s : K) : Subalgebra k K :=
  GlobalPresentations.normalization (Algebra.adjoin k ((A : Set K) ∪ (fun f => f / s) '' S))
def IsHomogeneous {j} (G : TorusGrading k K j) (f : K) : Prop := ∃ l, f ∈ G.pc l
def IsGeneratedOn (A : Subalgebra k K) (J : IdealSheaf k K) (S : Set K) : Prop := S ⊆ A ∧ ∀ R ∈ spec A, J R = spanIn R S
def LiesOver (W' W : BirationalSpace k K) : Prop := ∀ R' ∈ W', ∃ R ∈ W, Dominates R' R
def IsModification (W' W : BirationalSpace k K) : Prop :=
  LiesOver W' W ∧ ∀ O, IsValuationSubalgebra O → (∃ R ∈ W, Dominates O R) → ∃ R' ∈ W', Dominates O R'
def integralClosureIdeal (J : IdealSheaf k K) : IdealSheaf k K := fun R => Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (J R)
def radicalIdeal (J : IdealSheaf k K) : IdealSheaf k K := fun R => radicalIn R (J R)
end
variable (k : Type u) [Field k]

structure SubalgebraSpecProperties : Prop where
  spec_iff : ∀ {K : Type u} [Field K] [Algebra k K] {A R : Subalgebra k K}, R ∈ spec A ↔ IsLocalSubalgebra R ∧ IsLocalizationOf A R
  loc_iff : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K}, IsLocalSubalgebra R ↔ IsLocalRing R
  isU_iff : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} (x : R), IsUnitIn R (x : K) ↔ IsUnit x
  nonU_add : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K}, IsLocalSubalgebra R →
    spanIn R (nonUnitsIn R) = nonUnitsIn R
  atPrime : ∀ {K : Type u} [Field K] [Algebra k K] {A R : Subalgebra k K} (h : A ≤ R), R ∈ spec A →
    ∃ (p : Ideal A) (_ : p.IsPrime), (∀ a : A, a ∈ p ↔ ¬ IsUnitIn R a) ∧ R = localizationAt A p ∧
      @IsLocalization.AtPrime A _ R _ (Subalgebra.inclusion h).toRingHom.toAlgebra p _
  centre : ∀ {K : Type u} [Field K] [Algebra k K] {A S : Subalgebra k K}, IsLocalSubalgebra S → A ≤ S →
    ∃! R, R ∈ spec A ∧ Dominates S R
  self : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K}, IsLocalSubalgebra R → R ∈ spec R
  trans : ∀ {K : Type u} [Field K] [Algebra k K] {A R R' : Subalgebra k K}, R ∈ spec A → R' ∈ spec R → R' ∈ spec A
  mid : ∀ {K : Type u} [Field K] [Algebra k K] {A B R : Subalgebra k K}, R ∈ spec A → A ≤ B → B ≤ R → R ∈ spec B
  top : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K}, IsFractionSubalgebra A → ⊤ ∈ spec A
  span_local : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {S : Set K} {x : K},
    x ∈ spanIn A S ↔ ∀ R ∈ spec A, x ∈ spanIn R S
  mem_local : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {x : K}, x ∈ A ↔ ∀ R ∈ spec A, x ∈ R
  span_loc : ∀ {K : Type u} [Field K] [Algebra k K] {A R : Subalgebra k K} {S : Set K} {x : K}, IsLocalizationOf A R →
    (x ∈ spanIn R S ↔ ∃ b ∈ A, IsUnitIn R b ∧ b * x ∈ spanIn A S)
  chart : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K}, IsAffineChart A →
    IsNoetherianRing A ∧ IsFractionRing A K ∧ IsIntegrallyClosed A ∧ Algebra.FiniteType k A
  pt : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K}, IsPoint R → IsLocalSubalgebra R ∧ IsNormal R ∧ IsFractionSubalgebra R ∧
    IsNoetherianRing R ∧ IsFractionRing R K ∧ IsIntegrallyClosed R ∧ Algebra.EssFiniteType k R
  fin_span : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {S : Set K}, IsNoetherianRing A → S ⊆ A →
    ∃ T ⊆ S, T.Finite ∧ spanIn A T = spanIn A S
  val_ex : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K}, IsLocalSubalgebra R → ∃ O, IsValuationSubalgebra O ∧ Dominates O R
  val : ∀ {K : Type u} [Field K] [Algebra k K] {O : Subalgebra k K}, IsValuationSubalgebra O → IsLocalSubalgebra O ∧ IsNormal O ∧
    ∀ T : Set K, T.Finite → T.Nonempty → ∃ g ∈ T, spanIn O T = spanIn O {g}
  normal_val : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {x : K},
    IsIntegral A x ↔ ∀ O, IsValuationSubalgebra O → A ≤ O → x ∈ O
  gen_of_princ : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {T : Set K} {g : K}, IsLocalSubalgebra R → g ≠ 0 →
    spanIn R T = spanIn R {g} → ∃ t ∈ T, t ≠ 0 ∧ spanIn R T = spanIn R {t}
  princ_factor : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {I J : Submodule R K} {g : K}, IsLocalSubalgebra R →
    g ≠ 0 → I * J = Submodule.span R {g} → ∃ a, a ≠ 0 ∧ I = Submodule.span R {a}
  mem_away : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {f x : K}, f ∈ A → f ≠ 0 →
    (x ∈ localizationAway A f ↔ ∃ n : ℕ, f ^ n * x ∈ A)
  away_chart : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {f : K}, IsAffineChart A → f ∈ A → f ≠ 0 →
    IsAffineChart (localizationAway A f) ∧ spec (localizationAway A f) = {R ∈ spec A | IsUnitIn R f}
  span_away : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {S : Set K} {f x : K}, f ∈ A → f ≠ 0 →
    (x ∈ spanIn (localizationAway A f) S ↔ ∃ n : ℕ, f ^ n * x ∈ spanIn A S)
  spread : ∀ {K : Type u} [Field K] [Algebra k K] {A R : Subalgebra k K} {T : Set K}, R ∈ spec A → T.Finite → T ⊆ R →
    ∃ f ∈ A, IsUnitIn R f ∧ T ⊆ localizationAway A f
  refine : ∀ {K : Type u} [Field K] [Algebra k K] {A B R : Subalgebra k K}, IsAffineChart A → IsAffineChart B →
    R ∈ spec A → R ∈ spec B → ∃ f ∈ A, ∃ g ∈ B, IsUnitIn R f ∧ IsUnitIn R g ∧ localizationAway A f = localizationAway B g
  qc : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {T : Set K}, IsAffineChart A → T ⊆ A →
    ∃ T' ⊆ T, T'.Finite ∧ ∀ R ∈ spec A, (∃ f ∈ T, IsUnitIn R f) → ∃ f ∈ T', IsUnitIn R f

structure GradedSubalgebraProperties : Prop where
  decomp : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading k K j} {A : Subalgebra k K} {x : K}, G.IsGradedSubalgebra A → x ∈ A →
    ∃ (s : Finset (Fin j → ℤ)) (c : (Fin j → ℤ) → K), (∀ l, c l ∈ G.pc l ∧ c l ∈ A) ∧ x = ∑ l ∈ s, c l
  comp : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading k K j} {A : Subalgebra k K} {S : Set K}
    (s : Finset (Fin j → ℤ)) (c : (Fin j → ℤ) → K), G.IsGradedSubalgebra A → (∀ f ∈ S, IsHomogeneous G f) → (∀ l, c l ∈ G.pc l) →
    (∑ l ∈ s, c l) ∈ spanIn A S → ∀ l ∈ s, c l ∈ spanIn A S
  gens : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading k K j} {A : Subalgebra k K}, G.IsGradedSubalgebra A → A.FG →
    ∃ T : Set K, T.Finite ∧ (∀ f ∈ T, IsHomogeneous G f) ∧ A = Algebra.adjoin k T
  adjoin : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading k K j} {A : Subalgebra k K} {S : Set K}, G.IsGradedSubalgebra A →
    (∀ f ∈ S, IsHomogeneous G f) → G.IsGradedSubalgebra (Algebra.adjoin k ((A : Set K) ∪ S))
  denom : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading k K j} {A R : Subalgebra k K} {S : Set K} {x : K},
    G.IsGradedSubalgebra A → R ∈ spec A → (∀ f ∈ S, IsHomogeneous G f) → IsHomogeneous G x → x ∈ spanIn R S →
    ∃ h ∈ A, IsHomogeneous G h ∧ IsUnitIn R h ∧ h * x ∈ spanIn A S
  refine : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading k K j} {A B R : Subalgebra k K}, IsAffineChart A → IsAffineChart B →
    G.IsGradedSubalgebra A → G.IsGradedSubalgebra B → R ∈ spec A → R ∈ spec B →
    ∃ f ∈ A, ∃ g ∈ B, IsHomogeneous G f ∧ IsHomogeneous G g ∧ IsUnitIn R f ∧ IsUnitIn R g ∧ localizationAway A f = localizationAway B g ∧ G.IsGradedSubalgebra (localizationAway A f)
  spread : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading k K j} {A B R : Subalgebra k K}, G.IsGradedSubalgebra A → G.IsGradedSubalgebra B →
    B.FG → R ∈ spec A → B ≤ R → ∃ f ∈ A, IsHomogeneous G f ∧ IsUnitIn R f ∧ B ≤ localizationAway A f
  interInv : GradedChartsInter k

def NormalizationFinite : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K}, A.FG → IsFractionSubalgebra A →
  IsAffineChart (GlobalPresentations.normalization A) ∧ ∃ T : Set K, T.Finite ∧ (GlobalPresentations.normalization A : Set K) = spanIn A T
def NormalizationInvariant : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading k K j} {A : Subalgebra k K},
  G.IsGradedSubalgebra A → A.FG → IsFractionSubalgebra A → G.IsGradedSubalgebra (GlobalPresentations.normalization A)

structure VarietyProperties : Prop where
  pt : ∀ {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} {R}, IsNormalSeparatedVariety W → R ∈ W →
    ∃ A, IsAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ W
  dom_eq : ∀ {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} {R R' S}, IsNormalSeparatedVariety W → R ∈ W → R' ∈ W → IsLocalSubalgebra S →
    Dominates S R → Dominates S R' → R = R'
  gen : ∀ {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} {R R'}, IsNormalSeparatedVariety W → R ∈ W →
    (R' ∈ spec R ↔ R' ∈ W ∧ R ≤ R')
  chart_mem : ∀ {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} {A R}, IsNormalSeparatedVariety W → spec A ⊆ W → R ∈ W → A ≤ R →
    R ∈ spec A
  top : ∀ {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K}, IsNormalSeparatedVariety W → ⊤ ∈ W
  spec_var : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K}, IsAffineChart A → IsNormalSeparatedVariety (spec A)
  basis : ∀ {K : Type u} [Field K] [Algebra k K] {V W : BirationalSpace k K} {A R}, IsOpenIn V W → R ∈ V → IsAffineChart A → R ∈ spec A →
    ∃ f ∈ A, IsUnitIn R f ∧ spec (localizationAway A f) ⊆ V
  basis_inv : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading k K j} {V : BirationalSpace k K} {A R}, G.IsCoveredByGradedCharts V → R ∈ V →
    IsAffineChart A → G.IsGradedSubalgebra A → R ∈ spec A → ∃ f ∈ A, IsHomogeneous G f ∧ IsUnitIn R f ∧ spec (localizationAway A f) ⊆ V ∧ G.IsGradedSubalgebra (localizationAway A f)
  inter : ∀ {K : Type u} [Field K] [Algebra k K] {V V' W W' : BirationalSpace k K}, IsOpenIn V W → IsOpenIn V' W' →
    IsOpenIn (V ∩ V') W
  subcover : ∀ {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} {ι : Type u} (U : ι → BirationalSpace k K), IsNormalSeparatedVariety W →
    (∀ i, IsOpenIn (U i) W) → ∃ s : Set ι, s.Finite ∧ ⋃ i, U i = ⋃ i ∈ s, U i
  openVar : OpenSubsetIsVariety k
  inv_cover : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading k K j} {W : BirationalSpace k K}, IsNormalSeparatedVariety W → G.IsCoveredByGradedCharts W →
    ∃ s : Set (Subalgebra k K), s.Finite ∧ (∀ A ∈ s, IsAffineChart A ∧ G.IsGradedSubalgebra A) ∧ W = ⋃ A ∈ s, spec A
  above : ∀ {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} {A : Subalgebra k K}, IsNormalSeparatedVariety W → A.FG →
    IsOpenIn {R ∈ W | A ≤ R} W ∧ ∀ {j} (G : TorusGrading k K j), G.IsCoveredByGradedCharts W → G.IsGradedSubalgebra A → G.IsCoveredByGradedCharts {R ∈ W | A ≤ R}
  preim : ∀ {K : Type u} [Field K] [Algebra k K] {W' V W : BirationalSpace k K}, IsNormalSeparatedVariety W' → IsNormalSeparatedVariety W → LiesOver W' W →
    IsOpenIn V W → IsOpenIn {R' ∈ W' | ∃ R ∈ V, Dominates R' R} W' ∧ ∀ {j} (G : TorusGrading k K j), G.IsCoveredByGradedCharts W' →
      G.IsCoveredByGradedCharts V → G.IsCoveredByGradedCharts {R' ∈ W' | ∃ R ∈ V, Dominates R' R}
  noeth : ∀ {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K}, IsNormalSeparatedVariety W →
    WellFounded (fun V V' : {V // IsOpenIn V W} => V'.1 ⊂ V.1)
  eq_of_over : ∀ {K : Type u} [Field K] [Algebra k K] {W W' : BirationalSpace k K}, IsNormalSeparatedVariety W → IsNormalSeparatedVariety W' →
    LiesOver W W' → LiesOver W' W → W = W'
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
