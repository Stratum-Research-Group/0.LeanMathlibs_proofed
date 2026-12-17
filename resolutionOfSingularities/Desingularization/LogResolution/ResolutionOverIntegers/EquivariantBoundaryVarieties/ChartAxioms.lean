import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]
def IsLocalSubalgebra (R : Subalgebra k K) : Prop := ∀ x ∈ R, IsUnitIn R x ∨ IsUnitIn R (1 - x)
def IsLocalizationOf (A R : Subalgebra k K) : Prop := A ≤ R ∧ ∀ x ∈ R, ∃ a ∈ A, ∃ b ∈ A, IsUnitIn R b ∧ x = a / b
def IsChartPoint (R : Subalgebra k K) : Prop := ∃ A, IsNormalAffineChart A ∧ R ∈ spec A
def IsValuationSubalgebra (O : Subalgebra k K) : Prop := ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O
def IsNormal (S : Subalgebra k K) : Prop := ∀ x : K, IsIntegral S x → x ∈ S
def IsFractionField (A : Subalgebra k K) : Prop := ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b
def away (A : Subalgebra k K) (f : K) : Subalgebra k K := Algebra.adjoin k ((A : Set K) ∪ {f⁻¹})
def sections (A : Subalgebra k K) (J : IdealSheaf k K) : Set K := {f | f ∈ A ∧ ∀ R ∈ spec A, f ∈ J R}
def normalizedBlowupChart (A : Subalgebra k K) (S : Set K) (s : K) : Subalgebra k K :=
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (Algebra.adjoin k ((A : Set K) ∪ (fun f => f / s) '' S))
def IsHomogeneous {j} (G : TorusGrading k K j) (f : K) : Prop := ∃ l, f ∈ G.pc l
def IsGeneratedOn (A : Subalgebra k K) (J : IdealSheaf k K) (S : Set K) : Prop := S ⊆ A ∧ ∀ R ∈ spec A, J R = spanIn R S
def LiesOver (W' W : PointSpace k K) : Prop := ∀ R' ∈ W', ∃ R ∈ W, Dominates R' R
def IsModification (W' W : PointSpace k K) : Prop :=
  LiesOver W' W ∧ ∀ O, IsValuationSubalgebra O → (∃ R ∈ W, Dominates O R) → ∃ R' ∈ W', Dominates O R'
def integralClosureIdeal (J : IdealSheaf k K) : IdealSheaf k K := fun R => idealIntegralClosure R (J R)
def radicalIdeal (J : IdealSheaf k K) : IdealSheaf k K := fun R => radicalIn R (J R)
end
variable (k : Type u) [CommRing k]

structure ChartAxioms : Prop where
  spec_iff : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {A R : Subalgebra k K}, R ∈ spec A ↔ IsLocalSubalgebra R ∧ IsLocalizationOf A R
  loc_iff : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {R : Subalgebra k K}, IsLocalSubalgebra R ↔ IsLocalRing R
  isU_iff : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {R : Subalgebra k K} (x : R), IsUnitIn R (x : K) ↔ IsUnit x
  nonU_add : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {R : Subalgebra k K}, IsLocalSubalgebra R →
    spanIn R (nonUnitsIn R) = nonUnitsIn R
  atPrime : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {A R : Subalgebra k K} (h : A ≤ R), R ∈ spec A →
    ∃ (p : Ideal A) (_ : p.IsPrime), (∀ a : A, a ∈ p ↔ ¬ IsUnitIn R a) ∧ R = localizationAt A p ∧
      @IsLocalization.AtPrime A _ R _ (Subalgebra.inclusion h).toRingHom.toAlgebra p _
  centre : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {A S : Subalgebra k K}, IsLocalSubalgebra S → A ≤ S →
    ∃! R, R ∈ spec A ∧ Dominates S R
  self : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {R : Subalgebra k K}, IsLocalSubalgebra R → R ∈ spec R
  trans : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {A R R' : Subalgebra k K}, R ∈ spec A → R' ∈ spec R → R' ∈ spec A
  mid : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {A B R : Subalgebra k K}, R ∈ spec A → A ≤ B → B ≤ R → R ∈ spec B
  top : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {A : Subalgebra k K}, IsFractionField A → ⊤ ∈ spec A
  span_local : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {A : Subalgebra k K} {S : Set K} {x : K},
    x ∈ spanIn A S ↔ ∀ R ∈ spec A, x ∈ spanIn R S
  mem_local : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {A : Subalgebra k K} {x : K}, x ∈ A ↔ ∀ R ∈ spec A, x ∈ R
  span_loc : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {A R : Subalgebra k K} {S : Set K} {x : K}, IsLocalizationOf A R →
    (x ∈ spanIn R S ↔ ∃ b ∈ A, IsUnitIn R b ∧ b * x ∈ spanIn A S)
  chart : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {A : Subalgebra k K}, IsNormalAffineChart A →
    IsNoetherianRing A ∧ IsFractionRing A K ∧ IsIntegrallyClosed A ∧ Algebra.FiniteType k A
  pt : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {R : Subalgebra k K}, IsChartPoint R → IsLocalSubalgebra R ∧ IsNormal R ∧ IsFractionField R ∧
    IsNoetherianRing R ∧ IsFractionRing R K ∧ IsIntegrallyClosed R ∧ Algebra.EssFiniteType k R
  fin_span : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {A : Subalgebra k K} {S : Set K}, IsNoetherianRing A → S ⊆ A →
    ∃ T ⊆ S, T.Finite ∧ spanIn A T = spanIn A S
  val_ex : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {R : Subalgebra k K}, IsLocalSubalgebra R → ∃ O, IsValuationSubalgebra O ∧ Dominates O R
  val : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {O : Subalgebra k K}, IsValuationSubalgebra O → IsLocalSubalgebra O ∧ IsNormal O ∧
    ∀ T : Set K, T.Finite → T.Nonempty → ∃ g ∈ T, spanIn O T = spanIn O {g}
  normal_val : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {A : Subalgebra k K} {x : K},
    IsIntegral A x ↔ ∀ O, IsValuationSubalgebra O → A ≤ O → x ∈ O
  gen_of_princ : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {R : Subalgebra k K} {T : Set K} {g : K}, IsLocalSubalgebra R → g ≠ 0 →
    spanIn R T = spanIn R {g} → ∃ t ∈ T, t ≠ 0 ∧ spanIn R T = spanIn R {t}
  princ_factor : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {R : Subalgebra k K} {I J : Submodule R K} {g : K}, IsLocalSubalgebra R →
    g ≠ 0 → I * J = Submodule.span R {g} → ∃ a, a ≠ 0 ∧ I = Submodule.span R {a}
  mem_away : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {A : Subalgebra k K} {f x : K}, f ∈ A → f ≠ 0 →
    (x ∈ away A f ↔ ∃ n : ℕ, f ^ n * x ∈ A)
  away_chart : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {A : Subalgebra k K} {f : K}, IsNormalAffineChart A → f ∈ A → f ≠ 0 →
    IsNormalAffineChart (away A f) ∧ spec (away A f) = {R ∈ spec A | IsUnitIn R f}
  span_away : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {A : Subalgebra k K} {S : Set K} {f x : K}, f ∈ A → f ≠ 0 →
    (x ∈ spanIn (away A f) S ↔ ∃ n : ℕ, f ^ n * x ∈ spanIn A S)
  spread : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {A R : Subalgebra k K} {T : Set K}, R ∈ spec A → T.Finite → T ⊆ R →
    ∃ f ∈ A, IsUnitIn R f ∧ T ⊆ away A f
  refine : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {A B R : Subalgebra k K}, IsNormalAffineChart A → IsNormalAffineChart B →
    R ∈ spec A → R ∈ spec B → ∃ f ∈ A, ∃ g ∈ B, IsUnitIn R f ∧ IsUnitIn R g ∧ away A f = away B g
  qc : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {A : Subalgebra k K} {T : Set K}, IsNormalAffineChart A → T ⊆ A →
    ∃ T' ⊆ T, T'.Finite ∧ ∀ R ∈ spec A, (∃ f ∈ T, IsUnitIn R f) → ∃ f ∈ T', IsUnitIn R f

structure GradingProperties : Prop where
  decomp : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {j} {G : TorusGrading k K j} {A : Subalgebra k K} {x : K}, G.IsHomogeneous A → x ∈ A →
    ∃ (s : Finset (Fin j → ℤ)) (c : (Fin j → ℤ) → K), (∀ l, c l ∈ G.pc l ∧ c l ∈ A) ∧ x = ∑ l ∈ s, c l
  comp : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {j} {G : TorusGrading k K j} {A : Subalgebra k K} {S : Set K}
    (s : Finset (Fin j → ℤ)) (c : (Fin j → ℤ) → K), G.IsHomogeneous A → (∀ f ∈ S, IsHomogeneous G f) → (∀ l, c l ∈ G.pc l) →
    (∑ l ∈ s, c l) ∈ spanIn A S → ∀ l ∈ s, c l ∈ spanIn A S
  gens : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {j} {G : TorusGrading k K j} {A : Subalgebra k K}, G.IsHomogeneous A → A.FG →
    ∃ T : Set K, T.Finite ∧ (∀ f ∈ T, IsHomogeneous G f) ∧ A = Algebra.adjoin k T
  adjoin : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {j} {G : TorusGrading k K j} {A : Subalgebra k K} {S : Set K}, G.IsHomogeneous A →
    (∀ f ∈ S, IsHomogeneous G f) → G.IsHomogeneous (Algebra.adjoin k ((A : Set K) ∪ S))
  denom : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {j} {G : TorusGrading k K j} {A R : Subalgebra k K} {S : Set K} {x : K},
    G.IsHomogeneous A → R ∈ spec A → (∀ f ∈ S, IsHomogeneous G f) → IsHomogeneous G x → x ∈ spanIn R S →
    ∃ h ∈ A, IsHomogeneous G h ∧ IsUnitIn R h ∧ h * x ∈ spanIn A S
  refine : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {j} {G : TorusGrading k K j} {A B R : Subalgebra k K}, IsNormalAffineChart A → IsNormalAffineChart B →
    G.IsHomogeneous A → G.IsHomogeneous B → R ∈ spec A → R ∈ spec B →
    ∃ f ∈ A, ∃ g ∈ B, IsHomogeneous G f ∧ IsHomogeneous G g ∧ IsUnitIn R f ∧ IsUnitIn R g ∧ away A f = away B g ∧ G.IsHomogeneous (away A f)
  spread : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {j} {G : TorusGrading k K j} {A B R : Subalgebra k K}, G.IsHomogeneous A → G.IsHomogeneous B →
    B.FG → R ∈ spec A → B ≤ R → ∃ f ∈ A, IsHomogeneous G f ∧ IsUnitIn R f ∧ B ≤ away A f
  interInv : InvariantInter k

def NormalizationFinite : Prop := ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {A : Subalgebra k K}, A.FG → IsFractionField A →
  IsNormalAffineChart (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A) ∧ ∃ T : Set K, T.Finite ∧ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A : Set K) = spanIn A T
def NormalizationInvariant : Prop := ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {j} {G : TorusGrading k K j} {A : Subalgebra k K},
  G.IsHomogeneous A → A.FG → IsFractionField A → G.IsHomogeneous (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A)

structure VarietyProperties : Prop where
  pt : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {W : PointSpace k K} {R}, IsNormalVariety W → R ∈ W →
    ∃ A, IsNormalAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ W
  dom_eq : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {W : PointSpace k K} {R R' S}, IsNormalVariety W → R ∈ W → R' ∈ W → IsLocalSubalgebra S →
    Dominates S R → Dominates S R' → R = R'
  gen : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {W : PointSpace k K} {R R'}, IsNormalVariety W → R ∈ W →
    (R' ∈ spec R ↔ R' ∈ W ∧ R ≤ R')
  chart_mem : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {W : PointSpace k K} {A R}, IsNormalVariety W → spec A ⊆ W → R ∈ W → A ≤ R →
    R ∈ spec A
  top : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {W : PointSpace k K}, IsNormalVariety W → ⊤ ∈ W
  spec_var : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {A : Subalgebra k K}, IsNormalAffineChart A → IsNormalVariety (spec A)
  basis : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {V W : PointSpace k K} {A R}, IsOpenSubspace V W → R ∈ V → IsNormalAffineChart A → R ∈ spec A →
    ∃ f ∈ A, IsUnitIn R f ∧ spec (away A f) ⊆ V
  basis_inv : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {j} {G : TorusGrading k K j} {V : PointSpace k K} {A R}, G.IsCoveredByHomogeneousCharts V → R ∈ V →
    IsNormalAffineChart A → G.IsHomogeneous A → R ∈ spec A → ∃ f ∈ A, IsHomogeneous G f ∧ IsUnitIn R f ∧ spec (away A f) ⊆ V ∧ G.IsHomogeneous (away A f)
  inter : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {V V' W W' : PointSpace k K}, IsOpenSubspace V W → IsOpenSubspace V' W' →
    IsOpenSubspace (V ∩ V') W
  subcover : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {W : PointSpace k K} {ι : Type u} (U : ι → PointSpace k K), IsNormalVariety W →
    (∀ i, IsOpenSubspace (U i) W) → ∃ s : Set ι, s.Finite ∧ ⋃ i, U i = ⋃ i ∈ s, U i
  openVar : OpenSubsetIsVariety k
  inv_cover : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {j} {G : TorusGrading k K j} {W : PointSpace k K}, IsNormalVariety W → G.IsCoveredByHomogeneousCharts W →
    ∃ s : Set (Subalgebra k K), s.Finite ∧ (∀ A ∈ s, IsNormalAffineChart A ∧ G.IsHomogeneous A) ∧ W = ⋃ A ∈ s, spec A
  above : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {W : PointSpace k K} {A : Subalgebra k K}, IsNormalVariety W → A.FG →
    IsOpenSubspace {R ∈ W | A ≤ R} W ∧ ∀ {j} (G : TorusGrading k K j), G.IsCoveredByHomogeneousCharts W → G.IsHomogeneous A → G.IsCoveredByHomogeneousCharts {R ∈ W | A ≤ R}
  preim : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {W' V W : PointSpace k K}, IsNormalVariety W' → IsNormalVariety W → LiesOver W' W →
    IsOpenSubspace V W → IsOpenSubspace {R' ∈ W' | ∃ R ∈ V, Dominates R' R} W' ∧ ∀ {j} (G : TorusGrading k K j), G.IsCoveredByHomogeneousCharts W' →
      G.IsCoveredByHomogeneousCharts V → G.IsCoveredByHomogeneousCharts {R' ∈ W' | ∃ R ∈ V, Dominates R' R}
  noeth : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {W : PointSpace k K}, IsNormalVariety W →
    WellFounded (fun V V' : {V // IsOpenSubspace V W} => V'.1 ⊂ V.1)
  eq_of_over : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {W W' : PointSpace k K}, IsNormalVariety W → IsNormalVariety W' →
    LiesOver W W' → LiesOver W' W → W = W'
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
