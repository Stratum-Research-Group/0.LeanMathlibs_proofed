import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.Patching.LogBlowupHypotheses
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
def IsLocalSubalgebra (R : Subalgebra k K) : Prop := ∀ x ∈ R, Desingularization.LogRegularModels.IsUnitIn R x ∨ Desingularization.LogRegularModels.IsUnitIn R (1 - x)
def IsLocalizationOf (A R : Subalgebra k K) : Prop := A ≤ R ∧ ∀ x ∈ R, ∃ a ∈ A, ∃ b ∈ A, Desingularization.LogRegularModels.IsUnitIn R b ∧ x = a / b
def IsPoint (R : Subalgebra k K) : Prop := ∃ A, Desingularization.LogRegularModels.IsAffineChart A ∧ R ∈ Desingularization.LogRegularModels.spec A
def IsValuationSubalgebra (O : Subalgebra k K) : Prop := ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O
def IsNormal (S : Subalgebra k K) : Prop := ∀ x : K, IsIntegral S x → x ∈ S
def SpansFractionField (A : Subalgebra k K) : Prop := ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b
def away (A : Subalgebra k K) (f : K) : Subalgebra k K := Algebra.adjoin k ((A : Set K) ∪ {f⁻¹})
def sections (A : Subalgebra k K) (J : Desingularization.LogRegularModels.IdealSheaf k K) : Set K := {f | f ∈ A ∧ ∀ R ∈ Desingularization.LogRegularModels.spec A, f ∈ J R}
def normalizedBlowupChart (A : Subalgebra k K) (S : Set K) (s : K) : Subalgebra k K :=
  Desingularization.LogRegularModels.normalization (Algebra.adjoin k ((A : Set K) ∪ (fun f => f / s) '' S))
def IsHomogeneous {j} (G : Desingularization.LogRegularModels.TorusGrading k K j) (f : K) : Prop := ∃ l, f ∈ G.pc l
def IsGeneratedOn (A : Subalgebra k K) (J : Desingularization.LogRegularModels.IdealSheaf k K) (S : Set K) : Prop := S ⊆ A ∧ ∀ R ∈ Desingularization.LogRegularModels.spec A, J R = Desingularization.LogRegularModels.spanIn R S
def LiesOver (W' W : Desingularization.LogRegularModels.Model k K) : Prop := ∀ R' ∈ W', ∃ R ∈ W, Desingularization.LogRegularModels.Dominates R' R
def IsProperBirational (W' W : Desingularization.LogRegularModels.Model k K) : Prop :=
  LiesOver W' W ∧ ∀ O, IsValuationSubalgebra O → (∃ R ∈ W, Desingularization.LogRegularModels.Dominates O R) → ∃ R' ∈ W', Desingularization.LogRegularModels.Dominates O R'
def integralClosureIdeal (J : Desingularization.LogRegularModels.IdealSheaf k K) : Desingularization.LogRegularModels.IdealSheaf k K := fun R => Desingularization.LogRegularModels.integralClosureIdeal R (J R)
def radicalIdeal (J : Desingularization.LogRegularModels.IdealSheaf k K) : Desingularization.LogRegularModels.IdealSheaf k K := fun R => Desingularization.LogRegularModels.radical R (J R)
end
variable (k : Type u) [Field k]

structure SubalgebraSpectrumProperties : Prop where
  spec_iff : ∀ {K : Type u} [Field K] [Algebra k K] {A R : Subalgebra k K}, R ∈ Desingularization.LogRegularModels.spec A ↔ IsLocalSubalgebra R ∧ IsLocalizationOf A R
  loc_iff : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K}, IsLocalSubalgebra R ↔ IsLocalRing R
  isU_iff : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} (x : R), Desingularization.LogRegularModels.IsUnitIn R (x : K) ↔ IsUnit x
  nonU_add : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K}, IsLocalSubalgebra R →
    Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.nonUnits R) = Desingularization.LogRegularModels.nonUnits R
  atPrime : ∀ {K : Type u} [Field K] [Algebra k K] {A R : Subalgebra k K} (h : A ≤ R), R ∈ Desingularization.LogRegularModels.spec A →
    ∃ (p : Ideal A) (_ : p.IsPrime), (∀ a : A, a ∈ p ↔ ¬ Desingularization.LogRegularModels.IsUnitIn R a) ∧ R = Desingularization.LogRegularModels.localizationAt A p ∧
      @IsLocalization.AtPrime A _ R _ (Subalgebra.inclusion h).toRingHom.toAlgebra p _
  centre : ∀ {K : Type u} [Field K] [Algebra k K] {A S : Subalgebra k K}, IsLocalSubalgebra S → A ≤ S →
    ∃! R, R ∈ Desingularization.LogRegularModels.spec A ∧ Desingularization.LogRegularModels.Dominates S R
  self : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K}, IsLocalSubalgebra R → R ∈ Desingularization.LogRegularModels.spec R
  trans : ∀ {K : Type u} [Field K] [Algebra k K] {A R R' : Subalgebra k K}, R ∈ Desingularization.LogRegularModels.spec A → R' ∈ Desingularization.LogRegularModels.spec R → R' ∈ Desingularization.LogRegularModels.spec A
  mid : ∀ {K : Type u} [Field K] [Algebra k K] {A B R : Subalgebra k K}, R ∈ Desingularization.LogRegularModels.spec A → A ≤ B → B ≤ R → R ∈ Desingularization.LogRegularModels.spec B
  top : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K}, SpansFractionField A → ⊤ ∈ Desingularization.LogRegularModels.spec A
  span_local : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {S : Set K} {x : K},
    x ∈ Desingularization.LogRegularModels.spanIn A S ↔ ∀ R ∈ Desingularization.LogRegularModels.spec A, x ∈ Desingularization.LogRegularModels.spanIn R S
  mem_local : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {x : K}, x ∈ A ↔ ∀ R ∈ Desingularization.LogRegularModels.spec A, x ∈ R
  span_loc : ∀ {K : Type u} [Field K] [Algebra k K] {A R : Subalgebra k K} {S : Set K} {x : K}, IsLocalizationOf A R →
    (x ∈ Desingularization.LogRegularModels.spanIn R S ↔ ∃ b ∈ A, Desingularization.LogRegularModels.IsUnitIn R b ∧ b * x ∈ Desingularization.LogRegularModels.spanIn A S)
  chart : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K}, Desingularization.LogRegularModels.IsAffineChart A →
    IsNoetherianRing A ∧ IsFractionRing A K ∧ IsIntegrallyClosed A ∧ Algebra.FiniteType k A
  pt : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K}, IsPoint R → IsLocalSubalgebra R ∧ IsNormal R ∧ SpansFractionField R ∧
    IsNoetherianRing R ∧ IsFractionRing R K ∧ IsIntegrallyClosed R ∧ Algebra.EssFiniteType k R
  fin_span : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {S : Set K}, IsNoetherianRing A → S ⊆ A →
    ∃ T ⊆ S, T.Finite ∧ Desingularization.LogRegularModels.spanIn A T = Desingularization.LogRegularModels.spanIn A S
  val_ex : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K}, IsLocalSubalgebra R → ∃ O, IsValuationSubalgebra O ∧ Desingularization.LogRegularModels.Dominates O R
  val : ∀ {K : Type u} [Field K] [Algebra k K] {O : Subalgebra k K}, IsValuationSubalgebra O → IsLocalSubalgebra O ∧ IsNormal O ∧
    ∀ T : Set K, T.Finite → T.Nonempty → ∃ g ∈ T, Desingularization.LogRegularModels.spanIn O T = Desingularization.LogRegularModels.spanIn O {g}
  normal_val : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {x : K},
    IsIntegral A x ↔ ∀ O, IsValuationSubalgebra O → A ≤ O → x ∈ O
  gen_of_princ : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {T : Set K} {g : K}, IsLocalSubalgebra R → g ≠ 0 →
    Desingularization.LogRegularModels.spanIn R T = Desingularization.LogRegularModels.spanIn R {g} → ∃ t ∈ T, t ≠ 0 ∧ Desingularization.LogRegularModels.spanIn R T = Desingularization.LogRegularModels.spanIn R {t}
  princ_factor : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {I J : Submodule R K} {g : K}, IsLocalSubalgebra R →
    g ≠ 0 → I * J = Submodule.span R {g} → ∃ a, a ≠ 0 ∧ I = Submodule.span R {a}
  mem_away : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {f x : K}, f ∈ A → f ≠ 0 →
    (x ∈ away A f ↔ ∃ n : ℕ, f ^ n * x ∈ A)
  away_chart : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {f : K}, Desingularization.LogRegularModels.IsAffineChart A → f ∈ A → f ≠ 0 →
    Desingularization.LogRegularModels.IsAffineChart (away A f) ∧ Desingularization.LogRegularModels.spec (away A f) = {R ∈ Desingularization.LogRegularModels.spec A | IsUnitIn R f}
  span_away : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {S : Set K} {f x : K}, f ∈ A → f ≠ 0 →
    (x ∈ Desingularization.LogRegularModels.spanIn (away A f) S ↔ ∃ n : ℕ, f ^ n * x ∈ Desingularization.LogRegularModels.spanIn A S)
  spread : ∀ {K : Type u} [Field K] [Algebra k K] {A R : Subalgebra k K} {T : Set K}, R ∈ Desingularization.LogRegularModels.spec A → T.Finite → T ⊆ R →
    ∃ f ∈ A, Desingularization.LogRegularModels.IsUnitIn R f ∧ T ⊆ away A f
  refine : ∀ {K : Type u} [Field K] [Algebra k K] {A B R : Subalgebra k K}, Desingularization.LogRegularModels.IsAffineChart A → Desingularization.LogRegularModels.IsAffineChart B →
    R ∈ Desingularization.LogRegularModels.spec A → R ∈ Desingularization.LogRegularModels.spec B → ∃ f ∈ A, ∃ g ∈ B, Desingularization.LogRegularModels.IsUnitIn R f ∧ Desingularization.LogRegularModels.IsUnitIn R g ∧ away A f = away B g
  qc : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {T : Set K}, Desingularization.LogRegularModels.IsAffineChart A → T ⊆ A →
    ∃ T' ⊆ T, T'.Finite ∧ ∀ R ∈ Desingularization.LogRegularModels.spec A, (∃ f ∈ T, Desingularization.LogRegularModels.IsUnitIn R f) → ∃ f ∈ T', Desingularization.LogRegularModels.IsUnitIn R f

structure GradingProperties : Prop where
  decomp : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : Desingularization.LogRegularModels.TorusGrading k K j} {A : Subalgebra k K} {x : K}, G.IsInvariant A → x ∈ A →
    ∃ (s : Finset (Fin j → ℤ)) (c : (Fin j → ℤ) → K), (∀ l, c l ∈ G.pc l ∧ c l ∈ A) ∧ x = ∑ l ∈ s, c l
  comp : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : Desingularization.LogRegularModels.TorusGrading k K j} {A : Subalgebra k K} {S : Set K}
    (s : Finset (Fin j → ℤ)) (c : (Fin j → ℤ) → K), G.IsInvariant A → (∀ f ∈ S, IsHomogeneous G f) → (∀ l, c l ∈ G.pc l) →
    (∑ l ∈ s, c l) ∈ Desingularization.LogRegularModels.spanIn A S → ∀ l ∈ s, c l ∈ Desingularization.LogRegularModels.spanIn A S
  gens : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : Desingularization.LogRegularModels.TorusGrading k K j} {A : Subalgebra k K}, G.IsInvariant A → A.FG →
    ∃ T : Set K, T.Finite ∧ (∀ f ∈ T, IsHomogeneous G f) ∧ A = Algebra.adjoin k T
  adjoin : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : Desingularization.LogRegularModels.TorusGrading k K j} {A : Subalgebra k K} {S : Set K}, G.IsInvariant A →
    (∀ f ∈ S, IsHomogeneous G f) → G.IsInvariant (Algebra.adjoin k ((A : Set K) ∪ S))
  denom : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : Desingularization.LogRegularModels.TorusGrading k K j} {A R : Subalgebra k K} {S : Set K} {x : K},
    G.IsInvariant A → R ∈ Desingularization.LogRegularModels.spec A → (∀ f ∈ S, IsHomogeneous G f) → IsHomogeneous G x → x ∈ Desingularization.LogRegularModels.spanIn R S →
    ∃ h ∈ A, IsHomogeneous G h ∧ Desingularization.LogRegularModels.IsUnitIn R h ∧ h * x ∈ Desingularization.LogRegularModels.spanIn A S
  refine : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : Desingularization.LogRegularModels.TorusGrading k K j} {A B R : Subalgebra k K}, Desingularization.LogRegularModels.IsAffineChart A → Desingularization.LogRegularModels.IsAffineChart B →
    G.IsInvariant A → G.IsInvariant B → R ∈ Desingularization.LogRegularModels.spec A → R ∈ Desingularization.LogRegularModels.spec B →
    ∃ f ∈ A, ∃ g ∈ B, IsHomogeneous G f ∧ IsHomogeneous G g ∧ Desingularization.LogRegularModels.IsUnitIn R f ∧ Desingularization.LogRegularModels.IsUnitIn R g ∧ away A f = away B g ∧ G.IsInvariant (away A f)
  spread : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : Desingularization.LogRegularModels.TorusGrading k K j} {A B R : Subalgebra k K}, G.IsInvariant A → G.IsInvariant B →
    B.FG → R ∈ Desingularization.LogRegularModels.spec A → B ≤ R → ∃ f ∈ A, IsHomogeneous G f ∧ Desingularization.LogRegularModels.IsUnitIn R f ∧ B ≤ away A f
  interInv : InvSpaceInter k

def NormalizationFinite : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K}, A.FG → SpansFractionField A →
  Desingularization.LogRegularModels.IsAffineChart (Desingularization.LogRegularModels.normalization A) ∧ ∃ T : Set K, T.Finite ∧ (Desingularization.LogRegularModels.normalization A : Set K) = Desingularization.LogRegularModels.spanIn A T
def NormalizationInvariant : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : Desingularization.LogRegularModels.TorusGrading k K j} {A : Subalgebra k K},
  G.IsInvariant A → A.FG → SpansFractionField A → G.IsInvariant (Desingularization.LogRegularModels.normalization A)

structure NormalVarietyProperties : Prop where
  pt : ∀ {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} {R}, Desingularization.LogRegularModels.IsNormalVariety W → R ∈ W →
    ∃ A, Desingularization.LogRegularModels.IsAffineChart A ∧ R ∈ Desingularization.LogRegularModels.spec A ∧ Desingularization.LogRegularModels.spec A ⊆ W
  dom_eq : ∀ {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} {R R' S}, Desingularization.LogRegularModels.IsNormalVariety W → R ∈ W → R' ∈ W → IsLocalSubalgebra S →
    Desingularization.LogRegularModels.Dominates S R → Desingularization.LogRegularModels.Dominates S R' → R = R'
  gen : ∀ {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} {R R'}, Desingularization.LogRegularModels.IsNormalVariety W → R ∈ W →
    (R' ∈ Desingularization.LogRegularModels.spec R ↔ R' ∈ W ∧ R ≤ R')
  chart_mem : ∀ {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} {A R}, Desingularization.LogRegularModels.IsNormalVariety W → Desingularization.LogRegularModels.spec A ⊆ W → R ∈ W → A ≤ R →
    R ∈ Desingularization.LogRegularModels.spec A
  top : ∀ {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K}, Desingularization.LogRegularModels.IsNormalVariety W → ⊤ ∈ W
  spec_var : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K}, Desingularization.LogRegularModels.IsAffineChart A → Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.spec A)
  basis : ∀ {K : Type u} [Field K] [Algebra k K] {V W : Desingularization.LogRegularModels.Model k K} {A R}, Desingularization.LogRegularModels.IsOpenSubspace V W → R ∈ V → Desingularization.LogRegularModels.IsAffineChart A → R ∈ Desingularization.LogRegularModels.spec A →
    ∃ f ∈ A, Desingularization.LogRegularModels.IsUnitIn R f ∧ Desingularization.LogRegularModels.spec (away A f) ⊆ V
  basis_inv : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : Desingularization.LogRegularModels.TorusGrading k K j} {V : Desingularization.LogRegularModels.Model k K} {A R}, G.IsCoveredByInvariantCharts V → R ∈ V →
    Desingularization.LogRegularModels.IsAffineChart A → G.IsInvariant A → R ∈ Desingularization.LogRegularModels.spec A → ∃ f ∈ A, IsHomogeneous G f ∧ Desingularization.LogRegularModels.IsUnitIn R f ∧ Desingularization.LogRegularModels.spec (away A f) ⊆ V ∧ G.IsInvariant (away A f)
  inter : ∀ {K : Type u} [Field K] [Algebra k K] {V V' W W' : Desingularization.LogRegularModels.Model k K}, Desingularization.LogRegularModels.IsOpenSubspace V W → Desingularization.LogRegularModels.IsOpenSubspace V' W' →
    Desingularization.LogRegularModels.IsOpenSubspace (V ∩ V') W
  subcover : ∀ {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} {ι : Type u} (U : ι → Desingularization.LogRegularModels.Model k K), Desingularization.LogRegularModels.IsNormalVariety W →
    (∀ i, Desingularization.LogRegularModels.IsOpenSubspace (U i) W) → ∃ s : Set ι, s.Finite ∧ ⋃ i, U i = ⋃ i ∈ s, U i
  openVar : IsVarietyOfIsOpen k
  inv_cover : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : Desingularization.LogRegularModels.TorusGrading k K j} {W : Desingularization.LogRegularModels.Model k K}, Desingularization.LogRegularModels.IsNormalVariety W → G.IsCoveredByInvariantCharts W →
    ∃ s : Set (Subalgebra k K), s.Finite ∧ (∀ A ∈ s, Desingularization.LogRegularModels.IsAffineChart A ∧ G.IsInvariant A) ∧ W = ⋃ A ∈ s, Desingularization.LogRegularModels.spec A
  above : ∀ {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} {A : Subalgebra k K}, Desingularization.LogRegularModels.IsNormalVariety W → A.FG →
    Desingularization.LogRegularModels.IsOpenSubspace {R ∈ W | A ≤ R} W ∧ ∀ {j} (G : Desingularization.LogRegularModels.TorusGrading k K j), G.IsCoveredByInvariantCharts W → G.IsInvariant A → G.IsCoveredByInvariantCharts {R ∈ W | A ≤ R}
  preim : ∀ {K : Type u} [Field K] [Algebra k K] {W' V W : Desingularization.LogRegularModels.Model k K}, Desingularization.LogRegularModels.IsNormalVariety W' → Desingularization.LogRegularModels.IsNormalVariety W → LiesOver W' W →
    Desingularization.LogRegularModels.IsOpenSubspace V W → Desingularization.LogRegularModels.IsOpenSubspace {R' ∈ W' | ∃ R ∈ V, Desingularization.LogRegularModels.Dominates R' R} W' ∧ ∀ {j} (G : Desingularization.LogRegularModels.TorusGrading k K j), G.IsCoveredByInvariantCharts W' →
      G.IsCoveredByInvariantCharts V → G.IsCoveredByInvariantCharts {R' ∈ W' | ∃ R ∈ V, Desingularization.LogRegularModels.Dominates R' R}
  noeth : ∀ {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K}, Desingularization.LogRegularModels.IsNormalVariety W →
    WellFounded (fun V V' : {V // Desingularization.LogRegularModels.IsOpenSubspace V W} => V'.1 ⊂ V.1)
  eq_of_over : ∀ {K : Type u} [Field K] [Algebra k K] {W W' : Desingularization.LogRegularModels.Model k K}, Desingularization.LogRegularModels.IsNormalVariety W → Desingularization.LogRegularModels.IsNormalVariety W' →
    LiesOver W W' → LiesOver W' W → W = W'
end Desingularization.SemistableReduction.BirationalAlgebra
