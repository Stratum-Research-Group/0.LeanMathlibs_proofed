import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.LocalPrincipalization.StandingHypotheses
open scoped BigOperators
namespace Desingularization.LogResolution.BirationalAlgebra
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.Patching.ResolutionConditions
universe u
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
def IsLocalSubring (R : Subalgebra k K) : Prop := ∀ x ∈ R, Desingularization.LogRegularModels.IsUnitIn R x ∨ Desingularization.LogRegularModels.IsUnitIn R (1 - x)
def IsLocalizationOf (A R : Subalgebra k K) : Prop := A ≤ R ∧ ∀ x ∈ R, ∃ a ∈ A, ∃ b ∈ A, Desingularization.LogRegularModels.IsUnitIn R b ∧ x = a / b
def IsPoint (R : Subalgebra k K) : Prop := ∃ A, Desingularization.LogRegularModels.IsAffineChart A ∧ R ∈ Desingularization.LogRegularModels.spec A
def IsValuationSubalgebra (O : Subalgebra k K) : Prop := ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O
def IsNormal (S : Subalgebra k K) : Prop := ∀ x : K, IsIntegral S x → x ∈ S
def GeneratesField (A : Subalgebra k K) : Prop := ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b
def away (A : Subalgebra k K) (f : K) : Subalgebra k K := Algebra.adjoin k ((A : Set K) ∪ {f⁻¹})
def normalizedBlowupChart (A : Subalgebra k K) (S : Set K) (s : K) : Subalgebra k K :=
  Desingularization.LogRegularModels.normalization (Algebra.adjoin k ((A : Set K) ∪ (fun f => f / s) '' S))
def IsHomogeneous {j} (G : Desingularization.LogRegularModels.TorusGrading k K j) (f : K) : Prop := ∃ l, f ∈ G.pc l
def IsGeneratedOn (A : Subalgebra k K) (J : Desingularization.LogRegularModels.IdealSheaf k K) (S : Set K) : Prop := S ⊆ A ∧ ∀ R ∈ Desingularization.LogRegularModels.spec A, J R = Desingularization.LogRegularModels.spanIn R S
end
variable (k : Type u) [Field k]

structure LocalizationAxioms : Prop where
  spec_iff : ∀ {K : Type u} [Field K] [Algebra k K] {A R : Subalgebra k K}, R ∈ Desingularization.LogRegularModels.spec A ↔ IsLocalSubring R ∧ IsLocalizationOf A R
  loc_iff : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K}, IsLocalSubring R ↔ IsLocalRing R
  isU_iff : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} (x : R), Desingularization.LogRegularModels.IsUnitIn R (x : K) ↔ IsUnit x
  nonU_add : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K}, IsLocalSubring R →
    Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.nonUnits R) = Desingularization.LogRegularModels.nonUnits R
  atPrime : ∀ {K : Type u} [Field K] [Algebra k K] {A R : Subalgebra k K} (h : A ≤ R), R ∈ Desingularization.LogRegularModels.spec A →
    ∃ (p : Ideal A) (_ : p.IsPrime), (∀ a : A, a ∈ p ↔ ¬ Desingularization.LogRegularModels.IsUnitIn R a) ∧ R = Desingularization.LogRegularModels.localizationAt A p ∧
      @IsLocalization.AtPrime A _ R _ (Subalgebra.inclusion h).toRingHom.toAlgebra p _
  centre : ∀ {K : Type u} [Field K] [Algebra k K] {A S : Subalgebra k K}, IsLocalSubring S → A ≤ S →
    ∃! R, R ∈ Desingularization.LogRegularModels.spec A ∧ Desingularization.LogRegularModels.Dominates S R
  self : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K}, IsLocalSubring R → R ∈ Desingularization.LogRegularModels.spec R
  trans : ∀ {K : Type u} [Field K] [Algebra k K] {A R R' : Subalgebra k K}, R ∈ Desingularization.LogRegularModels.spec A → R' ∈ Desingularization.LogRegularModels.spec R → R' ∈ Desingularization.LogRegularModels.spec A
  mid : ∀ {K : Type u} [Field K] [Algebra k K] {A B R : Subalgebra k K}, R ∈ Desingularization.LogRegularModels.spec A → A ≤ B → B ≤ R → R ∈ Desingularization.LogRegularModels.spec B
  top : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K}, GeneratesField A → ⊤ ∈ Desingularization.LogRegularModels.spec A
  span_local : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {S : Set K} {x : K},
    x ∈ Desingularization.LogRegularModels.spanIn A S ↔ ∀ R ∈ Desingularization.LogRegularModels.spec A, x ∈ Desingularization.LogRegularModels.spanIn R S
  mem_local : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {x : K}, x ∈ A ↔ ∀ R ∈ Desingularization.LogRegularModels.spec A, x ∈ R
  span_loc : ∀ {K : Type u} [Field K] [Algebra k K] {A R : Subalgebra k K} {S : Set K} {x : K}, IsLocalizationOf A R →
    (x ∈ Desingularization.LogRegularModels.spanIn R S ↔ ∃ b ∈ A, Desingularization.LogRegularModels.IsUnitIn R b ∧ b * x ∈ Desingularization.LogRegularModels.spanIn A S)
  chart : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K}, Desingularization.LogRegularModels.IsAffineChart A →
    IsNoetherianRing A ∧ IsFractionRing A K ∧ IsIntegrallyClosed A ∧ Algebra.FiniteType k A
  pt : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K}, IsPoint R → IsLocalSubring R ∧ IsNormal R ∧ GeneratesField R ∧
    IsNoetherianRing R ∧ IsFractionRing R K ∧ IsIntegrallyClosed R ∧ Algebra.EssFiniteType k R
  fin_span : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {S : Set K}, IsNoetherianRing A → S ⊆ A →
    ∃ T ⊆ S, T.Finite ∧ Desingularization.LogRegularModels.spanIn A T = Desingularization.LogRegularModels.spanIn A S
  val_ex : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K}, IsLocalSubring R → ∃ O, IsValuationSubalgebra O ∧ Desingularization.LogRegularModels.Dominates O R
  val : ∀ {K : Type u} [Field K] [Algebra k K] {O : Subalgebra k K}, IsValuationSubalgebra O → IsLocalSubring O ∧ IsNormal O ∧
    ∀ T : Set K, T.Finite → T.Nonempty → ∃ g ∈ T, Desingularization.LogRegularModels.spanIn O T = Desingularization.LogRegularModels.spanIn O {g}
  normal_val : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {x : K},
    IsIntegral A x ↔ ∀ O, IsValuationSubalgebra O → A ≤ O → x ∈ O
  gen_of_princ : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {T : Set K} {g : K}, IsLocalSubring R → g ≠ 0 →
    Desingularization.LogRegularModels.spanIn R T = Desingularization.LogRegularModels.spanIn R {g} → ∃ t ∈ T, t ≠ 0 ∧ Desingularization.LogRegularModels.spanIn R T = Desingularization.LogRegularModels.spanIn R {t}
  princ_factor : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {I J : Submodule R K} {g : K}, IsLocalSubring R →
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
  interInv : InvariantInterClosed k

def FiniteNormalization : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K}, A.FG → GeneratesField A →
  Desingularization.LogRegularModels.IsAffineChart (Desingularization.LogRegularModels.normalization A) ∧ ∃ T : Set K, T.Finite ∧ (Desingularization.LogRegularModels.normalization A : Set K) = Desingularization.LogRegularModels.spanIn A T
end Desingularization.LogResolution.BirationalAlgebra
