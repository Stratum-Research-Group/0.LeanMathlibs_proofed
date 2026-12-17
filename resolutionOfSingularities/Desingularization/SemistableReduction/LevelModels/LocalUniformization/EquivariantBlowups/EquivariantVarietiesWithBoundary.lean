import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Field K] [Algebra k K]

abbrev ModelSpace {k : Type u} [Field k] (vk : Valuation k NNReal) (K : Type u) [Field K] [Algebra k K] := Set (Subalgebra vk.integer K)
abbrev IdealSheaf {k : Type u} [Field k] (vk : Valuation k NNReal) (K : Type u) [Field K] [Algebra k K] := Subalgebra vk.integer K → Set K

def IsUnitIn (R : Subalgebra vk.integer K) (f : K) : Prop := f ∈ R ∧ f ≠ 0 ∧ f⁻¹ ∈ R
def nonunitsIn (R : Subalgebra vk.integer K) : Set K := {f | f ∈ R ∧ ¬ IsUnitIn R f}
def span (R : Subalgebra vk.integer K) (S : Set K) : Set K := (Submodule.span R S : Set K)
def localizationAt (A : Subalgebra vk.integer K) (p : Ideal A) : Subalgebra vk.integer K :=
  Algebra.adjoin vk.integer ((A : Set K) ∪ {x | ∃ b : A, b ∉ p ∧ x = (b : K)⁻¹})
def spec (A : Subalgebra vk.integer K) : ModelSpace vk K := {R | ∃ p : Ideal A, p.IsPrime ∧ R = localizationAt A p}
def IsAffineChart (A : Subalgebra vk.integer K) : Prop :=
  A.FG ∧ (∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) ∧ ∀ x : K, IsIntegral A x → x ∈ A
def Dominates (R' R : Subalgebra vk.integer K) : Prop := R ≤ R' ∧ nonunitsIn R ⊆ nonunitsIn R'
def IsSeparatedVariety (W : ModelSpace vk K) : Prop :=
  (∃ s : Set (Subalgebra vk.integer K), s.Finite ∧ s.Nonempty ∧ (∀ A ∈ s, IsAffineChart A) ∧ W = ⋃ A ∈ s, spec A) ∧
  ∀ R ∈ W, ∀ R' ∈ W, ∀ O : Subalgebra vk.integer K, (∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) →
    Dominates O R → Dominates O R' → R = R'
def IsOpenSubspace (V W : ModelSpace vk K) : Prop :=
  V ⊆ W ∧ ∀ R ∈ V, ∃ A, IsAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ V
def IsCoherentIdealSheaf (W : ModelSpace vk K) (J : IdealSheaf vk K) : Prop :=
  ∀ A, IsAffineChart A → spec A ⊆ W → ∃ S : Set K, S.Finite ∧ S ⊆ A ∧ (∃ f ∈ S, f ≠ 0) ∧
    ∀ R ∈ spec A, J R = span R S
def integralClosureIdeal (R : Subalgebra vk.integer K) (I : Set K) : Set K :=
  {f | ∃ n : ℕ, ∃ c : ℕ → K, 0 < n ∧ (∀ i, c i ∈ ((Submodule.span R I) ^ i : Submodule R K)) ∧
    f ^ n + ∑ i ∈ Finset.range n, c (n - i) * f ^ i = 0}
def radical (R : Subalgebra vk.integer K) (I : Set K) : Set K := {f | f ∈ R ∧ ∃ n : ℕ, f ^ n ∈ span R I}
def IsCosupportedIn (W : ModelSpace vk K) (J π : IdealSheaf vk K) : Prop := ∀ R ∈ W, π R ⊆ radical R (J R)
def normalization (A : Subalgebra vk.integer K) : Subalgebra vk.integer K := Algebra.adjoin vk.integer {x | IsIntegral A x}
def normalizedBlowup (W : ModelSpace vk K) (J : IdealSheaf vk K) : ModelSpace vk K :=
  {R' | ∃ R ∈ W, ∃ j ∈ J R, j ≠ 0 ∧
    ∃ A, A = normalization (Algebra.adjoin vk.integer ((R : Set K) ∪ (fun f => f / j) '' J R)) ∧
      R' ∈ spec A ∧ Dominates R' R}
def pullback (W : ModelSpace vk K) (J : IdealSheaf vk K) : IdealSheaf vk K :=
  fun R' => span R' {f | ∃ R ∈ W, Dominates R' R ∧ f ∈ J R}
def extendFrom (V : ModelSpace vk K) (J : IdealSheaf vk K) : IdealSheaf vk K :=
  fun R => {f | f ∈ R ∧ ∀ R' ∈ V, R ≤ R' → f ∈ J R'}

structure TorusGrading {k : Type u} [Field k] (vk : Valuation k NNReal) (K : Type u) [Field K] [Algebra k K] (j : ℕ) where
  pc : (Fin j → ℤ) → Submodule k K
  one : (1 : K) ∈ pc 0
  mul : ∀ l l' x y, x ∈ pc l → y ∈ pc l' → x * y ∈ pc (l + l')
  inv : ∀ l x, x ∈ pc l → x⁻¹ ∈ pc (-l)
  indep : iSupIndep pc
  frac : ∀ x : K, ∃ a ∈ ⨆ l, pc l, ∃ b ∈ ⨆ l, pc l, b ≠ 0 ∧ x = a / b
def TorusGrading.IsHomogeneousSubalgebra {j} (G : TorusGrading vk K j) (A : Subalgebra vk.integer K) : Prop :=
  Subalgebra.toSubmodule A ≤ ⨆ l, (G.pc l).restrictScalars vk.integer ⊓ Subalgebra.toSubmodule A
def TorusGrading.IsCoveredByHomogeneousCharts {j} (G : TorusGrading vk K j) (V : ModelSpace vk K) : Prop :=
  ∀ R ∈ V, ∃ A, IsAffineChart A ∧ G.IsHomogeneousSubalgebra A ∧ R ∈ spec A ∧ spec A ⊆ V
def TorusGrading.IsHomogeneousIdeal {j} (G : TorusGrading vk K j) (V : ModelSpace vk K) (J : IdealSheaf vk K) : Prop :=
  ∀ A, IsAffineChart A → G.IsHomogeneousSubalgebra A → spec A ⊆ V → ∃ S : Set K, S ⊆ A ∧ (∀ f ∈ S, ∃ l, f ∈ G.pc l) ∧
    ∀ R ∈ spec A, J R = span R S
noncomputable def TorusGrading.rank {j} (G : TorusGrading vk K j) : ℕ :=
  Module.finrank ℤ (Submodule.span ℤ {l | G.pc l ≠ ⊥})
noncomputable def TorusGrading.degreeZeroTrdeg {j} (G : TorusGrading vk K j) : Cardinal.{u} :=
  Algebra.trdeg k (IntermediateField.adjoin k (G.pc 0 : Set K))

def IsResidueTranscendenceBasis (R : Subalgebra vk.integer K) {d : ℕ} (W : Fin d → K) : Prop :=
  (∀ p : MvPolynomial (Fin d) k, IsPrimitive vk p → IsUnitIn R (MvPolynomial.aeval W p)) ∧
  ∀ f ∈ R, ∃ q : MvPolynomial (Option (Fin d)) k, IsPrimitive vk q ∧
    MvPolynomial.aeval (fun o => Option.elim o f W) q ∈ nonunitsIn R
def polytopeMonoid {r m : ℕ} (vk : Valuation k NNReal) (t : Fin m → Fin r → kˣ) : Set (k × (Fin r → ℤ)) :=
  {q | ∀ s, vk (q.1 * ((∏ i, t s i ^ q.2 i : kˣ) : k)) ≤ 1}
def monomialTerm {r : ℕ} (e : Fin r → Kˣ) (q : k × (Fin r → ℤ)) : K := algebraMap k K q.1 * ((∏ i, e i ^ q.2 i : Kˣ) : K)
structure LogCoordinates (R : Subalgebra vk.integer K) (πR : Set K) where
  (r c d m : ℕ)
  e : Fin r → Kˣ
  t : Fin m → Fin r → kˣ
  y : Fin c → K
  W : Fin d → K
  hor : m = 0 → r = 0 ∧ ∀ a : k, algebraMap k K a ∈ R
  sharp : ∀ q ∈ polytopeMonoid vk t, q.1 ≠ 0 → (q.1⁻¹, -q.2) ∈ polytopeMonoid vk t → q.2 = 0
  maxl : nonunitsIn R = span R ({f | ∃ q ∈ polytopeMonoid vk t, q.1 ≠ 0 ∧ (q.1⁻¹, -q.2) ∉ polytopeMonoid vk t ∧ f = monomialTerm e q} ∪ Set.range y)
  res : IsResidueTranscendenceBasis R W
  sep : ∀ f ∈ R, ∃ q : MvPolynomial (Option (Fin d)) k, (∀ n, vk (q.coeff n) ≤ 1) ∧
    MvPolynomial.aeval (fun o => Option.elim o f W) q ∈ nonunitsIn R ∧
    IsUnitIn R (MvPolynomial.aeval (fun o => Option.elim o f W) (MvPolynomial.pderiv none q))
  dim : Algebra.trdeg k K = (r + c + d : ℕ)
  bdry : ∃ ϖ : k, ϖ ≠ 0 ∧ vk ϖ < 1 ∧ radical R πR = radical R {algebraMap k K ϖ}
def LogCoordinates.monoid {R : Subalgebra vk.integer K} {πR : Set K} (C : LogCoordinates R πR) : Set (k × (Fin C.r → ℤ)) := polytopeMonoid vk C.t
def HasLogCoordinates (π : IdealSheaf vk K) (R : Subalgebra vk.integer K) : Prop := Nonempty (LogCoordinates R (π R))
def LogCoordinates.IsSemistable {R : Subalgebra vk.integer K} {πR : Set K} (C : LogCoordinates R πR) : Prop :=
  C.m = 0 ∨ ∃ ϖ : k, ϖ ≠ 0 ∧ vk ϖ < 1 ∧
    ∀ q : k × (Fin C.r → ℤ), q ∈ C.monoid ↔ vk q.1 ≤ 1 ∧ ∀ i, vk (q.1 * ϖ ^ q.2 i) ≤ 1
def IsSemistableAt (π : IdealSheaf vk K) (R : Subalgebra vk.integer K) : Prop := ∃ C : LogCoordinates R (π R), C.IsSemistable
def monomials (π : IdealSheaf vk K) (R : Subalgebra vk.integer K) : Set K := {m | m ∈ R ∧ m ≠ 0 ∧ π R ⊆ radical R {m}}
def IsMonomialIdeal (π J : IdealSheaf vk K) (R : Subalgebra vk.integer K) : Prop := J R = span R (J R ∩ monomials π R)

structure EquivariantVarietyWithBoundary {k : Type u} [Field k] (vk : Valuation k NNReal) (K : Type u) [Field K] [Algebra k K] (j : ℕ) where
  X : ModelSpace vk K
  G : TorusGrading vk K j
  π : IdealSheaf vk K
  var : IsSeparatedVariety X
  inv : G.IsCoveredByHomogeneousCharts X
  idl : IsCoherentIdealSheaf X π
  πinv : G.IsHomogeneousIdeal X π
  reg : ∀ R ∈ X, (1 : K) ∈ π R → HasLogCoordinates π R
  ϖ : k
  nrm : ((vk ϖ : NNReal) : ℝ) = Real.exp (-1)
  const : ∀ R ∈ X, π R = span R {algebraMap k K ϖ}

structure SeminormPoint {k : Type u} [Field k] (vk : Valuation k NNReal) (K : Type u) [Field K] [Algebra k K] where
  R : Subalgebra vk.integer K
  v : K → ℝ
  junk : ∀ x, x ∉ R → v x = 0
  nonneg : ∀ x, 0 ≤ v x
  one : v 1 = 1
  mul : ∀ x ∈ R, ∀ y ∈ R, v (x * y) = v x * v y
  add : ∀ x ∈ R, ∀ y ∈ R, v (x + y) ≤ max (v x) (v y)
  triv : (∀ c : k, v (algebraMap k K c) = ((vk c : NNReal) : ℝ)) ∨ ∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1
  supp : ∀ x ∈ R, v x = 0 ↔ ¬ IsUnitIn R x
def SeminormPoint.HasCenter (w : SeminormPoint vk K) (R : Subalgebra vk.integer K) : Prop :=
  R ≤ w.R ∧ ∀ f ∈ R, w.v f ≤ 1 ∧ (w.v f < 1 ↔ ¬ IsUnitIn R f)
def EquivariantVarietyWithBoundary.tube {j} (F : EquivariantVarietyWithBoundary vk K j) (A : ModelSpace vk K) : Set (SeminormPoint vk K) :=
  {w | w.R ∈ F.X ∧ (1 : K) ∈ F.π w.R ∧ ∃ R ∈ A, w.HasCenter R}
noncomputable def idealNorm (W : ModelSpace vk K) (J : IdealSheaf vk K) (w : SeminormPoint vk K) : ℝ :=
  sSup {t | ∃ R ∈ W, w.HasCenter R ∧ ∃ f ∈ J R, t = w.v f}
def EquivariantVarietyWithBoundary.normalizedTube {j} (F : EquivariantVarietyWithBoundary vk K j) : Set (SeminormPoint vk K) :=
  {w | w ∈ F.tube F.X ∧ idealNorm F.X F.π w = Real.exp (-1)}
@[reducible] noncomputable def EquivariantVarietyWithBoundary.normTopology {j} (F : EquivariantVarietyWithBoundary vk K j) : TopologicalSpace (SeminormPoint vk K) :=
  ⨅ J : {J : IdealSheaf vk K // IsCoherentIdealSheaf F.X J ∧ IsCosupportedIn F.X J F.π},
    TopologicalSpace.induced (idealNorm F.X J.1) inferInstance
def EquivariantVarietyWithBoundary.IsAdmissibleIdeal {j} (F : EquivariantVarietyWithBoundary vk K j) (W : ModelSpace vk K) (J : IdealSheaf vk K) : Prop :=
  IsCoherentIdealSheaf W J ∧ F.G.IsHomogeneousIdeal W J ∧ IsCosupportedIn W J (pullback F.X F.π)
def EquivariantVarietyWithBoundary.IsAdmissibleBlowup {j} (F : EquivariantVarietyWithBoundary vk K j) (W : ModelSpace vk K) : Prop :=
  ∃ J, F.IsAdmissibleIdeal F.X J ∧ W = normalizedBlowup F.X J
end Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
