import Mathlib
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

abbrev PointSpace (k K : Type u) [CommRing k] [Field K] [Algebra k K] := Set (Subalgebra k K)
abbrev IdealSheaf (k K : Type u) [CommRing k] [Field K] [Algebra k K] := Subalgebra k K → Set K

def IsUnitIn (R : Subalgebra k K) (f : K) : Prop := f ∈ R ∧ f ≠ 0 ∧ f⁻¹ ∈ R
def nonUnitsIn (R : Subalgebra k K) : Set K := {f | f ∈ R ∧ ¬ IsUnitIn R f}
def spanIn (R : Subalgebra k K) (S : Set K) : Set K := (Submodule.span R S : Set K)
def localizationAt (A : Subalgebra k K) (p : Ideal A) : Subalgebra k K :=
  Algebra.adjoin k ((A : Set K) ∪ {x | ∃ b : A, b ∉ p ∧ x = (b : K)⁻¹})
def spec (A : Subalgebra k K) : PointSpace k K := {R | ∃ p : Ideal A, p.IsPrime ∧ R = localizationAt A p}
def IsNormalAffineChart (A : Subalgebra k K) : Prop :=
  A.FG ∧ (∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) ∧ ∀ x : K, IsIntegral A x → x ∈ A
def Dominates (R' R : Subalgebra k K) : Prop := R ≤ R' ∧ nonUnitsIn R ⊆ nonUnitsIn R'
def IsNormalVariety (W : PointSpace k K) : Prop :=
  (∃ s : Set (Subalgebra k K), s.Finite ∧ s.Nonempty ∧ (∀ A ∈ s, IsNormalAffineChart A) ∧ W = ⋃ A ∈ s, spec A) ∧
  ∀ R ∈ W, ∀ R' ∈ W, ∀ O : Subalgebra k K, (∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) →
    Dominates O R → Dominates O R' → R = R'
def IsOpenSubspace (V W : PointSpace k K) : Prop :=
  V ⊆ W ∧ ∀ R ∈ V, ∃ A, IsNormalAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ V
def IsCoherentIdeal (W : PointSpace k K) (J : IdealSheaf k K) : Prop :=
  ∀ A, IsNormalAffineChart A → spec A ⊆ W → ∃ S : Set K, S.Finite ∧ S ⊆ A ∧ (∃ f ∈ S, f ≠ 0) ∧
    ∀ R ∈ spec A, J R = spanIn R S
def idealIntegralClosure (R : Subalgebra k K) (I : Set K) : Set K :=
  {f | ∃ n : ℕ, ∃ c : ℕ → K, 0 < n ∧ (∀ i, c i ∈ ((Submodule.span R I) ^ i : Submodule R K)) ∧
    f ^ n + ∑ i ∈ Finset.range n, c (n - i) * f ^ i = 0}
def radicalIn (R : Subalgebra k K) (I : Set K) : Set K := {f | f ∈ R ∧ ∃ n : ℕ, f ^ n ∈ spanIn R I}
def IsCosupportedIn (W : PointSpace k K) (J π : IdealSheaf k K) : Prop := ∀ R ∈ W, π R ⊆ radicalIn R (J R)
def normalization (A : Subalgebra k K) : Subalgebra k K := Algebra.adjoin k {x | IsIntegral A x}
def normalizedBlowup (W : PointSpace k K) (J : IdealSheaf k K) : PointSpace k K :=
  {R' | ∃ R ∈ W, ∃ j ∈ J R, j ≠ 0 ∧
    ∃ A, A = normalization (Algebra.adjoin k ((R : Set K) ∪ (fun f => f / j) '' J R)) ∧
      R' ∈ spec A ∧ Dominates R' R}
def pullback (W : PointSpace k K) (J : IdealSheaf k K) : IdealSheaf k K :=
  fun R' => spanIn R' {f | ∃ R ∈ W, Dominates R' R ∧ f ∈ J R}
def extendByClosure (V : PointSpace k K) (J : IdealSheaf k K) : IdealSheaf k K :=
  fun R => {f | f ∈ R ∧ ∀ R' ∈ V, R ≤ R' → f ∈ J R'}

structure TorusGrading (k K : Type u) [CommRing k] [Field K] [Algebra k K] (j : ℕ) where
  pc : (Fin j → ℤ) → Submodule k K
  one : (1 : K) ∈ pc 0
  mul : ∀ l l' x y, x ∈ pc l → y ∈ pc l' → x * y ∈ pc (l + l')
  inv : ∀ l x, x ∈ pc l → x⁻¹ ∈ pc (-l)
  indep : iSupIndep pc
  frac : ∀ x : K, ∃ a ∈ ⨆ l, pc l, ∃ b ∈ ⨆ l, pc l, b ≠ 0 ∧ x = a / b
def TorusGrading.IsHomogeneous {j} (G : TorusGrading k K j) (A : Subalgebra k K) : Prop :=
  Subalgebra.toSubmodule A ≤ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule A
def TorusGrading.IsCoveredByHomogeneousCharts {j} (G : TorusGrading k K j) (V : PointSpace k K) : Prop :=
  ∀ R ∈ V, ∃ A, IsNormalAffineChart A ∧ G.IsHomogeneous A ∧ R ∈ spec A ∧ spec A ⊆ V
def TorusGrading.IsHomogeneousIdeal {j} (G : TorusGrading k K j) (V : PointSpace k K) (J : IdealSheaf k K) : Prop :=
  ∀ A, IsNormalAffineChart A → G.IsHomogeneous A → spec A ⊆ V → ∃ S : Set K, S ⊆ A ∧ (∀ f ∈ S, ∃ l, f ∈ G.pc l) ∧
    ∀ R ∈ spec A, J R = spanIn R S

def nonUnitMonomialIdeal (R : Subalgebra k K) {r : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) : Ideal R :=
  Ideal.span {x : R | ∃ a ∈ Q, a ≠ 0 ∧ (x : K) = ((∏ i, e i ^ a i : Kˣ) : K)}
structure LogCoordinates (R : Subalgebra k K) (πR : Set K) where
  (r c : ℕ)
  e : Fin r → Kˣ
  Q : AddSubmonoid (Fin r → ℤ)
  y : Fin c → K
  fg : Q.FG
  sat : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q → a ∈ Q
  gen : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤
  mem : ∀ a ∈ Q, ((∏ i, e i ^ a i : Kˣ) : K) ∈ R
  yR : ∀ i, y i ∈ R
  maxl : nonUnitsIn R = spanIn R ({f | ∃ a ∈ Q, a ≠ 0 ∧ f = ((∏ i, e i ^ a i : Kˣ) : K)} ∪ Set.range y)
  dimq : ringKrullDim (R ⧸ nonUnitMonomialIdeal R e Q) = (c : WithBot ℕ∞)
  dim : ringKrullDim R = ((r + c : ℕ) : WithBot ℕ∞)
  mono : ∀ m ∈ R, m ≠ 0 → πR ⊆ radicalIn R {m} → ∃ a ∈ Q, ∃ u, IsUnitIn R u ∧ m = u * ((∏ i, e i ^ a i : Kˣ) : K)
  inj : ∀ a ∈ Q, ∀ b ∈ Q, ∀ u, IsUnitIn R u → ((∏ i, e i ^ a i : Kˣ) : K) = u * ((∏ i, e i ^ b i : Kˣ) : K) → a = b
  bdry : ∃ a₀ ∈ Q, (∀ a ∈ Q, ∃ n : ℕ, n • a₀ - a ∈ Q) ∧
    radicalIn R πR = radicalIn R {((∏ i, e i ^ a₀ i : Kˣ) : K)}
def IsLogRegular (π : IdealSheaf k K) (R : Subalgebra k K) : Prop := Nonempty (LogCoordinates R (π R))
def IsSncAt (π : IdealSheaf k K) (R : Subalgebra k K) : Prop :=
  ∃ C : LogCoordinates R (π R), ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i
def boundaryMonoid (π : IdealSheaf k K) (R : Subalgebra k K) : Set K := {m | m ∈ R ∧ m ≠ 0 ∧ π R ⊆ radicalIn R {m}}
def IsMonomialIdealAt (π J : IdealSheaf k K) (R : Subalgebra k K) : Prop := J R = spanIn R (J R ∩ boundaryMonoid π R)

structure EquivariantBoundaryVariety (k K : Type u) [CommRing k] [Field K] [Algebra k K] (j : ℕ) where
  X : PointSpace k K
  G : TorusGrading k K j
  π : IdealSheaf k K
  var : IsNormalVariety X
  inv : G.IsCoveredByHomogeneousCharts X
  idl : IsCoherentIdeal X π
  πinv : G.IsHomogeneousIdeal X π
  reg : ∀ R ∈ X, (1 : K) ∈ π R → IsLogRegular π R
  p : ℕ
  p_prime : p.Prime
  p_nonunit : ¬ IsUnit (p : k)
  pπ : ∀ R ∈ X, (p : K) ∈ π R
  πdeg0 : ∀ R ∈ X, ∃ A, IsNormalAffineChart A ∧ G.IsHomogeneous A ∧ R ∈ spec A ∧ spec A ⊆ X ∧ ∃ S : Set K, S ⊆ A ∧
    (∀ f ∈ S, f ∈ G.pc 0) ∧ ∀ R' ∈ spec A, π R' = spanIn R' S

structure LocalSeminorm (k K : Type u) [CommRing k] [Field K] [Algebra k K] where
  R : Subalgebra k K
  v : K → ℝ
  junk : ∀ x, x ∉ R → v x = 0
  nonneg : ∀ x, 0 ≤ v x
  one : v 1 = 1
  mul : ∀ x ∈ R, ∀ y ∈ R, v (x * y) = v x * v y
  add : ∀ x ∈ R, ∀ y ∈ R, v (x + y) ≤ max (v x) (v y)
  triv : ∀ c : k, v (algebraMap k K c) ≤ 1
  supp : ∀ x ∈ R, v x = 0 ↔ ¬ IsUnitIn R x
def LocalSeminorm.IsCentredAt (w : LocalSeminorm k K) (R : Subalgebra k K) : Prop :=
  R ≤ w.R ∧ ∀ f ∈ R, w.v f ≤ 1 ∧ (w.v f < 1 ↔ ¬ IsUnitIn R f)
def EquivariantBoundaryVariety.tube {j} (F : EquivariantBoundaryVariety k K j) (A : PointSpace k K) : Set (LocalSeminorm k K) :=
  {w | w.R ∈ F.X ∧ (1 : K) ∈ F.π w.R ∧ ∃ R ∈ A, w.IsCentredAt R}
noncomputable def idealNorm (W : PointSpace k K) (J : IdealSheaf k K) (w : LocalSeminorm k K) : ℝ :=
  sSup {t | ∃ R ∈ W, w.IsCentredAt R ∧ ∃ f ∈ J R, t = w.v f}
def EquivariantBoundaryVariety.normSphere {j} (F : EquivariantBoundaryVariety k K j) : Set (LocalSeminorm k K) :=
  {w | w ∈ F.tube F.X ∧ idealNorm F.X F.π w = Real.exp (-1)}
@[reducible] noncomputable def EquivariantBoundaryVariety.topology {j} (F : EquivariantBoundaryVariety k K j) : TopologicalSpace (LocalSeminorm k K) :=
  ⨅ J : {J : IdealSheaf k K // IsCoherentIdeal F.X J ∧ IsCosupportedIn F.X J F.π},
    TopologicalSpace.induced (idealNorm F.X J.1) inferInstance
def EquivariantBoundaryVariety.IsAdmissibleIdeal {j} (F : EquivariantBoundaryVariety k K j) (W : PointSpace k K) (J : IdealSheaf k K) : Prop :=
  IsCoherentIdeal W J ∧ F.G.IsHomogeneousIdeal W J ∧ IsCosupportedIn W J (pullback F.X F.π)
def EquivariantBoundaryVariety.IsBlowupModel {j} (F : EquivariantBoundaryVariety k K j) (W : PointSpace k K) : Prop :=
  ∃ J, F.IsAdmissibleIdeal F.X J ∧ W = normalizedBlowup F.X J
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
