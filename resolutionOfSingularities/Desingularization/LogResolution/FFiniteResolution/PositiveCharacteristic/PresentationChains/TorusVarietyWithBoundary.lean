import Mathlib
import Desingularization.LogResolution.FFiniteResolution.FrobeniusFinite.PrimeSubfield
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

abbrev BirationalSpace (k K : Type u) [Field k] [Field K] [Algebra k K] := Set (Subalgebra k K)
abbrev IdealSheaf (k K : Type u) [Field k] [Field K] [Algebra k K] := Subalgebra k K → Set K

def IsUnitIn (R : Subalgebra k K) (f : K) : Prop := f ∈ R ∧ f ≠ 0 ∧ f⁻¹ ∈ R
def nonUnitsIn (R : Subalgebra k K) : Set K := {f | f ∈ R ∧ ¬ IsUnitIn R f}
def spanIn (R : Subalgebra k K) (S : Set K) : Set K := (Submodule.span R S : Set K)
def localizationAt (A : Subalgebra k K) (p : Ideal A) : Subalgebra k K :=
  Algebra.adjoin k ((A : Set K) ∪ {x | ∃ b : A, b ∉ p ∧ x = (b : K)⁻¹})
def spec (A : Subalgebra k K) : BirationalSpace k K := {R | ∃ p : Ideal A, p.IsPrime ∧ R = localizationAt A p}
def IsAffineChart (A : Subalgebra k K) : Prop :=
  A.FG ∧ (∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) ∧ ∀ x : K, IsIntegral A x → x ∈ A
def Dominates (R' R : Subalgebra k K) : Prop := R ≤ R' ∧ nonUnitsIn R ⊆ nonUnitsIn R'
def IsNormalSeparatedVariety (W : BirationalSpace k K) : Prop :=
  (∃ s : Set (Subalgebra k K), s.Finite ∧ s.Nonempty ∧ (∀ A ∈ s, IsAffineChart A) ∧ W = ⋃ A ∈ s, spec A) ∧
  ∀ R ∈ W, ∀ R' ∈ W, ∀ O : Subalgebra k K, (∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) →
    Dominates O R → Dominates O R' → R = R'
def IsOpenIn (V W : BirationalSpace k K) : Prop :=
  V ⊆ W ∧ ∀ R ∈ V, ∃ A, IsAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ V
def IsCoherentIdeal (W : BirationalSpace k K) (J : IdealSheaf k K) : Prop :=
  ∀ A, IsAffineChart A → spec A ⊆ W → ∃ S : Set K, S.Finite ∧ S ⊆ A ∧ (∃ f ∈ S, f ≠ 0) ∧
    ∀ R ∈ spec A, J R = spanIn R S
def integralClosureIdeal (R : Subalgebra k K) (I : Set K) : Set K :=
  {f | ∃ n : ℕ, ∃ c : ℕ → K, 0 < n ∧ (∀ i, c i ∈ ((Submodule.span R I) ^ i : Submodule R K)) ∧
    f ^ n + ∑ i ∈ Finset.range n, c (n - i) * f ^ i = 0}
def radicalIn (R : Subalgebra k K) (I : Set K) : Set K := {f | f ∈ R ∧ ∃ n : ℕ, f ^ n ∈ spanIn R I}
def IsCosupportedIn (W : BirationalSpace k K) (J π : IdealSheaf k K) : Prop := ∀ R ∈ W, π R ⊆ radicalIn R (J R)
def normalization (A : Subalgebra k K) : Subalgebra k K := Algebra.adjoin k {x | IsIntegral A x}
def normalizedBlowup (W : BirationalSpace k K) (J : IdealSheaf k K) : BirationalSpace k K :=
  {R' | ∃ R ∈ W, ∃ j ∈ J R, j ≠ 0 ∧
    ∃ A, A = normalization (Algebra.adjoin k ((R : Set K) ∪ (fun f => f / j) '' J R)) ∧
      R' ∈ spec A ∧ Dominates R' R}
def pullback (W : BirationalSpace k K) (J : IdealSheaf k K) : IdealSheaf k K :=
  fun R' => spanIn R' {f | ∃ R ∈ W, Dominates R' R ∧ f ∈ J R}
def extendFromOpen (V : BirationalSpace k K) (J : IdealSheaf k K) : IdealSheaf k K :=
  fun R => {f | f ∈ R ∧ ∀ R' ∈ V, R ≤ R' → f ∈ J R'}

structure TorusGrading (k K : Type u) [Field k] [Field K] [Algebra k K] (j : ℕ) where
  pc : (Fin j → ℤ) → Submodule k K
  one : (1 : K) ∈ pc 0
  mul : ∀ l l' x y, x ∈ pc l → y ∈ pc l' → x * y ∈ pc (l + l')
  inv : ∀ l x, x ∈ pc l → x⁻¹ ∈ pc (-l)
  indep : iSupIndep pc
  frac : ∀ x : K, ∃ a ∈ ⨆ l, pc l, ∃ b ∈ ⨆ l, pc l, b ≠ 0 ∧ x = a / b
def TorusGrading.IsGradedSubalgebra {j} (G : TorusGrading k K j) (A : Subalgebra k K) : Prop :=
  Subalgebra.toSubmodule A ≤ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule A
def TorusGrading.IsCoveredByGradedCharts {j} (G : TorusGrading k K j) (V : BirationalSpace k K) : Prop :=
  ∀ R ∈ V, ∃ A, IsAffineChart A ∧ G.IsGradedSubalgebra A ∧ R ∈ spec A ∧ spec A ⊆ V
def TorusGrading.IsHomogeneousIdeal {j} (G : TorusGrading k K j) (V : BirationalSpace k K) (J : IdealSheaf k K) : Prop :=
  ∀ A, IsAffineChart A → G.IsGradedSubalgebra A → spec A ⊆ V → ∃ S : Set K, S ⊆ A ∧ (∀ f ∈ S, ∃ l, f ∈ G.pc l) ∧
    ∀ R ∈ spec A, J R = spanIn R S
noncomputable def TorusGrading.rank {j} (G : TorusGrading k K j) : ℕ :=
  Module.finrank ℤ (Submodule.span ℤ {l | G.pc l ≠ ⊥})
noncomputable def TorusGrading.effectiveDimension {j} (G : TorusGrading k K j) : Cardinal.{u} :=
  Algebra.trdeg k (IntermediateField.adjoin k (G.pc 0 : Set K))

def HasPDegree (p : ℕ) (K : Type u) [CommRing K] (D : ℕ) : Prop :=
  1 < p ∧ ∃ t : Fin D → K, ∀ f : K, ∃! a : (Fin D → Fin p) → K, f = ∑ I, (∏ i, t i ^ (I i : ℕ)) * a I ^ p
def IsPGenerating (R : Subalgebra k K) (S : Set K) : Prop :=
  1 < ringExpChar K ∧ S ⊆ R ∧ ∀ f ∈ R, f ∈ Subring.closure ({x | ∃ g ∈ R, x = g ^ ringExpChar K} ∪ S)
theorem mem_of_mem_primeSubfield_bot (R : Subalgebra k K) {x : K} (h : x ∈ (⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K)) : x ∈ R := by
  obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 h
  exact R.algebraMap_mem (c : k)
def IsResiduePBasisLift (R : Subalgebra k K) {d : ℕ} (W : Fin d → K) : Prop :=
  (∀ i, W i ∈ R) ∧
  (∀ f ∈ R, ∃ c : (Fin d → Fin (ringExpChar K)) → K, (∀ β, c β ∈ R) ∧
      f - ∑ β, (∏ i, W i ^ (β i : ℕ)) * c β ^ ringExpChar K ∈ nonUnitsIn R) ∧
  (∀ c : (Fin d → Fin (ringExpChar K)) → K, (∀ β, c β ∈ R) →
      ∑ β, (∏ i, W i ^ (β i : ℕ)) * c β ^ ringExpChar K ∈ nonUnitsIn R → ∀ β, c β ∈ nonUnitsIn R)
structure LogCoordinates (R : Subalgebra k K) (πR : Set K) where
  (r c d : ℕ)
  e : Fin r → Kˣ
  Q : AddSubmonoid (Fin r → ℤ)
  y : Fin c → K
  W : Fin d → K
  fg : Q.FG
  sat : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q → a ∈ Q
  gen : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤
  maxl : nonUnitsIn R = spanIn R ({f | ∃ a ∈ Q, a ≠ 0 ∧ f = ((∏ i, e i ^ a i : Kˣ) : K)} ∪ Set.range y)
  res : IsResiduePBasisLift R W
  dim : HasPDegree (ringExpChar K) K (r + c + d)
  bdry : ∃ a₀ ∈ Q, (∀ a ∈ Q, ∃ n : ℕ, n • a₀ - a ∈ Q) ∧
    radicalIn R πR = radicalIn R {((∏ i, e i ^ a₀ i : Kˣ) : K)}
def IsLogRegular (π : IdealSheaf k K) (R : Subalgebra k K) : Prop := Nonempty (LogCoordinates R (π R))
def IsSimpleNormalCrossingsAt (π : IdealSheaf k K) (R : Subalgebra k K) : Prop :=
  ∃ C : LogCoordinates R (π R), ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i
def monomials (π : IdealSheaf k K) (R : Subalgebra k K) : Set K := {m | m ∈ R ∧ m ≠ 0 ∧ π R ⊆ radicalIn R {m}}
def IsMonomialIdeal (π J : IdealSheaf k K) (R : Subalgebra k K) : Prop := J R = spanIn R (J R ∩ monomials π R)

structure TorusVarietyWithBoundary (k K : Type u) [Field k] [Field K] [Algebra k K] (j : ℕ) where
  X : BirationalSpace k K
  G : TorusGrading k K j
  π : IdealSheaf k K
  var : IsNormalSeparatedVariety X
  inv : G.IsCoveredByGradedCharts X
  idl : IsCoherentIdeal X π
  πinv : G.IsHomogeneousIdeal X π
  reg : ∀ R ∈ X, (1 : K) ∈ π R → IsLogRegular π R

structure SeminormPoint (k K : Type u) [Field k] [Field K] [Algebra k K] where
  R : Subalgebra k K
  v : K → ℝ
  junk : ∀ x, x ∉ R → v x = 0
  nonneg : ∀ x, 0 ≤ v x
  one : v 1 = 1
  mul : ∀ x ∈ R, ∀ y ∈ R, v (x * y) = v x * v y
  add : ∀ x ∈ R, ∀ y ∈ R, v (x + y) ≤ max (v x) (v y)
  triv : ∀ c : k, v (algebraMap k K c) ≤ 1
  supp : ∀ x ∈ R, v x = 0 ↔ ¬ IsUnitIn R x
def SeminormPoint.HasCenterOn (w : SeminormPoint k K) (R : Subalgebra k K) : Prop :=
  R ≤ w.R ∧ ∀ f ∈ R, w.v f ≤ 1 ∧ (w.v f < 1 ↔ ¬ IsUnitIn R f)
def TorusVarietyWithBoundary.tube {j} (F : TorusVarietyWithBoundary k K j) (A : BirationalSpace k K) : Set (SeminormPoint k K) :=
  {w | w.R ∈ F.X ∧ (1 : K) ∈ F.π w.R ∧ ∃ R ∈ A, w.HasCenterOn R}
noncomputable def idealNorm (W : BirationalSpace k K) (J : IdealSheaf k K) (w : SeminormPoint k K) : ℝ :=
  sSup {t | ∃ R ∈ W, w.HasCenterOn R ∧ ∃ f ∈ J R, t = w.v f}
def TorusVarietyWithBoundary.normalizedTube {j} (F : TorusVarietyWithBoundary k K j) : Set (SeminormPoint k K) :=
  {w | w ∈ F.tube F.X ∧ idealNorm F.X F.π w = Real.exp (-1)}
@[reducible] noncomputable def TorusVarietyWithBoundary.normTopology {j} (F : TorusVarietyWithBoundary k K j) : TopologicalSpace (SeminormPoint k K) :=
  ⨅ J : {J : IdealSheaf k K // IsCoherentIdeal F.X J ∧ IsCosupportedIn F.X J F.π},
    TopologicalSpace.induced (idealNorm F.X J.1) inferInstance
def TorusVarietyWithBoundary.IsAdmissibleIdeal {j} (F : TorusVarietyWithBoundary k K j) (W : BirationalSpace k K) (J : IdealSheaf k K) : Prop :=
  IsCoherentIdeal W J ∧ F.G.IsHomogeneousIdeal W J ∧ IsCosupportedIn W J (pullback F.X F.π)
def TorusVarietyWithBoundary.IsNormalizedBlowup {j} (F : TorusVarietyWithBoundary k K j) (W : BirationalSpace k K) : Prop :=
  ∃ J, F.IsAdmissibleIdeal F.X J ∧ W = normalizedBlowup F.X J
end Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
