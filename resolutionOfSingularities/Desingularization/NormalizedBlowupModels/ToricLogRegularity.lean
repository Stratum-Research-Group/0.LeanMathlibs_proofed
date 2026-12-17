import Mathlib
open scoped BigOperators
namespace Desingularization.LogRegularModels
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

abbrev Model (k K : Type u) [Field k] [Field K] [Algebra k K] := Set (Subalgebra k K)
abbrev IdealSheaf (k K : Type u) [Field k] [Field K] [Algebra k K] := Subalgebra k K → Set K

def IsUnitIn (R : Subalgebra k K) (f : K) : Prop := f ∈ R ∧ f ≠ 0 ∧ f⁻¹ ∈ R
def nonUnits (R : Subalgebra k K) : Set K := {f | f ∈ R ∧ ¬ IsUnitIn R f}
def spanIn (R : Subalgebra k K) (S : Set K) : Set K := (Submodule.span R S : Set K)
def localizationAt (A : Subalgebra k K) (p : Ideal A) : Subalgebra k K :=
  Algebra.adjoin k ((A : Set K) ∪ {x | ∃ b : A, b ∉ p ∧ x = (b : K)⁻¹})
def spec (A : Subalgebra k K) : Model k K := {R | ∃ p : Ideal A, p.IsPrime ∧ R = localizationAt A p}
def IsAffineChart (A : Subalgebra k K) : Prop :=
  A.FG ∧ (∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) ∧ ∀ x : K, IsIntegral A x → x ∈ A
def Dominates (R' R : Subalgebra k K) : Prop := R ≤ R' ∧ nonUnits R ⊆ nonUnits R'
def IsNormalVariety (W : Model k K) : Prop :=
  (∃ s : Set (Subalgebra k K), s.Finite ∧ s.Nonempty ∧ (∀ A ∈ s, IsAffineChart A) ∧ W = ⋃ A ∈ s, spec A) ∧
  ∀ R ∈ W, ∀ R' ∈ W, ∀ O : Subalgebra k K, (∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) →
    Dominates O R → Dominates O R' → R = R'
def IsOpenSubspace (V W : Model k K) : Prop :=
  V ⊆ W ∧ ∀ R ∈ V, ∃ A, IsAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ V
def IsCoherentIdeal (W : Model k K) (J : IdealSheaf k K) : Prop :=
  ∀ A, IsAffineChart A → spec A ⊆ W → ∃ S : Set K, S.Finite ∧ S ⊆ A ∧ (∃ f ∈ S, f ≠ 0) ∧
    ∀ R ∈ spec A, J R = spanIn R S
def integralClosureIdeal (R : Subalgebra k K) (I : Set K) : Set K :=
  {f | ∃ n : ℕ, ∃ c : ℕ → K, 0 < n ∧ (∀ i, c i ∈ ((Submodule.span R I) ^ i : Submodule R K)) ∧
    f ^ n + ∑ i ∈ Finset.range n, c (n - i) * f ^ i = 0}
def radical (R : Subalgebra k K) (I : Set K) : Set K := {f | f ∈ R ∧ ∃ n : ℕ, f ^ n ∈ spanIn R I}
def IsCosupportedIn (W : Model k K) (J π : IdealSheaf k K) : Prop := ∀ R ∈ W, π R ⊆ radical R (J R)
def normalization (A : Subalgebra k K) : Subalgebra k K := Algebra.adjoin k {x | IsIntegral A x}
def normalizedBlowup (W : Model k K) (J : IdealSheaf k K) : Model k K :=
  {R' | ∃ R ∈ W, ∃ j ∈ J R, j ≠ 0 ∧
    ∃ A, A = normalization (Algebra.adjoin k ((R : Set K) ∪ (fun f => f / j) '' J R)) ∧
      R' ∈ spec A ∧ Dominates R' R}
def pullback (W : Model k K) (J : IdealSheaf k K) : IdealSheaf k K :=
  fun R' => spanIn R' {f | ∃ R ∈ W, Dominates R' R ∧ f ∈ J R}
def extendByClosure (V : Model k K) (J : IdealSheaf k K) : IdealSheaf k K :=
  fun R => {f | f ∈ R ∧ ∀ R' ∈ V, R ≤ R' → f ∈ J R'}

structure TorusGrading (k K : Type u) [Field k] [Field K] [Algebra k K] (j : ℕ) where
  pc : (Fin j → ℤ) → Submodule k K
  one : (1 : K) ∈ pc 0
  mul : ∀ l l' x y, x ∈ pc l → y ∈ pc l' → x * y ∈ pc (l + l')
  inv : ∀ l x, x ∈ pc l → x⁻¹ ∈ pc (-l)
  indep : iSupIndep pc
  frac : ∀ x : K, ∃ a ∈ ⨆ l, pc l, ∃ b ∈ ⨆ l, pc l, b ≠ 0 ∧ x = a / b
def TorusGrading.IsInvariant {j} (G : TorusGrading k K j) (A : Subalgebra k K) : Prop :=
  Subalgebra.toSubmodule A ≤ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule A
def TorusGrading.IsCoveredByInvariantCharts {j} (G : TorusGrading k K j) (V : Model k K) : Prop :=
  ∀ R ∈ V, ∃ A, IsAffineChart A ∧ G.IsInvariant A ∧ R ∈ spec A ∧ spec A ⊆ V
def TorusGrading.IsInvariantIdeal {j} (G : TorusGrading k K j) (V : Model k K) (J : IdealSheaf k K) : Prop :=
  ∀ A, IsAffineChart A → G.IsInvariant A → spec A ⊆ V → ∃ S : Set K, S ⊆ A ∧ (∀ f ∈ S, ∃ l, f ∈ G.pc l) ∧
    ∀ R ∈ spec A, J R = spanIn R S
noncomputable def TorusGrading.torusRank {j} (G : TorusGrading k K j) : ℕ :=
  Module.finrank ℤ (Submodule.span ℤ {l | G.pc l ≠ ⊥})
noncomputable def TorusGrading.effectiveDim {j} (G : TorusGrading k K j) : Cardinal.{u} :=
  Algebra.trdeg k (IntermediateField.adjoin k (G.pc 0 : Set K))

def IsResidueTranscendenceBasis (R : Subalgebra k K) {d : ℕ} (W : Fin d → K) : Prop :=
  (∀ p : MvPolynomial (Fin d) k, p ≠ 0 → IsUnitIn R (MvPolynomial.aeval W p)) ∧
  ∀ f ∈ R, ∃ q : MvPolynomial (Option (Fin d)) k, q ≠ 0 ∧
    MvPolynomial.aeval (fun o => Option.elim o f W) q ∈ nonUnits R
structure LogCoordinates (R : Subalgebra k K) (πR : Set K) where
  (r c d : ℕ)
  e : Fin r → Kˣ
  Q : AddSubmonoid (Fin r → ℤ)
  y : Fin c → K
  W : Fin d → K
  fg : Q.FG
  sat : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q → a ∈ Q
  gen : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤
  maxl : nonUnits R = spanIn R ({f | ∃ a ∈ Q, a ≠ 0 ∧ f = ((∏ i, e i ^ a i : Kˣ) : K)} ∪ Set.range y)
  res : IsResidueTranscendenceBasis R W
  sep : ∀ f ∈ R, ∃ q : MvPolynomial (Option (Fin d)) k,
    MvPolynomial.aeval (fun o => Option.elim o f W) q ∈ nonUnits R ∧
    IsUnitIn R (MvPolynomial.aeval (fun o => Option.elim o f W) (MvPolynomial.pderiv none q))
  dim : Algebra.trdeg k K = (r + c + d : ℕ)
  bdry : ∃ a₀ ∈ Q, (∀ a ∈ Q, ∃ n : ℕ, n • a₀ - a ∈ Q) ∧
    radical R πR = radical R {((∏ i, e i ^ a₀ i : Kˣ) : K)}
def IsLogRegular (π : IdealSheaf k K) (R : Subalgebra k K) : Prop := Nonempty (LogCoordinates R (π R))
def IsRegularWithNormalCrossings (π : IdealSheaf k K) (R : Subalgebra k K) : Prop :=
  ∃ C : LogCoordinates R (π R), ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i
def monomials (π : IdealSheaf k K) (R : Subalgebra k K) : Set K := {m | m ∈ R ∧ m ≠ 0 ∧ π R ⊆ radical R {m}}
def IsMonomialIdeal (π J : IdealSheaf k K) (R : Subalgebra k K) : Prop := J R = spanIn R (J R ∩ monomials π R)

structure TorusInvariantPair (k K : Type u) [Field k] [Field K] [Algebra k K] (j : ℕ) where
  X : Model k K
  G : TorusGrading k K j
  π : IdealSheaf k K
  var : IsNormalVariety X
  inv : G.IsCoveredByInvariantCharts X
  idl : IsCoherentIdeal X π
  πinv : G.IsInvariantIdeal X π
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
def SeminormPoint.HasCenter (w : SeminormPoint k K) (R : Subalgebra k K) : Prop :=
  R ≤ w.R ∧ ∀ f ∈ R, w.v f ≤ 1 ∧ (w.v f < 1 ↔ ¬ IsUnitIn R f)
def TorusInvariantPair.tube {j} (F : TorusInvariantPair k K j) (A : Model k K) : Set (SeminormPoint k K) :=
  {w | w.R ∈ F.X ∧ (1 : K) ∈ F.π w.R ∧ ∃ R ∈ A, w.HasCenter R}
noncomputable def idealNorm (W : Model k K) (J : IdealSheaf k K) (w : SeminormPoint k K) : ℝ :=
  sSup {t | ∃ R ∈ W, w.HasCenter R ∧ ∃ f ∈ J R, t = w.v f}
def TorusInvariantPair.link {j} (F : TorusInvariantPair k K j) : Set (SeminormPoint k K) :=
  {w | w ∈ F.tube F.X ∧ idealNorm F.X F.π w = Real.exp (-1)}
@[reducible] noncomputable def TorusInvariantPair.normTopology {j} (F : TorusInvariantPair k K j) : TopologicalSpace (SeminormPoint k K) :=
  ⨅ J : {J : IdealSheaf k K // IsCoherentIdeal F.X J ∧ IsCosupportedIn F.X J F.π},
    TopologicalSpace.induced (idealNorm F.X J.1) inferInstance
def TorusInvariantPair.IsAdmissibleIdeal {j} (F : TorusInvariantPair k K j) (W : Model k K) (J : IdealSheaf k K) : Prop :=
  IsCoherentIdeal W J ∧ F.G.IsInvariantIdeal W J ∧ IsCosupportedIn W J (pullback F.X F.π)
def TorusInvariantPair.IsNormalizedBlowupModel {j} (F : TorusInvariantPair k K j) (W : Model k K) : Prop :=
  ∃ J, F.IsAdmissibleIdeal F.X J ∧ W = normalizedBlowup F.X J
end Desingularization.LogRegularModels
