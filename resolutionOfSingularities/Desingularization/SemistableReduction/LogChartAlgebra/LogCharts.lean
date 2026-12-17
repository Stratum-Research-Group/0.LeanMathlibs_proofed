import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrumAxioms
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

noncomputable def laurentMonomial {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : K := ((∏ i, e i ^ a i : Kˣ) : K)

def monomialSubalgebra {r c d : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) :
    Subalgebra k K :=
  Algebra.adjoin k ({f | ∃ a ∈ Q, f = laurentMonomial e a} ∪ Set.range y ∪ Set.range W)

def MonomialsLinearIndependent {r c d : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) :
    Prop :=
  LinearIndependent k (fun t : Q × ((Fin c ⊕ Fin d) →₀ ℕ) =>
    laurentMonomial e (t.1 : Fin r → ℤ) * t.2.prod fun i n => Sum.elim y W i ^ n)

def IsEtaleInclusion (P A : Subalgebra k K) (h : P ≤ A) : Prop :=
  @Algebra.Etale P A _ _ (Subalgebra.inclusion h).toRingHom.toAlgebra

def IsEtaleLogChart (π : Desingularization.LogRegularModels.IdealSheaf k K) (A : Subalgebra k K) {r c d : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ))
    (y : Fin c → K) (W : Fin d → K) (a₀ : Fin r → ℤ) : Prop :=
  Desingularization.LogRegularModels.IsAffineChart A ∧ Q.FG ∧ (∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q → a ∈ Q) ∧
  AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤ ∧
  (∃ h : monomialSubalgebra e Q y W ≤ A, IsEtaleInclusion (monomialSubalgebra e Q y W) A h) ∧ MonomialsLinearIndependent (k := k) e Q y W ∧
  a₀ ∈ Q ∧ (∀ a ∈ Q, ∃ n : ℕ, n • a₀ - a ∈ Q) ∧ ∀ R ∈ Desingularization.LogRegularModels.spec A, Desingularization.LogRegularModels.radical R (π R) = Desingularization.LogRegularModels.radical R {laurentMonomial e a₀}

def IsTaylorMap {r c d : ℕ} (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (T : K)
    (τ : K →ₐ[k] MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K) : Prop :=
  (∀ f, constantCoeff (τ f) = f) ∧
  (∀ i, τ (e i) = C (e i : K) * (1 + C T * X (Sum.inl i))) ∧
  (∀ i, τ (y i) = C (y i) + C T * X (Sum.inr (Sum.inl i))) ∧
  (∀ i, τ (W i) = C (W i) + C T * X (Sum.inr (Sum.inr i)))

def IsReparametrization (R : Subalgebra k K) {σ σ' : Type} [Fintype σ] [DecidableEq σ]
    (c : σ → MvPowerSeries σ' K) : Prop :=
  (∀ i, HasCoeffsIn R (c i) ∧ constantCoeff (c i) = 0) ∧ ∃ h : σ' ≃ σ,
    Desingularization.LogRegularModels.IsUnitIn R (Matrix.det (Matrix.of fun i l : σ => coeff (Finsupp.single (h.symm l) 1) (c i)))
end

section
variable (k : Type u) [Field k]

def NormalEqInfLocalizationsHeightOne : Prop := ∀ (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
  (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F] (x : F),
  (∀ p : Ideal R, p.IsPrime → p.height = 1 → ∃ a b : R, b ∉ p ∧ x * algebraMap R F b = algebraMap R F a) →
  ∃ a : R, x = algebraMap R F a

def DimensionFormula : Prop := ∀ (A : Type u) [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] (n : ℕ),
  Algebra.trdeg k (FractionRing A) = n → ∀ q : Ideal A, q.IsPrime →
  ∃ h d : ℕ, q.height = h ∧ Algebra.trdeg k (FractionRing (A ⧸ q)) = d ∧ h + d = n

def DimensionFormulaAtPoint : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (R : Subalgebra k K) [IsLocalRing R] (n : ℕ),
  IsPoint R → Algebra.trdeg k K = n →
  ∃ h d : ℕ, ringKrullDim R = h ∧ Algebra.trdeg k (IsLocalRing.ResidueField R) = d ∧ h + d = n

def SncIffRegularParameters : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) [IsLocalRing R],
  IsPoint R → (Desingularization.LogRegularModels.IsRegularWithNormalCrossings π R ↔ IsRegularLocalRing R ∧ ∃ (m : ℕ) (z : Fin m → R) (S : Finset (Fin m)),
    Ideal.span (Set.range z) = IsLocalRing.maximalIdeal R ∧ ringKrullDim R = m ∧
    Desingularization.LogRegularModels.radical R (π R) = Desingularization.LogRegularModels.radical R {((∏ i ∈ S, z i : R) : K)})

def ExistsLogChartNearPoint : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K) (A R : Subalgebra k K),
  Desingularization.LogRegularModels.IsAffineChart A → R ∈ Desingularization.LogRegularModels.spec A → (∃ S : Set K, S.Finite ∧ IsGeneratedOn A π S) → ∀ C : Desingularization.LogRegularModels.LogCoordinates R (π R),
  ∃ s ∈ A, Desingularization.LogRegularModels.IsUnitIn R s ∧ ∃ a₀, IsEtaleLogChart π (away A s) C.e C.Q C.y C.W a₀

def LogChartPointHasLogCoord : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K) (A : Subalgebra k K) (r c d : ℕ)
  (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) (a₀ : Fin r → ℤ),
  IsEtaleLogChart π A e Q y W a₀ → ∀ R ∈ Desingularization.LogRegularModels.spec A,
  ∃ (C : Desingularization.LogRegularModels.LogCoordinates R (π R)) (φ : (Fin r → ℤ) →+ (Fin C.r → ℤ)), Function.Surjective φ ∧ C.Q = Q.map φ ∧
    (∀ a ∈ Q, φ a = 0 ↔ Desingularization.LogRegularModels.IsUnitIn R (laurentMonomial e a)) ∧ (∀ a, Desingularization.LogRegularModels.IsUnitIn R (laurentMonomial e a / laurentMonomial C.e (φ a))) ∧
    ∀ τ τ', IsTaylorMap (k := k) e y W 1 τ → IsTaylorMap (k := k) C.e C.y C.W 1 τ' →
      ∃ cc : (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) → MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K,
        IsReparametrization R cc ∧ ∀ f, τ f = subst cc (τ' f)

def LogChartSaturatedExtension : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π π' : Desingularization.LogRegularModels.IdealSheaf k K) (A : Subalgebra k K) (r c d : ℕ)
  (e : Fin r → Kˣ) (Q Q' : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) (a₀ : Fin r → ℤ),
  IsEtaleLogChart π A e Q y W a₀ → Q ≤ Q' → Q'.FG → (∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q' → a ∈ Q') →
  (∀ R ∈ Desingularization.LogRegularModels.spec (Algebra.adjoin k ((A : Set K) ∪ {f | ∃ a ∈ Q', f = laurentMonomial e a})),
    Desingularization.LogRegularModels.radical R (π' R) = Desingularization.LogRegularModels.radical R {laurentMonomial e a₀}) →
  IsNormal (Algebra.adjoin k ((A : Set K) ∪ {f | ∃ a ∈ Q', f = laurentMonomial e a})) ∧
  IsEtaleLogChart π' (Algebra.adjoin k ((A : Set K) ∪ {f | ∃ a ∈ Q', f = laurentMonomial e a})) e Q' y W a₀

def LogChartTaylorExistsUnique : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K) (A : Subalgebra k K) (r c d : ℕ)
  (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) (a₀ : Fin r → ℤ),
  IsEtaleLogChart π A e Q y W a₀ →
  (∀ T : K, ∃ τ, IsTaylorMap (k := k) e y W T τ ∧ (T ∈ A → ∀ f ∈ A, HasCoeffsIn A (τ f))) ∧
  ∀ {σ : Type} [Finite σ] (τ τ' : K →ₐ[k] MvPowerSeries σ K), (∀ f, constantCoeff (τ f) = f) →
    (∀ f, constantCoeff (τ' f) = f) → (∀ i, τ (e i) = τ' (e i)) → (∀ i, τ (y i) = τ' (y i)) →
    (∀ i, τ (W i) = τ' (W i)) → τ = τ'

def MonomialDivisorUnitTimesMonomial : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K),
  IsPoint R → ∀ C : Desingularization.LogRegularModels.LogCoordinates R (π R), ∀ m ∈ Desingularization.LogRegularModels.monomials π R, ∃ a ∈ C.Q, Desingularization.LogRegularModels.IsUnitIn R (m / laurentMonomial C.e a)

def SncIffMonoidFree : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K),
  IsPoint R → ∀ C : Desingularization.LogRegularModels.LogCoordinates R (π R),
  (Desingularization.LogRegularModels.IsRegularWithNormalCrossings π R ↔ ∃ f : (Fin C.r → ℤ) ≃+ (Fin C.r → ℤ), ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ f a i)

def TaylorPreservesMonomialDivisor : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (R : Subalgebra k K), IsPoint R →
  ∀ {σ : Type} [Finite σ] (τ : K →ₐ[k] MvPowerSeries σ K) (g m : K),
  (∀ f, constantCoeff (τ f) = f) → (∀ f ∈ R, HasCoeffsIn R (τ f)) → g ∈ R → g ≠ 0 → HasCoeffsIn (Desingularization.LogRegularModels.spanIn R {g}) (τ g) →
  m ∈ R → m ≠ 0 → g ∈ Desingularization.LogRegularModels.radical R {m} → HasCoeffsIn (Desingularization.LogRegularModels.spanIn R {m}) (τ m)

def TorusActsByAutomorphisms : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (G : Desingularization.LogRegularModels.TorusGrading k K j) (t : Fin j → kˣ),
  ∃ σ : K ≃ₐ[k] K, ∀ l, ∀ f ∈ G.pc l, σ f = algebraMap k K ((∏ i, t i ^ l i : kˣ) : k) * f

def ReparametrizationGaussNorm : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (R : Subalgebra k K) (w : Desingularization.LogRegularModels.SeminormPoint k K), w.HasCenter R →
  ∀ {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] (cc : σ → MvPowerSeries σ' K) (F : MvPowerSeries σ K),
  (∀ i, HasCoeffsIn R (cc i) ∧ constantCoeff (cc i) = 0) → HasCoeffsIn R F →
  Desingularization.SemistableReduction.BallPresentations.gaussNorm w (subst cc F) ≤ Desingularization.SemistableReduction.BallPresentations.gaussNorm w F ∧ (∀ d, coeff d (subst cc F) ∈ Desingularization.LogRegularModels.spanIn R (Set.range fun d' => coeff d' F)) ∧
  (IsReparametrization R cc → ∃ cc' : σ' → MvPowerSeries σ K, IsReparametrization R cc' ∧ ∀ G : MvPowerSeries σ K, HasCoeffsIn R G →
    subst cc' (subst cc G) = G)
end
