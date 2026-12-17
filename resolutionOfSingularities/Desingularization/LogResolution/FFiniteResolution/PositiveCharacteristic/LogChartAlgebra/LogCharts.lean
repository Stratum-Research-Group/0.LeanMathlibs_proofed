import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.SubalgebraSpecProperties
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

noncomputable def laurentMonomial {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : K := ((∏ i, e i ^ a i : Kˣ) : K)

def monomialAdjoin {r c d : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) :
    Subalgebra k K :=
  Algebra.adjoin k ({f | ∃ a ∈ Q, f = laurentMonomial e a} ∪ Set.range y ∪ Set.range W)

def IsLogChart (π : IdealSheaf k K) (A : Subalgebra k K) {r c d : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ))
    (y : Fin c → K) (W : Fin d → K) (a₀ : Fin r → ℤ) : Prop :=
  IsAffineChart A ∧ Q.FG ∧ (∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q → a ∈ Q) ∧
  AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤ ∧
  IsPGenerating A ({f | ∃ a ∈ Q, f = laurentMonomial e a} ∪ Set.range y ∪ Set.range W) ∧ HasPDegree (ringExpChar K) K (r + c + d) ∧
  a₀ ∈ Q ∧ (∀ a ∈ Q, ∃ n : ℕ, n • a₀ - a ∈ Q) ∧ ∀ R ∈ spec A, radicalIn R (π R) = radicalIn R {laurentMonomial e a₀}

def IsTaylorMap {r c d : ℕ} (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (T : K)
    (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K) : Prop :=
  (∀ f, constantCoeff (τ f) = f) ∧
  (∀ i, τ (e i) = C (e i : K) * (1 + C T * X (Sum.inl i))) ∧
  (∀ i, τ (y i) = C (y i) + C T * X (Sum.inr (Sum.inl i))) ∧
  (∀ i, τ (W i) = C (W i) + C T * X (Sum.inr (Sum.inr i)))

def IsReparametrization (R : Subalgebra k K) {σ σ' : Type} [Fintype σ] [DecidableEq σ]
    (c : σ → MvPowerSeries σ' K) : Prop :=
  (∀ i, HasCoeffsIn R (c i) ∧ constantCoeff (c i) = 0) ∧ ∃ h : σ' ≃ σ,
    IsUnitIn R (Matrix.det (Matrix.of fun i l : σ => coeff (Finsupp.single (h.symm l) 1) (c i)))
end

section
variable (k : Type u) [Field k]

def NormalEqInterHeightOneLocalizations : Prop := ∀ (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
  (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F] (x : F),
  (∀ p : Ideal R, p.IsPrime → p.height = 1 → ∃ a b : R, b ∉ p ∧ x * algebraMap R F b = algebraMap R F a) →
  ∃ a : R, x = algebraMap R F a

def DimensionFormula : Prop := ∀ (A : Type u) [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] (n : ℕ),
  Algebra.trdeg k (FractionRing A) = n → ∀ q : Ideal A, q.IsPrime →
  ∃ h d : ℕ, q.height = h ∧ Algebra.trdeg k (FractionRing (A ⧸ q)) = d ∧ h + d = n

def DimensionFormulaAtPoint : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (R : Subalgebra k K) [IsLocalRing R] (n : ℕ),
  IsPoint R → Algebra.trdeg k K = n →
  ∃ h d : ℕ, ringKrullDim R = h ∧ Algebra.trdeg k (IsLocalRing.ResidueField R) = d ∧ h + d = n

def SncIffRegularMonomialBoundary : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : IdealSheaf k K) (R : Subalgebra k K) [IsLocalRing R],
  IsPoint R → (IsSimpleNormalCrossingsAt π R ↔ IsRegularLocalRing R ∧ ∃ (m : ℕ) (z : Fin m → R) (S : Finset (Fin m)),
    Ideal.span (Set.range z) = IsLocalRing.maximalIdeal R ∧ ringKrullDim R = m ∧
    radicalIn R (π R) = radicalIn R {((∏ i ∈ S, z i : R) : K)})

def LogChartOnBasicOpen : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : IdealSheaf k K) (A R : Subalgebra k K),
  IsAffineChart A → R ∈ spec A → (∃ S : Set K, S.Finite ∧ IsGeneratedOn A π S) → ∀ C : LogCoordinates R (π R),
  ∃ s ∈ A, IsUnitIn R s ∧ ∃ a₀, IsLogChart π (localizationAway A s) C.e C.Q C.y C.W a₀

def LogChartPointHasLogCoord : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : IdealSheaf k K) (A : Subalgebra k K) (r c d : ℕ)
  (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) (a₀ : Fin r → ℤ),
  IsLogChart π A e Q y W a₀ → ∀ R ∈ spec A,
  ∃ (C : LogCoordinates R (π R)) (φ : (Fin r → ℤ) →+ (Fin C.r → ℤ)), Function.Surjective φ ∧ C.Q = Q.map φ ∧
    (∀ a ∈ Q, φ a = 0 ↔ IsUnitIn R (laurentMonomial e a)) ∧ (∀ a, IsUnitIn R (laurentMonomial e a / laurentMonomial C.e (φ a))) ∧
    ∀ τ τ', IsTaylorMap (k := k) e y W 1 τ → IsTaylorMap (k := k) C.e C.y C.W 1 τ' →
      ∃ cc : (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) → MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K,
        IsReparametrization R cc ∧ ∀ f, τ f = subst cc (τ' f)

def LogChartSaturatedBaseChange : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π π' : IdealSheaf k K) (A : Subalgebra k K) (r c d : ℕ)
  (e : Fin r → Kˣ) (Q Q' : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) (a₀ : Fin r → ℤ),
  IsLogChart π A e Q y W a₀ → Q ≤ Q' → Q'.FG → (∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q' → a ∈ Q') →
  (∀ R ∈ spec (Algebra.adjoin k ((A : Set K) ∪ {f | ∃ a ∈ Q', f = laurentMonomial e a})),
    radicalIn R (π' R) = radicalIn R {laurentMonomial e a₀}) →
  IsNormal (Algebra.adjoin k ((A : Set K) ∪ {f | ∃ a ∈ Q', f = laurentMonomial e a})) ∧
  IsLogChart π' (Algebra.adjoin k ((A : Set K) ∪ {f | ∃ a ∈ Q', f = laurentMonomial e a})) e Q' y W a₀

def LogChartTaylorMapExistsUnique : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : IdealSheaf k K) (A : Subalgebra k K) (r c d : ℕ)
  (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) (a₀ : Fin r → ℤ),
  IsLogChart π A e Q y W a₀ →
  (∀ T : K, ∃ τ, IsTaylorMap (k := k) e y W T τ ∧ (T ∈ A → ∀ f ∈ A, HasCoeffsIn A (τ f))) ∧
  ∀ {σ : Type} [Finite σ] (τ τ' : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K), (∀ f, constantCoeff (τ f) = f) →
    (∀ f, constantCoeff (τ' f) = f) → (∀ i, τ (e i) = τ' (e i)) → (∀ i, τ (y i) = τ' (y i)) →
    (∀ i, τ (W i) = τ' (W i)) → τ = τ'

def MonomialDivisorEqUnitMulMonomial : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : IdealSheaf k K) (R : Subalgebra k K),
  IsPoint R → ∀ C : LogCoordinates R (π R), ∀ m ∈ monomials π R, ∃ a ∈ C.Q, IsUnitIn R (m / laurentMonomial C.e a)

def SncIffFreeMonoid : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : IdealSheaf k K) (R : Subalgebra k K),
  IsPoint R → ∀ C : LogCoordinates R (π R),
  (IsSimpleNormalCrossingsAt π R ↔ ∃ f : (Fin C.r → ℤ) ≃+ (Fin C.r → ℤ), ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ f a i)

def TaylorMapPreservesMonomialDivisors : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (R : Subalgebra k K), IsPoint R →
  ∀ {σ : Type} [Finite σ] (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (g m : K),
  (∀ f, constantCoeff (τ f) = f) → (∀ f ∈ R, HasCoeffsIn R (τ f)) → g ∈ R → g ≠ 0 → HasCoeffsIn (spanIn R {g}) (τ g) →
  m ∈ R → m ≠ 0 → g ∈ radicalIn R {m} → HasCoeffsIn (spanIn R {m}) (τ m)

def TorusActsByAlgEquiv : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (G : TorusGrading k K j) (t : Fin j → kˣ),
  ∃ σ : K ≃ₐ[k] K, ∀ l, ∀ f ∈ G.pc l, σ f = algebraMap k K ((∏ i, t i ^ l i : kˣ) : k) * f

def ReparamGaussNormLE : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (R : Subalgebra k K) (w : SeminormPoint k K), w.HasCenterOn R →
  ∀ {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] (cc : σ → MvPowerSeries σ' K) (F : MvPowerSeries σ K),
  (∀ i, HasCoeffsIn R (cc i) ∧ constantCoeff (cc i) = 0) → HasCoeffsIn R F →
  Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w (subst cc F) ≤ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w F ∧ (∀ d, coeff d (subst cc F) ∈ spanIn R (Set.range fun d' => coeff d' F)) ∧
  (IsReparametrization R cc → ∃ cc' : σ' → MvPowerSeries σ K, IsReparametrization R cc' ∧ ∀ G : MvPowerSeries σ K, HasCoeffsIn R G →
    subst cc' (subst cc G) = G)
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
