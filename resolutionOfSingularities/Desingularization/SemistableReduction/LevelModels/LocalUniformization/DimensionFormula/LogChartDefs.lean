import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SpecLocalizationAxioms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

noncomputable def laurentMonomial {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : K := ((∏ i, e i ^ a i : Kˣ) : K)

def IsPolytopeMonoid {k : Type u} [Field k] (vk : Valuation k NNReal) {r : ℕ} (Q : Set (k × (Fin r → ℤ))) : Prop :=
  ∃ (m : ℕ) (t : Fin m → Fin r → kˣ), (m = 0 → r = 0) ∧ Q = polytopeMonoid vk t

def monoidTermAlgebra {r c d : ℕ} (e : Fin r → Kˣ) (Q : Set (k × (Fin r → ℤ))) (y : Fin c → K) (W : Fin d → K) :
    Subalgebra vk.integer K :=
  Algebra.adjoin vk.integer ({f | ∃ q ∈ Q, f = monomialTerm e q} ∪ Set.range y ∪ Set.range W)

def LogMonomialsLinearIndependent {r c d : ℕ} (e : Fin r → Kˣ) (_Q : Set (k × (Fin r → ℤ))) (y : Fin c → K) (W : Fin d → K) :
    Prop :=
  LinearIndependent k (fun t : (Fin r → ℤ) × ((Fin c ⊕ Fin d) →₀ ℕ) =>
    laurentMonomial e t.1 * t.2.prod fun i n => Sum.elim y W i ^ n)

def IsEtaleInclusion (P A : Subalgebra vk.integer K) (h : P ≤ A) : Prop :=
  @Algebra.Etale P A _ _ (Subalgebra.inclusion h).toRingHom.toAlgebra

def IsLogChart (π : IdealSheaf vk K) (A : Subalgebra vk.integer K) {r c d : ℕ} (e : Fin r → Kˣ) (Q : Set (k × (Fin r → ℤ)))
    (y : Fin c → K) (W : Fin d → K) (a₀ : k × (Fin r → ℤ)) : Prop :=
  IsAffineChart A ∧ IsPolytopeMonoid vk Q ∧
  (∃ h : monoidTermAlgebra (vk := vk) e Q y W ≤ A, IsEtaleInclusion (monoidTermAlgebra e Q y W) A h) ∧ LogMonomialsLinearIndependent (k := k) e Q y W ∧
  a₀ ∈ Q ∧ a₀.1 ≠ 0 ∧ (∀ q ∈ Q, q.1 ≠ 0 → ∃ n : ℕ, (a₀.1 ^ n / q.1, n • a₀.2 - q.2) ∈ Q) ∧
  ∀ R ∈ spec A, radical R (π R) = radical R {monomialTerm e a₀}

def IsTaylorMap {r c d : ℕ} (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (T : K)
    (τ : K →ₐ[k] MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K) : Prop :=
  (∀ f, constantCoeff (τ f) = f) ∧
  (∀ i, τ (e i) = C (e i : K) * (1 + C T * X (Sum.inl i))) ∧
  (∀ i, τ (y i) = C (y i) + C T * X (Sum.inr (Sum.inl i))) ∧
  (∀ i, τ (W i) = C (W i) + C T * X (Sum.inr (Sum.inr i)))

def IsReparametrization (R : Subalgebra vk.integer K) {σ σ' : Type} [Fintype σ] [DecidableEq σ]
    (c : σ → MvPowerSeries σ' K) : Prop :=
  (∀ i, HasCoeffsIn R (c i) ∧ constantCoeff (c i) = 0) ∧ ∃ h : σ' ≃ σ,
    IsUnitIn R (Matrix.det (Matrix.of fun i l : σ => coeff (Finsupp.single (h.symm l) 1) (c i)))
end

section
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

def NormalEqInterHeightOneLocalizations : Prop := ∀ (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
  (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F] (x : F),
  (∀ p : Ideal R, p.IsPrime → p.height = 1 → ∃ a b : R, b ∉ p ∧ x * algebraMap R F b = algebraMap R F a) →
  ∃ a : R, x = algebraMap R F a

def DimensionFormulaFiniteType : Prop := ∀ (A : Type u) [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] (n : ℕ),
  Algebra.trdeg k (FractionRing A) = n → ∀ q : Ideal A, q.IsPrime →
  ∃ h d : ℕ, q.height = h ∧ Algebra.trdeg k (FractionRing (A ⧸ q)) = d ∧ h + d = n

def DimensionFormulaPoint : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (R : Subalgebra vk.integer K) [IsLocalRing R] (n : ℕ),
  IsPoint R → Algebra.trdeg k K = n →
  ∃ (h d : ℕ) (W : Fin d → K), IsResidueTranscendenceBasis R W ∧ h + d = n ∧
    ((∀ c : k, algebraMap k K c ∈ R) → ringKrullDim R = h) ∧
    ((∃ c : k, c ≠ 0 ∧ algebraMap k K c ∈ nonunitsIn R) →
      ringKrullDim (R ⧸ Ideal.span {x : R | ∃ c : k, vk c < 1 ∧ (x : K) = algebraMap k K c}) = h)

def LogChartNearGoodPoint : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : IdealSheaf vk K) (A R : Subalgebra vk.integer K),
  IsAffineChart A → R ∈ spec A → (∃ S : Set K, S.Finite ∧ IsGeneratedOn A π S) → ∀ C : LogCoordinates R (π R),
  ∃ s ∈ A, IsUnitIn R s ∧ ∃ a₀, IsLogChart π (away A s) C.e C.monoid C.y C.W a₀

def PointsOfLogChartGood : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : IdealSheaf vk K) (A : Subalgebra vk.integer K) (r c d : ℕ)
  (e : Fin r → Kˣ) (Q : Set (k × (Fin r → ℤ))) (y : Fin c → K) (W : Fin d → K) (a₀ : k × (Fin r → ℤ)),
  IsLogChart π A e Q y W a₀ → ∀ R ∈ spec A,
  ∃ (C : LogCoordinates R (π R)) (φ : (Fin r → ℤ) →+ (Fin C.r → ℤ)), Function.Surjective φ ∧
    (∀ q ∈ Q, q.1 ≠ 0 → ∃ q' ∈ C.monoid, q'.1 ≠ 0 ∧ q'.2 = φ q.2 ∧ IsUnitIn R (monomialTerm e q / monomialTerm C.e q')) ∧
    (∀ q' ∈ C.monoid, q'.1 ≠ 0 → ∃ q ∈ Q, ∃ f ∈ Q, q.1 ≠ 0 ∧ f.1 ≠ 0 ∧ IsUnitIn R (monomialTerm e f) ∧ IsUnitIn R (monomialTerm C.e q' * monomialTerm e f / monomialTerm e q)) ∧
    (∀ q ∈ Q, q.1 ≠ 0 → IsUnitIn R (monomialTerm e q) → φ q.2 = 0) ∧ (∀ a, φ a = 0 → ∃ c : k, c ≠ 0 ∧ IsUnitIn R (monomialTerm e (c, a))) ∧
    (∀ a, ∃ c : k, c ≠ 0 ∧ IsUnitIn R (laurentMonomial e a / monomialTerm C.e (c, φ a))) ∧
    ∀ τ τ', IsTaylorMap (k := k) e y W 1 τ → IsTaylorMap (k := k) C.e C.y C.W 1 τ' →
      ∃ cc : (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) → MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K,
        IsReparametrization R cc ∧ ∀ f, τ f = subst cc (τ' f)

def LogChartBaseChange : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π π' : IdealSheaf vk K) (A : Subalgebra vk.integer K) (r c d : ℕ)
  (e : Fin r → Kˣ) (Q Q' : Set (k × (Fin r → ℤ))) (y : Fin c → K) (W : Fin d → K) (a₀ : k × (Fin r → ℤ)),
  IsLogChart π A e Q y W a₀ → Q ⊆ Q' → IsPolytopeMonoid vk Q' →
  (∀ R ∈ spec (Algebra.adjoin vk.integer ((A : Set K) ∪ {f | ∃ q ∈ Q', f = monomialTerm e q})),
    radical R (π' R) = radical R {monomialTerm e a₀}) →
  IsNormal (Algebra.adjoin vk.integer ((A : Set K) ∪ {f | ∃ q ∈ Q', f = monomialTerm e q})) ∧
  IsLogChart π' (Algebra.adjoin vk.integer ((A : Set K) ∪ {f | ∃ q ∈ Q', f = monomialTerm e q})) e Q' y W a₀

def LogChartTaylorExistsUnique : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : IdealSheaf vk K) (A : Subalgebra vk.integer K) (r c d : ℕ)
  (e : Fin r → Kˣ) (Q : Set (k × (Fin r → ℤ))) (y : Fin c → K) (W : Fin d → K) (a₀ : k × (Fin r → ℤ)),
  IsLogChart π A e Q y W a₀ →
  (∀ T : K, ∃ τ, IsTaylorMap (k := k) e y W T τ ∧ (T ∈ A → ∀ f ∈ A, HasCoeffsIn A (τ f))) ∧
  ∀ {σ : Type} [Finite σ] (τ τ' : K →ₐ[k] MvPowerSeries σ K), (∀ f, constantCoeff (τ f) = f) →
    (∀ f, constantCoeff (τ' f) = f) → (∀ i, τ (e i) = τ' (e i)) → (∀ i, τ (y i) = τ' (y i)) →
    (∀ i, τ (W i) = τ' (W i)) → τ = τ'

def MonomialEqUnitMulTerm : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : IdealSheaf vk K) (R : Subalgebra vk.integer K),
  IsPoint R → ∀ C : LogCoordinates R (π R), ∀ m ∈ monomials π R, ∃ q ∈ C.monoid, q.1 ≠ 0 ∧ IsUnitIn R (m / monomialTerm C.e q)

def SemistableIffSimplexMonoid : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : IdealSheaf vk K) (R : Subalgebra vk.integer K),
  IsPoint R → ∀ C : LogCoordinates R (π R),
  (IsSemistableAt π R ↔ C.m = 0 ∨ ∃ (f : (Fin C.r → ℤ) ≃+ (Fin C.r → ℤ)) (χ : Fin C.r → kˣ) (ϖ : k), ϖ ≠ 0 ∧ vk ϖ < 1 ∧
    ∀ q : k × (Fin C.r → ℤ), q ∈ C.monoid ↔ vk (q.1 * ((∏ i, χ i ^ f q.2 i : kˣ) : k)) ≤ 1 ∧
      ∀ i, vk (q.1 * ((∏ l, χ l ^ f q.2 l : kˣ) : k) * ϖ ^ f q.2 i) ≤ 1)

def TaylorCoeffSpanOfMemRadical : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (R : Subalgebra vk.integer K), IsPoint R →
  ∀ {σ : Type} [Finite σ] (τ : K →ₐ[k] MvPowerSeries σ K) (g m : K),
  (∀ f, constantCoeff (τ f) = f) → (∀ f ∈ R, HasCoeffsIn R (τ f)) → g ∈ R → g ≠ 0 → HasCoeffsIn (span R {g}) (τ g) →
  m ∈ R → m ≠ 0 → g ∈ radical R {m} → HasCoeffsIn (span R {m}) (τ m)

def TorusActsByAlgEquiv : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (G : TorusGrading vk K j) (t : Fin j → kˣ),
  ∃ σ : K ≃ₐ[k] K, ∀ l, ∀ f ∈ G.pc l, σ f = algebraMap k K ((∏ i, t i ^ l i : kˣ) : k) * f

def GaussNormCoeffSpanOfSubstReparam : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (R : Subalgebra vk.integer K) (w : SeminormPoint vk K), w.HasCenter R →
  ∀ {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] (cc : σ → MvPowerSeries σ' K) (F : MvPowerSeries σ K),
  (∀ i, HasCoeffsIn R (cc i) ∧ constantCoeff (cc i) = 0) → HasCoeffsIn R F →
  Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w (subst cc F) ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w F ∧ (∀ d, coeff d (subst cc F) ∈ span R (Set.range fun d' => coeff d' F)) ∧
  (IsReparametrization R cc → ∃ cc' : σ' → MvPowerSeries σ K, IsReparametrization R cc' ∧ ∀ G : MvPowerSeries σ K, HasCoeffsIn R G →
    subst cc' (subst cc G) = G)
end

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
