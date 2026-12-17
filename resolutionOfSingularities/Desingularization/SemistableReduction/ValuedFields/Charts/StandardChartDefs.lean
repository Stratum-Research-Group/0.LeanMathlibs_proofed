import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.Charts.ChartCoordinates
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuationCharts
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

def PerronKernel : Prop :=
  ∀ (m : ℕ) (g : Fin m → ℝ) (S : Finset (Fin m → ℤ)), (∀ a ∈ S, 0 < ∑ i, (a i : ℝ) * g i) →
    ∃ (r c : ℕ) (b : Module.Basis (Fin r ⊕ Fin c) ℤ (Fin m → ℤ)), r + c = m ∧
      LinearIndependent ℤ (fun j : Fin r => ∑ i, (b (.inl j) i : ℝ) * g i) ∧
      (∀ j, 0 < ∑ i, (b (.inl j) i : ℝ) * g i) ∧ (∀ l, ∑ i, (b (.inr l) i : ℝ) * g i = 0) ∧
      ∀ a ∈ S, ∀ j, 0 < b.repr a (.inl j)

def IsEssentiallyFiniteType {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)
    (A : Subalgebra (valuationRing k w) Ω) : Prop :=
  ∃ B₀ : Subalgebra (valuationRing k w) Ω, B₀.FG ∧ B₀ ≤ A ∧ A ≤ center w B₀

def initialGenerators {Ω : Type u} {r c : ℕ} (x0 : Ω) (x : Fin r → Ω) (y : Fin c → Ω) : Unit ⊕ Fin r ⊕ Fin c → Ω :=
  Sum.elim (fun _ => x0) (Sum.elim x y)

variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def PerronMultiplicative : Prop :=
  ∀ (ι : Type) [Fintype ι] (u : ι → Ω), (∀ i, u i ≠ 0) →
    ∃ (r c : ℕ) (b : Module.Basis (Fin r ⊕ Fin c) ℤ (ι → ℤ)), r + c = Fintype.card ι ∧
      IsValueIndependent k w (fun j : Fin r => Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial u (b (.inl j))) ∧
      (∀ l, ∃ γ : k, γ ≠ 0 ∧ w (Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial u (b (.inr l))) = w (algebraMap k Ω γ)) ∧
      (∀ a, (∃ γ : k, γ ≠ 0 ∧ w (Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial u a) = w (algebraMap k Ω γ)) → ∀ j, b.repr a (.inl j) = 0) ∧
      ∀ a, Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial u a = Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial (fun j => Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial u (b j)) (b.repr a)

def IsPrestandardChart : Prop :=
  ∀ (B : Subalgebra (valuationRing k w) Ω), B.FG → (∀ f ∈ B, w f ≤ 1) → ∀ (ι : Type) [Fintype ι] (z : ι → Ω) (s : ℕ)
    (W : Fin s → Ω), (∀ i, z i ∈ center w B ∧ w (z i) < 1) → (∀ l, W l ∈ center w B) → IsResidueAlgIndependent k w W →
    (∀ f ∈ center w B, w f < 1 → initialIdealCenter (center w B) z f) → IsResidueFieldSeparableOver w (center w B) W →
    ∃ (θ : Ω) (G : (MvPolynomial (ι ⊕ Fin s) (valuationRing k w))[X]), G.Monic ∧
      (G.map (MvPolynomial.aeval (Sum.elim z W)).toRingHom).eval θ = 0 ∧
      w ((derivative (G.map (MvPolynomial.aeval (Sum.elim z W)).toRingHom)).eval θ) = 1 ∧
      center w B = center w (Algebra.adjoin (valuationRing k w) (insert θ (Set.range (Sum.elim z W))))

def IsStandardChart : Prop :=
  ∀ (K : IntermediateField k Ω) (C : MonomialChart w K), AlgebraicIndependent k C.parameter ∧ ∃ θ G, C.IsStandard θ G

def IsNormalChart : Prop :=
  ∀ (K : IntermediateField k Ω) (C : MonomialChart w K), ∀ f ∈ K, IsIntegral C.R f → f ∈ C.R

def IsMonomialValuation : Prop :=
  ∀ (K : IntermediateField k Ω) (C : MonomialChart w K),
    (∀ b, C.monomial b → ∀ ϖ : k, ϖ ≠ 0 → w (algebraMap k Ω ϖ) < 1 →
      ∃ N : ℕ, ∃ g ∈ C.R, algebraMap k Ω ϖ ^ N / b = algebraMap k Ω ϖ * g) ∧
    ∀ C' : MonomialChart w K, C.Dominates C' → (∀ ψ, C.IsContainedInFull ψ → C'.IsContainedInFull ψ) ∧ ∀ ψ, C.HasCenterOn ψ → C'.HasCenterOn ψ

def IsDualBasis : Prop :=
  ∀ (K : IntermediateField k Ω) (C : MonomialChart w K), (∃ d, C.IsDual d) ∧
    ∀ d, C.IsDual d → (∀ i (f : K), (f : Ω) ∈ C.R → d i f ∈ C.R) ∧
      (∀ i (f : K), (f : Ω) = C.x0 → d i f = Sum.elim (fun _ => -C.x0) (fun _ => 0) i) ∧ (∀ i (f : K), d i f ∈ K) ∧
      (∀ d', C.IsDual d' → d' = d) ∧
      ∀ (D : Derivation k K Ω) (τ : C.Index → K), (∀ i, (τ i : Ω) = C.parameter i) →
        ∀ f, D f = ∑ i, D (τ i) / C.valuation i * d i f

def HasSeparatingCoordinate : Prop :=
  ∀ (B : Subalgebra (valuationRing k w) Ω), B.FG → (∀ f ∈ B, w f ≤ 1) → ∃ (s : ℕ) (W : Fin s → Ω),
    (∀ l, W l ∈ center w B) ∧ IsResidueAlgIndependent k w W ∧ IsResidueFieldSeparableOver w (center w B) W ∧
    ∀ (m : ℕ) (W' : Fin m → Ω), (∀ l, W' l ∈ center w B) → IsResidueAlgIndependent k w W' → m ≤ s

def ExistsEtaleSemistableChart : Prop :=
  ∀ (K : IntermediateField k Ω) (B : Subalgebra (valuationRing k w) Ω) (r c s : ℕ) (π : k) (x0 : Ω) (x : Fin r → Ω)
    (y : Fin c → Ω) (W : Fin s → Ω), IsAffine w K B → π ≠ 0 → w (algebraMap k Ω π) < 1 →
    x0 * ∏ i, x i = algebraMap k Ω π → x0 ∈ center w B ∧ w x0 < 1 → (∀ i, x i ∈ center w B ∧ w (x i) < 1) →
    (∀ j, y j ∈ center w B ∧ w (y j) < 1) → (∀ l, W l ∈ center w B) →
    (∀ f ∈ center w B, w f < 1 → initialIdealCenter (center w B) (initialGenerators x0 x y) f) → IsValueIndependent k w x → IsResidueAlgIndependent k w W →
    r = rationalRank k (restrict w K) → s = residueTranscendenceDegree k (restrict w K) →
    ((r + c + s : ℕ) : Cardinal.{u}) = Algebra.trdeg k K →
    ∃ C : MonomialChart w K, C.R = center w B ∧ C.HasCoordinatesXY x y ∧ C.HasUniformizer π x0

def IsImmediateExtension : Prop :=
  ∀ (l K' : IntermediateField k Ω) (C : MonomialChart w l) (s : Finset Ω) (r' c' : ℕ) (π' : k) (x0' : Ω) (x' : Fin r' → Ω)
    (y' : Fin c' → Ω) (R' : Subalgebra (valuationRing k w) Ω), K' = l ⊔ IntermediateField.adjoin k (s : Set Ω) →
    R' = center w (C.R ⊔ Algebra.adjoin (valuationRing k w) (s : Set Ω)) → (∀ z ∈ s, w z ≤ 1) →
    π' ≠ 0 → w (algebraMap k Ω π') < 1 → x0' * ∏ i, x' i = algebraMap k Ω π' → x0' ∈ R' ∧ w x0' < 1 →
    (∀ i, x' i ∈ R' ∧ w (x' i) < 1) → (∀ j, y' j ∈ R' ∧ w (y' j) < 1) →
    (∀ z ∈ s, ∃ z₀ ∈ C.R, initialIdealCenter R' (initialGenerators x0' x' y') (z - z₀)) →
    (∀ i, initialIdealCenter R' (initialGenerators x0' x' y') (C.baseCoordinatesXY i)) → IsValueIndependent k w x' → r' = rationalRank k (restrict w K') →
    C.s = residueTranscendenceDegree k (restrict w K') → ((r' + c' + C.s : ℕ) : Cardinal.{u}) = Algebra.trdeg k K' →
    ∃ C' : MonomialChart w K', C'.R = R' ∧ C'.HasCoordinatesXY x' y' ∧ C'.HasCoordinateW C.W ∧ C'.HasUniformizer π' x0'

def ResidueFieldDichotomy : Prop :=
  ∀ (l : IntermediateField k Ω) (C : MonomialChart w l) (z : Ω), w z ≤ 1 →
    (IsResidueAlgIndependent k w (Fin.snoc (α := fun _ => Ω) C.W z) ∧
      ∀ H : Polynomial Ω, (∀ i, H.coeff i ∈ C.R) → w (H.eval z) < 1 → ∀ i, w (H.coeff i) < 1) ∨
    ∃ h, IsMinimalOverResidueField w C.R z h

def IsAlgebraicValuationExtension : Prop :=
  ∀ (l K' : IntermediateField k Ω) (C : MonomialChart w l) (s : Finset Ω) (z : Ω) (h : Polynomial Ω) (r' c' : ℕ)
    (π' : k) (x0' : Ω) (x' : Fin r' → Ω) (y' : Fin c' → Ω) (R' : Subalgebra (valuationRing k w) Ω),
    K' = l ⊔ IntermediateField.adjoin k (insert z (s : Set Ω)) →
    R' = center w (C.R ⊔ Algebra.adjoin (valuationRing k w) (insert z (s : Set Ω))) → w z ≤ 1 → (∀ a ∈ s, w a ≤ 1) →
    π' ≠ 0 → w (algebraMap k Ω π') < 1 → x0' * ∏ i, x' i = algebraMap k Ω π' → x0' ∈ R' ∧ w x0' < 1 →
    (∀ i, x' i ∈ R' ∧ w (x' i) < 1) → (∀ j, y' j ∈ R' ∧ w (y' j) < 1) →
    (∀ a ∈ s, initialIdealCenter R' (initialGenerators x0' x' y') a) → (∀ i, initialIdealCenter R' (initialGenerators x0' x' y') (C.baseCoordinatesXY i)) →
    IsMinimalOverResidueField w C.R z h → initialIdealCenter R' (initialGenerators x0' x' y') (h.eval z) →
    IsValueIndependent k w x' → r' = rationalRank k (restrict w K') → C.s = residueTranscendenceDegree k (restrict w K') →
    ((r' + c' + C.s : ℕ) : Cardinal.{u}) = Algebra.trdeg k K' →
    ∃ C' : MonomialChart w K', C'.R = R' ∧ C'.HasCoordinatesXY x' y' ∧ C'.HasUniformizer π' x0'

end Desingularization.SemistableReduction.RegularModels.ValuationCharts
