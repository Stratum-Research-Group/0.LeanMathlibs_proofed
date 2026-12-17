import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ChartsOfValuations.ChartPredicates
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts
open Desingularization.SemistableReduction.LocalMonomialization

def PerronLattice : Prop :=
  ∀ (m : ℕ) (g : Fin m → ℝ) (S : Finset (Fin m → ℤ)), (∀ a ∈ S, 0 < ∑ i, (a i : ℝ) * g i) →
    ∃ (r c : ℕ) (b : Module.Basis (Fin r ⊕ Fin c) ℤ (Fin m → ℤ)), r + c = m ∧
      LinearIndependent ℤ (fun j : Fin r => ∑ i, (b (.inl j) i : ℝ) * g i) ∧
      (∀ j, 0 < ∑ i, (b (.inl j) i : ℝ) * g i) ∧ (∀ l, ∑ i, (b (.inr l) i : ℝ) * g i = 0) ∧
      ∀ a ∈ S, ∀ j, 0 < b.repr a (.inl j)

variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def PerronMultiplicative : Prop :=
  ∀ (ι : Type) [Fintype ι] (u : ι → Ω), (∀ i, u i ≠ 0) → ∀ S : Finset (ι → ℤ), (∀ a ∈ S, w (laurentMonomial u a) < 1) →
    ∃ (r c : ℕ) (b : Module.Basis (Fin r ⊕ Fin c) ℤ (ι → ℤ)), r + c = Fintype.card ι ∧
      Desingularization.MultiplicativelyIndependentValues w (fun j : Fin r => laurentMonomial u (b (.inl j))) ∧ (∀ j, w (laurentMonomial u (b (.inl j))) < 1) ∧
      (∀ l, w (laurentMonomial u (b (.inr l))) = 1) ∧ (∀ a ∈ S, ∀ j, 0 < b.repr a (.inl j)) ∧
      (∀ a, w (laurentMonomial u a) = 1 → ∀ j, b.repr a (.inl j) = 0) ∧
      ∀ a, laurentMonomial u a = laurentMonomial (fun j => laurentMonomial u (b j)) (b.repr a)

def ExistsMonogenicPresentation : Prop :=
  ∀ (B : Subalgebra k Ω), B.FG → (∀ f ∈ B, w f ≤ 1) → ∀ (ι : Type) [Fintype ι] (z : ι → Ω) (s : ℕ)
    (W : Fin s → Ω), (∀ i, z i ∈ localizationAtCenterSubalgebra w B ∧ w (z i) < 1) → (∀ l, W l ∈ localizationAtCenterSubalgebra w B) → Desingularization.AlgebraicIndependentResidues k w W →
    (∀ f ∈ localizationAtCenterSubalgebra w B, w f < 1 → MemIdealSpan (localizationAtCenterSubalgebra w B) z f) → ResidueSeparableOver w (localizationAtCenterSubalgebra w B) W →
    ∃ (θ : Ω) (G : (MvPolynomial (ι ⊕ Fin s) k)[X]), G.Monic ∧
      (G.map (MvPolynomial.aeval (Sum.elim z W)).toRingHom).eval θ = 0 ∧
      w ((derivative (G.map (MvPolynomial.aeval (Sum.elim z W)).toRingHom)).eval θ) = 1 ∧
      localizationAtCenterSubalgebra w B = localizationAtCenterSubalgebra w (Algebra.adjoin k (insert θ (Set.range (Sum.elim z W))))

def ChartHasMonicStandardPresentation : Prop :=
  ∀ (K : IntermediateField k Ω) (C : MonomialChart w K), AlgebraicIndependent k C.coordinates ∧ ∃ θ G, C.IsStandardEtale θ G

def CoordinateIdealsPrime : Prop :=
  ∀ (K : IntermediateField k Ω) (C : MonomialChart w K) (J : Finset (Fin C.r ⊕ Fin C.c)),
    (∀ f ∈ C.R, ∀ g ∈ C.R, MemIdealSpan C.R (fun j : J => C.params j) (f * g) →
      MemIdealSpan C.R (fun j : J => C.params j) f ∨ MemIdealSpan C.R (fun j : J => C.params j) g) ∧
    ∀ i ∉ J, ¬ MemIdealSpan C.R (fun j : J => C.params j) (C.params i)

def ChartsIntegrallyClosed : Prop :=
  ∀ (K : IntermediateField k Ω) (C : MonomialChart w K), ∀ f ∈ K, IsIntegral C.R f → f ∈ C.R

def ChartMonomialProperties : Prop :=
  ∀ (K : IntermediateField k Ω) (C : MonomialChart w K),
    (∀ a : Fin C.r → ℤ, (∏ i, C.x i ^ a i) ∈ C.R → ∀ i, 0 ≤ a i) ∧
    (∀ f ∈ C.R, ∀ g ∈ C.R, C.IsMonomial (f * g) → C.IsMonomial f) ∧
    (∀ b ∈ C.R, C.IsMonomial b → ∃ N : ℕ, (∏ i, C.x i) ^ N / b ∈ C.R) ∧
    ∀ C' : MonomialChart w K, C.IsDominatedBy C' → (∀ ψ, C.IsMultipleOfFullMonomial ψ → C'.IsMultipleOfFullMonomial ψ) ∧ ∀ ψ, C.IsAdaptedMonomial ψ → C'.IsAdaptedMonomial ψ

def DualDerivationsExistUnique : Prop :=
  ∀ (K : IntermediateField k Ω) (C : MonomialChart w K), (∃ d, C.IsDualDerivationBasis d) ∧
    ∀ d, C.IsDualDerivationBasis d → (∀ i (f : K), (f : Ω) ∈ C.R → d i f ∈ C.R) ∧
      (∀ i (f : K), (f : Ω) ∈ C.R → d i f / C.logNormalizer i ∈ C.R) ∧ (∀ i (f : K), d i f ∈ K) ∧
      (∀ d', C.IsDualDerivationBasis d' → d' = d) ∧
      ∀ (D : Derivation k K Ω) (τ : C.CoordinateIndex → K), (∀ i, (τ i : Ω) = C.coordinates i) →
        ∀ f, D f = ∑ i, D (τ i) / C.logNormalizer i * d i f

def ExistsSeparatingResidueBasis : Prop :=
  ∀ (B : Subalgebra k Ω), B.FG → (∀ f ∈ B, w f ≤ 1) → ∃ (s : ℕ) (W : Fin s → Ω),
    (∀ l, W l ∈ localizationAtCenterSubalgebra w B) ∧ Desingularization.AlgebraicIndependentResidues k w W ∧ ResidueSeparableOver w (localizationAtCenterSubalgebra w B) W ∧
    ∀ (m : ℕ) (W' : Fin m → Ω), (∀ l, W' l ∈ localizationAtCenterSubalgebra w B) → Desingularization.AlgebraicIndependentResidues k w W' → m ≤ s

def ChartExistsOfParameters : Prop :=
  ∀ (K : IntermediateField k Ω) (B : Subalgebra k Ω) (r c s : ℕ) (x : Fin r → Ω) (y : Fin c → Ω)
    (W : Fin s → Ω), IsAffineModel w K B → (∀ i, x i ∈ localizationAtCenterSubalgebra w B ∧ w (x i) < 1) →
    (∀ j, y j ∈ localizationAtCenterSubalgebra w B ∧ w (y j) < 1) → (∀ l, W l ∈ localizationAtCenterSubalgebra w B) →
    (∀ f ∈ localizationAtCenterSubalgebra w B, w f < 1 → MemIdealSpan (localizationAtCenterSubalgebra w B) (Sum.elim x y) f) → Desingularization.MultiplicativelyIndependentValues w x → Desingularization.AlgebraicIndependentResidues k w W →
    r = Desingularization.rationalRank (Desingularization.restrict w K) → s = Desingularization.residueTrdeg k (Desingularization.restrict w K) →
    ((r + c + s : ℕ) : Cardinal.{u}) = Algebra.trdeg k K →
    ∃ C : MonomialChart w K, C.R = localizationAtCenterSubalgebra w B ∧ C.HasParameters x y

def ChartOfStandardPresentation : Prop :=
  ∀ (K : IntermediateField k Ω) (r c s : ℕ) (x : Fin r → Ω) (y : Fin c → Ω) (W : Fin s → Ω) (θ : Ω)
    (G : (MvPolynomial (Fin r ⊕ Fin c ⊕ Fin s) k)[X]),
    K = IntermediateField.adjoin k (insert θ (Set.range (Sum.elim x (Sum.elim y W)))) →
    (∀ i, w (x i) < 1) → (∀ j, w (y j) < 1) → Desingularization.MultiplicativelyIndependentValues w x → Desingularization.AlgebraicIndependentResidues k w W → G.Monic →
    (G.map (MvPolynomial.aeval (Sum.elim x (Sum.elim y W))).toRingHom).eval θ = 0 →
    w ((derivative (G.map (MvPolynomial.aeval (Sum.elim x (Sum.elim y W))).toRingHom)).eval θ) = 1 →
    r = Desingularization.rationalRank (Desingularization.restrict w K) → s = Desingularization.residueTrdeg k (Desingularization.restrict w K) →
    ((r + c + s : ℕ) : Cardinal.{u}) = Algebra.trdeg k K →
    ∃ C : MonomialChart w K, C.R = localizationAtCenterSubalgebra w (Algebra.adjoin k (insert θ (Set.range (Sum.elim x (Sum.elim y W))))) ∧
      C.HasParameters x y ∧ C.HasResidueCoords W

def ChartExtendsSameResidueField : Prop :=
  ∀ (l K' : IntermediateField k Ω) (C : MonomialChart w l) (s : Finset Ω) (r' c' : ℕ) (x' : Fin r' → Ω)
    (y' : Fin c' → Ω) (R' : Subalgebra k Ω), K' = l ⊔ IntermediateField.adjoin k (s : Set Ω) →
    R' = localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin k (s : Set Ω)) → (∀ z ∈ s, w z ≤ 1) →
    (∀ i, x' i ∈ R' ∧ w (x' i) < 1) → (∀ j, y' j ∈ R' ∧ w (y' j) < 1) →
    (∀ z ∈ s, ∃ z₀ ∈ C.R, MemIdealSpan R' (Sum.elim x' y') (z - z₀)) →
    (∀ i, MemIdealSpan R' (Sum.elim x' y') (C.params i)) → Desingularization.MultiplicativelyIndependentValues w x' → r' = Desingularization.rationalRank (Desingularization.restrict w K') →
    C.s = Desingularization.residueTrdeg k (Desingularization.restrict w K') → ((r' + c' + C.s : ℕ) : Cardinal.{u}) = Algebra.trdeg k K' →
    ∃ C' : MonomialChart w K', C'.R = R' ∧ C'.HasParameters x' y' ∧ C'.HasResidueCoords C.W

def ResidueTranscendentalOrHasMinpoly : Prop :=
  ∀ (l : IntermediateField k Ω) (C : MonomialChart w l) (z : Ω), w z ≤ 1 →
    (Desingularization.AlgebraicIndependentResidues k w (Fin.snoc (α := fun _ => Ω) C.W z) ∧
      ∀ H : Polynomial Ω, (∀ i, H.coeff i ∈ C.R) → w (H.eval z) < 1 → ∀ i, w (H.coeff i) < 1) ∨
    ∃ h, IsResidueMinpolyLift w C.R z h

def ChartExtendsAlgebraicResidue : Prop :=
  ∀ (l K' : IntermediateField k Ω) (C : MonomialChart w l) (s : Finset Ω) (z : Ω) (h : Polynomial Ω) (r' c' : ℕ)
    (x' : Fin r' → Ω) (y' : Fin c' → Ω) (R' : Subalgebra k Ω),
    K' = l ⊔ IntermediateField.adjoin k (insert z (s : Set Ω)) →
    R' = localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin k (insert z (s : Set Ω))) → w z ≤ 1 → (∀ a ∈ s, w a ≤ 1) →
    (∀ i, x' i ∈ R' ∧ w (x' i) < 1) → (∀ j, y' j ∈ R' ∧ w (y' j) < 1) →
    (∀ a ∈ s, MemIdealSpan R' (Sum.elim x' y') a) → (∀ i, MemIdealSpan R' (Sum.elim x' y') (C.params i)) →
    IsResidueMinpolyLift w C.R z h → MemIdealSpan R' (Sum.elim x' y') (h.eval z) →
    Desingularization.MultiplicativelyIndependentValues w x' → r' = Desingularization.rationalRank (Desingularization.restrict w K') → C.s = Desingularization.residueTrdeg k (Desingularization.restrict w K') →
    ((r' + c' + C.s : ℕ) : Cardinal.{u}) = Algebra.trdeg k K' →
    ∃ C' : MonomialChart w K', C'.R = R' ∧ C'.HasParameters x' y'

def ChartExtendsTranscendentalResidue : Prop :=
  ∀ (l K' : IntermediateField k Ω) (C : MonomialChart w l) (s : Finset Ω) (z : Ω) (r' c' : ℕ)
    (x' : Fin r' → Ω) (y' : Fin c' → Ω) (R' : Subalgebra k Ω),
    K' = l ⊔ IntermediateField.adjoin k (insert z (s : Set Ω)) →
    R' = localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin k (insert z (s : Set Ω))) → (∀ a ∈ s, w a ≤ 1) →
    (∀ i, x' i ∈ R' ∧ w (x' i) < 1) → (∀ j, y' j ∈ R' ∧ w (y' j) < 1) →
    (∀ a ∈ s, MemIdealSpan R' (Sum.elim x' y') a) → (∀ i, MemIdealSpan R' (Sum.elim x' y') (C.params i)) →
    Desingularization.AlgebraicIndependentResidues k w (Fin.snoc (α := fun _ => Ω) C.W z) →
    Desingularization.MultiplicativelyIndependentValues w x' → r' = Desingularization.rationalRank (Desingularization.restrict w K') → C.s + 1 = Desingularization.residueTrdeg k (Desingularization.restrict w K') →
    ((r' + c' + (C.s + 1) : ℕ) : Cardinal.{u}) = Algebra.trdeg k K' →
    ∃ C' : MonomialChart w K', C'.R = R' ∧ C'.HasParameters x' y' ∧ C'.HasResidueCoords (Fin.snoc (α := fun _ => Ω) C.W z)

end Desingularization.SemistableReduction.Charts
