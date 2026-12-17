import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ChartNotions
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

def PerronWithKernel : Prop :=
  ∀ (m : ℕ) (g : Fin m → ℝ) (S : Finset (Fin m → ℤ)), (∀ a ∈ S, 0 < ∑ i, (a i : ℝ) * g i) →
    ∃ (r c : ℕ) (b : Module.Basis (Fin r ⊕ Fin c) ℤ (Fin m → ℤ)), r + c = m ∧
      LinearIndependent ℤ (fun j : Fin r => ∑ i, (b (.inl j) i : ℝ) * g i) ∧
      (∀ j, 0 < ∑ i, (b (.inl j) i : ℝ) * g i) ∧ (∀ l, ∑ i, (b (.inr l) i : ℝ) * g i = 0) ∧
      ∀ a ∈ S, ∀ j, 0 < b.repr a (.inl j)

def IsBetweenFGAndLocalizationAtCenter {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)
    (A : Subalgebra (groundValuationRing k w) Ω) : Prop :=
  ∃ B₀ : Subalgebra (groundValuationRing k w) Ω, B₀.FG ∧ B₀ ≤ A ∧ A ≤ localizationAtCenterSubalgebra w B₀

def maxIdealGenerators {Ω : Type u} {r c : ℕ} (x0 : Ω) (x : Fin r → Ω) (y : Fin c → Ω) : Unit ⊕ Fin r ⊕ Fin c → Ω :=
  Sum.elim (fun _ => x0) (Sum.elim x y)

variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def PerronMultiplicative : Prop :=
  ∀ (ι : Type) [Fintype ι] (u : ι → Ω), (∀ i, u i ≠ 0) →
    ∃ (r c : ℕ) (b : Module.Basis (Fin r ⊕ Fin c) ℤ (ι → ℤ)), r + c = Fintype.card ι ∧
      ValuesMulIndependent k w (fun j : Fin r => laurentMonomial u (b (.inl j))) ∧
      (∀ l, ∃ γ : k, γ ≠ 0 ∧ w (laurentMonomial u (b (.inr l))) = w (algebraMap k Ω γ)) ∧
      (∀ a, (∃ γ : k, γ ≠ 0 ∧ w (laurentMonomial u a) = w (algebraMap k Ω γ)) → ∀ j, b.repr a (.inl j) = 0) ∧
      ∀ a, laurentMonomial u a = laurentMonomial (fun j => laurentMonomial u (b j)) (b.repr a)

def ExistsMonogenicPresentation : Prop :=
  ∀ (B : Subalgebra (groundValuationRing k w) Ω), B.FG → (∀ f ∈ B, w f ≤ 1) → ∀ (ι : Type) [Fintype ι] (z : ι → Ω) (s : ℕ)
    (W : Fin s → Ω), (∀ i, z i ∈ localizationAtCenterSubalgebra w B ∧ w (z i) < 1) → (∀ l, W l ∈ localizationAtCenterSubalgebra w B) → ResiduesAlgebraicIndependent k w W →
    (∀ f ∈ localizationAtCenterSubalgebra w B, w f < 1 → MemIdealSpanSupMaximalIdealOfBase (localizationAtCenterSubalgebra w B) z f) → ResidueSeparableOver w (localizationAtCenterSubalgebra w B) W →
    ∃ (θ : Ω) (G : (MvPolynomial (ι ⊕ Fin s) (groundValuationRing k w))[X]), G.Monic ∧
      (G.map (MvPolynomial.aeval (Sum.elim z W)).toRingHom).eval θ = 0 ∧
      w ((derivative (G.map (MvPolynomial.aeval (Sum.elim z W)).toRingHom)).eval θ) = 1 ∧
      localizationAtCenterSubalgebra w B = localizationAtCenterSubalgebra w (Algebra.adjoin (groundValuationRing k w) (insert θ (Set.range (Sum.elim z W))))

def ChartHasStandardPresentation : Prop :=
  ∀ (K : IntermediateField k Ω) (C : ValuationChart w K), AlgebraicIndependent k C.coord ∧ ∃ θ G, C.IsStandardEtalePresentation θ G

def ChartRingsNormal : Prop :=
  ∀ (K : IntermediateField k Ω) (C : ValuationChart w K), ∀ f ∈ K, IsIntegral C.R f → f ∈ C.R

def MonomialProperties : Prop :=
  ∀ (K : IntermediateField k Ω) (C : ValuationChart w K),
    (∀ b, C.IsMonomial b → ∀ ϖ : k, ϖ ≠ 0 → w (algebraMap k Ω ϖ) < 1 →
      ∃ N : ℕ, ∃ g ∈ C.R, algebraMap k Ω ϖ ^ N / b = algebraMap k Ω ϖ * g) ∧
    ∀ C' : ValuationChart w K, C.IsRefinedBy C' → (∀ ψ, C.IsGroundMaximalIdealMultiple ψ → C'.IsGroundMaximalIdealMultiple ψ) ∧ ∀ ψ, C.IsAdaptedMonomial ψ → C'.IsAdaptedMonomial ψ

def DualDerivationsExist : Prop :=
  ∀ (K : IntermediateField k Ω) (C : ValuationChart w K), (∃ d, C.IsDualDerivationBasis d) ∧
    ∀ d, C.IsDualDerivationBasis d → (∀ i (f : K), (f : Ω) ∈ C.R → d i f ∈ C.R) ∧
      (∀ i (f : K), (f : Ω) = C.x0 → d i f = Sum.elim (fun _ => -C.x0) (fun _ => 0) i) ∧ (∀ i (f : K), d i f ∈ K) ∧
      (∀ d', C.IsDualDerivationBasis d' → d' = d) ∧
      ∀ (D : Derivation k K Ω) (τ : C.CoordinateIndex → K), (∀ i, (τ i : Ω) = C.coord i) →
        ∀ f, D f = ∑ i, D (τ i) / C.logScale i * d i f

def ExistsSeparatingResidueBasis : Prop :=
  ∀ (B : Subalgebra (groundValuationRing k w) Ω), B.FG → (∀ f ∈ B, w f ≤ 1) → ∃ (s : ℕ) (W : Fin s → Ω),
    (∀ l, W l ∈ localizationAtCenterSubalgebra w B) ∧ ResiduesAlgebraicIndependent k w W ∧ ResidueSeparableOver w (localizationAtCenterSubalgebra w B) W ∧
    ∀ (m : ℕ) (W' : Fin m → Ω), (∀ l, W' l ∈ localizationAtCenterSubalgebra w B) → ResiduesAlgebraicIndependent k w W' → m ≤ s

def ChartExistsOfParameters : Prop :=
  ∀ (K : IntermediateField k Ω) (B : Subalgebra (groundValuationRing k w) Ω) (r c s : ℕ) (π : k) (x0 : Ω) (x : Fin r → Ω)
    (y : Fin c → Ω) (W : Fin s → Ω), IsAffineModel w K B → π ≠ 0 → w (algebraMap k Ω π) < 1 →
    x0 * ∏ i, x i = algebraMap k Ω π → x0 ∈ localizationAtCenterSubalgebra w B ∧ w x0 < 1 → (∀ i, x i ∈ localizationAtCenterSubalgebra w B ∧ w (x i) < 1) →
    (∀ j, y j ∈ localizationAtCenterSubalgebra w B ∧ w (y j) < 1) → (∀ l, W l ∈ localizationAtCenterSubalgebra w B) →
    (∀ f ∈ localizationAtCenterSubalgebra w B, w f < 1 → MemIdealSpanSupMaximalIdealOfBase (localizationAtCenterSubalgebra w B) (maxIdealGenerators x0 x y) f) → ValuesMulIndependent k w x → ResiduesAlgebraicIndependent k w W →
    r = rationalRank k (restrictValuation w K) → s = residueTrdeg k (restrictValuation w K) →
    ((r + c + s : ℕ) : Cardinal.{u}) = Algebra.trdeg k K →
    ∃ C : ValuationChart w K, C.R = localizationAtCenterSubalgebra w B ∧ C.HasParameters x y ∧ C.HasPiAndComplementaryParameter π x0

def StandardPresentationIsChart : Prop :=
  ∀ (K : IntermediateField k Ω) (r c s : ℕ) (π : k) (x0 : Ω) (x : Fin r → Ω) (y : Fin c → Ω) (W : Fin s → Ω) (θ : Ω)
    (G : Polynomial Ω),
    K = IntermediateField.adjoin k (insert θ (Set.range (Sum.elim x (Sum.elim y W)))) →
    π ≠ 0 → w (algebraMap k Ω π) < 1 → x0 * ∏ i, x i = algebraMap k Ω π → w x0 < 1 →
    (∀ i, w (x i) < 1) → (∀ j, w (y j) < 1) → ValuesMulIndependent k w x → ResiduesAlgebraicIndependent k w W → G.Monic →
    (∀ n, G.coeff n ∈ Algebra.adjoin (groundValuationRing k w) (insert x0 (Set.range (Sum.elim x (Sum.elim y W))))) →
    G.eval θ = 0 → w ((derivative G).eval θ) = 1 →
    r = rationalRank k (restrictValuation w K) → s = residueTrdeg k (restrictValuation w K) →
    ((r + c + s : ℕ) : Cardinal.{u}) = Algebra.trdeg k K →
    ∃ C : ValuationChart w K,
      C.R = localizationAtCenterSubalgebra w (Algebra.adjoin (groundValuationRing k w) (insert θ (insert x0 (Set.range (Sum.elim x (Sum.elim y W)))))) ∧
      C.HasParameters x y ∧ C.HasResidueCoordinates W ∧ C.HasPiAndComplementaryParameter π x0

def ChartExtendsSameResidue : Prop :=
  ∀ (l K' : IntermediateField k Ω) (C : ValuationChart w l) (s : Finset Ω) (r' c' : ℕ) (π' : k) (x0' : Ω) (x' : Fin r' → Ω)
    (y' : Fin c' → Ω) (R' : Subalgebra (groundValuationRing k w) Ω), K' = l ⊔ IntermediateField.adjoin k (s : Set Ω) →
    R' = localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin (groundValuationRing k w) (s : Set Ω)) → (∀ z ∈ s, w z ≤ 1) →
    π' ≠ 0 → w (algebraMap k Ω π') < 1 → x0' * ∏ i, x' i = algebraMap k Ω π' → x0' ∈ R' ∧ w x0' < 1 →
    (∀ i, x' i ∈ R' ∧ w (x' i) < 1) → (∀ j, y' j ∈ R' ∧ w (y' j) < 1) →
    (∀ z ∈ s, ∃ z₀ ∈ C.R, MemIdealSpanSupMaximalIdealOfBase R' (maxIdealGenerators x0' x' y') (z - z₀)) →
    (∀ i, MemIdealSpanSupMaximalIdealOfBase R' (maxIdealGenerators x0' x' y') (C.maxIdealGenerators i)) → ValuesMulIndependent k w x' → r' = rationalRank k (restrictValuation w K') →
    C.s = residueTrdeg k (restrictValuation w K') → ((r' + c' + C.s : ℕ) : Cardinal.{u}) = Algebra.trdeg k K' →
    ∃ C' : ValuationChart w K', C'.R = R' ∧ C'.HasParameters x' y' ∧ C'.HasResidueCoordinates C.W ∧ C'.HasPiAndComplementaryParameter π' x0'

def ResidueTranscendentalOrMinpoly : Prop :=
  ∀ (l : IntermediateField k Ω) (C : ValuationChart w l) (z : Ω), w z ≤ 1 →
    (ResiduesAlgebraicIndependent k w (Fin.snoc (α := fun _ => Ω) C.W z) ∧
      ∀ H : Polynomial Ω, (∀ i, H.coeff i ∈ C.R) → w (H.eval z) < 1 → ∀ i, w (H.coeff i) < 1) ∨
    ∃ h, IsResidueMinpolyLift w C.R z h

def ChartExtendsTranscendentalResidue : Prop :=
  ∀ (l K' : IntermediateField k Ω) (C : ValuationChart w l) (s : Finset Ω) (z : Ω) (r' c' : ℕ)
    (π' : k) (x0' : Ω) (x' : Fin r' → Ω) (y' : Fin c' → Ω) (R' : Subalgebra (groundValuationRing k w) Ω),
    K' = l ⊔ IntermediateField.adjoin k (insert z (s : Set Ω)) →
    R' = localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin (groundValuationRing k w) (insert z (s : Set Ω))) → (∀ a ∈ s, w a ≤ 1) →
    π' ≠ 0 → w (algebraMap k Ω π') < 1 → x0' * ∏ i, x' i = algebraMap k Ω π' → x0' ∈ R' ∧ w x0' < 1 →
    (∀ i, x' i ∈ R' ∧ w (x' i) < 1) → (∀ j, y' j ∈ R' ∧ w (y' j) < 1) →
    (∀ a ∈ s, MemIdealSpanSupMaximalIdealOfBase R' (maxIdealGenerators x0' x' y') a) → (∀ i, MemIdealSpanSupMaximalIdealOfBase R' (maxIdealGenerators x0' x' y') (C.maxIdealGenerators i)) →
    ResiduesAlgebraicIndependent k w (Fin.snoc (α := fun _ => Ω) C.W z) →
    ValuesMulIndependent k w x' → r' = rationalRank k (restrictValuation w K') → C.s + 1 = residueTrdeg k (restrictValuation w K') →
    ((r' + c' + (C.s + 1) : ℕ) : Cardinal.{u}) = Algebra.trdeg k K' →
    ∃ C' : ValuationChart w K', C'.R = R' ∧ C'.HasParameters x' y' ∧ C'.HasResidueCoordinates (Fin.snoc (α := fun _ => Ω) C.W z) ∧ C'.HasPiAndComplementaryParameter π' x0'

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
