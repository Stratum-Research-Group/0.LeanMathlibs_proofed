import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.ValuationCharts.ChartDefs
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.LocalUniformizationCharts
open Desingularization.LogResolution.LocalMonomialization

def ExistsPositiveLatticeBasis : Prop :=
  ∀ (m : ℕ) (g : Fin m → ℝ) (S : Finset (Fin m → ℤ)), (∀ a ∈ S, 0 < ∑ i, (a i : ℝ) * g i) →
    ∃ (r c : ℕ) (b : Module.Basis (Fin r ⊕ Fin c) ℤ (Fin m → ℤ)), r + c = m ∧
      LinearIndependent ℤ (fun j : Fin r => ∑ i, (b (.inl j) i : ℝ) * g i) ∧
      (∀ j, 0 < ∑ i, (b (.inl j) i : ℝ) * g i) ∧ (∀ l, ∑ i, (b (.inr l) i : ℝ) * g i = 0) ∧
      ∀ a ∈ S, ∀ j, 0 < b.repr a (.inl j)

variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def ExistsMonomialBasis : Prop :=
  ∀ (ι : Type) [Fintype ι] (u : ι → Ω), (∀ i, u i ≠ 0) → ∀ S : Finset (ι → ℤ), (∀ a ∈ S, w (laurentMonomial u a) < 1) →
    ∃ (r c : ℕ) (b : Module.Basis (Fin r ⊕ Fin c) ℤ (ι → ℤ)), r + c = Fintype.card ι ∧
      Desingularization.MultiplicativelyIndependentValues w (fun j : Fin r => laurentMonomial u (b (.inl j))) ∧ (∀ j, w (laurentMonomial u (b (.inl j))) < 1) ∧
      (∀ l, w (laurentMonomial u (b (.inr l))) = 1) ∧ (∀ a ∈ S, ∀ j, 0 < b.repr a (.inl j)) ∧
      (∀ a, w (laurentMonomial u a) = 1 → ∀ j, b.repr a (.inl j) = 0) ∧
      ∀ a, laurentMonomial u a = laurentMonomial (fun j => laurentMonomial u (b j)) (b.repr a)

def CoordIdealsPrime : Prop :=
  ∀ (K : IntermediateField k Ω) (C : ValuationChart w K) (J : Finset (Fin C.r ⊕ Fin C.c)),
    (∀ f ∈ C.R, ∀ g ∈ C.R, MemIdealSpan C.R (fun j : J => C.params j) (f * g) →
      MemIdealSpan C.R (fun j : J => C.params j) f ∨ MemIdealSpan C.R (fun j : J => C.params j) g) ∧
    ∀ i ∉ J, ¬ MemIdealSpan C.R (fun j : J => C.params j) (C.params i)

def ChartIsIntegrallyClosed : Prop :=
  ∀ (K : IntermediateField k Ω) (C : ValuationChart w K), ∀ f ∈ K, IsIntegral C.R f → f ∈ C.R

def ChartMonomialProperties : Prop :=
  ∀ (K : IntermediateField k Ω) (C : ValuationChart w K),
    (∀ a : Fin C.r → ℤ, (∏ i, C.x i ^ a i) ∈ C.R → ∀ i, 0 ≤ a i) ∧
    (∀ f ∈ C.R, ∀ g ∈ C.R, C.IsMonomial (f * g) → C.IsMonomial f) ∧
    (∀ b ∈ C.R, C.IsMonomial b → ∃ N : ℕ, (∏ i, C.x i) ^ N / b ∈ C.R) ∧
    ∀ C' : ValuationChart w K, C.IsDominatedBy C' → (∀ ψ, C.IsMultipleOfFullMonomial ψ → C'.IsMultipleOfFullMonomial ψ) ∧ ∀ ψ, C.IsAdaptedMonomial ψ → C'.IsAdaptedMonomial ψ

def DualDerivationsExistUnique : Prop :=
  ∀ (K : IntermediateField k Ω) (C : ValuationChart w K), (∃ d, C.IsDualDerivations d) ∧
    ∀ d, C.IsDualDerivations d → (∀ i (f : K), (f : Ω) ∈ C.R → d i f ∈ C.R) ∧
      (∀ i (f : K), (f : Ω) ∈ C.R → d i f / C.logNormalizer i ∈ C.R) ∧ (∀ i (f : K), d i f ∈ K) ∧
      (∀ d', C.IsDualDerivations d' → d' = d) ∧
      ∀ (D : Derivation k K Ω) (τ : C.CoordinateIndex → K), (∀ i, (τ i : Ω) = C.coords i) →
        ∀ f, D f = ∑ i, D (τ i) / C.logNormalizer i * d i f

def ChartParamsSpanAndTrdeg : Prop := ∀ (K : IntermediateField k Ω) (C : ValuationChart w K),
  Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PSpansWithin (ringExpChar Ω) (C.R : Set Ω) C.coords ∧ HasPDegree K (C.r + C.c + C.s)

def ValuationChartDenominatorsOver : Prop := ∀ (κ : Subfield Ω) (K : IntermediateField k Ω) (C : ValuationChart w K),
  (∀ A, IsAffineModel κ w K A → C.HasMonomialDenominators A → C.IsCenterOfFiniteType κ) ∧ ∀ C₀ : ValuationChart w K, C₀.IsCenterOfFiniteType κ → C₀.IsDominatedBy C → C.IsCenterOfFiniteType κ

end Desingularization.LogResolution.LocalUniformizationCharts
