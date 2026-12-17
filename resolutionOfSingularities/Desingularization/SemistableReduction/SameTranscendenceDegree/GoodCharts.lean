import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SameTranscendenceDegree.ChartTransfer
import Desingularization.SemistableReduction.ChartsOfValuations.ChartPredicates
import Desingularization.SemistableReduction.AbhyankarInequality.ValuationExtensionProperties
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.GoodCharts
open Desingularization.SemistableReduction.LocalMonomialization

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def CoeffsMem (l : IntermediateField k Ω) (ψ : Polynomial Ω) : Prop := ∀ i, ψ.coeff i ∈ l

def IsAdmissibleState (l : IntermediateField k Ω) (U : Ω) : Prop :=
  Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict w l) ∧ Transcendental l U ∧ SameRatRankResTrdeg w l (l ⊔ k⟮U⟯) ∧
    (w U < 1 ∨ (w U = 1 ∧ ∀ c ∈ l, 1 ≤ w (U - c)))

def IsGoodChart {K : IntermediateField k Ω} (C : MonomialChart w K) (A : Subalgebra k Ω) (U : Ω) (Ψ : Finset Ω)
    (ψ : Polynomial Ω) : Prop :=
  C.HasMonomialDenominatorsOver (A ⊔ Algebra.adjoin k {U}) ∧ (∀ a ∈ Ψ, C.IsAdaptedMonomial a) ∧ C.IsMonomial (ψ.eval U) ∧
    (w U < 1 → ∃ β, C.IsMonomial β ∧ w β = w U ∧ U / β ∈ C.R)

def ExistsGoodChartWith (l : IntermediateField k Ω) (U : Ω) (ψ : Polynomial Ω)
    (P : ∀ K : IntermediateField k Ω, MonomialChart w K → Prop) : Prop :=
  ∀ K, K = l ⊔ k⟮U⟯ → ∀ A, IsAffineModel w l A → ∀ Ψ : Finset Ω, (∀ a ∈ Ψ, a ∈ l ∧ a ≠ 0) →
    ∃ C : MonomialChart w K, IsGoodChart w C A U Ψ ψ ∧ P K C

def IsSmallIntegralAt (l : IntermediateField k Ω) (U : Ω) (h : Polynomial Ω) : Prop :=
  (∀ i, h.coeff i ∈ l ∧ w (h.coeff i) ≤ 1) ∧ w (h.eval U) < 1

def MemMonomialMultiple {K : IntermediateField k Ω} (C : MonomialChart w K) (f : Ω) (ρ : ℝ≥0) : Prop :=
  ∃ β, C.IsMonomial β ∧ w β < ρ ∧ f / β ∈ C.R

def ExistsGoodChart (l : IntermediateField k Ω) (U : Ω) (ψ : Polynomial Ω) : Prop := ExistsGoodChartWith w l U ψ fun _ _ => True

def ExistsGoodChartSmall (l : IntermediateField k Ω) (U : Ω) (ψ : Polynomial Ω) : Prop :=
  ∀ h, IsSmallIntegralAt w l U h → ExistsGoodChartWith w l U ψ fun _ C => C.IsMultipleOfFullMonomial (h.eval U)

def ExistsGoodChartMemMultiple (l : IntermediateField k Ω) (U : Ω) (ψ : Polynomial Ω) (f : Ω) (ρ : ℝ≥0) : Prop :=
  ExistsGoodChartWith w l U ψ fun _ C => MemMonomialMultiple w C f ρ

def ExistsGoodChartMemMultipleSmall (l : IntermediateField k Ω) (U : Ω) (ψ : Polynomial Ω) (f : Ω) (ρ : ℝ≥0) : Prop :=
  ∀ h, IsSmallIntegralAt w l U h → ExistsGoodChartWith w l U ψ fun _ C => MemMonomialMultiple w C f ρ ∧ C.IsMultipleOfFullMonomial (h.eval U)

def IsMinimalPowApprox (p : ℕ) (l : IntermediateField k Ω) (U a : Ω) (j : ℕ) (ρ : ℝ≥0) : Prop :=
  a ∈ l ∧ w (U ^ p ^ j - a) < ρ ^ p ^ j ∧ ∀ i < j, ∀ b ∈ l, ρ ^ p ^ i ≤ w (U ^ p ^ i - b)

def IsIsolatedSimpleRoot (f : Polynomial Ω) (a : Ω) (ρ : ℝ≥0) : Prop :=
  f.eval a = 0 ∧ (derivative f).eval a ≠ 0 ∧
    ∀ i, 2 ≤ i → w ((hasseDeriv i f).eval a) * ρ ^ (i - 1) ≤ w ((derivative f).eval a)

noncomputable def henselizationField (l : IntermediateField k Ω) : IntermediateField k Ω := adjoin k (Desingularization.henselization w l)

noncomputable def rootDegreeSum (l : IntermediateField k Ω) (ψ : Polynomial Ω) : ℕ :=
  (ψ.roots.map fun τ => (minpoly (henselizationField w l) τ).natDegree).sum

def IsTopDominantIndex (r : ℝ≥0) (F : PowerSeries Ω) (n : ℕ) (γ : ℝ≥0) : Prop :=
  w (PowerSeries.coeff n F) * r ^ n = γ ∧ (∀ i, w (PowerSeries.coeff i F) * r ^ i ≤ γ) ∧
    ∀ i, n < i → w (PowerSeries.coeff i F) * r ^ i < γ

noncomputable def rootCount (ψ : Polynomial Ω) (P : Ω → Prop) : ℕ := by
  classical exact Multiset.card (ψ.roots.filter P)

end

variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) (p : ℕ)

def ExistsGoodChartSmallForSameTrdeg (l : IntermediateField k Ω) (Q : Ω → ℕ → Prop) : Prop :=
  ∀ (l' : IntermediateField k Ω) (U' : Ω) (ψ' : Polynomial Ω), Algebra.trdeg k l' = Algebra.trdeg k l →
    IsAdmissibleState w l' U' → ψ' ≠ 0 → CoeffsMem l' ψ' → Q U' (potential w l' U' ψ') → ExistsGoodChartSmall w l' U' ψ'

def GoodChartOfPotentialZero : Prop :=
  ∀ (l : IntermediateField k Ω) (U : Ω) (ψ : Polynomial Ω), HasLocalMonomialization w l → IsAdmissibleState w l U → ψ ≠ 0 → CoeffsMem l ψ →
    w U < 1 → potential w l U ψ = 0 → ExistsGoodChart w l U ψ

def MultipleChartOfValueOutsideGroup : Prop :=
  ∀ (l : IntermediateField k Ω) (U a : Ω) (j : ℕ) (ψ : Polynomial Ω), HasLocalMonomialization w l → IsAdmissibleState w l U → ψ ≠ 0 →
    CoeffsMem l ψ → 0 < j → IsMinimalPowApprox w p l U a j (infDist w U l) → (∃ c ∈ l, ∀ b ∈ l, w b ≠ w (U - c)) →
    ExistsGoodChartSmallForSameTrdeg k Ω w l (fun _ d => p * d ≤ potential w l U ψ) →
    ExistsGoodChartMemMultiple w l U ψ (U ^ p ^ j - a) (infDist w U l ^ p ^ j)

def MultipleChartOfSameValueGroup : Prop :=
  ∀ (l : IntermediateField k Ω) (U a : Ω) (j : ℕ) (ψ : Polynomial Ω), HasLocalMonomialization w l → IsAdmissibleState w l U → ψ ≠ 0 →
    CoeffsMem l ψ → 0 < j → IsMinimalPowApprox w p l U a j (infDist w U l) → (∀ c ∈ l, ∃ b ∈ l, w b = w (U - c)) →
    ExistsGoodChartSmallForSameTrdeg k Ω w l (fun U' d => w U' < 1 ∧ p * d ≤ potential w l U ψ) →
    ExistsGoodChartMemMultiple w l U ψ (U ^ p ^ j - a) (infDist w U l ^ p ^ j)

def SmallFactorAndRecentring : Prop :=
  ∀ (l : IntermediateField k Ω) (U : Ω) (ψ : Polynomial Ω),
    (w U < 1 → ExistsGoodChart w l U ψ → ExistsGoodChartSmall w l U ψ) ∧
    (∀ (a : Ω) (j : ℕ) (ρ : ℝ≥0), ρ ≤ 1 → IsMinimalPowApprox w p l U a j ρ →
      (w U < 1 ∨ (w U = 1 ∧ ρ = 1)) →
      ExistsGoodChartMemMultiple w l U ψ (U ^ p ^ j - a) (ρ ^ p ^ j) → ExistsGoodChartMemMultipleSmall w l U ψ (U ^ p ^ j - a) (ρ ^ p ^ j)) ∧
    (∀ (a : Ω) (ρ : ℝ≥0), a ∈ l → w (U - a) < ρ → ρ ≤ w U → w U ≤ 1 →
      ExistsGoodChart w l (U - a) (taylor a ψ) → ExistsGoodChartMemMultiple w l U ψ (U - a) ρ)

def ExistsFarRootApprox : Prop :=
  ∀ (l : IntermediateField k Ω) (U τ : Ω), IsIntegral l τ → w (U - τ) < infDist w U l →
    ∃ (j : ℕ) (a : Ω) (f : Polynomial Ω), CoeffsMem l f ∧ IsIsolatedSimpleRoot w f a (infDist w U l ^ p ^ j) ∧
      IsMinimalPowApprox w p (l ⊔ k⟮a⟯) U a j (infDist w U l) ∧
      ∀ τ', IsIntegral l τ' → w (U - τ') < infDist w U l → a ∈ henselizationField w l ⊔ k⟮τ'⟯

def DescentFromAdjoin : Prop :=
  ∀ (l : IntermediateField k Ω) (U a : Ω) (q : ℕ) (ρ : ℝ≥0) (f ψ : Polynomial Ω), HasLocalMonomialization w l → IsAdmissibleState w l U →
    CoeffsMem l ψ → CoeffsMem l f → ρ ≤ 1 → IsIsolatedSimpleRoot w f a ρ → w (U ^ q - a) < ρ →
    ExistsGoodChartMemMultipleSmall w (l ⊔ k⟮a⟯) U ψ (U ^ q - a) ρ → ExistsGoodChartSmall w l U ψ

def PotentialProgress : Prop :=
  ∀ (l : IntermediateField k Ω) (U : Ω), IsAdmissibleState w l U →
    (∀ τ, IsIntegral l τ → w (U - τ) ≤ infDist w U l → ∃ τ', IsIntegral l τ' ∧ w (U - τ') < infDist w U l) ∧
    ∀ a, IsIntegral l a → Algebra.trdeg k (l ⊔ k⟮a⟯ : IntermediateField k Ω) = Algebra.trdeg k l ∧
      Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict w (l ⊔ k⟮a⟯)) ∧
      (infDist w U l ≤ infDist w U (l ⊔ k⟮a⟯) → IsAdmissibleState w (l ⊔ k⟮a⟯) U ∧ infDist w U (l ⊔ k⟮a⟯) = infDist w U l) ∧
      (w (U - a) < 1 → IsAdmissibleState w (l ⊔ k⟮a⟯) (U - a)) ∧
      ∀ ψ : Polynomial Ω, ψ ≠ 0 → CoeffsMem l ψ → potential w (l ⊔ k⟮a⟯) U ψ ≤ potential w l U ψ ∧
        potential w (l ⊔ k⟮a⟯) (U - a) (taylor a ψ) = potential w (l ⊔ k⟮a⟯) U ψ ∧
        (w (U - a) < infDist w U l →
          (∀ τ', IsIntegral l τ' → w (U - τ') < infDist w U l → a ∈ henselizationField w l ⊔ k⟮τ'⟯) →
          0 < potential w (l ⊔ k⟮a⟯) U ψ → rootDegreeSum w (l ⊔ k⟮a⟯) (taylor a ψ) < rootDegreeSum w l ψ)

def ExistsGoodChartSmallForAllStates : Prop :=
  ∀ (l : IntermediateField k Ω) (U : Ω) (ψ : Polynomial Ω), LocalMonomializationSameTrdeg k Ω w l → IsAdmissibleState w l U → ψ ≠ 0 →
    CoeffsMem l ψ → ExistsGoodChartSmall w l U ψ

end Desingularization.SemistableReduction.GoodCharts
