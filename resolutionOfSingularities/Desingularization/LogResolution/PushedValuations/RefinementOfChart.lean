import Desingularization.LogResolution.PushedValuations.AdjoinTupleEqualizer
import Desingularization.LogResolution.PushedValuations.RequiredChartElements
import Desingularization.LogResolution.PushedValuations.ComapSupAdjoin
import Desingularization.LogResolution.StableChartRefinement.GaussExtensionOfAdjoinTuple
import Desingularization.LogResolution.StableChartRefinement.FieldRangeEquiv
import Desingularization.LogResolution.StableChartRefinement.AlgebraicIndependentAppend
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedRefinement
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
namespace GaussGroundField
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem isAdaptedMonomial_cast_iff {L L' : IntermediateField k Ω} (h : L = L') (C : ValuationChart (normValuation Ω) L) (ψ : Ω) :
    (h ▸ C).IsAdaptedMonomial ψ ↔ C.IsAdaptedMonomial ψ := by
  subst h
  exact Iff.rfl

theorem mapsCenterToHenselization_cast_iff {L L' : IntermediateField k Ω} (h : L = L') (C : ValuationChart (normValuation Ω) L) {N : ℕ} (a : Fin N → Ω)
    (g : Ω ≃ₐ[k] Ω) : MapsCenterToHenselization κg (h ▸ C) a g ↔ MapsCenterToHenselization κg C a g := by
  subst h
  exact Iff.rfl

variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

noncomputable def mkOfChart (Y : PushedValuationWithFamilies X) {m : ℕ} (bZ : Fin m → Ω) (rZ : Fin m → ℝ≥0) (hr : ∀ i, 0 < rZ i ∧ rZ i < 1)
    (hG : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange).val bZ rZ)
    (Qb : adjoinTuple (adjoinTuple K ![Y.u]) bZ →ₐ[k] Ω)
    (hQ : ∀ (f : adjoinTuple K ![Y.u]) (f' : adjoinTuple (adjoinTuple K ![Y.u]) bZ), (f : Ω) = f' → Qb f' = Y.Q f)
    (hQb : ∀ i (f' : adjoinTuple (adjoinTuple K ![Y.u]) bZ), (f' : Ω) = bZ i → Qb f' = bZ i)
    (A : Subalgebra k Ω) (hA : IsAffineModel κg (normValuation Ω) K A ∧ (X.C₁.R : Set Ω) = centerLocalization (normValuation Ω) A)
    {L' : IntermediateField k Ω} (hF : L' = Qb.fieldRange) (C : ValuationChart (normValuation Ω) L')
    (den : C.HasMonomialDenominators (((A ⊔ Algebra.adjoin k (insert Y.u (Set.range bZ))).comap (adjoinTuple (adjoinTuple K ![Y.u]) bZ).val).map Qb))
    (mono : C.IsMonomial Y.u ∧ ∀ i, C.IsMonomial (bZ i))
    (above : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) bZ, (f : Ω) ∈ X.C₃.R → Qb f ∈ C.R ∧ (‖(f : Ω)‖ < 1 → C.IsMultipleOfFullMonomial (Qb f)) ∧
      (X.C₃.IsMonomial (f : Ω) → C.IsMonomial (Qb f)))
    (nu : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) bZ, (f : Ω) = ((X.ν₃ : K) : Ω) / Y.u → C.IsMultipleOfFullMonomial (Qb f)) : GaussExtension Y where
  m := m
  b := bZ
  r := rZ
  r_mem := hr
  gauss := hG
  Qb := Qb
  Qb_Q := hQ
  Qb_b := hQb
  A₁ := A
  hA₁ := hA
  R₁ := hF ▸ C
  den := by subst hF; exact den
  mono := by subst hF; exact mono
  above := by subst hF; exact above
  nu := by subst hF; exact nu

end GaussGroundField
end Desingularization.LogResolution.PushedBall.PushedRefinement
