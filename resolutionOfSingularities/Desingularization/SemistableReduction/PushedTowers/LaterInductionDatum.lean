import Desingularization.SemistableReduction.PushedTowers.EqualizerIntermediateField
import Desingularization.SemistableReduction.PushedTowers.ExtendByZero
import Desingularization.SemistableReduction.PushedTowers.SupAdjoinComap
import Desingularization.SemistableReduction.StableCharts.GaussExtensionOfFlows
import Desingularization.SemistableReduction.StableCharts.FieldRangeOfGaussTuple
import Desingularization.SemistableReduction.StableCharts.AppendSingleIndependence
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.PushedInductionDatum
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions
namespace LaterGaussExtension
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem isAdaptedMonomial_cast_iff {L L' : IntermediateField k Ω} (h : L = L') (C : MonomialChart (normValuation Ω) L) (ψ : Ω) :
    (h ▸ C).IsAdaptedMonomial ψ ↔ C.IsAdaptedMonomial ψ := by
  subst h
  exact Iff.rfl

theorem isStableInHenselization_cast_iff {L L' : IntermediateField k Ω} (h : L = L') (C : MonomialChart (normValuation Ω) L) {N : ℕ} (a : Fin N → Ω)
    (g : Ω ≃ₐ[k] Ω) : IsStableInHenselization (h ▸ C) a g ↔ IsStableInHenselization C a g := by
  subst h
  exact Iff.rfl

theorem trdeg_sup_adjoinTuple_finite {M₀ F L : IntermediateField k Ω} (hM : Algebra.trdeg k M₀ < Cardinal.aleph0)
    (hF : Algebra.EssFiniteType k F) (hL : Algebra.EssFiniteType k L) {N e : ℕ} (a : Fin N → Ω) (x : Fin e → Ω) :
    Algebra.trdeg k (M₀ ⊔ adjoinTuple (adjoinTuple F a) x ⊔ L : IntermediateField k Ω) < Cardinal.aleph0 := by
  have e1 : (M₀ ⊔ adjoinTuple (adjoinTuple F a) x : IntermediateField k Ω) = adjoinTuple (adjoinTuple (M₀ ⊔ F) a) x := by
    simp only [adjoinTuple, sup_assoc]
  rw [e1]
  refine PushedEmbedding.trdeg_sup_finite_of_fg _ L ?_ (IntermediateField.essFiniteType_iff.1 hL)
  exact ChartCast.trdeg_adjoinTuple_lt_alephZero (ChartCast.trdeg_adjoinTuple_lt_alephZero
    (PushedEmbedding.trdeg_sup_finite_of_fg M₀ F hM (IntermediateField.essFiniteType_iff.1 hF)) a) x

variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

noncomputable def mkLaterDatum (Y : PushedValuation X) {m : ℕ} (bZ : Fin m → Ω) (rZ : Fin m → ℝ≥0) (hr : ∀ i, 0 < rZ i ∧ rZ i < 1)
    (hG : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange).val bZ rZ)
    (Qb : adjoinTuple (adjoinTuple K ![Y.u]) bZ →ₐ[k] Ω)
    (hQ : ∀ (f : adjoinTuple K ![Y.u]) (f' : adjoinTuple (adjoinTuple K ![Y.u]) bZ), (f : Ω) = f' → Qb f' = Y.Q f)
    (hQb : ∀ i (f' : adjoinTuple (adjoinTuple K ![Y.u]) bZ), (f' : Ω) = bZ i → Qb f' = bZ i)
    (A : Subalgebra k Ω) (hA : IsAffineModel (normValuation Ω) K A ∧ (X.C₁.R : Set Ω) = localizationSetAtCenter (normValuation Ω) A)
    {L' : IntermediateField k Ω} (hF : L' = Qb.fieldRange) (C : MonomialChart (normValuation Ω) L')
    (den : C.HasMonomialDenominatorsOver (((A ⊔ Algebra.adjoin k (insert Y.u (Set.range bZ))).comap (adjoinTuple (adjoinTuple K ![Y.u]) bZ).val).map Qb))
    (mono : C.IsMonomial Y.u ∧ ∀ i, C.IsMonomial (bZ i))
    (above : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) bZ, (f : Ω) ∈ X.C₃.R → Qb f ∈ C.R ∧ (‖(f : Ω)‖ < 1 → C.IsMultipleOfFullMonomial (Qb f)) ∧
      (X.C₃.IsMonomial (f : Ω) → C.IsMonomial (Qb f)))
    (nu : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) bZ, (f : Ω) = ((X.ν₃ : K) : Ω) / Y.u → C.IsMultipleOfFullMonomial (Qb f)) : LaterGaussExtension Y where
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

end LaterGaussExtension
end Desingularization.SemistableReduction.FormalFlows.PushedInductionDatum
