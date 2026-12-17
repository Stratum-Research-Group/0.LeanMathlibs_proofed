import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FormalFlows.ChartOfEq
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace PushedInductionDatum
namespace ScaledCoefficientCharts

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem scaledCoeffsInChart_of_extendsTo_of_tightTranslation (hTA : TightTranslationRingConditions k Ω) (hCK : PreservedByToricRefinements k Ω) [Desingularization.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω]
    (hB : LargeField k Ω) (K : IntermediateField k Ω) (A : FormalFlow K) (N : ℕ) (a : Fin N → Ω) (z : Ω) (jp : Fin N)
    (Φ : IsometricFamily K a) {s : ℕ} (u : Fin s → Ω) (r : Fin s → ℝ≥0) (C₀ C : MonomialChart (normValuation Ω) (adjoinTuple K u))
    (Φ' : IsometricFamily (adjoinTuple K u) a) (hch : Relation.ReflTransGen IsToricRefinement C₀ C)
    (hGa : IsGaussTuple (normValuation Ω) K.val a 1) (hr : ∀ i, 0 < r i ∧ r i ≤ 1) (hGu : IsGaussTuple (normValuation Ω) (adjoinTuple K a).val u r)
    (hAx : IsFormalFlowFamily A z jp Φ) (hz : ‖z‖₊ = A.radius) (hfix : ∃ f : K, (f : Ω) = z ∧ A.τ f = PowerSeries.C f)
    (hzS : C₀.IsAdaptedMonomial z)
    (hW : ∃ (f : K) (e : ℕ), 0 < e ∧ (f : Ω) ≠ 0 ∧ ‖A.coeff e f‖₊ * A.radius ^ e = ‖(f : Ω)‖₊ ∧ C₀.IsMonomial (f : Ω) ∧
      C₀.IsMonomial (A.coeff e f))
    (hhens : ∀ f ∈ Desingularization.henselization (normValuation Ω) (adjoinTuple K a), Φ'.g f = Φ.g f) (hΦu : ∀ i, Φ'.g (u i) = u i)
    (hst : StableAt C₀ a Φ'.g)
    (hden : ∀ B : Subalgebra k Ω, IsAffineModel (normValuation Ω) K B → (A.Sg : Set Ω) = localizationSetAtCenter (normValuation Ω) B →
      C₀.HasMonomialDenominatorsOver (B ⊔ Algebra.adjoin k (Set.range u)))
    (hu : ∀ i, C₀.IsAdaptedMonomial (u i)) (hz1 : ‖z‖₊ < 1) :
    ∀ A' : FormalFlow (adjoinTuple K u), A.ExtendsTo le_sup_left (Set.range u) A' →
      ScaledCoeffsInChart A' C z ∧ (‖z‖₊ < A.cap → HasUnitScaledCoeff A' C z) := by
  intro A' hA'
  have h1 := hTA hB K A N a z jp Φ u r C₀ Φ' hGa hr hGu hAx hz hfix hzS hW hhens hΦu hst hden hu A' hA'
  have hzR : z ∈ C₀.R := hzS.2.1 hz1.le
  have hz1' : ‖z‖ < 1 := by
    have : (‖z‖₊ : ℝ) < 1 := by exact_mod_cast hz1
    simpa using this
  have h2 := (hCK (fun c hc => by simpa using hB.triv c hc) _ C₀ C hch).2.2.2 A' z hzR hz1' h1.1
  exact ⟨h2.1, fun hc => h2.2 (h1.2 hc)⟩

theorem exists_isToricRefinement_scaledCoeffsInChart (hTo : ExistsToricRefinementForAxes k Ω) [Desingularization.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω] (hB : LargeField k Ω)
    (F : IntermediateField k Ω) (R₀ : MonomialChart (normValuation Ω) F) (m : ℕ) (Ax : Fin m → FormalFlow F) (zz : Fin m → Ω)
    (Zs : Set Ω) (β : Fin m → Prop)
    (hSg : ∀ i, ((Ax i).Sg : Set Ω) ⊆ R₀.R)
    (hz : ∀ i, R₀.IsAdaptedMonomial (zz i)) (hz0 : ∀ i, zz i ≠ 0) (hz1 : ∀ i, ‖zz i‖₊ < 1)
    (hA₀ : ∀ i, ∃ A₀ : Subalgebra k Ω, IsAffineModel (normValuation Ω) F A₀ ∧ (A₀ : Set Ω) ⊆ (Ax i).Sg ∧ R₀.HasMonomialDenominatorsOver A₀)
    (hfix : ∀ i, ∀ y ∈ Zs, ∃ f : F, (f : Ω) = y ∧ (Ax i).τ f = PowerSeries.C f ∧ y ∈ R₀.R)
    (hM : ∀ i, ∀ zR : R₀.R, (zR : Ω) = zz i →
      (∀ π, InUnitBall (normValuation Ω) R₀.R R₀.x π → ∀ c : Ω, ‖c‖ < 1 →
        ∃ π', InUnitBall (normValuation Ω) R₀.R R₀.x π' ∧ IsFlowTranslate k Ω (Ax i) zR c Zs π π') ∧
      (β i → ∃ S : Finset Ω, (∀ s ∈ S, ‖s‖ ≤ 1) ∧
        ∀ π, InUnitBall (normValuation Ω) R₀.R R₀.x π → ∀ c : Ω, ‖c‖ = 1 → (∀ s ∈ S, ‖c - s‖ = 1) →
          ¬ ∃ π', InUnitBall (normValuation Ω) R₀.R R₀.x π' ∧ IsFlowTranslate k Ω (Ax i) zR c Zs π π')) :
    ∃ C' : MonomialChart (normValuation Ω) F, Relation.ReflTransGen IsToricRefinement R₀ C' ∧
      ∀ i, ScaledCoeffsInChart (Ax i) C' (zz i) ∧ (β i → HasUnitScaledCoeff (Ax i) C' (zz i)) := by
  classical
  refine hTo hB F R₀ m Ax zz Zs β hSg (fun i => ⟨(hz i).2.1 (hz1 i).le, hz0 i, ?_, (hz i).1⟩) hA₀ hfix
    (fun i zR hzR => (hM i zR hzR).1) (fun i hβ => ?_)
  · have : (‖zz i‖₊ : ℝ) < 1 := by exact_mod_cast hz1 i
    simpa using this
  · obtain ⟨S, hS1, hS⟩ := (hM i ⟨zz i, (hz i).2.1 (hz1 i).le⟩ rfl).2 hβ
    refine ⟨S, hS1, fun zR hzR π hπ c hc hcS => ?_⟩
    have : zR = ⟨zz i, (hz i).2.1 (hz1 i).le⟩ := Subtype.ext hzR
    subst this
    exact hS π hπ c hc hcS

end ScaledCoefficientCharts
end PushedInductionDatum
end Desingularization.SemistableReduction.FormalFlows
