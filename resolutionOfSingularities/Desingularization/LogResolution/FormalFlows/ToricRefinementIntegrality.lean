import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FormalFlows.ChartOfEq
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace PushedRefinement
namespace ScaledCoefficients

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem scaledCoeffsIntegral_of_reflTransGen_isToricRefinement (hTA : RingConditionsOfTightTranslation k Ω) (hCK : ToricRefinementPreservesChart k Ω) [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω]
    (hB : IsLargeHahnField k Ω) (K : IntermediateField k Ω) (A : FormalFlow K) (N : ℕ) (a : Fin N → Ω) (z : Ω) (jp : Fin N)
    (Φ : AutomorphismFamily κg K a) {s : ℕ} (u : Fin s → Ω) (r : Fin s → ℝ≥0) (C₀ C : ValuationChart (normValuation Ω) (adjoinTuple K u))
    (Φ' : AutomorphismFamily κg (adjoinTuple K u) a) (hch : Relation.ReflTransGen IsToricRefinement C₀ C)
    (hAG : A.IsAffineOver κg) (hV : IsValuedFunctionFieldOverGround κg K) (hF : IsFull (normValuation Ω) K)
    (hGa : IsGaussTuple (normValuation Ω) K.val a 1) (hr : ∀ i, 0 < r i ∧ r i ≤ 1) (hGu : IsGaussTuple (normValuation Ω) (adjoinTuple K a).val u r)
    (hAx : IsFlowFamily A z jp Φ) (hz : ‖z‖₊ = A.radius) (hfix : ∃ f : K, (f : Ω) = z ∧ A.τ f = PowerSeries.C f)
    (hzS : C₀.IsAdaptedMonomial z)
    (hW : ∃ (f : K) (e : ℕ), 0 < e ∧ (f : Ω) ≠ 0 ∧ ‖A.coeff e f‖₊ * A.radius ^ e = ‖(f : Ω)‖₊ ∧ C₀.IsMonomial (f : Ω) ∧
      C₀.IsMonomial (A.coeff e f))
    (hhens : ∀ f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a), Φ'.g f = Φ.g f) (hΦu : ∀ i, Φ'.g (u i) = u i)
    (hst : IsStableAt κg C₀ a Φ'.g)
    (hden : ∀ B : Subalgebra k Ω, IsAffineModel κg (normValuation Ω) K B → (A.Sg : Set Ω) = centerLocalization (normValuation Ω) B →
      C₀.HasMonomialDenominators (B ⊔ Algebra.adjoin k (Set.range u)))
    (hu : ∀ i, C₀.IsAdaptedMonomial (u i)) (hz1 : ‖z‖₊ < 1) :
    ∀ A' : FormalFlow (adjoinTuple K u), A.IsExtensionTo le_sup_left (Set.range u) A' →
      ScaledCoeffsIntegral A' C z ∧ (‖z‖₊ < A.cap → ExistsScaledCoeffUnit A' C z) := by
  intro A' hA'
  have h1 := hTA κg hB K A N a z jp Φ u r C₀ Φ' hAG hV hF hGa hr hGu hAx hz hfix hzS hW hhens hΦu hst hden hu A' hA'
  have hzR : z ∈ C₀.R := hzS.2.1 hz1.le
  have hz1' : ‖z‖ < 1 := by
    have : (‖z‖₊ : ℝ) < 1 := by exact_mod_cast hz1
    simpa using this
  have h2 := (hCK κg (fun c hc => by simpa using hB.triv c hc) _ C₀ C hch).2.2.2 A' z hzR hz1' h1.1
  exact ⟨h2.1, fun hc => h2.2 (h1.2 hc)⟩

theorem exists_reflTransGen_isToricRefinement_scaledCoeffsIntegral (hTo : ExistsToricRefinementRingConditions k Ω) [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω] (hB : IsLargeHahnField k Ω)
    (F : IntermediateField k Ω) (R₀ : ValuationChart (normValuation Ω) F) (m : ℕ) (Ax : Fin m → FormalFlow F) (zz : Fin m → Ω)
    (Zs : Set Ω) (β : Fin m → Prop) (hAG : ∀ i, (Ax i).IsAffineOver κg)
    (hSg : ∀ i, ((Ax i).Sg : Set Ω) ⊆ R₀.R)
    (hz : ∀ i, R₀.IsAdaptedMonomial (zz i)) (hz0 : ∀ i, zz i ≠ 0) (hz1 : ∀ i, ‖zz i‖₊ < 1)
    (hA₀ : ∀ i, ∃ A₀ : Subalgebra k Ω, IsAffineModel κg (normValuation Ω) F A₀ ∧ (A₀ : Set Ω) ⊆ (Ax i).Sg ∧ R₀.HasMonomialDenominators A₀)
    (hfix : ∀ i, ∀ y ∈ Zs, ∃ f : F, (f : Ω) = y ∧ (Ax i).τ f = PowerSeries.C f ∧ y ∈ R₀.R)
    (hM : ∀ i, ∀ zR : R₀.R, (zR : Ω) = zz i →
      (∀ π, IsInUnitBall (normValuation Ω) R₀.R R₀.x π → ∀ c : Ω, ‖c‖ < 1 →
        ∃ π', IsInUnitBall (normValuation Ω) R₀.R R₀.x π' ∧ IsFlowTranslate k Ω (Ax i) zR c Zs π π') ∧
      (β i → ∃ S : Finset Ω, (∀ s ∈ S, ‖s‖ ≤ 1) ∧
        ∀ π, IsInUnitBall (normValuation Ω) R₀.R R₀.x π → ∀ c : Ω, ‖c‖ = 1 → (∀ s ∈ S, ‖c - s‖ = 1) →
          ¬ ∃ π', IsInUnitBall (normValuation Ω) R₀.R R₀.x π' ∧ IsFlowTranslate k Ω (Ax i) zR c Zs π π')) :
    ∃ C' : ValuationChart (normValuation Ω) F, Relation.ReflTransGen IsToricRefinement R₀ C' ∧
      ∀ i, ScaledCoeffsIntegral (Ax i) C' (zz i) ∧ (β i → ExistsScaledCoeffUnit (Ax i) C' (zz i)) := by
  classical
  refine hTo κg hB F R₀ m Ax zz Zs β hAG hSg (fun i => ⟨(hz i).2.1 (hz1 i).le, hz0 i, ?_, (hz i).1⟩) hA₀ hfix
    (fun i zR hzR => (hM i zR hzR).1) (fun i hβ => ?_)
  · have : (‖zz i‖₊ : ℝ) < 1 := by exact_mod_cast hz1 i
    simpa using this
  · obtain ⟨S, hS1, hS⟩ := (hM i ⟨zz i, (hz i).2.1 (hz1 i).le⟩ rfl).2 hβ
    refine ⟨S, hS1, fun zR hzR π hπ c hc hcS => ?_⟩
    have : zR = ⟨zz i, (hz i).2.1 (hz1 i).le⟩ := Subtype.ext hzR
    subst this
    exact hS π hπ c hc hcS

end ScaledCoefficients
end PushedRefinement
end Desingularization.LogResolution.PushedBall
