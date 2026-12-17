import Desingularization.FunctorialResolution.BlowupChartFiniteness.BoundedSetLocalizes
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.BlowupChartFiniteness

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.ChainConstruction Desingularization.FunctorialResolution.ValuativeIdealBounds Desingularization.FunctorialResolution.FormalTubes.HahnNorm Desingularization.FunctorialResolution.ValuativeIdealOverlaps

noncomputable section

def GeneratorChartFG : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (A K : Type u)
    [CommRing A] [Algebra k A] [CommRing K] [Algebra A K] [IsLocalization (nonZeroDivisors A) K],
    Algebra.FiniteType k A → IsReduced A → ∀ (𝔠 IS : Ideal A) (Q : BigradedData A K) (q m : ℕ) [IsDomain (powerSubalgebra k Q.baseIdeal q)]
    (S : JetSetup k A K Q q m) (T6 : S.TubeCover) (hρ : IsRepresentation S.ρ) (F : Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2)) (ι Λ : Type)
    [Fintype ι] [Fintype Λ] (Ach : ι → Subalgebra k S.AmbientFunctionField) (ci cj : Λ → ι)
    (hh : Λ → Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (k₀ d : ℕ) (s : Finset ℕ) (e : ℕ → K),
    IsReesData Q 𝔠 IS → IsDimensionDecomposition k Q s e → ArcsLiftToCharts.{u} → JetCoverConditions S T6 hρ F Ach ci cj hh J k₀ d →
    ∀ (mc : ℕ) (cc : Fin mc → A), Ideal.span (Set.range cc) = 𝔠 * (𝔠 * IS) → (∀ i, cc i ∈ nonZeroDivisors A) →
    ∀ (c c' : A) (hc : algebraMap A K c ∈ Q.piece (0 + 1, 0)) (hc' : algebraMap A K c' ∈ Q.piece (0, 0 + 1)), c ∈ 𝔠 →
      c' ∈ 𝔠 * IS → ∀ (hnz : c * c' ∈ nonZeroDivisors A)
      (ρ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c') →+* Q.Chart hc hc'), IsInvariantChartEmbedding Q 𝔠 IS c c' hc hc' ρ →
      ∀ g ∈ Ideal.comap ρ (weightedFittingIdeal k Q hc hc' s e),
        awayToFraction (c * c') hnz (g : Localization.Away (algebraMap A K (c * c'))) ∈ nonZeroDivisors K →
        (normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g).FG

end

theorem boundedSetLocalizesOnGeneratorChart_of (hAtt : Desingularization.FunctorialResolution.ValuativeIdealBounds.BoundAttainedOnGeneratorChart.{u}) (hLift : PointLiftsFromGeneratorChart.{u}) (hFG : GeneratorChartFG.{u}) : BoundedSetLocalizesOnGeneratorChart.{u} := by
  unfold BoundedSetLocalizesOnGeneratorChart
  intro k _ _ _ p _ _ A K _ _ _ _ _ hft hred 𝔠 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d s e hR hD hArc hP
    mc cc hspan hcc c c' hc hc' h𝔠 hIS hnz ρ hρe g hgI hgK x hx hxK
  have hbase : Q.baseIdeal = IS := by
    unfold IsReesData at hR
    exact hR.1
  have hIS' : c' ∈ IS := (Submodule.mul_le.mpr fun a _ b hb => IS.mul_mem_left a hb) hIS
  have hcc' : c * c' ∈ IS := IS.mul_mem_left c hIS'
  have hT := ratio_mem_generatorChart (k := k) (Q := Q) (s := s) (e := e) (hc := hc) (hc' := hc') (hnz := hnz)
    (ρ := ρ) (g := g) hspan hIS
  refine boundedSet_localizes_on_generatorChart_of_attainment (s₀ := (c * c') ^ (k₀ * d + 1)) hft hP
    (normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g)
    (blowupChart_integrallyClosed _ _ _)
    (hFG k p A K hft hred 𝔠 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hD hArc hP mc cc hspan hcc c c' hc hc'
      h𝔠 hIS hnz ρ hρe g hgI hgK)
    ?_ (pow_mem hnz _) hT ?_ ?_ ?_ hx hxK
  · rw [hbase, pow_succ]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hcc' _)
  · rw [hbase]
    exact ratio_mem_span_second_ideal hspan hIS
  · intro κ _ _ hκ P t P₀ hgood hover
    exact hAtt k p A K hft hred 𝔠 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hD hArc hP mc cc hspan hcc c c' hc hc'
      h𝔠 hIS hnz ρ hρe g hgI hgK κ hκ P t P₀ hgood hover
  · intro κ _ _ hκ η hk hη hnorm
    have hη' : η ⟨algebraMap A K (c * c'), Subalgebra.algebraMap_mem _ _⟩ ≠ 0 := by
      intro h0
      apply hη
      have hpow : (⟨algebraMap A K ((c * c') ^ (k₀ * d + 1)), Subalgebra.algebraMap_mem _ _⟩ :
          normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g) =
          ⟨algebraMap A K (c * c'), Subalgebra.algebraMap_mem _ _⟩ ^ (k₀ * d + 1) := by
        apply Subtype.ext
        simp [map_pow]
      rw [hpow, map_pow, h0, zero_pow (Nat.succ_ne_zero _)]
    exact hLift k p A K hft hred 𝔠 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hD hArc hP mc cc hspan hcc c c' hc
      hc' h𝔠 hIS hnz ρ hρe g hgI hgK κ hκ η hk hη' hT hnorm

end Desingularization.FunctorialResolution.BlowupChartFiniteness
