import Desingularization.FunctorialResolution.ValuativeIdealBounds.AttainmentOnGeneratorCharts
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.ValuativeIdealBounds

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.ChainConstruction Desingularization.FunctorialResolution.FormalTubes.HahnNorm Desingularization.FunctorialResolution.ValuativeIdealBounds

noncomputable section

def LiftAndDescent : Prop :=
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
        letI : Algebra k (Q.Chart hc hc') := JetSetup.chartAlgebra hc hc'
        letI : Algebra k (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (weightedFittingIdeal k Q hc hc' s e) (ρ g)) :=
          ((algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (weightedFittingIdeal k Q hc hc' s e) (ρ g))).comp
            (algebraMap k (Q.Chart hc hc'))).toAlgebra
        let toR : Q.bigradedAlgebra →+* _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (weightedFittingIdeal k Q hc hc' s e) (ρ g) :=
          (algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (weightedFittingIdeal k Q hc hc' s e) (ρ g))).comp (algebraMap Q.bigradedAlgebra (Q.Chart hc hc'))
        let Tch : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (weightedFittingIdeal k Q hc hc' s e) (ρ g) :=
          algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (weightedFittingIdeal k Q hc hc' s e) (ρ g)) (Q.chartParameter hc hc')
      ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
        ∀ (P : Q.FibrePoint (HahnRing κ)) (t : HahnRing κ) (P₀ : normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g →+* HahnRing κ), S.IsGoodPoint P t → PointLiesOver P P₀ →
        ∃ η : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (weightedFittingIdeal k Q hc hc' s e) (ρ g) →ₐ[k] HahnRing κ, (∀ x, P.eval x = η (toR x)) ∧
          ∃ G : Finset (normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g), (∀ h ∈ G, (h : K) ∈ valuationBoundedSet S Ach J d (normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g)) ∧
            ∀ φ ∈ jetIdealSet S Ach J d toR Tch, ∃ h ∈ G, hahnNorm (η φ) ≤ hahnNorm (P₀ h)

theorem eval_chartParameter {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {Q : BigradedData A K} {κ : Type u} [Field κ]
    {c c' : K} (hc : c ∈ Q.piece (0 + 1, 0)) (hc' : c' ∈ Q.piece (0, 0 + 1)) (P : Q.FibrePoint (HahnRing κ)) {t : HahnRing κ} (hT : P.HasParameter t)
    (φ : Q.Chart hc hc' →+* HahnRing κ) (hφ : ∀ x, P.eval x = φ (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') x)) :
    φ (Q.chartParameter hc hc') = t := by
  have key : P.eval (Q.generator hc) * P.eval (Q.generator hc') *
      φ (IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc')) = 1 := by
    rw [hφ, hφ, ← map_mul φ, ← map_mul φ, ← map_mul (algebraMap Q.bigradedAlgebra (Q.Chart hc hc')),
      IsLocalization.Away.mul_invSelf, map_one]
  rw [BigradedData.chartParameter.eq_1, map_mul φ, ← hφ, map_mul, hT 0 0 c' hc']
  linear_combination t * key

theorem boundAttainedOnGeneratorChart_of_liftAndDescent (hF : NormalizedChartRegularity.{u}) (hL : LiftAndDescent.{u}) : BoundAttainedOnGeneratorChart.{u} := by
  intro k _ _ _ p _ _ A K _ _ _ _ _ hfin hred 𝔠 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d s e hR hD hArc hJC mc cc
    hspan hcc c c' hc hc' h𝔠 hIS hnz ρ hρi g hg hgnz κ _ _ hκ P t P₀ hG hO
  letI : Algebra k (Q.Chart hc hc') := JetSetup.chartAlgebra hc hc'
  letI : Algebra k (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (weightedFittingIdeal k Q hc hc' s e) (ρ g)) :=
    ((algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (weightedFittingIdeal k Q hc hc' s e) (ρ g))).comp
      (algebraMap k (Q.Chart hc hc'))).toAlgebra
  obtain ⟨η, hη, G, hGb, hGφ⟩ := hL k p A K hfin hred 𝔠 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hD hArc hJC mc cc
    hspan hcc c c' hc hc' h𝔠 hIS hnz ρ hρi g hg hgnz κ hκ P t P₀ hG hO
  have hTt : η (algebraMap (Q.Chart hc hc') _ (Q.chartParameter hc hc')) = t := by
    have h0 := eval_chartParameter hc hc' P hG.2.1 (η.toRingHom.comp (algebraMap (Q.Chart hc hc')
      (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (weightedFittingIdeal k Q hc hc' s e) (ρ g)))) (fun x => hη x)
    exact h0
  obtain ⟨i₀, y, hy, hnorm⟩ := (hF k p A K hfin hred 𝔠 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hD hArc hJC mc cc
    hspan hcc c c' hc hc' h𝔠 hIS ρ hρi g hg).2 κ hκ η (by rw [hTt]; exact hG.2.2.2.1) (by rw [hTt]; exact hG.2.2.2.2) P hη
  refine ⟨i₀, y, fun v hv => by rw [hy v hv, hTt], ?_⟩
  rw [← hnorm, setNorm.eq_1]
  by_cases hGne : G.Nonempty
  · obtain ⟨h, hhG, hmax⟩ := G.exists_max_image (fun h => hahnNorm (P₀ h)) hGne
    refine ⟨h, hGb h hhG, Real.sSup_le ?_ (hahnNorm_nonneg _)⟩
    rintro _ ⟨φ, hφ, rfl⟩
    obtain ⟨h', hh', hle⟩ := hGφ φ hφ
    exact hle.trans (hmax h' hh')
  · refine ⟨0, ⟨zero_mem _, fun κ' _ _ _ P' t' P₀' _ _ i' y' _ => ?_⟩, Real.sSup_le ?_ (hahnNorm_nonneg _)⟩
    · show hahnNorm (P₀' 0) ≤ _
      rw [map_zero, hahnNorm_zero]
      refine pow_nonneg ?_ d
      rw [setNorm.eq_1]
      exact Real.sSup_nonneg (by rintro _ ⟨a, -, rfl⟩; exact hahnNorm_nonneg _)
    · rintro _ ⟨φ, hφ, rfl⟩
      obtain ⟨h', hh', -⟩ := hGφ φ hφ
      exact (hGne ⟨h', hh'⟩).elim

end

end Desingularization.FunctorialResolution.ValuativeIdealBounds
