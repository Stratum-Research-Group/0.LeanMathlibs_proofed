import Desingularization.FunctorialResolution.ValuativeIdealBounds.LiftAndDescent
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.ValuativeIdealBounds

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.ChainConstruction Desingularization.FunctorialResolution.FormalTubes.HahnNorm Desingularization.FunctorialResolution.ValuativeIdealBounds

noncomputable section

def EmbeddingRelation {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {Q : BigradedData A K} {R : Type u} [CommRing R]
    (toR : Q.bigradedAlgebra →+* R) (h : K) (r : R) : Prop :=
  ∀ (ν : ℕ × ℕ) (xa xb : K) (ha : xa ∈ Q.piece ν) (hb : xb ∈ Q.piece ν), h * xb = xa → r * toR (Q.generator hb) = toR (Q.generator ha)

def PointLiftsToChart : Prop :=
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
        ∃ η : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (weightedFittingIdeal k Q hc hc' s e) (ρ g) →ₐ[k] HahnRing κ, ∀ x, P.eval x = η (toR x)

def PsiIdealDescends : Prop :=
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
      ∃ G : Finset (normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g), (∀ h ∈ G, (h : K) ∈ valuationBoundedSet S Ach J d (normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g)) ∧
        ∀ φ ∈ jetIdealSet S Ach J d toR Tch, φ ∈ Ideal.span {r : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (weightedFittingIdeal k Q hc hc' s e) (ρ g) | ∃ h ∈ G, EmbeddingRelation toR (h : K) r}

theorem eval_of_embeddingRelation {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {Q : BigradedData A K} {κ : Type u} [Field κ]
    {R : Type u} [CommRing R] (toR : Q.bigradedAlgebra →+* R) {X : Subalgebra A K} (P : Q.FibrePoint (HahnRing κ)) (P₀ : X →+* HahnRing κ)
    (hO : PointLiesOver P P₀) (η : R →+* HahnRing κ) (hη : ∀ x, P.eval x = η (toR x)) (h : X) (r : R)
    (hr : EmbeddingRelation toR (h : K) r) : η r = P₀ h := by
  obtain ⟨ν, xa, xb, ha, hb, hrep, hne⟩ := hO.2 h
  have h1 := congrArg η (hr ν xa xb ha hb hrep)
  rw [map_mul, ← hη, ← hη, hO.1 h ν xa xb ha hb hrep hne] at h1
  exact mul_right_cancel₀ hne h1

theorem liftAndDescent_of (hLi : PointLiftsToChart.{u}) (hDe : PsiIdealDescends.{u}) : LiftAndDescent.{u} := by
  intro k _ _ _ p _ _ A K _ _ _ _ _ hft hred 𝔠 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d s e hR hD hFF hP mc cc
    hspan hnzd c c' hc hc' hc𝔠 hc'𝔠 hnz ρ hXX g hg hgn toR Tch κ _ _ hκ P t P₀ hG hO
  classical
  letI : Algebra k (Q.Chart hc hc') := JetSetup.chartAlgebra hc hc'
  letI : Algebra k (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (weightedFittingIdeal k Q hc hc' s e) (ρ g)) :=
    ((algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (weightedFittingIdeal k Q hc hc' s e) (ρ g))).comp (algebraMap k (Q.Chart hc hc'))).toAlgebra
  obtain ⟨η, hη⟩ := hLi k p A K hft hred 𝔠 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hD hFF hP mc cc
    hspan hnzd c c' hc hc' hc𝔠 hc'𝔠 hnz ρ hXX g hg hgn κ hκ P t P₀ hG hO
  obtain ⟨G, hGJ, hGs⟩ := hDe k p A K hft hred 𝔠 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hD hFF hP mc cc
    hspan hnzd c c' hc hc' hc𝔠 hc'𝔠 hnz ρ hXX g hg hgn
  refine ⟨η, hη, insert 0 G, ?_, ?_⟩
  · intro h hh'
    rcases Finset.mem_insert.1 hh' with rfl | hG'
    · refine ⟨zero_mem _, fun κ' _ _ _ P' t' P₀' _ _ i₁ y' _ => ?_⟩
      show hahnNorm (P₀' 0) ≤ _
      rw [map_zero, hahnNorm_zero]
      exact pow_nonneg (normOnSet_nonneg _ _) _
    · exact hGJ h hG'
  · intro φ hφ
    have hmem := hGs φ hφ
    clear hφ
    induction hmem using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨h, hG', hrel⟩ := hx
      refine ⟨h, Finset.mem_insert_of_mem hG', le_of_eq ?_⟩
      exact congrArg hahnNorm (eval_of_embeddingRelation _ P P₀ hO η.toRingHom hη h x hrel)
    | zero => exact ⟨0, Finset.mem_insert_self _ _, by rw [map_zero, map_zero]⟩
    | add x y _ _ hx hy =>
      obtain ⟨h₁, h₁G, hx'⟩ := hx
      obtain ⟨h₂, h₂G, hy'⟩ := hy
      rcases le_total (hahnNorm (P₀ h₁)) (hahnNorm (P₀ h₂)) with h12 | h12
      · exact ⟨h₂, h₂G, (map_add η x y ▸ hahnNorm_add_le_max _ _).trans (max_le (hx'.trans h12) hy')⟩
      · exact ⟨h₁, h₁G, (map_add η x y ▸ hahnNorm_add_le_max _ _).trans (max_le hx' (hy'.trans h12))⟩
    | smul r x _ hx =>
      obtain ⟨h₁, h₁G, hx'⟩ := hx
      refine ⟨h₁, h₁G, ?_⟩
      rw [smul_eq_mul, map_mul, hahnNorm_mul]
      calc hahnNorm (η r) * hahnNorm (η x) ≤ 1 * hahnNorm (η x) := mul_le_mul_of_nonneg_right (hahnNorm_le_one _) (hahnNorm_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact hx'

theorem boundAttainedOnGeneratorChart_of_lift_descent (hF : NormalizedChartRegularity.{u}) (hLi : PointLiftsToChart.{u}) (hDe : PsiIdealDescends.{u}) : BoundAttainedOnGeneratorChart.{u} :=
  boundAttainedOnGeneratorChart_of_liftAndDescent hF (liftAndDescent_of hLi hDe)

end

end Desingularization.FunctorialResolution.ValuativeIdealBounds
