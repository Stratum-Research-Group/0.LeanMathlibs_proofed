import Desingularization.FunctorialResolution.SetupOverBase.BasisCharts.Generators
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

open Polynomial TensorProduct Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension

namespace Desingularization.FunctorialResolution.SetupOverBase.BasisCharts

lemma chartConditions_of_idempotent (k : Type u) [Field k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]
    [IsLocalization (nonZeroDivisors A) K] [Algebra k A] [IsReduced A] [Algebra.FiniteType k A]
    (Q : BigradedData A K) (hSS : Algebra.FiniteType A Q.bigradedAlgebra) (h h₃ : ℕ) (hCC : ChartConstantBounds k Q h h₃)
    {e : K} (he0 : e ∈ Q.piece 0) (hei : IsIdempotentElem e) {a : ℕ}
    (hrel : ∀ Qe : BigradedData A (Localization.Away e), IsRestriction Q e Qe → HasRelativeDimension k Qe a)
    {n n' : ℕ} {x x' : K} (hx : x ∈ Q.piece (n + 1, 0)) (hx' : x' ∈ Q.piece (0, n' + 1)) :
    letI : Algebra k (Q.Chart (mul_idempotent_mem_piece Q hx he0) (mul_idempotent_mem_piece Q hx' he0)) :=
        ((algebraMap A (Q.Chart (mul_idempotent_mem_piece Q hx he0) (mul_idempotent_mem_piece Q hx' he0))).comp (algebraMap k A)).toAlgebra
    letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) (Q.chartParameter (mul_idempotent_mem_piece Q hx he0) (mul_idempotent_mem_piece Q hx' he0))
    Algebra.FiniteType k[X] (Q.Chart (mul_idempotent_mem_piece Q hx he0) (mul_idempotent_mem_piece Q hx' he0)) ∧
      (Q.chartParameter (mul_idempotent_mem_piece Q hx he0) (mul_idempotent_mem_piece Q hx' he0) ^ h ∈ fittingIdeal (Q.Chart (mul_idempotent_mem_piece Q hx he0) (mul_idempotent_mem_piece Q hx' he0))
        (KaehlerDifferential k[X] (Q.Chart (mul_idempotent_mem_piece Q hx he0) (mul_idempotent_mem_piece Q hx' he0))) a) ∧
      (∀ y : Algebra.H1Cotangent k[X] (Q.Chart (mul_idempotent_mem_piece Q hx he0) (mul_idempotent_mem_piece Q hx' he0)),
        Q.chartParameter (mul_idempotent_mem_piece Q hx he0) (mul_idempotent_mem_piece Q hx' he0) ^ h₃ • y = 0) := by
  obtain ⟨hsm0, hrk0⟩ :=
    (good_away_chart_iff k Q a (mul_idempotent_mem_piece Q hx he0) (mul_idempotent_mem_piece Q hx' he0)).mp (good_chart_of_idempotent k Q he0 hei hrel hx hx')
  have hfg0 := finiteType_of_tower_away (k := k) (B := A) inferInstance (finiteType_chart Q hSS (mul_idempotent_mem_piece Q hx he0) (mul_idempotent_mem_piece Q hx' he0))
    (Q.chartParameter (mul_idempotent_mem_piece Q hx he0) (mul_idempotent_mem_piece Q hx' he0))
  have HF0 := (hCC n n' _ _ (mul_idempotent_mem_piece Q hx he0) (mul_idempotent_mem_piece Q hx' he0)).1 a hrk0
  letI : Algebra k (Q.Chart (mul_idempotent_mem_piece Q hx he0) (mul_idempotent_mem_piece Q hx' he0)) :=
    ((algebraMap A (Q.Chart (mul_idempotent_mem_piece Q hx he0) (mul_idempotent_mem_piece Q hx' he0))).comp (algebraMap k A)).toAlgebra
  let F : GenericallySmoothFamily k (Q.Chart (mul_idempotent_mem_piece Q hx he0) (mul_idempotent_mem_piece Q hx' he0)) :=
    { parameter := Q.chartParameter (mul_idempotent_mem_piece Q hx he0) (mul_idempotent_mem_piece Q hx' he0)
      relativeDimension := a
      fittingExponent := h
      reduced := Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.DimensionDecomposition.isReduced_chart Q _ _
      parameter_mem_nonZeroDivisors := Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.rees_chart_exceptionalGenerator_mem_nonZeroDivisors _ _
      finiteType := hfg0
      smooth_away_parameter := hsm0
      finrank_kaehler_eq := hrk0
      parameter_pow_mem_fittingIdeal := HF0 }
  exact ⟨hfg0, HF0, (hCC n n' _ _ (mul_idempotent_mem_piece Q hx he0) (mul_idempotent_mem_piece Q hx' he0)).2 F rfl⟩

end Desingularization.FunctorialResolution.SetupOverBase.BasisCharts
