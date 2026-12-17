import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TeichmullerUntiltNorm
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TeichmullerUntiltNormSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartMapUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WittVectorAdicComplete
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ChartDistLeIffEqualReductions.SpanOfCoordinates
section

open NNReal

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S : Type w} [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ChartDistLeIffEqualReductions.sub_mem_span_of_coords (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j j' : S →+* WittVector p O) {τ₀' : Fin n → O}
    (hL' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j' τ₀') {ϖ : O}
    (hϖ0 : ϖ ≠ 0) (hϖ1 : V.v ϖ < 1) (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j j')
    (ht : ∀ i, j' (C.coord i) - j (C.coord i) ∈
      Ideal.span ({WittVector.teichmuller p ϖ, j' (C.equation p)} : Set (WittVector p O))) :
    ∀ s, j' s - j s ∈
      Ideal.span ({WittVector.teichmuller p ϖ, j' (C.equation p)} : Set (WittVector p O)) := by
  have hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j' (C.equation p)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V n S C j' τ₀' hL'
  obtain ⟨-, -, hAdd, hLe, -, -, -, -, -, -, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hξ
  choose a b hab using fun i => Ideal.mem_span_pair.1 (ht i)
  let φ : MvPolynomial (Fin n) ℤ →+* WittVector p O :=
    MvPolynomial.eval₂Hom (Int.castRingHom (WittVector p O))
      (fun i => j' (C.coord i) - b i * j' (C.equation p))
  let I : Ideal (WittVector p O) := Ideal.span {WittVector.teichmuller p ϖ}
  have hc : ((Ideal.Quotient.mk I).comp j).comp C.τ = (Ideal.Quotient.mk I).comp φ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact (eq_intCast ((((Ideal.Quotient.mk I).comp j).comp C.τ).comp MvPolynomial.C) r).trans
        (eq_intCast (((Ideal.Quotient.mk I).comp φ).comp MvPolynomial.C) r).symm
    · intro i
      simp only [RingHom.comp_apply, φ, MvPolynomial.eval₂Hom_X']
      rw [Ideal.Quotient.eq]
      have h1 : j (C.τ (MvPolynomial.X i)) - (j' (C.coord i) - b i * j' (C.equation p)) =
          -(a i) * WittVector.teichmuller p ϖ := by
        have h2 := hab i
        show j (C.coord i) - (j' (C.coord i) - b i * j' (C.equation p)) = -(a i) * WittVector.teichmuller p ϖ
        linear_combination h2
      rw [h1]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  obtain ⟨η, ⟨hη1, hη2⟩, -⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsUniqueAdicLift n S C (WittVector p O) I (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.wittIsAdicComplete V ϖ hϖ0 hϖ1) φ
      ((Ideal.Quotient.mk I).comp j) hc
  have hηj : ∀ s, η s - j s ∈ I := fun s => by
    rw [← Ideal.Quotient.eq]
    exact congrArg (fun f => f s) hη2
  have hηt : ∀ i, η (C.coord i) = j' (C.coord i) - b i * j' (C.equation p) := fun i => by
    have h := congrArg (fun f => f (MvPolynomial.X i)) hη1
    simpa [φ, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.coord] using h
  have hIJ : I ≤ Ideal.span ({WittVector.teichmuller p ϖ, j' (C.equation p)} : Set (WittVector p O)) :=
    Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
  have hEU := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.chartMapEqOfCoordsEq V n S C (j' (C.equation p))
    ((Ideal.Quotient.mk (Ideal.span {j' (C.equation p)})).comp η)
    ((Ideal.Quotient.mk (Ideal.span {j' (C.equation p)})).comp j') hξ ?_ ?_
  · intro s
    have h := congrArg (fun f => f s) hEU
    simp only [RingHom.comp_apply] at h
    rw [Ideal.Quotient.eq] at h
    have h3 : j' s - j s = -(η s - j' s) + (η s - j s) := by ring
    rw [h3]
    refine Ideal.add_mem _ ((Ideal.neg_mem_iff _).2 ?_) (hIJ (hηj s))
    have hsub : Ideal.span {j' (C.equation p)} ≤
        Ideal.span ({WittVector.teichmuller p ϖ, j' (C.equation p)} : Set (WittVector p O)) :=
      Ideal.span_mono (by simp)
    exact hsub h
  · intro i
    simp only [RingHom.comp_apply]
    rw [Ideal.Quotient.eq, hηt]
    have h4 : j' (C.coord i) - b i * j' (C.equation p) - j' (C.coord i) = -(b i) * j' (C.equation p) := by ring
    rw [h4]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  · intro s
    simp only [RingHom.comp_apply]
    rw [← map_sub, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRingNorm.untiltRingNorm_mk (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) hξ]
    have h5 : η s - j' s = (η s - j s) + -(j' s - j s) := by ring
    rw [h5]
    refine lt_of_le_of_lt (hAdd _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt ((hLe _ ϖ).2 (hIJ (hηj s))) hϖ1
    · apply _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ChartDistLeIffEqualReductions.untiltNorm_lt_one V hξ
      rw [map_neg, Valuation.map_neg, map_sub]
      have := hS s
      rwa [map_sub] at this

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ChartDistLeIffEqualReductions.SpanOfCoordinates
