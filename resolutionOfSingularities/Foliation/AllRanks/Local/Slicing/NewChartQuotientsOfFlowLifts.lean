import Foliation.AllRanks.Local.Slicing.NewChartLocalizationAtBoundary

set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

universe u

namespace Foliation.AllRanks.Local.Slicing

section

open IsLocalRing Curves.Local.Derivations Statement.RationalCharts Slicing Polynomial

section Lifts

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} {P : SliceChoices D} {Q : SliceLiftChoices P}
variable {m : ℕ} {xt xtt : Fin Q.sliceChart.r → Q.ExtendedFractionField} {newF : Q.LiftedChartVars → Q.ExtendedFractionField} {R'E : Subalgebra k E}
  {ι : R'E →ₐ[k] SliceCompletionWithVariable Q.sliceChart} {yv : Q.LiftedChartVars → R'E} {tE : Fin Q.sliceChart.d → R'E}

def LiftsBoundedUnitMonomialUpToSmall (Q : SliceLiftChoices P) : Prop :=
  ∀ (fb gb : Q.sliceAmbient) (hfb : fb ∈ Q.sliceChart.R) (hgb : gb ∈ Q.sliceChart.R), fb ∈ P.sliceAffineRing Q.sliceMap → gb ∈ P.sliceAffineRing Q.sliceMap → gb ≠ 0 →
    Q.sliceChart.IsUnitMulMonomial gb →
    ∀ f g : E, f ∈ chartIntersectBase P.chart → g ∈ chartIntersectBase P.chart → P.sliceMapExtendByZero Q.sliceMap f = fb → P.sliceMapExtendByZero Q.sliceMap g = gb →
      ∀ (wg : Q.sliceChart.R) (bg : Fin Q.sliceChart.r → ℕ), IsUnit wg → gb = (wg : Q.sliceAmbient) * Q.sliceChart.monomial bg →
        ∀ (N : ℕ) (hg : truncatedFlow P.normalizedDerivation P.sliceElement N g ∈ P.chart.R), (∀ j, bg j ≤ N) →
          ∃ s, Q.IsBoundarySmall (N + 1 - Finset.univ.sup bg) s ∧
            Q.βb (Q.completionMap ⟨_, hg⟩) = Q.completionInclusion (Q.sliceCompletionMap ⟨gb, hgb⟩) * (1 + s)

def IsSlicedChartQuotient (yv : Q.LiftedChartVars → R'E) (z : E) : Prop :=
  ∃ f g : E, z = f / g ∧ D.IsHomogeneous f ∧ IsIntegral D.A f ∧ g ∈ D.A ∧ g ≠ 0 ∧ IsUnitMulBoundaryMonomial yv g

theorem isSlicedChartQuotient_one : IsSlicedChartQuotient yv (1 : E) := ⟨1, 1, by simp, ⟨1, one_mem _, 0, by simp [laurentMonomial]⟩, isIntegral_one, one_mem _,
  one_ne_zero, isUnitMulBoundaryMonomial_one⟩

theorem isSlicedChartQuotient_zero : IsSlicedChartQuotient yv (0 : E) := ⟨0, 1, by simp, ⟨0, zero_mem _, 0, by simp [laurentMonomial]⟩, isIntegral_zero, one_mem _,
  one_ne_zero, isUnitMulBoundaryMonomial_one⟩

def IsLiftOfBoundedMonomial (Q : SliceLiftChoices P) (g : E) (N : ℕ) : Prop :=
  g ∈ chartIntersectBase P.chart ∧ ∃ gb : Q.sliceAmbient, gb ∈ P.sliceAffineRing Q.sliceMap ∧ gb ≠ 0 ∧ P.sliceMapExtendByZero Q.sliceMap g = gb ∧
    ∃ wg : Q.sliceChart.R, IsUnit wg ∧ ∃ bg : Fin Q.sliceChart.r → ℕ, (∀ j, bg j ≤ N) ∧ gb = (wg : Q.sliceAmbient) * Q.sliceChart.monomial bg

theorem IsLiftOfBoundedMonomial.mono {g : E} {B N : ℕ} (h : IsLiftOfBoundedMonomial Q g B) (hBN : B ≤ N) : IsLiftOfBoundedMonomial Q g N := by
  obtain ⟨hgO, gb, hgA, hg0, hjg, wg, hwg, bg, hbg, hgb⟩ := h
  exact ⟨hgO, gb, hgA, hg0, hjg, wg, hwg, bg, fun j => (hbg j).trans hBN, hgb⟩

theorem isLiftOfBoundedMonomial_of_isDegreeZeroLift {ebr : Q.sliceAmbient} {f g : E} (hL : Q.IsDegreeZeroLift ebr f g) : f ∈ chartIntersectBase P.chart ∧ ∃ B, IsLiftOfBoundedMonomial Q g B := by
  obtain ⟨fb, gb, hfA, hgA, hg0, ⟨wg, hwg, bg, hgb⟩, -, hfO, hgO, -, hjg⟩ := hL
  exact ⟨hfO, Finset.univ.sup bg, hgO, gb, hgA, hg0, hjg, wg, hwg, bg,
    fun j => Finset.le_sup (Finset.mem_univ j), hgb⟩

theorem isLiftOfBoundedMonomial_of_isHomogeneousCoordinateLift {p : Fin Q.sliceChart.c} {al : Fin D.numBoundary → ℤ} {f g : E} (hL : Q.IsHomogeneousCoordinateLift p al f g) : ∃ B, IsLiftOfBoundedMonomial Q g B := by
  obtain ⟨-, -, fb, gb, -, -, hgA, hg0, ⟨wg, hwg, bg, hgb⟩, -, -, -, -, hgO, hjg⟩ := hL
  exact ⟨Finset.univ.sup bg, hgO, gb, hgA, hg0, hjg, wg, hwg, bg, fun j => Finset.le_sup (Finset.mem_univ j), hgb⟩

namespace IsSlicedChartEmbedding

variable (h : IsSlicedChartEmbedding Q m xt xtt newF R'E ι yv tE)
include h

theorem isUnitMulBoundaryMonomial_phiN (j0 : Fin Q.sliceChart.r) (h91 : LiftsBoundedUnitMonomialUpToSmall Q) (hAH : ∀ z ∈ P.sliceAffineRing Q.sliceMap, z ∈ Q.sliceChart.R)
    (hO1 : ∀ N, ∀ f ∈ chartIntersectBase P.chart, truncatedFlow P.normalizedDerivation P.sliceElement N f ∈ chartIntersectBase P.chart) {g : E} {gb : Q.sliceAmbient} (hgA : gb ∈ P.sliceAffineRing Q.sliceMap)
    (hg0 : gb ≠ 0) (hgO : g ∈ chartIntersectBase P.chart) (hjg : P.sliceMapExtendByZero Q.sliceMap g = gb) {wg : Q.sliceChart.R} (hwg : IsUnit wg)
    {bg : Fin Q.sliceChart.r → ℕ} (hgb : gb = (wg : Q.sliceAmbient) * Q.sliceChart.monomial bg) (N : ℕ) (hN : ∀ j, bg j ≤ N) :
    IsUnitMulBoundaryMonomial yv (truncatedFlow P.normalizedDerivation P.sliceElement N g) ∧ truncatedFlow P.normalizedDerivation P.sliceElement N g ≠ 0 := by
  have hgR := (hO1 N g hgO).1
  obtain ⟨s, hs, hβ⟩ := h91 gb gb (hAH _ hgA) (hAH _ hgA) hgA hgA hg0 ⟨wg, hwg, bg, hgb⟩ g g hgO hgO hjg hjg wg bg
    hwg hgb N hgR hN
  have hm' : 1 ≤ N + 1 - Finset.univ.sup bg := by
    have : Finset.univ.sup bg ≤ N := Finset.sup_le fun j _ => hN j
    omega
  exact h.isUnitMulBoundaryMonomial_of_lift j0 hm' hs hβ hwg (gb := ⟨gb, hAH _ hgA⟩) hgb

theorem isSlicedChartQuotient_phiN_div (j0 : Fin Q.sliceChart.r) (h91 : LiftsBoundedUnitMonomialUpToSmall Q) (hAH : ∀ z ∈ P.sliceAffineRing Q.sliceMap, z ∈ Q.sliceChart.R)
    (hO1 : ∀ N, ∀ f ∈ chartIntersectBase P.chart, truncatedFlow P.normalizedDerivation P.sliceElement N f ∈ chartIntersectBase P.chart)
    (hβx : ∀ j, ∃ W : SliceCompletionWithVariable Q.sliceChart, IsUnit W ∧ ∃ b : Fin Q.sliceChart.r → ℕ, (∀ i, 1 ≤ b i) ∧
      Q.βb (Q.completionMap (P.chart.monomialParam j)) = W * Q.completionMonomial b) (hAK : D.A ≤ D.K.toSubalgebra)
    (hNote : ∀ z ∈ chartIntersectBase P.chart, ∃ f g : D.A, (g : E) ≠ 0 ∧ z = (f : E) / g ∧ P.chart.IsUnitMulMonomial (g : E))
    {f g : E} (N : ℕ) (hfO : f ∈ chartIntersectBase P.chart) (hG : IsLiftOfBoundedMonomial Q g N) :
    IsSlicedChartQuotient yv (truncatedFlow P.normalizedDerivation P.sliceElement N f / truncatedFlow P.normalizedDerivation P.sliceElement N g) := by
  obtain ⟨hgO, gb, hgA, hg0, hjg, wg, hwg, bg, hbg, hgb⟩ := hG
  obtain ⟨hUM, hne⟩ := h.isUnitMulBoundaryMonomial_phiN j0 h91 hAH hO1 hgA hg0 hgO hjg hwg hgb N hbg
  exact h.exists_homog_quotient_of_mem hβx hAK hNote (hO1 N f hfO) (hO1 N g hgO) hne hUM

end IsSlicedChartEmbedding

end Lifts

end

end Foliation.AllRanks.Local.Slicing
