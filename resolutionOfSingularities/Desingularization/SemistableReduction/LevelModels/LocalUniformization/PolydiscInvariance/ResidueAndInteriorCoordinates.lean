import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.PushedPointCenter
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ChartMonomialTerms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BallGaussPointProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PushedValuationInvariant
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isBoundedOnPolydisc_of_sumComm {α β : Type} {w : SeminormPoint vk K} {ρ : α → ℝ} {ρ' : β → ℝ} {F : MvPowerSeries (β ⊕ α) K} {t : ℝ}
    (h : IsBoundedOnPolydisc w (Sum.elim ρ ρ') (fun d => F (Finsupp.equivMapDomain (Equiv.sumComm α β) d)) t) :
    IsBoundedOnPolydisc w (Sum.elim ρ' ρ) F t := by
  have hd : ∀ d'' : β ⊕ α →₀ ℕ,
      Finsupp.equivMapDomain (Equiv.sumComm α β) (Finsupp.equivMapDomain (Equiv.sumComm α β).symm d'') = d'' := by
    intro d''
    ext i
    simp [Finsupp.equivMapDomain_apply]
  refine ⟨fun d'' => ?_, fun d'' => ?_⟩
  · have h1 := h.1 (Finsupp.equivMapDomain (Equiv.sumComm α β).symm d'')
    change F _ ∈ w.R at h1
    rw [hd] at h1
    exact h1
  · have h2 := h.2 (Finsupp.equivMapDomain (Equiv.sumComm α β).symm d'')
    change w.v (F _) * _ ≤ t at h2
    rw [hd] at h2
    have e : radiusPow (Sum.elim ρ ρ') (Finsupp.equivMapDomain (Equiv.sumComm α β).symm d'') = radiusPow (Sum.elim ρ' ρ) d'' := by
      unfold radiusPow
      rw [Finsupp.prod_equivMapDomain]
      apply Finsupp.prod_congr
      intro a _
      cases a <;> rfl
    rw [e] at h2
    exact h2

theorem interiorCoord_mem_ring {η : SeminormPoint vk K} (Cr : FramedSemistableRing η) (j : Fin Cr.c) : Cr.y j ∈ Cr.R := by
  have hn : Cr.y j ∈ nonunitsIn Cr.R := by
    rw [Cr.maxl]
    exact Submodule.subset_span (Or.inl (Or.inr ⟨j, rfl⟩))
  exact hn.1

theorem residueCoord_mem_ring {η : SeminormPoint vk K} (Cr : FramedSemistableRing η) (j : Fin Cr.d) : Cr.W j ∈ Cr.R := by
  have hw := Cr.res.1 (MvPolynomial.X j) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.isPrimitive_X j)
  rw [MvPolynomial.aeval_X] at hw
  exact hw.1

theorem commutesUpToSubstitution_of_preservesCoordinates (hCB : MoveCommutesWithBall vk) (hRS : SemistableChartLogCoordinates vk) (hPowerSeriesExtensionProperties : PowerSeriesExtensionProperties vk) {η : SeminormPoint vk K} (Cr : FramedSemistableRing η)
    (q : PowerSeriesHom vk K Cr.CoordIndex) (hb : IsTranslationBall vk q Cr.coord Cr.isMultiplicative) {σ' : Type} [Finite σ'] (τ : PowerSeriesHom vk K σ') (hτ : IsDeformationMap τ)
    (hkept : Cr.PreservesCoordinates τ) : CommutesUpToSubstitution Cr.R τ q := by
  have hqk := preservesCoordinates_ball hRS hPowerSeriesExtensionProperties Cr q hb
  have hsep : IsSeparablyGenerated vk (Sum.elim Cr.coord (Empty.elim : Empty → K)) := fun f => by
    have hf := hb.2.1 f
    have e : Set.range (Empty.elim : Empty → K) = ∅ := Set.range_eq_empty _
    rwa [Set.Sum.elim_range, e, Set.union_empty]
  have hxi : ∀ i, if Cr.isMultiplicative i then ScalesByUnit (Cr.R : Set K) τ (Cr.coord i) else HasCoeffsIn (Cr.R : Set K) (τ (Cr.coord i)) := by
    rintro (j | j | j | j)
    · simp only [FramedSemistableRing.isMultiplicative, FramedSemistableRing.coord, Sum.elim_inl, if_true]
      exact hkept.2.1 j
    · simp only [FramedSemistableRing.isMultiplicative, FramedSemistableRing.coord, Sum.elim_inr, Sum.elim_inl, Bool.false_eq_true, if_false]
      exact hkept.1 _ (interiorCoord_mem_ring Cr j)
    · simp only [FramedSemistableRing.isMultiplicative, FramedSemistableRing.coord, Sum.elim_inr, Sum.elim_inl, Bool.false_eq_true, if_false]
      exact hkept.1 _ (residueCoord_mem_ring Cr j)
    · simp only [FramedSemistableRing.isMultiplicative, FramedSemistableRing.coord, Sum.elim_inr, if_true]
      exact hkept.2.2 j
  have hsc1 : ScalesByUnit (Cr.R : Set K) τ 1 := by
    refine ⟨1, fun d => ?_, by simp, by simp⟩
    classical
    rw [coeff_one]
    split_ifs
    · exact Cr.R.one_mem
    · exact Cr.R.zero_mem
  exact (hCB Cr.R Cr.R τ q Cr.coord Cr.isMultiplicative (Empty.elim : Empty → K) 1 hτ hb.1 le_rfl hsep hb.2.2.2.1
    (fun b => b.elim) Cr.R.one_mem one_ne_zero
    (fun f hf d _ => ⟨coeff d (q f), hqk.1 f hf d, (one_mul _).symm⟩) hxi (fun b => b.elim) hsc1).1

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BallGaussPointProperties
