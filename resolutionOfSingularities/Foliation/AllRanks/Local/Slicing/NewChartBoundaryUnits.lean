import Foliation.AllRanks.Local.Slicing.SliceExtensionFreeAtCompletion
import Foliation.AllRanks.Local.Slicing.DerivationClearDenominators

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing MvPowerSeries Statement.RationalCharts Slicing CodimOne.Local

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E} {P : SliceChoices D} (Q : SliceLiftChoices P)

set_option maxHeartbeats 2000000 in
theorem newChartBoundary_eq_unit_mul {n ρ : ℕ} (hQ : Q.IsAdmissible n ρ) {N m : ℕ} (hm1 : 1 ≤ m)
    {xf xg : Fin Q.sliceChart.r → E} {tf tg : Fin Q.sliceChart.d → E} {al' : Fin Q.sliceChart.c → Fin D.numBoundary → ℤ} {yf yg : Fin Q.sliceChart.c → E}
    {fl gl : (p : Fin Q.sliceChart.c) → Fin (Q.sliceChart.numCenterParams p) → E} {xt xtt : Fin Q.sliceChart.r → Q.ExtendedFractionField} {ttF : Fin Q.sliceChart.d → Q.ExtendedFractionField}
    {yt atF : Fin Q.sliceChart.c → Q.ExtendedFractionField} {newF : Q.LiftedChartVars → Q.ExtendedFractionField}
    (hNP : Q.IsLiftedParameters N m xf xg tf tg al' yf yg fl gl xt xtt ttF yt atF newF)
    (hσ : ∀ i, ∃ w : SliceCompletionWithVariable Q.sliceChart, IsUnit w ∧
      newF (.inr (.inl i)) = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (w * Q.completionInclusion (Q.sliceCompletionMap (Q.sliceChart.boundaryParam i))))
    {κ' : IntermediateField k E} {A : Subalgebra k E} {ι : A →ₐ[k] SliceCompletionWithVariable Q.sliceChart} {yv : Q.LiftedChartVars → A}
    {tE : Fin Q.sliceChart.d → A} (hNC : Q.IsLiftedChart newF ttF κ' A ι yv tE) (b' : Fin Q.sliceChart.r ⊕ Fin D.numBoundary) :
    ∃ u : SliceCompletionWithVariable Q.sliceChart, IsUnit u ∧
      ι (yv (Sum.elim (fun i => .inl i) (fun i => .inr (.inl i)) b')) = u * sliceToCompletionHom Q (Q.sliceChart.boundary b') := by
  obtain ⟨-, -, -, -, -, -, -, hc, hincl, -⟩ := postHolds_components Q hQ
  obtain ⟨-, -, -, hιy, -⟩ := hNC
  have hinj : Function.Injective (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField) := IsFractionRing.injective (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField
  have hxb : ∀ j, Q.sliceBoundaryInCompletion j = sliceToCompletionHom Q (Q.sliceChart.monomialParam j) := fun j => rfl
  have hxbm : ∀ j, Q.sliceBoundaryInCompletion j ∈ varsIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ := by
    intro j
    show Q.completionInclusion (Q.sliceCompletionMap (Q.sliceChart.vars (.inl j))) ∈ _
    rw [hc.2, hincl.1]; exact X_mem_varsIdeal _
  rcases b' with i | i
  · obtain ⟨-, hxtt⟩ := hNP.2.2.1 i
    obtain ⟨s, hs, hxs⟩ := hxtt
    have hnew : newF (.inl i) = xtt i := hNP.2.2.2.1 i
    have hs1 : s ∈ varsIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ := by
      have hPP : Q.boundaryProduct ∈ varsIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ := by
        rw [SliceLiftChoices.boundaryProduct, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        exact Ideal.mul_mem_right _ _ (hxbm i)
      have h1 : s ∈ Ideal.span {Q.boundaryProduct} := Ideal.pow_le_self (by omega) hs
      obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 h1
      exact Ideal.mul_mem_left _ _ hPP
    have hu : IsUnit (1 + s) := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff]
      have := (mem_varsIdeal_pow_iff 1 s).1 (by rw [pow_one]; exact hs1) 0 (by simp)
      simp only [MvPowerSeries.coeff_zero_eq_constantCoeff] at this
      simp [this]
    refine ⟨1 + s, hu, hinj ?_⟩
    show algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (ι (yv (.inl i))) = _
    rw [hιy, hnew, hxs, mul_comm (Q.sliceBoundaryInCompletion i)]
    rfl
  · obtain ⟨w, hw, hwe⟩ := hσ i
    refine ⟨w, hw, hinj ?_⟩
    show algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (ι (yv (.inr (.inl i)))) = _
    rw [hιy, hwe]; rfl

end Foliation.AllRanks.Local.Slicing
