import Foliation.AllRanks.Local.Slicing.NewChartCondA

set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

universe u

namespace Foliation.AllRanks.Local.Slicing

section

open IsLocalRing Curves.Local.Derivations Statement.RationalCharts Slicing Polynomial

theorem isAlgebraic_of_pow_eq_one {k A : Type*} [Field k] [CommRing A] [Algebra k A] [Nontrivial A] {z : A} {n : ℕ}
    (hn : 0 < n) (hz : z ^ n = 1) : IsAlgebraic k z :=
  ⟨X ^ n - Polynomial.C 1, X_pow_sub_C_ne_zero hn 1, by simp [hz]⟩

section S4

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} {P : SliceChoices D} {Q : SliceLiftChoices P}
variable {m : ℕ} {xt xtt : Fin Q.sliceChart.r → Q.ExtendedFractionField} {newF : Q.LiftedChartVars → Q.ExtendedFractionField} {R'E : Subalgebra k E}
  {ι : R'E →ₐ[k] SliceCompletionWithVariable Q.sliceChart} {yv : Q.LiftedChartVars → R'E} {tE : Fin Q.sliceChart.d → R'E}

theorem liftedChart_containsRootsOfUnity (h : IsSlicedChartEmbedding Q m xt xtt newF R'E ι yv tE) (hC : P.chart.IsOfRationalType) (hCH : Q.sliceChart.IsOfRationalType)
    (κ' : IntermediateField k E)
    (hκ' : ∀ z : R'E, (z : E) ∈ κ' ↔ IsAlgebraic (Algebra.adjoin k (Set.range (fun j => ((tE j : R'E) : E)))) (z : E))
    (eps' : R'E →ₐ[k] Ω) (x : Fin Q.sliceChart.r → E) (qx : Fin Q.sliceChart.r → Fin Q.sliceChart.r → ℤ)
    (nexp : Fin D.numBoundary → Fin Q.sliceChart.r → ℤ) (yS aS : Option (Fin Q.sliceChart.c) → E)
    (rhS : Option (Fin Q.sliceChart.c) → Fin Q.sliceChart.r → ℤ) (je : Fin Q.sliceChart.c → ℕ) (e : (p : Fin Q.sliceChart.c) → Fin (je p) → E)
    (Pp : (p : Fin Q.sliceChart.c) → Polynomial (Algebra.adjoin k (Set.range (e p)))) :
    (liftedChart Q κ' R'E tE yv eps' (liftedChartRootOrder Q) x qx nexp yS aS rhS je e Pp).ContainsRootsOfUnity := by
  obtain ⟨hdvdC, ζC, hζCκ, hζC⟩ := hC.2.2.2.2
  obtain ⟨-, ζH, hζHκ, hζH⟩ := hCH.2.2.2.2
  have hmpC : 0 < P.chart.chartRootOrder := hC.2.1.2.1
  have hmpH : 0 < Q.sliceChart.chartRootOrder := hCH.2.1.2.1
  have hκalg : ∀ z : R'E, IsAlgebraic k (z : E) → (z : E) ∈ κ' := fun z hz =>
    (hκ' z).2 (hz.extendScalars (algebraMap k _).injective)
  refine ⟨hdvdC.trans (Nat.dvd_lcm_left _ _), ?_⟩

  have hζCR : ζC ∈ R'E := h.chart_le (hC.1.isHenselizationAtOrigin.1 ζC hζCκ)
  have hζCκ' : ζC ∈ κ' := hκalg ⟨ζC, hζCR⟩ (isAlgebraic_of_pow_eq_one hmpC hζC.pow_eq_one)

  let c : Q.sliceChart.κ := ⟨ζH, hζHκ⟩
  have hc : IsPrimitiveRoot c Q.sliceChart.chartRootOrder := IsPrimitiveRoot.of_map_of_injective (f := Q.sliceChart.κ.val) hζH
    Subtype.val_injective
  have hr : IsPrimitiveRoot (MvPowerSeries.C c : SliceCompletionWithVariable Q.sliceChart) Q.sliceChart.chartRootOrder :=
    hc.map_of_injective (f := (MvPowerSeries.C : Q.sliceChart.κ →+* SliceCompletionWithVariable Q.sliceChart)) MvPowerSeries.C_injective
  obtain ⟨z, hz⟩ := (h.mem_range_iff_isAlgebraic _).2 ((isAlgebraic_of_pow_eq_one (k := k) hmpH hr.pow_eq_one).extendScalars
    (algebraMap k _).injective)
  have hzp : IsPrimitiveRoot z Q.sliceChart.chartRootOrder := IsPrimitiveRoot.of_map_of_injective (f := ι) (hz ▸ hr) h.injective
  have hzE : IsPrimitiveRoot (z : E) Q.sliceChart.chartRootOrder := hzp.map_of_injective (f := R'E.val) Subtype.val_injective
  have hzκ' : (z : E) ∈ κ' := hκalg z (isAlgebraic_of_pow_eq_one hmpH hzE.pow_eq_one)
  have hL := IsPrimitiveRoot.pow_mul_pow_lcm hζC hzE hmpC.ne' hmpH.ne'
  exact ⟨_, mul_mem (pow_mem hζCκ' _) (pow_mem hzκ' _), hL⟩

end S4

end

end Foliation.AllRanks.Local.Slicing
