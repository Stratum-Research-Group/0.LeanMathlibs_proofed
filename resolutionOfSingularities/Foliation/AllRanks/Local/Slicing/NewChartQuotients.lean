import Foliation.AllRanks.Local.Slicing.NewChartRootsOfUnity

set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

universe u

namespace Foliation.AllRanks.Local.Slicing

section

open IsLocalRing Curves.Local.Derivations Statement.RationalCharts Slicing Polynomial

section Quot

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} {P : SliceChoices D} {Q : SliceLiftChoices P}
variable {m : ℕ} {xt xtt : Fin Q.sliceChart.r → Q.ExtendedFractionField} {newF : Q.LiftedChartVars → Q.ExtendedFractionField} {R'E : Subalgebra k E}
  {ι : R'E →ₐ[k] SliceCompletionWithVariable Q.sliceChart} {yv : Q.LiftedChartVars → R'E} {tE : Fin Q.sliceChart.d → R'E}

def IsUnitMulBoundaryMonomial (yv : Q.LiftedChartVars → R'E) (z : E) : Prop :=
  ∃ w : R'E, IsUnit w ∧ ∃ b : Fin Q.sliceChart.r → ℕ, z = (w : E) * ∏ i, (yv (.inl i) : E) ^ b i

theorem isUnitMulBoundaryMonomial_mul {z z' : E} (hz : IsUnitMulBoundaryMonomial yv z) (hz' : IsUnitMulBoundaryMonomial yv z') : IsUnitMulBoundaryMonomial yv (z * z') := by
  obtain ⟨w, hw, b, rfl⟩ := hz
  obtain ⟨w', hw', b', rfl⟩ := hz'
  refine ⟨w * w', hw.mul hw', b + b', ?_⟩
  simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, Subalgebra.coe_mul]
  ring

theorem isUnitMulBoundaryMonomial_pow {z : E} (hz : IsUnitMulBoundaryMonomial yv z) (n : ℕ) : IsUnitMulBoundaryMonomial yv (z ^ n) := by
  induction n with
  | zero => exact ⟨1, isUnit_one, 0, by simp⟩
  | succ n ih => rw [pow_succ]; exact isUnitMulBoundaryMonomial_mul ih hz

theorem isUnitMulBoundaryMonomial_one : IsUnitMulBoundaryMonomial yv (1 : E) := ⟨1, isUnit_one, 0, by simp⟩

theorem liftedChart_isUnitMulMonomial_of_isUnitMulBoundaryMonomial (κ' : IntermediateField k E) (eps' : R'E →ₐ[k] Ω) (mp : ℕ) (x : Fin Q.sliceChart.r → E)
    (qx : Fin Q.sliceChart.r → Fin Q.sliceChart.r → ℤ) (nexp : Fin D.numBoundary → Fin Q.sliceChart.r → ℤ) (yS aS : Option (Fin Q.sliceChart.c) → E)
    (rhS : Option (Fin Q.sliceChart.c) → Fin Q.sliceChart.r → ℤ) (je : Fin Q.sliceChart.c → ℕ) (e : (p : Fin Q.sliceChart.c) → Fin (je p) → E)
    (Pp : (p : Fin Q.sliceChart.c) → Polynomial (Algebra.adjoin k (Set.range (e p)))) {z : E} (hz : IsUnitMulBoundaryMonomial yv z) :
    (liftedChart Q κ' R'E tE yv eps' mp x qx nexp yS aS rhS je e Pp).IsUnitMulMonomial z := by
  obtain ⟨w, hw, b, he⟩ := hz
  exact ⟨w, hw, b, he⟩

theorem mem_valueField_of_le (hv : D.A ≤ D.K.toSubalgebra) (a : D.A) : (a : E) ∈ D.K := hv a.2

theorem isHomogeneous_of_mem_valueField {z : E} (hz : z ∈ D.K) : D.IsHomogeneous z := ⟨z, hz, 0, by simp⟩

namespace IsSlicedChartEmbedding

variable (h : IsSlicedChartEmbedding Q m xt xtt newF R'E ι yv tE)
include h

theorem isUnitMulBoundaryMonomial_of_isUnitMulMonomial
    (hβx : ∀ j, ∃ W : SliceCompletionWithVariable Q.sliceChart, IsUnit W ∧ ∃ b : Fin Q.sliceChart.r → ℕ, (∀ i, 1 ≤ b i) ∧
      Q.βb (Q.completionMap (P.chart.monomialParam j)) = W * Q.completionMonomial b) {z : E} (hz : P.chart.IsUnitMulMonomial z) : IsUnitMulBoundaryMonomial yv z := by
  obtain ⟨w, hw, b, he⟩ := h.unitMulMonomial_transport hβx hz
  exact ⟨w, hw, b, he⟩

theorem exists_homog_quotient_of_mem
    (hβx : ∀ j, ∃ W : SliceCompletionWithVariable Q.sliceChart, IsUnit W ∧ ∃ b : Fin Q.sliceChart.r → ℕ, (∀ i, 1 ≤ b i) ∧
      Q.βb (Q.completionMap (P.chart.monomialParam j)) = W * Q.completionMonomial b) (hAK : D.A ≤ D.K.toSubalgebra)
    (hNote : ∀ z ∈ chartIntersectBase P.chart, ∃ f g : D.A, (g : E) ≠ 0 ∧ z = (f : E) / g ∧ P.chart.IsUnitMulMonomial (g : E))
    {u v : E} (hu : u ∈ chartIntersectBase P.chart) (hv : v ∈ chartIntersectBase P.chart) (hv0 : v ≠ 0) (hvm : IsUnitMulBoundaryMonomial yv v) :
    ∃ f g : E, u / v = f / g ∧ D.IsHomogeneous f ∧ IsIntegral D.A f ∧ g ∈ D.A ∧ g ≠ 0 ∧ IsUnitMulBoundaryMonomial yv g := by
  obtain ⟨fA, gA, hgA, rfl, hgAm⟩ := hNote u hu
  obtain ⟨fA', gA', hgA', rfl, hgAm'⟩ := hNote v hv
  have hfA' : (fA' : E) ≠ 0 := by
    intro h0; apply hv0; rw [h0, zero_div]
  refine ⟨(fA : E) * gA', (gA : E) * fA', ?_, isHomogeneous_of_mem_valueField (mul_mem (hAK fA.2) (hAK gA'.2)), ?_,
    mul_mem gA.2 fA'.2, mul_ne_zero hgA hfA', ?_⟩
  · field_simp
  · exact (isIntegral_algebraMap (x := fA)).mul (isIntegral_algebraMap (x := gA'))
  · have : (fA' : E) = ((fA' : E) / gA') * gA' := by field_simp
    rw [this]
    exact isUnitMulBoundaryMonomial_mul (h.isUnitMulBoundaryMonomial_of_isUnitMulMonomial hβx hgAm) (isUnitMulBoundaryMonomial_mul hvm (h.isUnitMulBoundaryMonomial_of_isUnitMulMonomial hβx hgAm'))

theorem exists_homog_quotient_of_kummer
    (hβx : ∀ j, ∃ W : SliceCompletionWithVariable Q.sliceChart, IsUnit W ∧ ∃ b : Fin Q.sliceChart.r → ℕ, (∀ i, 1 ≤ b i) ∧
      Q.βb (Q.completionMap (P.chart.monomialParam j)) = W * Q.completionMonomial b) (hAK : D.A ≤ D.K.toSubalgebra)
    (hNote : ∀ z ∈ chartIntersectBase P.chart, ∃ f g : D.A, (g : E) ≠ 0 ∧ z = (f : E) / g ∧ P.chart.IsUnitMulMonomial (g : E))
    (hm0 : 0 < D.rootOrder) (hnK : ∀ i, D.n i ^ D.rootOrder ∈ D.K)
    {k₂ : E} (hk₂ : k₂ ∈ D.K) (al : Fin D.numBoundary → ℤ) (g1 : D.A) (hg1 : (g1 : E) ≠ 0) (hg1m : P.chart.IsUnitMulMonomial (g1 : E))
    (j : ℕ) (hR : (g1 : E) ^ j * (k₂ * laurentMonomial D.n al) ∈ P.chart.R)
    {v : E} (hv : v ∈ chartIntersectBase P.chart) (hv0 : v ≠ 0) (hvm : IsUnitMulBoundaryMonomial yv v) :
    ∃ f g : E, k₂ * laurentMonomial D.n al / v = f / g ∧ D.IsHomogeneous f ∧ IsIntegral D.A f ∧ g ∈ D.A ∧ g ≠ 0 ∧ IsUnitMulBoundaryMonomial yv g := by
  set hh := (g1 : E) ^ j * (k₂ * laurentMonomial D.n al) with hhh

  have hzK : laurentMonomial D.n al ^ D.rootOrder ∈ D.K := by
    unfold laurentMonomial
    rw [← Finset.prod_pow]
    refine prod_mem fun i _ => ?_
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    exact zpow_mem (hnK i) _
  have hhK : hh ^ D.rootOrder ∈ D.K := by
    rw [hhh, mul_pow, mul_pow]
    exact mul_mem (pow_mem (pow_mem (hAK g1.2) _) _) (mul_mem (pow_mem hk₂ _) hzK)
  have hhO1 : hh ^ D.rootOrder ∈ chartIntersectBase P.chart := ⟨pow_mem hR _, hhK⟩
  obtain ⟨fA, gA, hgA, hfe, hgAm⟩ := hNote _ hhO1
  obtain ⟨fA', gA', hgA', rfl, hgAm'⟩ := hNote v hv
  have hfA' : (fA' : E) ≠ 0 := by
    intro h0; apply hv0; rw [h0, zero_div]

  have hint : IsIntegral D.A ((gA : E) * hh) := by
    have hpow : ((gA : E) * hh) ^ D.rootOrder = ((gA ^ (D.rootOrder - 1) * fA : D.A) : E) := by
      rw [mul_pow, hfe]
      push_cast
      have : (gA : E) ^ D.rootOrder = (gA : E) ^ (D.rootOrder - 1) * gA := by
        rw [← pow_succ, Nat.sub_add_cancel hm0]
      rw [this]
      field_simp
    refine IsIntegral.of_pow hm0 ?_
    rw [hpow]
    exact isIntegral_algebraMap (x := gA ^ (D.rootOrder - 1) * fA)
  have hg1j : (g1 : E) ^ j ≠ 0 := pow_ne_zero _ hg1
  refine ⟨(gA : E) * gA' * hh, (gA : E) * (g1 : E) ^ j * fA', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hhh]; field_simp
  · refine ⟨(gA : E) * gA' * (g1 : E) ^ j * k₂, ?_, al, ?_⟩
    · exact mul_mem (mul_mem (mul_mem (hAK gA.2) (hAK gA'.2)) (pow_mem (hAK g1.2) _)) hk₂
    · rw [hhh]; unfold laurentMonomial; ring
  · have : (gA : E) * gA' * hh = ((gA : E) * hh) * gA' := by ring
    rw [this]
    exact hint.mul (isIntegral_algebraMap (x := gA'))
  · exact mul_mem (mul_mem gA.2 (pow_mem g1.2 _)) fA'.2
  · exact mul_ne_zero (mul_ne_zero hgA hg1j) hfA'
  · have : (fA' : E) = ((fA' : E) / gA') * gA' := by field_simp
    rw [this]
    exact isUnitMulBoundaryMonomial_mul (isUnitMulBoundaryMonomial_mul (h.isUnitMulBoundaryMonomial_of_isUnitMulMonomial hβx hgAm) (isUnitMulBoundaryMonomial_pow (h.isUnitMulBoundaryMonomial_of_isUnitMulMonomial hβx hg1m) j))
      (isUnitMulBoundaryMonomial_mul hvm (h.isUnitMulBoundaryMonomial_of_isUnitMulMonomial hβx hgAm'))

end IsSlicedChartEmbedding

end Quot

end

end Foliation.AllRanks.Local.Slicing
