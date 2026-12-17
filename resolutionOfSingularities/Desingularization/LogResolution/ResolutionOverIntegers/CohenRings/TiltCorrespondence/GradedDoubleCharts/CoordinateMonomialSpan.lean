import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.ProductChartRing
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

section
variable {Λ K₁ K₂ : Type u} [CommRing Λ] [Field K₁] [Field K₂] [Algebra Λ K₁] [Algebra K₁ K₂] [Algebra Λ K₂]
  [IsScalarTower Λ K₁ K₂]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm.spanIn_algebraMap_prod_coordinate_pow_eq {p : ℕ} {π : IdealSheaf Λ K₁} {U : PointSpace Λ K₁} (zc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) {r : ℕ}
    {I : Finset (Fin r)} {J : Finset (Fin zc.n)} (μ : {i // i ∈ I} ≃ {l // l ∈ J}) (X : Fin r → K₂) (α : Fin r → ℕ)
    (a : K₁) (hun : ∀ l ∈ zc.C.xs, l ∉ J → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc l ≠ 0 ∧ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc l)⁻¹ ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse zc.A a)
    (hαm : ∀ i (hi : i ∈ I), zc.C.α (μ ⟨i, hi⟩).1 = α i) (hx0 : ∀ i (hi : i ∈ I), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc (μ ⟨i, hi⟩).1 ≠ 0)
    (hl0 : ∀ i, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.fiberCoordinate zc μ X i ≠ 0)
    {R' : Subalgebra Λ K₂} (hB : productChartRing (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse zc.A a) I (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.fiberCoordinate zc μ X) X ≤ R') :
    spanIn R' {algebraMap K₁ K₂ ((∏ i, zc.xA i ^ zc.C.α i : zc.A) : K₁)} = spanIn R' {∏ i, X i ^ α i} := by
  have hm : ((∏ i, zc.xA i ^ zc.C.α i : zc.A) : K₁) = ∏ l, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc l ^ zc.C.α l := by
    simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue]; push_cast; rfl
  set ax : Fin zc.n → K₂ := fun l => algebraMap K₁ K₂ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc l) with hax
  set lam := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.fiberCoordinate zc μ X with hlam
  have hmemB : ∀ y : K₁, y ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse zc.A a → algebraMap K₁ K₂ y ∈ R' := fun y hy =>
    hB (Algebra.subset_adjoin (Or.inl (Or.inl (Subalgebra.mem_map.2 ⟨y, hy, rfl⟩))))
  have hlamU : ∀ i ∈ I, IsUnitIn R' (lam i) := fun i hi =>
    ⟨hB (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, hi, Or.inl rfl⟩))), hl0 i,
      hB (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, hi, Or.inr rfl⟩)))⟩
  have hXI : ∀ i ∉ I, lam i = X i := fun i hi => by simp [hlam, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.fiberCoordinate, hi]
  have hXU : ∀ i ∉ I, IsUnitIn R' (X i) := fun i hi =>
    ⟨hB (Algebra.subset_adjoin (Or.inr ⟨i, hi, Or.inl rfl⟩)), by rw [← hXI i hi]; exact hl0 i,
      hB (Algebra.subset_adjoin (Or.inr ⟨i, hi, Or.inr rfl⟩))⟩
  have hzA : ∀ l, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc l ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse zc.A a := fun l => le_adjoinInverse _ _ (zc.xA l).2
  have hdU : ∀ l ∈ Jᶜ, IsUnitIn R' (ax l ^ zc.C.α l) := by
    intro l hl
    rw [Finset.mem_compl] at hl
    by_cases hx : l ∈ zc.C.xs
    · obtain ⟨h0, hinv⟩ := hun l hx hl
      refine isUnitIn_pow ⟨hmemB _ (hzA l), (map_ne_zero _).2 h0, ?_⟩ _
      show (algebraMap K₁ K₂ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc l))⁻¹ ∈ R'
      rw [← map_inv₀]; exact hmemB _ hinv
    · rw [zc.C.α_zero l hx, pow_zero]; exact ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩
  set d := ∏ l ∈ Jᶜ, ax l ^ zc.C.α l with hd
  set c := (∏ i ∈ I, lam i ^ α i) * ∏ i ∈ Iᶜ, X i ^ α i with hc
  have hdU' : IsUnitIn R' d := isUnitIn_prod _ _ hdU
  have hcU : IsUnitIn R' c := ExistsZariskiChartOnPolynomialExtension.isUnitIn_mul (isUnitIn_prod _ _ fun i hi => isUnitIn_pow (hlamU i hi) _)
    (isUnitIn_prod _ _ fun i hi => isUnitIn_pow (hXU i (Finset.mem_compl.1 hi)) _)
  have h1 : ∏ l ∈ J, ax l ^ zc.C.α l = ∏ i : {i // i ∈ I}, ax (μ i).1 ^ α i.1 := by
    rw [← Finset.prod_coe_sort J, ← Equiv.prod_comp μ]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← hαm i.1 i.2]
  have h4 : ∀ i : {i // i ∈ I}, ax (μ i).1 ^ α i.1 * lam i.1 ^ α i.1 = X i.1 ^ α i.1 := by
    intro i
    rw [← mul_pow]
    congr 1
    simp only [hax, hlam, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.fiberCoordinate, dif_pos i.2]
    exact mul_div_cancel₀ _ ((map_ne_zero _).2 (hx0 i.1 i.2))
  have E : algebraMap K₁ K₂ (∏ l, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc l ^ zc.C.α l) * c = (∏ i, X i ^ α i) * d := by
    rw [map_prod]
    simp only [map_pow]
    rw [← Finset.prod_mul_prod_compl J, ← Finset.prod_mul_prod_compl I (fun i => X i ^ α i), hc]
    have e1 : (∏ l ∈ J, algebraMap K₁ K₂ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc l) ^ zc.C.α l) = ∏ l ∈ J, ax l ^ zc.C.α l := rfl
    have e2 : (∏ l ∈ Jᶜ, algebraMap K₁ K₂ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc l) ^ zc.C.α l) = d := rfl
    rw [e1, e2, h1, ← Finset.prod_coe_sort I (fun i => lam i ^ α i), ← Finset.prod_coe_sort I (fun i => X i ^ α i)]
    rw [← Finset.prod_congr rfl (fun i _ => h4 i), Finset.prod_mul_distrib]
    ring
  have hval : algebraMap K₁ K₂ ((∏ i, zc.xA i ^ zc.C.α i : zc.A) : K₁) = (d * c⁻¹) * ∏ i, X i ^ α i := by
    rw [hm, show d * c⁻¹ * ∏ i, X i ^ α i = (∏ i, X i ^ α i) * d / c by ring, eq_div_iff hcU.2.1]
    exact E
  rw [hval]
  have hu := ExistsZariskiChartOnPolynomialExtension.isUnitIn_mul hdU' (isUnitIn_inv hcU)
  exact ExistsTorsorWithMonomialBoundaryNoetherian.spanIn_unit_mul hu.1 hu.2.2 hu.2.1

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm
