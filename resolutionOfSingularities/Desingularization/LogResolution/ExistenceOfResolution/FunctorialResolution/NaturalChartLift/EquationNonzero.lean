import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartExistence.EtaleDeformationData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.QuotientLiftMap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.BoundaryComplement
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAlongEtale
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionDomain.ZeroSectionDomain
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.CotangentIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.QuotientRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.CenterIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.CenterIdealSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.EquationNonzero
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.equation_ne_zero_in_localization {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S)
    [IsDomain (S ⧸ Ideal.span {C.equation p})]
    (hZ : ¬ IsUnit (Ideal.Quotient.mk (Ideal.span {C.equation p}) (∏ i, C.coord i ^ C.α i))) :
    ∀ (q : Ideal S) [q.IsPrime], C.equation p ∈ q → algebraMap S (Localization.AtPrime q) (C.equation p) ≠ 0 := by
  obtain ⟨M, hM, hxM⟩ := Ideal.exists_le_maximal (Ideal.span {(Ideal.Quotient.mk (Ideal.span {C.equation p})
    (∏ i, C.coord i ^ C.α i))}) (by rw [Ne, Ideal.span_singleton_eq_top]; exact hZ)
  set z := M.comap (Ideal.Quotient.mk (Ideal.span {C.equation p})) with hz
  haveI hzp : z.IsPrime := Ideal.comap_isPrime _ _
  have hxz : (∏ i, C.coord i ^ C.α i) ∈ z := hxM (Ideal.mem_span_singleton_self _)
  have hFFz : C.equation p ∈ z := by
    show Ideal.Quotient.mk _ _ ∈ M
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)]
    exact M.zero_mem
  obtain ⟨i, -, hi⟩ := Ideal.IsPrime.prod_mem_iff.1 hxz
  have hα : C.α i ≠ 0 := fun h0 => hzp.ne_top ((Ideal.eq_top_iff_one z).2 (by simpa [h0] using hi))
  have hti : C.coord i ∈ z := hzp.mem_of_pow_mem _ hi
  have hsplit := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.equation_eq_sub_coord_mul_of_exponent_ne_zero (p := p) C hα
  set hh := C.coord i ^ (C.α i - 1) * (∏ j ∈ Finset.univ.erase i, C.coord j ^ C.α j) * C.g
  have hpz : (p : S) ∈ z := by
    have : (p : S) = C.equation p + C.coord i * hh := by rw [hsplit]; ring
    rw [this]; exact z.add_mem hFFz (z.mul_mem_right _ hti)
  have hFF0 : algebraMap S (Localization.AtPrime z) (C.equation p) ≠ 0 := by
    intro h0
    obtain ⟨hy, hli⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.cotangent_linearIndependent_localization p C z (fun _ : Fin 1 => i) (fun a b _ => Subsingleton.elim a b)
      hpz (fun _ => hti)
    set L := Localization.AtPrime z
    have e1 : algebraMap S L (p : S) = algebraMap S L (C.coord i) * algebraMap S L hh := by
      have := congrArg (algebraMap S L) hsplit
      rw [map_sub, map_mul, h0] at this
      exact (sub_eq_zero.1 this.symm)
    have ha : algebraMap S L (C.coord i) ∈ maximalIdeal L := hy 1
    have hah : algebraMap S L (C.coord i) * algebraMap S L hh ∈ maximalIdeal L :=
      Ideal.mul_mem_right _ _ ha
    have hv0 : (maximalIdeal L).toCotangent ⟨_, hy 0⟩ =
        algebraMap L (ResidueField L) (algebraMap S L hh) • (maximalIdeal L).toCotangent ⟨_, hy 1⟩ := by
      have e2 : (⟨_, hy 0⟩ : maximalIdeal L) = ⟨_, hah⟩ := Subtype.ext e1
      rw [e2, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.toCotangent_mul_eq_residue_smul _ _ ha hah]
      rfl
    have := Fintype.linearIndependent_iff.1 hli
      ![1, -(algebraMap L (ResidueField L) (algebraMap S L hh))] (by
        rw [Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hv0, one_smul, neg_smul, add_neg_cancel]) 0
    simp at this
  intro q hq hFFq h0
  obtain ⟨⟨s, hs⟩, hsFF⟩ := (IsLocalization.map_eq_zero_iff q.primeCompl _ _).1 h0
  have : IsRegularLocalRing (Localization.AtPrime z) := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.isRegularLocalRing_localization C z
  have : IsDomain (Localization.AtPrime z) := _root_.IsRegularLocalRing.isDomain _
  have hs0 : algebraMap S (Localization.AtPrime z) s = 0 := by
    have h2 : algebraMap S (Localization.AtPrime z) s * algebraMap S _ (C.equation p) = 0 := by
      rw [← map_mul, hsFF, map_zero]
    exact (mul_eq_zero.1 h2).resolve_right hFF0
  obtain ⟨⟨w, hw⟩, hws⟩ := (IsLocalization.map_eq_zero_iff z.primeCompl _ _).1 hs0
  have h3 : Ideal.Quotient.mk (Ideal.span {C.equation p}) w * Ideal.Quotient.mk (Ideal.span {C.equation p}) s = 0 := by
    rw [← map_mul, hws, map_zero]
  rcases mul_eq_zero.1 h3 with h | h
  · exact hw ((Ideal.span_singleton_le_iff_mem _).2 hFFz (Ideal.Quotient.eq_zero_iff_mem.mp h))
  · exact hs ((Ideal.span_singleton_le_iff_mem _).2 hFFq (Ideal.Quotient.eq_zero_iff_mem.mp h))

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.EquationNonzero
