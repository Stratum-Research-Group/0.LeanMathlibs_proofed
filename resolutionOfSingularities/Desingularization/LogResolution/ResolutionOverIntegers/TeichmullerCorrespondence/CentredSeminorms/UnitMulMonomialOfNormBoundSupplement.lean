import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.UnitMulMonomialOfNormBound
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.JacobianNormLowerBound
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.JacobianNormLowerBoundSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.MonomialDivisibility
namespace Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.UnitMulMonomialOfNormBoundSupplement
section
open IsLocalRing
universe u

section

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsUnitMulMonomialOfNormGe.isChartPoint_of_mem {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K} {R : Subalgebra k K} (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety X) (hR : R ∈ X) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsChartPoint R := by
  obtain ⟨⟨s, -, -, hs, rfl⟩, -⟩ := hX
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, hA, hRA⟩ := hR
  exact ⟨A, hs A hA, hRA⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsUnitMulMonomialOfNormGe.toFun_zero (w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm k K) : w.v 0 = 0 :=
  (w.supp 0 w.R.zero_mem).2 fun hu => hu.2.1 rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsUnitMulMonomialOfNormGe.toFun_pos_of_point_eq_top (w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm k K) (hw : w.R = ⊤) {f : K} (hf : f ≠ 0) : 0 < w.v f := by
  have hm : ∀ x : K, x ∈ w.R := fun x => by rw [hw]; exact Algebra.mem_top
  refine lt_of_le_of_ne (w.nonneg f) fun h => ?_
  exact (w.supp f (hm f)).1 h.symm ⟨hm f, hf, hm _⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsUnitMulMonomialOfNormGe.toFun_div_le_one_of_le (w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm k K) (hw : w.R = ⊤) {a b : K} (hb : b ≠ 0) (hab : w.v a ≤ w.v b) :
    w.v (a / b) ≤ 1 := by
  have hm : ∀ x : K, x ∈ w.R := fun x => by rw [hw]; exact Algebra.mem_top
  have h1 : w.v (a / b) * w.v b = w.v a := by
    rw [← w.mul _ (hm _) _ (hm _), div_mul_cancel₀ a hb]
  exact le_of_mul_le_mul_right (by rw [h1, one_mul]; exact hab) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsUnitMulMonomialOfNormGe.toFun_pos_of_point_eq_top w hw hb)

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.isUnitMulMonomialOfNormGe_of_valuativeCriterion (k : Type u) [CommRing k] (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativeCriterion (k := k)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsUnitMulMonomialOfNormGe k := by
  intro K _ _ _ X R hX hR _ _ s x μ₀ Del hx hle
  have hpt : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsChartPoint R := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsUnitMulMonomialOfNormGe.isChartPoint_of_mem hX hR
  have : IsDomain R := _root_.IsRegularLocalRing.isDomain R
  have hP0 : ((∏ l, x l ^ μ₀ l : R) : K) ≠ 0 := by
    intro h
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsUnitMulMonomialOfNormGe.prod_pow_ne_zero x hx μ₀ (Subtype.ext (by simpa using h))
  obtain ⟨w₀, hw₀, hc₀⟩ := hV.ex hpt
  have hD0 : (Del : K) ≠ 0 := by
    intro h
    have h1 := hle w₀ hw₀ hc₀
    rw [h, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsUnitMulMonomialOfNormGe.toFun_zero] at h1
    exact absurd h1 (not_le.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsUnitMulMonomialOfNormGe.toFun_pos_of_point_eq_top w₀ hw₀ hP0))
  have hmem : ((∏ l, x l ^ μ₀ l : R) : K) / Del ∈ R :=
    (hV.mem hpt).2 fun w hw hc => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsUnitMulMonomialOfNormGe.toFun_div_le_one_of_le w hw hD0 (hle w hw hc)
  have hdvd : Del ∣ ∏ l, x l ^ μ₀ l := by
    refine ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
    show ((∏ l, x l ^ μ₀ l : R) : K) = (Del : K) * (((∏ l, x l ^ μ₀ l : R) : K) / Del)
    field_simp
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.dvdMonomialIsUnitMulMonomial R s x μ₀ Del hx hdvd

end

end Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.UnitMulMonomialOfNormBoundSupplement
