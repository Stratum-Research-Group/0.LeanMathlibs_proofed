import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.HahnSeriesValuationField
import Desingularization.LogResolution.HahnFieldEmbeddings.HahnEmbedding
import Mathlib.FieldTheory.PerfectClosure
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PerfectCompleteValuationField

open NNReal Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u

variable {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]

def valuationOfSeminorm {R : Type*} [CommRing R] (w : R → ℝ≥0) (hw : IsMulUltrametricSeminorm w) : Valuation R ℝ≥0 where
  toFun := w
  map_zero' := hw.1
  map_one' := hw.2.1
  map_mul' := hw.2.2.1
  map_add_le_max' := hw.2.2.2

section
variable {N : ℕ} (w : MvPolynomial (Fin N) (PerfectClosure κ p) → ℝ≥0) (hw : IsMulUltrametricSeminorm w)

abbrev QuotientBySupport := MvPolynomial (Fin N) (PerfectClosure κ p) ⧸ (valuationOfSeminorm w hw).supp

abbrev QuotientFractionField := FractionRing (QuotientBySupport w hw)

theorem nonZeroDivisors_le_primeCompl_supp : nonZeroDivisors (QuotientBySupport w hw) ≤ ((valuationOfSeminorm w hw).onQuot le_rfl).supp.primeCompl := by
  intro y hy hy0
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  have h0 : (valuationOfSeminorm w hw) a = 0 := hy0
  have : Ideal.Quotient.mk (valuationOfSeminorm w hw).supp a = 0 := Ideal.Quotient.eq_zero_iff_mem.2 h0
  exact nonZeroDivisors.ne_zero hy this

noncomputable def fractionFieldValuation : Valuation (QuotientFractionField w hw) ℝ≥0 :=
  ((valuationOfSeminorm w hw).onQuot le_rfl).extendToLocalization (nonZeroDivisors_le_primeCompl_supp w hw) (QuotientFractionField w hw)

theorem fractionFieldValuation_algebraMap_mk (a : MvPolynomial (Fin N) (PerfectClosure κ p)) :
    fractionFieldValuation w hw (algebraMap (QuotientBySupport w hw) (QuotientFractionField w hw) (Ideal.Quotient.mk _ a)) = w a := by
  rw [fractionFieldValuation, Valuation.extendToLocalization_apply_map_apply]; rfl

include hw in
theorem apply_C_eq_one_of_ne_zero (hw1 : ∀ g, w g ≤ 1) {c : PerfectClosure κ p} (hc : c ≠ 0) : w (MvPolynomial.C c) = 1 := by
  have h1 : w (MvPolynomial.C c) * w (MvPolynomial.C c⁻¹) = 1 := by
    rw [← hw.2.2.1, ← map_mul, mul_inv_cancel₀ hc, map_one, hw.2.1]
  apply le_antisymm (hw1 _)
  calc (1 : ℝ≥0) = w (MvPolynomial.C c) * w (MvPolynomial.C c⁻¹) := h1.symm
    _ ≤ w (MvPolynomial.C c) * 1 := mul_le_mul_of_nonneg_left (hw1 _) (by positivity)
    _ = w (MvPolynomial.C c) := mul_one _

theorem fractionFieldValuation_algebraMap_eq_one (hw1 : ∀ g, w g ≤ 1) (c : PerfectClosure κ p) (hc : c ≠ 0) :
    fractionFieldValuation w hw (algebraMap (PerfectClosure κ p) (QuotientFractionField w hw) c) = 1 := by
  rw [IsScalarTower.algebraMap_apply (PerfectClosure κ p) (QuotientBySupport w hw) (QuotientFractionField w hw),
    show algebraMap (PerfectClosure κ p) (QuotientBySupport w hw) c = Ideal.Quotient.mk _ (MvPolynomial.C c) from rfl, fractionFieldValuation_algebraMap_mk]
  exact apply_C_eq_one_of_ne_zero w hw hw1 hc

theorem trdeg_quotientFractionField_lt_alephZero : Algebra.trdeg (PerfectClosure κ p) (QuotientFractionField w hw) < Cardinal.aleph0 := by
  have : Algebra.EssFiniteType (PerfectClosure κ p) (QuotientFractionField w hw) :=
    inferInstanceAs (Algebra.EssFiniteType (PerfectClosure κ p) (Localization (nonZeroDivisors (QuotientBySupport w hw))))
  exact _root_.trdeg_lt_aleph0 (PerfectClosure κ p) (QuotientFractionField w hw)
end

theorem boundedSeminormsArePullbacks_of_exists_valuationEmbedding {κ' L : Type u} [Field κ'] [Algebra (PerfectClosure κ p) κ'] [Field L] [CharP L p]
    [IsAlgClosed L]
    (hE : ∀ (K : Type u) [Field K] [Algebra (PerfectClosure κ p) K],
      Algebra.trdeg (PerfectClosure κ p) K < Cardinal.aleph0 →
      ∀ v : Valuation K ℝ≥0, (∀ c : PerfectClosure κ p, c ≠ 0 → v (algebraMap (PerfectClosure κ p) K c) = 1) →
        ∃ P : K →ₐ[PerfectClosure κ p] Desingularization.AbsorbingWords.RealHahnSeries κ', ∀ f, ‖P f‖₊ = v f)
    (ι : κ' →+* L) : BoundedSeminormsArePullbacks (perfectCompleteValuation p (L := L)) κ := by
  intro N w hw hw1
  obtain ⟨P, hP⟩ := hE (QuotientFractionField w hw) (trdeg_quotientFractionField_lt_alephZero w hw) (fractionFieldValuation w hw) (fractionFieldValuation_algebraMap_eq_one w hw hw1)
  let g : MvPolynomial (Fin N) (PerfectClosure κ p) →+* Desingularization.AbsorbingWords.RealHahnSeries L :=
    (Desingularization.AbsorbingWords.RealHahnSeries.map ι).comp ((P : QuotientFractionField w hw →+* Desingularization.AbsorbingWords.RealHahnSeries κ').comp
      ((algebraMap (QuotientBySupport w hw) (QuotientFractionField w hw)).comp (Ideal.Quotient.mk _)))
  have hg : ∀ a, ‖g a‖ = w a := fun a => by
    show ‖Desingularization.AbsorbingWords.RealHahnSeries.map ι (P (algebraMap (QuotientBySupport w hw) (QuotientFractionField w hw) (Ideal.Quotient.mk _ a)))‖ = w a
    rw [Desingularization.AbsorbingWords.RealHahnSeries.norm_map, ← coe_nnnorm, hP, fractionFieldValuation_algebraMap_mk]
  refine ⟨g.codRestrict (closedUnitBallSubring L) (fun a => by rw [mem_closedUnitBallSubring, hg]; exact_mod_cast hw1 a), fun a => ?_⟩
  apply NNReal.coe_injective
  rw [perfectCompleteValuation_v_eq, coe_normValuation, ← hg a]
  rfl

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PerfectCompleteValuationField
