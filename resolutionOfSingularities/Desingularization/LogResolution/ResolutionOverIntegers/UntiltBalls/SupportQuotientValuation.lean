import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.HahnSeriesUnitBall
import Desingularization.LogResolution.HahnFieldEmbeddings.HahnEmbedding
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HahnSeriesUnitBall

open NNReal Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords

variable {p : ℕ} [Fact p.Prime]

def valuationOfFun {R : Type*} [CommRing R] (w : R → ℝ≥0) (hw : IsMulUltrametricSeminorm w) : Valuation R ℝ≥0 where
  toFun := w
  map_zero' := hw.1
  map_one' := hw.2.1
  map_mul' := hw.2.2.1
  map_add_le_max' := hw.2.2.2

section
variable {N : ℕ} (w : MvPolynomial (Fin N) (ZMod p) → ℝ≥0) (hw : IsMulUltrametricSeminorm w)

abbrev suppQuotient := MvPolynomial (Fin N) (ZMod p) ⧸ (valuationOfFun w hw).supp

abbrev suppQuotientFractionRing := FractionRing (suppQuotient w hw)

theorem nonZeroDivisors_le_primeCompl_supp : nonZeroDivisors (suppQuotient w hw) ≤ ((valuationOfFun w hw).onQuot le_rfl).supp.primeCompl := by
  intro y hy hy0
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  have h0 : (valuationOfFun w hw) a = 0 := hy0
  have h1 : Ideal.Quotient.mk (valuationOfFun w hw).supp a = 0 := Ideal.Quotient.eq_zero_iff_mem.2 h0
  exact nonZeroDivisors.ne_zero hy h1

noncomputable def fractionRingValuation : Valuation (suppQuotientFractionRing w hw) ℝ≥0 :=
  ((valuationOfFun w hw).onQuot le_rfl).extendToLocalization (nonZeroDivisors_le_primeCompl_supp w hw) (suppQuotientFractionRing w hw)

theorem valuation_algebraMap_mk_eq (a : MvPolynomial (Fin N) (ZMod p)) :
    fractionRingValuation w hw (algebraMap (suppQuotient w hw) (suppQuotientFractionRing w hw) (Ideal.Quotient.mk _ a)) = w a := by
  rw [fractionRingValuation, Valuation.extendToLocalization_apply_map_apply]; rfl

include hw in
theorem apply_C_eq_one_of_ne_zero {c : ZMod p} (hc : c ≠ 0) : w (MvPolynomial.C c) = 1 := by
  have hp : p - 1 ≠ 0 := by have := (Fact.out : p.Prime).one_lt; omega
  have h1 : (valuationOfFun w hw) (MvPolynomial.C c) ^ (p - 1) = 1 := by
    rw [← map_pow, ← map_pow, ZMod.pow_card_sub_one_eq_one hc, map_one, map_one]
  exact (pow_eq_one_iff_of_nonneg (by positivity) hp).1 h1

theorem valuation_algebraMap_eq_one_of_ne_zero (c : ZMod p) (hc : c ≠ 0) : fractionRingValuation w hw (algebraMap (ZMod p) (suppQuotientFractionRing w hw) c) = 1 := by
  rw [IsScalarTower.algebraMap_apply (ZMod p) (suppQuotient w hw) (suppQuotientFractionRing w hw),
    show algebraMap (ZMod p) (suppQuotient w hw) c = Ideal.Quotient.mk _ (MvPolynomial.C c) from rfl, valuation_algebraMap_mk_eq]
  exact apply_C_eq_one_of_ne_zero w hw hc

theorem trdeg_lt_alephZero : Algebra.trdeg (ZMod p) (suppQuotientFractionRing w hw) < Cardinal.aleph0 := by
  have : Algebra.EssFiniteType (ZMod p) (suppQuotientFractionRing w hw) :=
    inferInstanceAs (Algebra.EssFiniteType (ZMod p) (Localization (nonZeroDivisors (suppQuotient w hw))))
  exact _root_.trdeg_lt_aleph0 (ZMod p) (suppQuotientFractionRing w hw)
end

theorem of_forall_finite_trdeg_exists_isometry {κ L : Type} [Field κ] [Algebra (ZMod p) κ] [Field L] [CharP L p] [IsAlgClosed L]
    (hE : ∀ (K : Type) [Field K] [Algebra (ZMod p) K], Algebra.trdeg (ZMod p) K < Cardinal.aleph0 →
      ∀ v : Valuation K ℝ≥0, (∀ c : ZMod p, c ≠ 0 → v (algebraMap (ZMod p) K c) = 1) →
        ∃ P : K →ₐ[ZMod p] Desingularization.AbsorbingWords.RealHahnSeries κ, ∀ f, ‖P f‖₊ = v f)
    (ι : κ →+* L) : SeminormEqEvalZMod (unitBallValued p (L := L)) := by
  intro N w hw hw1
  obtain ⟨P, hP⟩ := hE (suppQuotientFractionRing w hw) (trdeg_lt_alephZero w hw) (fractionRingValuation w hw) (valuation_algebraMap_eq_one_of_ne_zero w hw)
  let g : MvPolynomial (Fin N) (ZMod p) →+* Desingularization.AbsorbingWords.RealHahnSeries L :=
    (Desingularization.AbsorbingWords.RealHahnSeries.map ι).comp ((P : suppQuotientFractionRing w hw →+* Desingularization.AbsorbingWords.RealHahnSeries κ).comp
      ((algebraMap (suppQuotient w hw) (suppQuotientFractionRing w hw)).comp (Ideal.Quotient.mk _)))
  have hg : ∀ a, ‖g a‖ = w a := fun a => by
    show ‖Desingularization.AbsorbingWords.RealHahnSeries.map ι (P (algebraMap (suppQuotient w hw) (suppQuotientFractionRing w hw) (Ideal.Quotient.mk _ a)))‖ = w a
    rw [Desingularization.AbsorbingWords.RealHahnSeries.norm_map, ← coe_nnnorm, hP, valuation_algebraMap_mk_eq]
  let τ : Fin N → UnitBall L := fun i =>
    ⟨g (MvPolynomial.X i), by rw [mem_unitBallSubring_iff, hg]; exact_mod_cast hw1 _⟩
  refine ⟨τ, fun f => NNReal.coe_injective ?_⟩
  rw [unitBallValued_v, coe_normValuation, ← hg f]
  have key : ((unitBallSubring L).subtype).comp
      (MvPolynomial.eval₂Hom (ZMod.castHom (dvd_refl p) (UnitBall L)) τ) = g := by
    apply MvPolynomial.ringHom_ext
    · intro c
      exact RingHom.congr_fun (Subsingleton.elim (((unitBallSubring L).subtype).comp
        ((MvPolynomial.eval₂Hom (ZMod.castHom (dvd_refl p) (UnitBall L)) τ).comp MvPolynomial.C))
        (g.comp MvPolynomial.C)) c
    · intro i
      simp [τ]
  exact congrArg (‖·‖) (RingHom.congr_fun key f).symm

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HahnSeriesUnitBall
