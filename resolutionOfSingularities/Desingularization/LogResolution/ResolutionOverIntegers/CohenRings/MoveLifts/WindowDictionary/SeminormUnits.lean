import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.WindowConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ValuationSubalgebraCenter
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GradedPieceMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.InverseOfDominating end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.InverseOfDominating
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm.uNorm_congr_of_span_eq {ξ ξ' : WittVector p O} (h : Ideal.span {ξ} = Ideal.span {ξ'}) (x : WittVector p O) :
    untiltNorm Vp ξ x = untiltNorm Vp ξ' x := by
  unfold untiltNorm
  congr 2
  ext c
  simp only [Set.mem_ofPred_eq]
  rw [Ideal.span_insert, Ideal.span_insert, h]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm.uNorm_mul_unit (ξ x : WittVector p O) {w : WittVector p O} (hw : IsUnit w) :
    untiltNorm Vp ξ (x * w) = untiltNorm Vp ξ x := by
  unfold untiltNorm
  congr 2
  ext c
  simp only [Set.mem_ofPred_eq]
  exact Ideal.mul_unit_mem_iff_mem _ hw

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm.isUnit_of_v_sub_one_lt_one {c : O} (hc : Vp.v (c - 1) < 1) : IsUnit c := by
  have h1 : Vp.v (c - 1) < Vp.v 1 := by rw [Vp.v.map_one]; exact hc
  have h2 : Vp.v (1 + (c - 1)) = Vp.v 1 := Vp.v.map_add_eq_of_lt_left h1
  have e : (1 : O) + (c - 1) = c := by ring
  rw [e] at h2
  exact isUnit_of_dvd_one (Vp.dvd_of_le 1 c (le_of_eq h2.symm))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm.untiltFieldNorm_algebraMap_mk (hCy : UntiltFieldIsValued Vp) {ξ : WittVector p O} (hd : IsDistinguished Vp ξ) (x : WittVector p O) :
    untiltFieldNorm Vp ξ (algebraMap (UntiltRing Vp ξ) (UntiltField Vp ξ) (Ideal.Quotient.mk _ x)) = untiltNorm Vp ξ x := by
  rw [(hCy ξ hd).2.2.2.2.2.1, (hCy ξ hd).1]

end

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {t : Fin mt → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm.seminorm_eq_untiltFieldNorm (P : UntiltPoint Vp k K' t) {x : K'} (hx : x ∈ P.R) : P.seminorm x = (untiltFieldNorm Vp P.ξ (P.η ⟨x, hx⟩) : ℝ) := by
  unfold UntiltPoint.seminorm; rw [dif_pos hx]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm.seminorm_eq_uNorm_teichmuller_of_isTiltAt (hCy : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K' t) {x : K'} {c : O} (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsTiltAt P x c) :
    P.seminorm x = (untiltNorm Vp P.ξ (WittVector.teichmuller p c) : ℝ) := by
  obtain ⟨hx, he⟩ := h
  rw [seminorm_eq_untiltFieldNorm P hx, he, untiltFieldNorm_algebraMap_mk hCy P.dist]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm.isUnit_of_seminorm_pos (hCy : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K' t) {x : K'} (h : 0 < P.seminorm x) : IsUnitIn P.R x := by
  have hx : x ∈ P.R := by
    by_contra hn; unfold UntiltPoint.seminorm at h; rw [dif_neg hn] at h; exact lt_irrefl _ h
  by_contra hn
  have h0 := (P.ker ⟨x, hx⟩).2 hn
  rw [seminorm_eq_untiltFieldNorm P hx, h0, ((hCy P.ξ P.dist).2.2.2.2.1 0).2 rfl] at h
  exact lt_irrefl _ (by exact_mod_cast h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm.seminorm_pow (hCy : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K' t) {x : K'} (hx : x ∈ P.R) (n : ℕ) : P.seminorm (x ^ n) = P.seminorm x ^ n := by
  induction n with
  | zero => simp [valuation_one hCy P]
  | succ n ih => rw [pow_succ, valuation_mul hCy P (pow_mem hx n) hx, ih, pow_succ]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm.seminorm_prod (hCy : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K' t) {ι : Type*} (s : Finset ι) (x : ι → K')
    (hx : ∀ i, x i ∈ P.R) : P.seminorm (∏ i ∈ s, x i) = ∏ i ∈ s, P.seminorm (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valuation_one hCy P]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, valuation_mul hCy P (hx a) (prod_mem fun i _ => hx i), ih]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm.valuation_eq_of_span_untiltGenerator_eq_of_sameValueAt (hCy : UntiltFieldIsValued Vp) (P Q : UntiltPoint Vp k K' t) (hξ : Ideal.span {P.ξ} = Ideal.span {Q.ξ}) {x : K'}
    (hP : x ∈ P.R) (hQ : x ∈ Q.R) (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SameValueAt P Q x hP hQ) : P.seminorm x = Q.seminorm x := by
  obtain ⟨a, b, hbP, hbQ, eP, eQ⟩ := h
  have := (hCy P.ξ P.dist).2.1
  have := (hCy Q.ξ Q.dist).2.1
  have nP := congrArg (untiltFieldNorm Vp P.ξ) eP
  have nQ := congrArg (untiltFieldNorm Vp Q.ξ) eQ
  rw [(hCy P.ξ P.dist).2.2.1, untiltFieldNorm_algebraMap_mk hCy P.dist, untiltFieldNorm_algebraMap_mk hCy P.dist] at nP
  rw [(hCy Q.ξ Q.dist).2.2.1, untiltFieldNorm_algebraMap_mk hCy Q.dist, untiltFieldNorm_algebraMap_mk hCy Q.dist, ← uNorm_congr_of_span_eq hξ, ← uNorm_congr_of_span_eq hξ] at nQ
  have hb0 : untiltNorm Vp P.ξ b ≠ 0 := by
    rw [← untiltFieldNorm_algebraMap_mk hCy P.dist]
    intro h0
    have := ((hCy P.ξ P.dist).2.2.2.2.1 _).1 h0
    exact hbP (IsFractionRing.injective (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ) (by rw [this, map_zero]))
  rw [seminorm_eq_untiltFieldNorm P hP, seminorm_eq_untiltFieldNorm Q hQ]
  congr 1
  exact mul_left_cancel₀ hb0 (nP.trans nQ.symm)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm
