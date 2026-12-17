import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.WittResidue
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.ChartSubalgebraAwayMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.GradedEvaluation
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm
open AddMonoidAlgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.WittResidue
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin (evalTorusPoint)
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.WittResidue.constantCoeffAlgHom (n : ℕ) : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O :=
  { (MvPowerSeries.constantCoeff : MvPowerSeries (Fin n) (WittVector p O) →+* WittVector p O) with
    commutes' := fun r => by simp [MvPowerSeries.algebraMap_apply] }

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.WittResidue.isOpenUnitBallPoint_constantCoeffAlgHom (V : PerfectCompleteValuation p O) (n : ℕ) : IsOpenUnitBallPoint V (0 : Fin n → O) (constantCoeffAlgHom n) :=
  ⟨fun i => by simp, fun i => by simp [constantCoeffAlgHom]⟩

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.WittResidue.liftResidueUnit (V : PerfectCompleteValuation p O) (x : (ResidueField V)ˣ) : Oˣ :=
  (isUnit_of_not_mem_maximalIdeal V (x := (Ideal.Quotient.mk_surjective (x : ResidueField V)).choose) (by
    intro h
    apply x.ne_zero
    rw [← (Ideal.Quotient.mk_surjective (x : ResidueField V)).choose_spec]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h)).unit

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.WittResidue.residueUnits_liftResidueUnit (V : PerfectCompleteValuation p O) {l : ℕ} (t : Fin l → (ResidueField V)ˣ) :
    residueUnits V (fun i => liftResidueUnit V (t i)) = t := by
  funext i
  ext
  simp [residueUnits, liftResidueUnit, (Ideal.Quotient.mk_surjective ((t i : ResidueField V))).choose_spec]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.WittResidue.residueUnits_one (V : PerfectCompleteValuation p O) {l : ℕ} : residueUnits V (1 : Fin l → Oˣ) = 1 := by
  funext i
  simp [residueUnits]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.WittResidue.centerTorusPoint (n : ℕ) {l : ℕ} (γ : Fin l → Oˣ) : PolydiscPoint p O n l := (0, constantCoeffAlgHom n, γ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.WittResidue.wittResidue_eq_of_algebraMap_eq (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {x y : WittVector p O}
    (h : algebraMap (UntiltRing V ξ) (UntiltField V ξ) (Ideal.Quotient.mk _ x) = algebraMap (UntiltRing V ξ) (UntiltField V ξ) (Ideal.Quotient.mk _ y)) :
    wittResidue V x = wittResidue V y := by
  have h1 := IsFractionRing.injective (UntiltRing V ξ) (UntiltField V ξ) h
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton'] at h1
  obtain ⟨z, hz⟩ := h1
  rw [← sub_eq_zero, ← map_sub, ← hz, map_mul, wittResidue_eq_zero_of_isDistinguished V hξ, mul_zero]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.WittResidue.residueFunction (V : PerfectCompleteValuation p O) {K' : Type u} {n l : ℕ} (E : K' → LaurentPowerSeries p O n l) (a : K')
    (t : Fin l → (ResidueField V)ˣ) : ResidueField V :=
  evalTorusPoint t (residueLaurentPolynomial V (E a))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.WittResidue.wittResidue_evalLaurent_eq_residueFunction (V : PerfectCompleteValuation p O) {K' : Type u} {n l : ℕ} (E : K' → LaurentPowerSeries p O n l) (a : K') (q : PolydiscPoint p O n l)
    (hq : IsOpenUnitBallPoint V q.1 q.2.1) : wittResidue V (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.evalLaurent (E a) q) = residueFunction V E a (residueUnits V q.2.2) :=
  wittResidue_evalLaurent V (E a) q hq

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.WittResidue
