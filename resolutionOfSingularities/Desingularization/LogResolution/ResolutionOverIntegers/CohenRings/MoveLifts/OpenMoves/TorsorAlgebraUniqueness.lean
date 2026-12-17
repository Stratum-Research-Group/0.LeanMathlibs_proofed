import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.FormallyUnramifiedCongruence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.FormallyUnramifiedNilpotentUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem ringHom_eq_of_formallyUnramified_torsorAlgebra (Vp : PerfectCompleteValuation p O) : EqOfFormallyUnramifiedOfCongModLtOne Vp := by
  intro kb n S _ C J r r' lab ϖ ρ ρ' hU hϖ hx hθ ⟨ϖ', hϖ', hd⟩
  have hc : ρ.comp (polynomialToTorsorAlgebra p kb C J lab) = ρ'.comp (polynomialToTorsorAlgebra p kb C J lab) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      obtain ⟨z, rfl⟩ : ∃ z : ℤ, c = z := ⟨c.down, by ext; simp⟩
      simp
    · rintro (a | l)
      · simpa [polynomialToTorsorAlgebra] using hx a
      · simpa [polynomialToTorsorAlgebra] using hθ l
  let _ : Algebra (IntegralCoordinateRing kb r n) (TorsorAlgebra p C J r') := (polynomialToTorsorAlgebra p kb C J lab).toAlgebra
  let _ : Algebra (IntegralCoordinateRing kb r n) (O ⧸ Ideal.span {ϖ}) := (ρ.comp (polynomialToTorsorAlgebra p kb C J lab)).toAlgebra
  have _ : Algebra.FormallyUnramified (IntegralCoordinateRing kb r n) (TorsorAlgebra p C J r') := hU
  let g : TorsorAlgebra p C J r' →ₐ[IntegralCoordinateRing kb r n] O ⧸ Ideal.span {ϖ} :=
    { ρ with commutes' := fun _ => rfl }
  let g' : TorsorAlgebra p C J r' →ₐ[IntegralCoordinateRing kb r n] O ⧸ Ideal.span {ϖ} :=
    { ρ' with commutes' := fun x => (RingHom.congr_fun hc x).symm }
  have hI : IsNilpotent (Ideal.span {Ideal.Quotient.mk (Ideal.span {ϖ}) ϖ'}) := by
    obtain ⟨m, hm⟩ := isNilpotent_of_valuation_lt Vp ϖ ϖ' hϖ hϖ'
    exact ⟨m, by rw [Ideal.span_singleton_pow, hm, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]⟩
  have key := Algebra.FormallyUnramified.lift_unique _ hI g g'
    (AlgHom.ext fun e => Ideal.Quotient.eq.2 (hd e))
  exact RingHom.ext fun e =>
    congrArg (fun h : TorsorAlgebra p C J r' →ₐ[IntegralCoordinateRing kb r n] O ⧸ Ideal.span {ϖ} => h e) key

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence
