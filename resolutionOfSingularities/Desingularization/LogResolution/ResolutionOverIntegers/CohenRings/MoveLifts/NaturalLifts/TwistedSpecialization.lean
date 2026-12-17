import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.CharacterGrading
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.LiftSpecialization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase)

universe u

namespace TwistedMoveLift.TeichmullerTwist

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K'] {l : ℕ} (G : TorusGrading k K' l)
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {tt : Fin mt → k}

noncomputable def teichmullerUnits (Q : UntiltPoint Vp k K' tt) (γ : Fin l → Oˣ) : Fin l → (UntiltField Vp Q.ξ)ˣ := fun i =>
  Units.map ((algebraMap (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ)).toMonoidHom.comp
    ((Ideal.Quotient.mk (Ideal.span {Q.ξ})).toMonoidHom.comp (WittVector.teichmuller p))) (γ i)

theorem characterValue_teichmullerUnits (Q : UntiltPoint Vp k K' tt) (γ : Fin l → Oˣ) (u : Fin l → ℤ) :
    (characterValue (teichmullerUnits Q γ) u : UntiltField Vp Q.ξ) =
      algebraMap (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ) (Ideal.Quotient.mk _ (teichmullerCharacter p γ u : WittVector p O)) := by
  let F : WittVector p O →* UntiltField Vp Q.ξ := (algebraMap (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ)).toMonoidHom.comp
    (Ideal.Quotient.mk (Ideal.span {Q.ξ})).toMonoidHom
  have e : characterValue (teichmullerUnits Q γ) u = Units.map F (teichmullerCharacter p γ u) := by
    simp only [characterValue, teichmullerCharacter, map_prod, map_zpow]
    rfl
  rw [e, Units.coe_map]
  rfl

variable (A : Subalgebra k K') (hA : G.IsHomogeneous A) (Q : UntiltPoint Vp k K' tt) (hAQ : A ≤ Q.R) (γ : Fin l → Oˣ)

noncomputable def specializationOn : A →+* UntiltField Vp Q.ξ :=
  (Q.η : Q.R →+* UntiltField Vp Q.ξ).comp (Subalgebra.inclusion hAQ).toRingHom

noncomputable def twistedSpecializationOn : A →+* UntiltField Vp Q.ξ :=
  letI := gradedRing G A hA
  twistByCharacter (gradingPiece G A) (teichmullerUnits Q γ) (specializationOn A Q hAQ)

theorem twistedEval_apply_of_mem_piece {u : Fin l → ℤ} {a : A} (ha : (a : K') ∈ G.pc u) :
    twistedSpecializationOn G A hA Q hAQ γ a = (characterValue (teichmullerUnits Q γ) u : UntiltField Vp Q.ξ) * Q.η ⟨a, hAQ a.2⟩ := by
  letI := gradedRing G A hA
  exact twistByCharacter_of_mem (gradingPiece G A) (teichmullerUnits Q γ) (specializationOn A Q hAQ) (show a ∈ gradingPiece G A u from ha)

variable [IsDomain (UntiltRing Vp Q.ξ)]

noncomputable abbrev twistedKernel : Ideal A := RingHom.ker (twistedSpecializationOn G A hA Q hAQ γ)

instance instIsPrimeTwistedKernel : (twistedKernel G A hA Q hAQ γ).IsPrime := RingHom.ker_isPrime _

noncomputable abbrev twistedSupport : Subalgebra k K' := localizationAt A (twistedKernel G A hA Q hAQ γ)

theorem twistedEval_isUnit_primeCompl : ∀ y : (twistedKernel G A hA Q hAQ γ).primeCompl, IsUnit (twistedSpecializationOn G A hA Q hAQ γ y) := by
  intro y
  have h : twistedSpecializationOn G A hA Q hAQ γ y ≠ 0 := fun h => y.2 (RingHom.mem_ker.mpr h)
  exact isUnit_iff_ne_zero.2 h

noncomputable def twistedSpecialization : twistedSupport G A hA Q hAQ γ →+* UntiltField Vp Q.ξ :=
  letI := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.algebraLocalizationAt A (twistedKernel G A hA Q hAQ γ)
  haveI := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.isLocalization_localizationAt A (twistedKernel G A hA Q hAQ γ) inferInstance
  IsLocalization.lift (M := (twistedKernel G A hA Q hAQ γ).primeCompl) (twistedEval_isUnit_primeCompl G A hA Q hAQ γ)

theorem twistedSpecialization_mk (x : A) :
    twistedSpecialization G A hA Q hAQ γ ⟨x, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ x.2⟩ = twistedSpecializationOn G A hA Q hAQ γ x := by
  let _ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.algebraLocalizationAt A (twistedKernel G A hA Q hAQ γ)
  have := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.isLocalization_localizationAt A (twistedKernel G A hA Q hAQ γ) inferInstance
  exact IsLocalization.lift_eq (M := (twistedKernel G A hA Q hAQ γ).primeCompl) (twistedEval_isUnit_primeCompl G A hA Q hAQ γ) x

theorem twistedSpecialization_eq_zero_iff (x : twistedSupport G A hA Q hAQ γ) :
    twistedSpecialization G A hA Q hAQ γ x = 0 ↔ ¬ IsUnitIn (twistedSupport G A hA Q hAQ γ) (x : K') := by
  obtain ⟨a, b, hb, e⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.exists_mul_eq_of_mem_localizationAt A (twistedKernel G A hA Q hAQ γ) inferInstance x x.2
  have hb0 := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.coe_ne_zero_of_notMem hb
  have e' : x * ⟨b, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ b.2⟩ = ⟨a, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ a.2⟩ :=
    Subtype.ext e
  have he := congrArg (twistedSpecialization G A hA Q hAQ γ) e'
  rw [map_mul, twistedSpecialization_mk, twistedSpecialization_mk] at he
  have hgb : twistedSpecializationOn G A hA Q hAQ γ b ≠ 0 := fun h => hb (RingHom.mem_ker.mpr h)
  have key : twistedSpecialization G A hA Q hAQ γ x = 0 ↔ a ∈ twistedKernel G A hA Q hAQ γ := by
    rw [RingHom.mem_ker, ← he]
    constructor
    · intro h; rw [h, zero_mul]
    · intro h; exact (mul_eq_zero.mp h).resolve_right hgb
  rw [key]
  constructor
  · rintro ha ⟨_, hx0, hxi⟩
    have e1 : x * ⟨(x : K')⁻¹, hxi⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hx0)
    have h3 := congrArg (twistedSpecialization G A hA Q hAQ γ) e1
    rw [map_mul, map_one, key.mpr ha, zero_mul] at h3
    exact zero_ne_one h3
  · intro hU
    by_contra ha
    apply hU
    have ha0 := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.coe_ne_zero_of_notMem ha
    have hx : (x : K') = a / b := by rw [eq_div_iff hb0, e]
    refine ⟨x.2, ?_, ?_⟩
    · rw [hx]; exact div_ne_zero ha0 hb0
    · rw [hx, inv_div, div_eq_mul_inv]
      exact Subalgebra.mul_mem _ (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ b.2)
        (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.inv_mem_localizationAt _ _ ha)

theorem algebraMap_mem_piece_zero (r : k) : algebraMap k K' r ∈ G.pc 0 := by
  rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ r G.one

theorem twistedSpecialization_algebraMap (r : k) : twistedSpecialization G A hA Q hAQ γ (algebraMap k (twistedSupport G A hA Q hAQ γ) r) = Q.η (algebraMap k Q.R r) := by
  have e : (algebraMap k (twistedSupport G A hA Q hAQ γ) r) =
      ⟨((algebraMap k A r : A) : K'), Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ (algebraMap k A r).2⟩ := Subtype.ext rfl
  rw [e, twistedSpecialization_mk, twistedEval_apply_of_mem_piece G A hA Q hAQ γ (algebraMap_mem_piece_zero G r), characterValue_zero, Units.val_one, one_mul]
  rfl

noncomputable def twistedPoint : UntiltPoint Vp k K' tt where
  ξ := Q.ξ
  dist := Q.dist
  R := twistedSupport G A hA Q hAQ γ
  η := twistedSpecialization G A hA Q hAQ γ
  ker := twistedSpecialization_eq_zero_iff G A hA Q hAQ γ
  adm := fun i => by rw [twistedSpecialization_algebraMap]; exact Q.adm i
  bdd := fun c => by rw [twistedSpecialization_algebraMap]; exact Q.bdd c

end

end TwistedMoveLift.TeichmullerTwist

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
