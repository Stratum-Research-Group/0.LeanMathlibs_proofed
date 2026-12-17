import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerLiftModPow
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerLiftModPowSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.TeichmullerLift
section
open WittVector

universe u w

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n : ℕ} {S : Type w} [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.strictMono_succ : StrictMono (fun m : ℕ => m + 1) := fun _ _ h => Nat.succ_lt_succ h

variable (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (τ : S →+* O)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.lift : S →+* WittVector p O :=
  IsAdicComplete.StrictMono.liftRingHom (Ideal.span {((p : ℕ) : WittVector p O)}) _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.strictMono_succ
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.liftModPow C τ) (fun {m} => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.factorPow_comp_liftModPow C τ m)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.mk_lift (m : ℕ) (s : S) :
    Ideal.Quotient.mk ((Ideal.span {((p : ℕ) : WittVector p O)}) ^ (m + 1)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.lift C τ s) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.liftModPow C τ m s :=
  IsAdicComplete.StrictMono.mk_liftRingHom (n := m)
    (Ideal.span {((p : ℕ) : WittVector p O)}) _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.strictMono_succ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.liftModPow C τ) _ s

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.isTeichmullerLift_lift : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift C τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.lift C τ) := by
  constructor
  · refine RingHom.ext fun s => ?_
    have h := RingHom.congr_fun (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.liftModPow_spec C τ 0).1 s
    rw [RingHom.comp_apply, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.mk_lift C τ 0 s, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.quotientConstantCoeff_mk] at h
    exact h
  · intro i
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.eq_of_forall_mk_pow_eq
    intro m
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.mk_lift]
    have h := RingHom.congr_fun (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.liftModPow_spec C τ m).2 (MvPolynomial.X i)
    simpa [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.teichmullerEval, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.coord] using h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.unique (j1 j2 : S →+* WittVector p O) (h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift C τ j1) (h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift C τ j2) :
    j1 = j2 := by
  have hg : ∀ (m : ℕ) (j : S →+* WittVector p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift C τ j →
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.quotientConstantCoeff m).comp ((Ideal.Quotient.mk
        ((Ideal.span {((p : ℕ) : WittVector p O)}) ^ (m + 1))).comp j) = τ :=
    fun m j hj => RingHom.ext fun s => by
      show _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.quotientConstantCoeff m (Ideal.Quotient.mk _ (j s)) = τ s
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.quotientConstantCoeff_mk]
      exact RingHom.congr_fun hj.1 s
  have hc : ∀ (m : ℕ) (j : S →+* WittVector p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift C τ j →
      ((Ideal.Quotient.mk
        ((Ideal.span {((p : ℕ) : WittVector p O)}) ^ (m + 1))).comp j).comp C.τ =
        (Ideal.Quotient.mk _).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.teichmullerEval C τ) := fun m j hj => by
    rw [RingHom.comp_assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.comp_coordMap_eq_teichmullerEval C τ j hj]
  refine RingHom.ext fun s => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.eq_of_forall_mk_pow_eq _ _ fun m => ?_
  have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.lift_mod_pow_unique C τ m _ _ (hg m j1 h1) (hg m j2 h2) (hc m j1 h1) (hc m j2 h2)
  exact RingHom.congr_fun h s

end

section

universe u w

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.exists_unique_teichmuller_lift (n : ℕ) (S : Type w) [CommRing S] : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUniqueTeichmullerLift (p := p) (O := O) n S :=
  fun C τ => ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.lift C τ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.isTeichmullerLift_lift C τ,
    fun j hj => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.unique C τ j _ hj (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.isTeichmullerLift_lift C τ)⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.teichmuller_lift_isPointLift (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLiftIsPointLift V n S := by
  intro C τ j ht hj
  refine ⟨⟨fun i _ => ⟨1, isUnit_one, by rw [mul_one]; exact hj.2 i⟩, ht.1, ht.2⟩, ?_⟩
  have hFF : j (C.equation p) =
      (p : WittVector p O) - WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ) * j C.g := by
    simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer, map_prod, hj.2]
  rw [hFF]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isDistinguishedSubTeichmuller V _ _ ht.2

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.TeichmullerLift
