import Mathlib
import Foliation.EquivariantResolution.LiftInductionStatements
import Foliation.EquivariantResolution.BlowupLiftStatements
import Foliation.EquivariantResolution.DerivationSheafStatement
import ResolutionCharZero.Blowup.Sequence

universe u

open AlgebraicGeometry CategoryTheory Opposite

namespace Foliation.EquivariantResolution

open Statement Hironaka

def withStructMap {k : Type u} [Field k] {X : Scheme.{u}} {p q : X ⟶ Spec (CommRingCat.of k)} (h : q = p)
    (θ : SchemeDerivation k X p) : SchemeDerivation k X q where
  der := θ.der
  isDerivation := by subst h; exact θ.isDerivation
  map_restrict := θ.map_restrict

@[simp] theorem withStructMap_der {k : Type u} [Field k] {X : Scheme.{u}} {p q : X ⟶ Spec (CommRingCat.of k)}
    (h : q = p) (θ : SchemeDerivation k X p) : (withStructMap h θ).der = θ.der := rfl

theorem liftsPreserveMarkedIdealAndBoundary_of_liftPreservesBlowupTransforms (hT : LiftPreservesBlowupTransforms.{u}) (hC : PreservesComapOfLift.{u}) : LiftsPreserveMarkedIdealAndBoundary.{u} := by
  intro k _ X p I m E s θ θs hI hE h0 hstep i hi
  induction i with
  | zero =>
    refine ⟨?_, fun D hD => ?_⟩
    · rw [s.ideal_zero]
      exact hC k _ _ p _ _ θ (θs 0) I h0 hI
    · rw [s.boundary_zero, List.mem_map] at hD
      obtain ⟨D', hD', rfl⟩ := hD
      exact hC k _ _ p _ _ θ (θs 0) D' h0 (hE D' hD')
  | succ i ih =>
    have hlt : i < s.toBlowupSeq.length := hi
    obtain ⟨ihI, ihB⟩ := ih (Nat.le_of_lt hlt)
    obtain ⟨hcen, hlift⟩ := hstep i hlt
    have hsm : s.toBlowupSeq.blowupMap i ≫ s.toBlowupSeq.structMap i ≫ p =
        s.toBlowupSeq.structMap (i + 1) ≫ p := by
      rw [s.toBlowupSeq.structMap_succ, Category.assoc]
    let θ' := withStructMap hsm (θs (i + 1))
    have hlift' : θ'.IsLift (s.toBlowupSeq.blowupMap i) (θs i) := hlift
    obtain ⟨hex, hctl, hstr⟩ := hT k _ _ (s.toBlowupSeq.structMap i ≫ p) (s.toBlowupSeq.blowupMap i)
      (s.toBlowupSeq.center i) (s.toBlowupSeq.isBlowup i hlt) (θs i) θ' hcen hlift'
    refine ⟨?_, fun D hD => ?_⟩
    · exact hctl (s.ideal i) (s.ideal (i + 1)) m ihI (s.ideal_succ i hlt)
    · rw [s.boundary_succ i hlt, List.mem_append, List.mem_map, List.mem_singleton] at hD
      rcases hD with ⟨D', hD', rfl⟩ | rfl
      · exact hstr D' (ihB D' hD')
      · exact hex

end Foliation.EquivariantResolution
