import Mathlib
import Foliation.EquivariantResolution.MarkedConcatLift
import Foliation.EquivariantResolution.MonomialCenterPreservation
import Foliation.EquivariantResolution.BlowupLift

universe u

open AlgebraicGeometry CategoryTheory Opposite

namespace Foliation.EquivariantResolution

open Statement Hironaka

section OneStep

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} {Z : X.IdealSheafData}

theorem blowupDataProj_oneStep_succ (hsm : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p)) (hsnc : HasSNCWith p Z E)
    (hord : (Z.support : Set ↥X) ⊆ coSupport I m)
    (hdiv : ∃ B : (Desingularization.Blowup.blowup Z).IdealSheafData, (Z.comap (Desingularization.Blowup.blowup.proj Z)) ^ m * B = I.comap (Desingularization.Blowup.blowup.proj Z))
    (i : ℕ) :
    BlowupData.proj (MarkedBlowupData.oneStep p I m E Z hsm hsnc hord hdiv).toBlowupData (i + 1) =
      Desingularization.Blowup.blowup.proj Z := by
  induction i with
  | zero =>
    rw [BlowupData.proj_succ, BlowupData.proj_zero]
    exact Category.comp_id _
  | succ j ih =>
    rw [BlowupData.proj_succ, ih]
    exact Category.id_comp _

theorem markedDataLiftsDerivations_oneStep (hsm : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p)) (hsnc : HasSNCWith p Z E)
    (hord : (Z.support : Set ↥X) ⊆ coSupport I m)
    (hdiv : ∃ B : (Desingularization.Blowup.blowup Z).IdealSheafData, (Z.comap (Desingularization.Blowup.blowup.proj Z)) ^ m * B = I.comap (Desingularization.Blowup.blowup.proj Z))
    (hZ : ∀ θ : SchemeDerivation k X p, θ.Preserves I → (∀ D ∈ E, θ.Preserves D) → θ.Preserves Z) :
    MarkedDataLiftsDerivations (MarkedBlowupData.oneStep p I m E Z hsm hsnc hord hdiv) := by
  intro θ hI hE
  have hθZ := hZ θ hI hE
  obtain ⟨θ', hθ', -⟩ := existsUniqueLiftAlongBlowup_of_existsUniqueDerGlueOfAffineBasis existsUniqueDerGlueOfAffineBasis k X (Desingularization.Blowup.blowup Z) p (Desingularization.Blowup.blowup.proj Z) Z (Desingularization.Blowup.blowup.isBlowupAlongIdealSheaf_proj Z) θ hθZ
  have h0 : BlowupData.proj (MarkedBlowupData.oneStep p I m E Z hsm hsnc hord hdiv).toBlowupData 0 ≫ p = p := by
    rw [BlowupData.proj_zero]
    exact Category.id_comp p
  have h1 : ∀ j, BlowupData.proj (MarkedBlowupData.oneStep p I m E Z hsm hsnc hord hdiv).toBlowupData (j + 1) ≫ p =
      Desingularization.Blowup.blowup.proj Z ≫ p := fun j => congrArg (· ≫ p) (blowupDataProj_oneStep_succ hsm hsnc hord hdiv j)
  refine ⟨fun i => match i with
    | 0 => (withStructMap h0 θ : SchemeDerivation k X _)
    | j + 1 => (withStructMap (h1 j) θ' : SchemeDerivation k (Desingularization.Blowup.blowup Z) _), isLift_id_self θ, ?_⟩
  intro i hi
  have hi0 : i = 0 := Nat.lt_one_iff.mp hi
  subst hi0
  exact ⟨hθZ, hθ'⟩

end OneStep

theorem markedDataLiftsDerivations_monomialIterate (hT : LiftPreservesBlowupTransforms.{u}) (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (hV : T.Valid) (n : ℕ) :
    MarkedDataLiftsDerivations (MarkedBlowupData.monomialIterate hinv (emptyMarkedData T.structMap T.ideal T.mult T.boundary) n) := by
  induction n with
  | zero => exact markedDataLiftsDerivations_emptyMarkedData
  | succ n ih =>
    rw [MarkedBlowupData.monomialIterate_succ]
    unfold MarkedBlowupData.monomialStep
    split_ifs with h
    · refine markedDataLiftsDerivations_concat hT hinv _ _ ih (markedDataLiftsDerivations_oneStep _ _ _ _ ?_)
      intro θ _ hE
      have hN : AlgebraicGeometry.IsNoetherian
          ((MarkedBlowupData.monomialIterate hinv (emptyMarkedData T.structMap T.ideal T.mult T.boundary) n).obj
            (MarkedBlowupData.monomialIterate hinv (emptyMarkedData T.structMap T.ideal T.mult T.boundary) n).length) :=
        MarkedBlowupSeq.isNoetherian_obj effectiveCartierNoComponent hV
        (MarkedBlowupData.monomialIterate hinv (emptyMarkedData T.structMap T.ideal T.mult T.boundary) n).toMarkedSeq
        _ le_rfl
      exact centerIdealPreserved _ _ _ θ _ _ _ hE
    · exact ih

theorem monomialPrincipalizationLiftsDerivations_of_liftPreservesBlowupTransforms (hT : LiftPreservesBlowupTransforms.{u}) : MonomialPrincipalizationLiftsDerivations.{u} := by
  intro hinv T hV θ hI hE
  have := markedDataLiftsDerivations_monomialIterate hT hinv T hV
    (sInf {n : ℕ | MarkedBlowupData.Stalls hinv (emptyMarkedData T.structMap T.ideal T.mult T.boundary) n})
    θ hI hE
  exact (liftsAlongBlowupSeq_toSeq_iff _ _ _).2 this

end Foliation.EquivariantResolution
