import Mathlib
import Foliation.EquivariantResolution.OrderReductionStageSpec
import Foliation.EquivariantResolution.DerivationSheaf
import Foliation.EquivariantResolution.DerivationLiftLocalIso
import Foliation.EquivariantResolution.PreservedIdealSheaf
import ResolutionCharZero.Principalization.OrderReduction.MaxContactStep
import ResolutionCharZero.Principalization.OrderReduction.OrderRedBodyAssembly
import ResolutionCharZero.Principalization.OrderReduction.MaxContactCoverTriple
import ResolutionCharZero.Principalization.OrderReduction.CallBookkeeping
import ResolutionCharZero.Principalization.OrderReduction.TrackedHypersurface

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace Foliation.EquivariantResolution

open Statement Hironaka

def CoverTripleLiftsAlongCoverSeq : Prop :=
  ∀ (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u}) (n : ℕ),
    (∀ j : ℕ, DivisorReductionLiftsDerivations (fun d => d ≤ n) j ((kollarRules hres).stageDivisor n j)) →
    ∀ (T : MarkedTriple.{u}) (h : MaxContactFunctor.Hyp (fun d => d ≤ n) T)
      (θS : SchemeDerivation T.base (MaxContactStep.coverTriple T h.valid).scheme
        (MaxContactStep.coverTriple T h.valid).structMap),
      θS.Preserves (MaxContactStep.coverTriple T h.valid).ideal →
      (∀ D ∈ (MaxContactStep.coverTriple T h.valid).boundary, θS.Preserves D) →
      LiftsAlongBlowupData (MaxContactStep.coverSeq T h.valid isoInvariance
          (fun S _ j => (kollarRules hres).stageDivisor n j S)).toBlowupData
        (MaxContactStep.coverTriple T h.valid).structMap θS

theorem liftsAlongBlowupSeq_of_length_eq_zero {k : Type u} [Field k] {X : Scheme.{u}} (s : BlowupSeq X)
    (p : X ⟶ Spec (CommRingCat.of k)) (θ : SchemeDerivation k X p) (hs : s.length = 0) :
    LiftsAlongBlowupSeq s p θ := by
  obtain ⟨θ0, h0, -⟩ := existsUniqueLiftOpenImmersion k X (s.obj 0) p s.isoZero.hom θ
  have e : s.isoZero.hom ≫ p = s.structMap 0 ≫ p := by rw [BlowupSeq.structMap_zero]
  refine ⟨fun i => match i with
    | 0 => withStructMap' e θ0
    | _ + 1 => SchemeDerivation.zero k _ _, h0, fun i hi => ?_⟩
  omega

theorem liftsAlong_maxContactBody (hT : LiftsAlongStrictPullbackSeqIff.{u}) (hCL : OpensCoprodDescIsLocalIso.{u}) (T : MarkedTriple.{u})
    (hV : T.Valid) (hOB : T.OrderBounded)
    (rc : ∀ S : MarkedTriple.{u}, S.dim ≤ T.dim → ℕ → S.Seq)
    (hcore : ∀ (htrim : (MaxContactBody.trim T).Valid)
      (θS : SchemeDerivation T.base (MaxContactStep.coverTriple (MaxContactBody.trim T) htrim).scheme
        (MaxContactStep.coverTriple (MaxContactBody.trim T) htrim).structMap),
      (coSupport T.ideal T.mult).Nonempty →
      θS.Preserves (MaxContactStep.coverTriple (MaxContactBody.trim T) htrim).ideal →
      (∀ D ∈ (MaxContactStep.coverTriple (MaxContactBody.trim T) htrim).boundary, θS.Preserves D) →
      LiftsAlongBlowupData (MaxContactStep.coverSeq (MaxContactBody.trim T) htrim isoInvariance rc).toBlowupData
        (MaxContactStep.coverTriple (MaxContactBody.trim T) htrim).structMap θS)
    (θ : SchemeDerivation T.base T.scheme T.structMap) (hI : θ.Preserves T.ideal)
    (hBd : ∀ D ∈ T.boundary, θ.Preserves D) :
    LiftsAlongBlowupSeq (MaxContactBody.body isoInvariance T rc).toBlowupSeq T.structMap θ := by
  by_cases hne : coSupport T.ideal T.mult = ∅
  · rw [MaxContactBody.body_of_coSupport_eq_empty _ _ _ hV hne]
    exact liftsAlongBlowupSeq_of_length_eq_zero _ _ _ rfl
  have htrim : (MaxContactBody.trim T).Valid := OrderRedBody.trimValid T hV
  cases hd : MaxContactBody.descend (MaxContactBody.trim T)
      (MaxContactStep.coverTriple (MaxContactBody.trim T) htrim)
      (MaxContactStep.coverMap (MaxContactBody.trim T) htrim)
      (MaxContactStep.coverSeq (MaxContactBody.trim T) htrim isoInvariance rc) with
  | none =>
    rw [MaxContactStep.body_eq_emptySeq _ _ _ hV hne htrim hd]
    exact liftsAlongBlowupSeq_of_length_eq_zero _ _ _ rfl
  | some d =>
    rw [MaxContactStep.body_eq_remarkTriple _ _ _ hV hne htrim d hd]
    by_cases hm : d.IsMarked T.structMap T.ideal T.mult T.boundary
    swap
    · rw [MaxContactStep.remarkTriple_eq_emptySeq T d hm]
      exact liftsAlongBlowupSeq_of_length_eq_zero _ _ _ rfl
    rw [MaxContactStep.remarkTriple_toBlowupSeq T d hm]
    have hsp := MaxContactStep.isStrictPullbackSeq_of_descend_eq_some _ _ hd
    have hgood := MaxContactStep.isGoodCover_coverData _ htrim
      (OrderRedBody.starFacts.exists_goodCover _ htrim hOB)
    have hsurj : Function.Surjective (MaxContactStep.coverMap (MaxContactBody.trim T) htrim).base :=
      (MaxContactStep.surjective_coverMap_of_good _ htrim hgood).surj
    have hloc : ∀ x : (MaxContactStep.coverTriple (MaxContactBody.trim T) htrim).scheme,
        ∃ V : (MaxContactStep.coverTriple (MaxContactBody.trim T) htrim).scheme.Opens, x ∈ V ∧
          IsOpenImmersion (V.ι ≫ MaxContactStep.coverMap (MaxContactBody.trim T) htrim) :=
      fun x => hCL _ _ _ x
    obtain ⟨θS, hθS, -⟩ := existsUniqueLiftLocalIso T.base T.scheme _ T.structMap
      (MaxContactStep.coverMap (MaxContactBody.trim T) htrim) hloc θ
    refine (hT T.base T.scheme _ T.structMap _ hsurj hloc d.toSeq _ hsp θ θS hθS).2 ?_
    refine ((liftsAlongBlowupDataIffSeq T.base _ _ θS).1 _).2 ?_
    refine hcore htrim θS (Set.nonempty_iff_ne_empty.2 hne) ?_ ?_
    · have : LocallyOfFiniteType T.structMap := hV.locallyOfFiniteType
      have htu : θ.Preserves (MaxContactStep.tunedIdeal (MaxContactBody.trim T) htrim) :=
        ((preservesDerivIdealIterAndTuned T.base T.scheme T.structMap θ T.ideal hI).2 _ _)
      exact preservesComapOfLift T.base T.scheme _ T.structMap _ _ θ θS _ hθS htu
    · intro D hD'
      obtain ⟨D0, hD0, rfl⟩ := List.mem_map.1 hD'
      have hD0' : D0 ∈ T.boundary := (List.mem_filter.1 hD0).1
      exact preservesComapOfLift T.base T.scheme _ T.structMap _ _ θ θS _ hθS (hBd D0 hD0')

theorem orderReductionLiftsOfDivisorReduction_of_coverTripleLiftsAlongCoverSeq (hcore : CoverTripleLiftsAlongCoverSeq.{u}) (hT : LiftsAlongStrictPullbackSeqIff.{u})
    (hCL : OpensCoprodDescIsLocalIso.{u}) : OrderReductionLiftsOfDivisorReduction.{u} := by
  intro hres n hD T hV hdim hOB θ hI hBd
  exact liftsAlong_maxContactBody hT hCL T hV hOB _ (fun htrim θS hne hSI hSB =>
    hcore hres n hD (MaxContactBody.trim T) ⟨hdim, hOB, hne, htrim⟩ θS hSI hSB) θ hI hBd

end Foliation.EquivariantResolution
