import Mathlib
import Foliation.EquivariantResolution.ConcatLift
import Foliation.EquivariantResolution.MarkedPreservation

universe u

open AlgebraicGeometry CategoryTheory Opposite

namespace Foliation.EquivariantResolution

open Statement Hironaka

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def MarkedDataLiftsDerivations (d : MarkedBlowupData p I m E) : Prop :=
  ∀ θ : SchemeDerivation k X p, θ.Preserves I → (∀ D ∈ E, θ.Preserves D) →
    ∃ θs, IsLiftFamilyAlongBlowupData d.toBlowupData p θ θs

theorem liftsAlongBlowupSeq_iff_isLiftFamilyAlongBlowupData_ofSeq (s : BlowupSeq X) (p : X ⟶ Spec (CommRingCat.of k)) (θ : SchemeDerivation k X p) :
    LiftsAlongBlowupSeq s p θ ↔ ∃ θs, IsLiftFamilyAlongBlowupData (BlowupData.ofSeq s) p θ θs := by
  have hs : ∀ i, s.structMap i ≫ p = BlowupData.proj (BlowupData.ofSeq s) i ≫ p := fun i =>
    congrArg (· ≫ p) (BlowupData.ofSeq_proj s i).symm
  constructor
  · rintro ⟨θs, h0, hst⟩
    exact ⟨fun i => withStructMap (hs i).symm (θs i), h0, fun i hi => hst i hi⟩
  · rintro ⟨θs, h0, hst⟩
    exact ⟨fun i => withStructMap (hs i) (θs i), h0, fun i hi => hst i hi⟩

theorem preserves_markedIdeal_boundary_of_isLiftFamilyAlongBlowupData (hT : LiftPreservesBlowupTransforms.{u}) (d : MarkedBlowupData p I m E) (θ : SchemeDerivation k X p)
    (θs : ∀ i : ℕ, SchemeDerivation k (d.obj i) (BlowupData.proj d.toBlowupData i ≫ p))
    (hI : θ.Preserves I) (hE : ∀ D ∈ E, θ.Preserves D) (hf : IsLiftFamilyAlongBlowupData d.toBlowupData p θ θs)
    (i : ℕ) (hi : i ≤ d.length) :
    (θs i).Preserves (d.ideal i) ∧ ∀ D ∈ d.boundary i, (θs i).Preserves D := by
  have hs : ∀ i, d.toMarkedSeq.toBlowupSeq.structMap i ≫ p = BlowupData.proj d.toBlowupData i ≫ p :=
    fun i => congrArg (· ≫ p) (BlowupData.toSeq_structMap d.toBlowupData i)
  have hstep : ∀ i, i < d.toMarkedSeq.toBlowupSeq.length →
      (withStructMap (hs i) (θs i)).Preserves (d.toMarkedSeq.toBlowupSeq.center i) ∧
      (withStructMap (hs (i + 1)) (θs (i + 1))).IsLift (d.toMarkedSeq.toBlowupSeq.blowupMap i)
        (withStructMap (hs i) (θs i)) := by
    intro i hi
    obtain ⟨a, b⟩ := hf.2 i hi
    refine ⟨a, ?_⟩
    have e : d.toMarkedSeq.toBlowupSeq.blowupMap i = d.map i := BlowupData.toSeq_blowupMap d.toBlowupData i
    rw [e]
    exact b
  exact liftsPreserveMarkedIdealAndBoundary_of_liftPreservesBlowupTransforms hT preservesComapOfLift k X p I m E d.toMarkedSeq θ (fun i => withStructMap (hs i) (θs i)) hI hE
    hf.1 hstep i hi

theorem markedDataLiftsDerivations_concat (hT : LiftPreservesBlowupTransforms.{u}) (hinv : IsoInvariance.{u}) (d : MarkedBlowupData p I m E)
    (t : MarkedBlowupData (d.proj d.toBlowupData.length ≫ p) (d.ideal d.toBlowupData.length) m
      (d.boundary d.toBlowupData.length))
    (hd : MarkedDataLiftsDerivations d) (ht : MarkedDataLiftsDerivations t) : MarkedDataLiftsDerivations (d.concat t hinv) := by
  intro θ hI hE
  obtain ⟨θs, hf⟩ := hd θ hI hE
  obtain ⟨hIt, hEt⟩ := preserves_markedIdeal_boundary_of_isLiftFamilyAlongBlowupData hT d θ θs hI hE hf d.length le_rfl
  have hq : d.proj d.length ≫ p = BlowupData.proj d.toBlowupData d.length ≫ p := by
    rw [MarkedBlowupData.proj_eq]
  let θtop : SchemeDerivation k (d.obj d.length) (d.proj d.length ≫ p) := withStructMap hq (θs d.length)
  obtain ⟨θt, hft⟩ := ht θtop hIt hEt
  have hla : LiftsAlongBlowupSeq t.toBlowupData.toSeq (d.proj d.length ≫ p) θtop :=
    (liftsAlongBlowupSeq_toSeq_iff _ _ _).2 ⟨θt, hft⟩
  have hla' : LiftsAlongBlowupSeq t.toBlowupData.toSeq (BlowupData.proj d.toBlowupData d.length ≫ p)
      (θs d.length) :=
    liftsAlong_congr_structureMap _ _ _ hq.symm θtop (θs d.length) rfl hla
  have := liftsAlongConcat k X p d.toBlowupData t.toBlowupData θ θs hf.1 hf.2 hla'
  exact (liftsAlongBlowupSeq_toSeq_iff _ _ _).1 this

theorem markedDataLiftsDerivations_emptyMarkedData : MarkedDataLiftsDerivations (emptyMarkedData p I m E) := by
  intro θ _ _
  have h0 : BlowupData.proj (emptyBlowupData X) 0 ≫ p = p := by
    rw [BlowupData.proj_zero]
    exact Category.id_comp p
  refine ⟨fun i => match i with
    | 0 => withStructMap h0 θ
    | _ + 1 => SchemeDerivation.zero k _ _, ?_, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  exact isLift_id_self θ

theorem liftsAlongBlowupSeq_emptyBlowupSeq (θ : SchemeDerivation k X p) : LiftsAlongBlowupSeq (emptyBlowupSeq X) p θ := by
  have h0 : (emptyBlowupSeq X).structMap 0 ≫ p = p := by
    rw [BlowupSeq.structMap_zero]
    exact Category.id_comp p
  refine ⟨fun i => match i with
    | 0 => withStructMap h0 θ
    | _ + 1 => SchemeDerivation.zero k _ _, ?_, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  exact isLift_id_self θ

theorem markedDataLiftsDerivations_appendCall (hT : LiftPreservesBlowupTransforms.{u}) (hinv : IsoInvariance.{u}) (s : MarkedBlowupData p I m E)
    (hs : MarkedDataLiftsDerivations s) (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (t : MarkedBlowupSeq (s.proj s.length ≫ p) J μ (s.boundary s.length))
    (ht : ∀ θ : SchemeDerivation k (s.obj s.length) (s.proj s.length ≫ p), θ.Preserves (s.ideal s.length) →
      (∀ D ∈ s.boundary s.length, θ.Preserves D) → LiftsAlongBlowupSeq t.toBlowupSeq (s.proj s.length ≫ p) θ) :
    MarkedDataLiftsDerivations (appendCall hinv s J μ t) := by
  by_cases hm : (BlowupData.ofSeq t.toBlowupSeq).IsMarked (s.proj s.length ≫ p) (s.ideal s.length) m
      (s.boundary s.length)
  · have e : remarkSeq s J μ t = some ((BlowupData.ofSeq t.toBlowupSeq).toMarkedData (s.proj s.length ≫ p)
        (s.ideal s.length) m (s.boundary s.length) hm) := dif_pos hm
    unfold appendCall
    rw [e]
    refine markedDataLiftsDerivations_concat hT hinv s _ hs ?_
    intro θ hI hE
    exact (liftsAlongBlowupSeq_iff_isLiftFamilyAlongBlowupData_ofSeq _ _ _).1 (ht θ hI hE)
  · have e : remarkSeq s J μ t = none := dif_neg hm
    unfold appendCall
    rw [e]
    exact hs

end Foliation.EquivariantResolution
