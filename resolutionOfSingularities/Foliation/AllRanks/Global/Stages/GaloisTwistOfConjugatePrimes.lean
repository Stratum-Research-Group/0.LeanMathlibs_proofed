import Foliation.AllRanks.Global.Stages.GaloisTwistIntoLocalRingFromPrimes
import Foliation.AllRanks.Global.KummerCharts.KummerChartFinite
import Foliation.AllRanks.Global.Stages.AdjoinRootUnitStandardEtale

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Stages Compat.Torification

universe u

def PrimesOverConjugateOnFiniteSubfield : Prop :=
  ∀ {R L E : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field L] [Algebra R L] [IsFractionRing R L]
    [Field E] [Algebra L E] [Algebra R E] [IsScalarTower R L E] [CharZero L] [IsAlgClosed E]
    [Algebra.IsAlgebraic L E] (P1 P2 : Ideal (integralClosure R E)) [P1.IsPrime] [P2.IsPrime]
    (_ : P1.comap (algebraMap R (integralClosure R E)) = P2.comap (algebraMap R (integralClosure R E)))
    (F : IntermediateField L E) [FiniteDimensional L F],
    ∃ τ : E ≃ₐ[L] E, ∀ x : integralClosure R E, (x : E) ∈ F → ∀ y : integralClosure R E, (y : E) = τ x →
      (y ∈ P2 ↔ x ∈ P1)

section GalTwistHelpers

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

private def intermediateFractionField (B : Subalgebra k E) : IntermediateField k E where
  carrier := fracE B
  mul_mem' := by
    rintro x y ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
    exact ⟨a * c, B.mul_mem ha hc, b * d, B.mul_mem hb hd, mul_ne_zero hb0 hd0,
      (div_mul_div_comm a b c d)⟩
  one_mem' := ⟨1, B.one_mem, 1, B.one_mem, one_ne_zero, by simp⟩
  add_mem' := by
    rintro x y ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
    exact ⟨a * d + b * c, B.add_mem (B.mul_mem ha hd) (B.mul_mem hb hc), b * d, B.mul_mem hb hd,
      mul_ne_zero hb0 hd0, div_add_div _ _ hb0 hd0⟩
  zero_mem' := ⟨0, B.zero_mem, 1, B.one_mem, one_ne_zero, by simp⟩
  algebraMap_mem' := fun r => ⟨algebraMap k E r, B.algebraMap_mem r, 1, B.one_mem, one_ne_zero, by simp⟩
  inv_mem' := by
    rintro x ⟨a, ha, b, hb, hb0, rfl⟩
    by_cases ha0 : a = 0
    · exact ⟨0, B.zero_mem, 1, B.one_mem, one_ne_zero, by simp [ha0]⟩
    · exact ⟨b, hb, a, ha, ha0, inv_div a b⟩

private theorem mem_intermediateFractionField_iff {B : Subalgebra k E} {x : E} : x ∈ intermediateFractionField B ↔ x ∈ fracE B := Iff.rfl

private theorem coe_mem_pset_iff {A : Subalgebra k E} (I : Ideal A) (y : A) : (y : E) ∈ idealSet I ↔ y ∈ I := by
  constructor
  · rintro ⟨z, hz, hzy⟩
    rwa [show z = y from Subtype.ext hzy] at hz
  · intro h
    exact ⟨y, h, rfl⟩

end GalTwistHelpers

set_option maxHeartbeats 1000000 in
theorem primesOverConjugateInIntegralClosure_of_primesOverConjugateOnFiniteSubfield (hc : PrimesOverConjugateOnFiniteSubfield.{u}) : PrimesOverConjugateInIntegralClosure.{u} := by
  intro k E _ _ _ hk0 hE K hKE F0 S hKF hN hFS hSfg Q PP hQ hPP hmeet
  haveI : CharZero k := hk0
  haveI : IsAlgClosed E := hE
  haveI : Algebra.IsAlgebraic K E := hKE
  haveI := hQ
  haveI := hPP

  let L0 : IntermediateField k E := intermediateFractionField F0
  have hF0L : ∀ a ∈ F0, a ∈ L0 := fun a ha => ⟨a, ha, 1, F0.one_mem, one_ne_zero, (div_one a).symm⟩
  letI : Algebra F0 L0 := KummerCharts.algebraToFunctionField L0 F0 hF0L
  haveI : IsScalarTower F0 L0 E := KummerCharts.algebraToFunctionField_isScalarTower L0 F0 hF0L
  haveI : IsFractionRing F0 L0 := KummerCharts.algebraToFunctionField_isFractionRing L0 F0 hF0L (fun x hx => hx)
  haveI : IsIntegrallyClosed F0 := isIntegrallyClosed_of_isNormalDomE F0 hN
  haveI : CharZero L0 := charZero_of_injective_algebraMap (algebraMap k L0).injective
  have hKL : K ≤ L0 := fun a ha => hKF ⟨a, ha⟩
  letI : Algebra K L0 := (IntermediateField.inclusion hKL).toRingHom.toAlgebra
  haveI : IsScalarTower K L0 E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.IsAlgebraic L0 E := Algebra.IsAlgebraic.extendScalars (R := K) (algebraMap K L0).injective

  let T : Subring E := S.toSubring ⊓ (integralClosure F0 E).toSubring
  have hTS : ∀ x : T, (x : E) ∈ S := fun x => (Subring.mem_inf.1 x.2).1
  have hTB : ∀ x : T, (x : E) ∈ integralClosure F0 E := fun x => (Subring.mem_inf.1 x.2).2
  let iS : T →+* S :=
    { toFun := fun x => ⟨x, hTS x⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let iB : T →+* integralClosure F0 E :=
    { toFun := fun x => ⟨x, hTB x⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI aTB : Algebra T (integralClosure F0 E) := iB.toAlgebra
  have hF0T : ∀ a : F0, (a : E) ∈ T := fun a =>
    Subring.mem_inf.2 ⟨hFS a.2, (integralClosure F0 E).algebraMap_mem a⟩
  let jT : F0 →+* T :=
    { toFun := fun a => ⟨a, hF0T a⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI aFT : Algebra F0 T := jT.toAlgebra
  let aFB : Algebra F0 (integralClosure F0 E) := (integralClosure F0 E).algebra
  haveI : @IsScalarTower F0 T (integralClosure F0 E) aFT.toSMul aTB.toSMul aFB.toSMul :=
    @IsScalarTower.of_algebraMap_eq F0 T (integralClosure F0 E) inferInstance inferInstance
      (integralClosure F0 E).toCommSemiring.toSemiring aFT aTB aFB (fun _ => rfl)
  haveI : Algebra.IsIntegral T (integralClosure F0 E) :=
    ⟨fun b => (integralClosure.isIntegral b).tower_top⟩

  let q : Ideal T := Q.comap iS
  haveI : q.IsPrime := Ideal.comap_isPrime iS Q
  obtain ⟨P1, -, hP1, hP1c⟩ := Ideal.exists_ideal_over_prime_of_isIntegral q (⊥ : Ideal (integralClosure F0 E))
    (by
      intro x hx
      rw [Ideal.mem_comap, Ideal.mem_bot] at hx
      have hx0 : x = 0 := Subtype.ext (congrArg Subtype.val hx :)
      rw [hx0]
      exact q.zero_mem)
  haveI := hP1

  let e : integralClosure F0 E →+* integralClosureSubalgebra F0 :=
    { toFun := fun x => ⟨x, x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let P2 : Ideal (integralClosure F0 E) := PP.comap e
  haveI : P2.IsPrime := Ideal.comap_isPrime e PP
  have hP1mem : ∀ x : integralClosure F0 E, (x : E) ∈ S → (x ∈ P1 ↔ (x : E) ∈ idealSet Q) := by
    intro x hxS
    let xt : T := ⟨x, Subring.mem_inf.2 ⟨hxS, x.2⟩⟩
    have hx : algebraMap T (integralClosure F0 E) xt = x := rfl
    rw [← hx, ← Ideal.mem_under, hP1c, Ideal.mem_comap]
    exact (coe_mem_pset_iff Q (iS xt)).symm
  have hP2mem : ∀ y : integralClosure F0 E, y ∈ P2 ↔ (y : E) ∈ idealSet PP := fun y =>
    Ideal.mem_comap.trans (coe_mem_pset_iff PP (e y)).symm
  have hcomap : P1.comap (algebraMap F0 (integralClosure F0 E)) =
      P2.comap (algebraMap F0 (integralClosure F0 E)) := by
    ext a
    rw [Ideal.mem_comap, Ideal.mem_comap, hP2mem, hP1mem _ (hFS a.2)]
    have h := Set.ext_iff.1 hmeet (a : E)
    have ha : (a : E) ∈ (F0 : Set E) := a.2
    simp only [Set.mem_inter_iff, ha, and_true] at h
    exact h.symm

  obtain ⟨t, htfin, htS⟩ := Subalgebra.fg_def.1 hSfg
  haveI : Finite t := htfin.to_subtype
  let F : IntermediateField L0 E := IntermediateField.adjoin L0 t
  haveI : FiniteDimensional L0 F :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  have hSF : ∀ x ∈ S, x ∈ F := by
    intro x hx
    rw [← htS] at hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact IntermediateField.subset_adjoin L0 t hx
    | algebraMap r => exact F.algebraMap_mem ⟨algebraMap k E r, L0.algebraMap_mem r⟩
    | add x y _ _ hx hy => exact F.add_mem hx hy
    | mul x y _ _ hx hy => exact F.mul_mem hx hy
  obtain ⟨τ, hτ⟩ := hc (R := F0) (L := L0) (E := E) P1 P2 hcomap F
  let τK : E ≃ₐ[K] E := AlgEquiv.ofRingEquiv (f := τ.toRingEquiv) (fun a => τ.commutes ⟨(a : E), hKL a.2⟩)
  refine ⟨τK, ?_, ?_⟩
  · intro x hx
    have hxL : x ∈ L0 := (IntermediateField.adjoin_le_iff.2 (fun a ha => hF0L a ha)) hx
    exact τ.commutes ⟨x, hxL⟩
  · intro x hxS hxint
    have hxB : x ∈ integralClosure F0 E := hxint
    have hτint : IsIntegral F0 (τ x) := hxint.map ((τ : E ≃ₐ[L0] E).toAlgHom.restrictScalars F0)
    have h := hτ ⟨x, hxB⟩ (hSF x hxS) ⟨τ x, hτint⟩ rfl
    exact (hP2mem ⟨τ x, hτint⟩).symm.trans (h.trans (hP1mem ⟨x, hxB⟩ hxS))

end Foliation.AllRanks.Global.Stages

end
