import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FaceRetraction
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FaceRetraction
universe w

def ToricFPairFlatOverMonoidAlgebra (p : ℕ) : Prop :=
  ∀ {r c : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (S : Type w) [CommRing S] (T : ToricFPair p Q c S),
    letI := algebraMonoidAlgebra T
    Module.Flat (AddMonoidAlgebra ULiftInt.{w} Q) S

namespace FaceRetraction

section
variable {p r c : ℕ} {Q F : AddSubmonoid (Fin r → ℤ)} {S : Type w} [CommRing S]

noncomputable def faceComplementIdeal (T : ToricFPair p Q c S) (F : AddSubmonoid (Fin r → ℤ)) : Ideal S :=
  Ideal.span {s | ∃ q : Q, (q : Fin r → ℤ) ∉ F ∧ s = T.χ (Multiplicative.ofAdd q)}

noncomputable def quotientNatCastQuotientMap (I : Ideal S) (N : ℕ) : S ⧸ Ideal.span {(N : S)} →+* (S ⧸ I) ⧸ Ideal.span {((N : ℕ) : S ⧸ I)} :=
  (Ideal.quotEquivOfEq (by rw [Ideal.map_span, Set.image_singleton, map_natCast])).toRingHom.comp
    (Ideal.quotientMap ((Ideal.span {(N : S)}).map (Ideal.Quotient.mk I)) (Ideal.Quotient.mk I) Ideal.le_comap_map)

theorem quotientNatCastQuotientMap_mk (I : Ideal S) (N : ℕ) (s : S) :
    quotientNatCastQuotientMap I N (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (Ideal.Quotient.mk I s) := rfl

end

section
variable {p r c : ℕ} {Q F : AddSubmonoid (Fin r → ℤ)} {S : Type w} [CommRing S]

theorem algebraMonoidAlgebra_single (T : ToricFPair p Q c S) (q : Q) :
    letI := algebraMonoidAlgebra T
    algebraMap (AddMonoidAlgebra ULiftInt.{w} Q) S (AddMonoidAlgebra.single q 1) = T.χ (Multiplicative.ofAdd q) := by
  letI : Algebra ULiftInt.{w} S := ((Int.castRingHom S).comp (ULift.ringEquiv.{0, w}).toRingHom).toAlgebra
  erw [AddMonoidAlgebra.lift_single]
  rw [Algebra.smul_def, map_one, one_mul]

theorem map_monoidAlgebraFaceComplementIdeal (T : ToricFPair p Q c S) :
    letI := algebraMonoidAlgebra T
    (monoidAlgebraFaceComplementIdeal ULiftInt.{w} Q F).map (algebraMap (AddMonoidAlgebra ULiftInt.{w} Q) S) = faceComplementIdeal T F := by
  letI := algebraMonoidAlgebra T
  rw [monoidAlgebraFaceComplementIdeal, Ideal.map_span, faceComplementIdeal]
  congr 1
  ext s
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨q, hq, algebraMonoidAlgebra_single T q⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨_, ⟨q, hq, rfl⟩, algebraMonoidAlgebra_single T q⟩

theorem mem_monoidAlgebraFaceComplementIdeal_of_natCast_mul_mem (hp : p ≠ 0) (hF : IsFace Q F) (g : AddMonoidAlgebra ULiftInt.{w} Q) :
    (p : AddMonoidAlgebra ULiftInt.{w} Q) * g ∈ monoidAlgebraFaceComplementIdeal ULiftInt.{w} Q F → g ∈ monoidAlgebraFaceComplementIdeal ULiftInt.{w} Q F := by
  rw [← ker_faceRetraction ULiftInt.{w} hF (AddEquiv.refl F), RingHom.mem_ker, RingHom.mem_ker, map_mul, map_natCast]
  intro h
  ext f
  have h1 := congrArg (fun x : AddMonoidAlgebra ULiftInt.{w} F => x.coeff f) h
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h1 ⊢
  rw [← nsmul_eq_mul] at h1
  simp only [AddMonoidAlgebra.coeff_smul] at h1
  rw [Finsupp.smul_apply] at h1
  have h2 : p • (ULift.ringEquiv.{0, w} (((faceRetraction ULiftInt.{w} hF (AddEquiv.refl F)) g).coeff f)) = 0 := by
    rw [← map_nsmul, h1, map_zero]
  rw [nsmul_eq_mul, mul_eq_zero] at h2
  exact h2.resolve_left (by exact_mod_cast hp)

theorem eq_zero_of_natCast_mul_eq_zero_quotient_face_of_flat (hp : p ≠ 0) (T : ToricFPair p Q c S) (hF : IsFace Q F)
    (hfl : letI := algebraMonoidAlgebra T; Module.Flat (AddMonoidAlgebra ULiftInt.{w} Q) S) :
    ∀ x : S ⧸ faceComplementIdeal T F, (p : S ⧸ faceComplementIdeal T F) * x = 0 → x = 0 := by
  letI := algebraMonoidAlgebra T
  have hinj : Function.Injective (DistribSMul.toLinearMap (AddMonoidAlgebra ULiftInt.{w} Q)
      (AddMonoidAlgebra ULiftInt.{w} Q ⧸ monoidAlgebraFaceComplementIdeal ULiftInt.{w} Q F) (p : AddMonoidAlgebra ULiftInt.{w} Q)) := by
    refine (injective_iff_map_eq_zero _).mpr fun a ha => ?_
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [DistribSMul.toLinearMap_apply] at ha
    have ha' : Ideal.Quotient.mk (monoidAlgebraFaceComplementIdeal ULiftInt.{w} Q F) ((p : AddMonoidAlgebra ULiftInt.{w} Q) * g) = 0 := ha
    rw [Ideal.Quotient.eq_zero_iff_mem] at ha'
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_monoidAlgebraFaceComplementIdeal_of_natCast_mul_mem hp hF g ha')
  have hT := Module.Flat.lTensor_preserves_injective_linearMap (M := S) _ hinj
  rw [LinearMap.lTensor_smul_action] at hT
  let E := Algebra.TensorProduct.quotIdealMapEquivTensorQuot S (monoidAlgebraFaceComplementIdeal ULiftInt.{w} Q F)
  have key : ∀ y : S ⧸ (monoidAlgebraFaceComplementIdeal ULiftInt.{w} Q F).map (algebraMap (AddMonoidAlgebra ULiftInt.{w} Q) S),
      (p : S ⧸ (monoidAlgebraFaceComplementIdeal ULiftInt.{w} Q F).map (algebraMap (AddMonoidAlgebra ULiftInt.{w} Q) S)) * y = 0 → y = 0 := by
    intro y hy
    apply E.injective
    rw [map_zero]
    apply hT
    rw [map_zero, DistribSMul.toLinearMap_apply, ← algebraMap_smul S (p : AddMonoidAlgebra ULiftInt.{w} Q) (E y),
      map_natCast, ← map_smul E (p : S) y, Algebra.smul_def, map_natCast, hy, map_zero]
  intro x hx
  let e2 := Ideal.quotEquivOfEq (map_monoidAlgebraFaceComplementIdeal (F := F) T)
  apply e2.symm.injective
  rw [map_zero]
  apply key
  rw [← map_natCast e2.symm p, ← map_mul, hx, map_zero]
end

end FaceRetraction

section
variable {p r c : ℕ} {Q F : AddSubmonoid (Fin r → ℤ)} {S : Type w} [CommRing S]

theorem eq_zero_of_natCast_mul_eq_zero_quotient_face (hp : p ≠ 0) (hToricFPairFlatOverMonoidAlgebra : ToricFPairFlatOverMonoidAlgebra.{w} p) (T : ToricFPair p Q c S) (hF : IsFace Q F) :
    ∀ x : S ⧸ faceComplementIdeal T F, (p : S ⧸ faceComplementIdeal T F) * x = 0 → x = 0 :=
  eq_zero_of_natCast_mul_eq_zero_quotient_face_of_flat hp T hF (hToricFPairFlatOverMonoidAlgebra Q S T)

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
