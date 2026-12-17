import Desingularization.FunctorialResolution.JetTubes.TruncatedLifts.ReductionModuloPowers
import Desingularization.FunctorialResolution.JetTubes.TruncatedLifts.EtaleRigidity
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

def ambientEvaluation {Λ : Type u} [CommRing Λ] (σ' : powerSubalgebra k Q.baseIdeal q →+* Λ) (t : Λ) (x : Fin S.jetData.rank → Λ) :
    _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank →+* Λ :=
  MvPolynomial.eval₂Hom σ' (fun o => match o with
    | none => t
    | some l => x l)

lemma eval_base_section {Λ : Type u} [CommRing Λ] (σ' : powerSubalgebra k Q.baseIdeal q →+* Λ) (Pb : Q.FibrePoint Λ) (hlev : Pb.LiesOnLevel m)
    (hbase : ∀ c, Pb.eval (algebraMap A Q.bigradedAlgebra (quotientLift _ (S.truncatedJetMap c))) = σ' c) (c : powerSubalgebra k Q.baseIdeal q) :
    Pb.eval (algebraMap A Q.bigradedAlgebra (S.jetLift c)) = σ' c := by
  have h1 : Ideal.Quotient.mk (Q.baseIdeal ^ m) (S.jetLift c) =
      Ideal.Quotient.mk (Q.baseIdeal ^ m) (quotientLift _ (S.truncatedJetMap c)) := by
    rw [S.jetLift_spec]
    exact (Function.surjInv_eq Ideal.Quotient.mk_surjective _).symm
  have h2 := hlev _ (Ideal.Quotient.eq.mp h1)
  rw [map_sub, map_sub, sub_eq_zero] at h2
  rw [h2, hbase]

lemma chartLift_algebraMap {Λ : Type u} [CommRing Λ] (Pb : Q.FibrePoint Λ) {a' b' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (a' + 1, 0))
    (h₂ : m₂ ∈ Q.piece (0, b' + 1)) (hu : IsUnit (Pb.eval (Q.generator h₁ * Q.generator h₂))) (s : Q.bigradedAlgebra) :
    IsLocalization.Away.lift (S := Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂) hu (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) s) = Pb.eval s := by
  exact IsLocalization.Away.lift_eq _ hu s

include S in
lemma chartLift_parameter {Λ : Type u} [CommRing Λ] (Pb : Q.FibrePoint Λ) (t : Λ) {a' b' : ℕ} {m₁ m₂ : K}
    (h₁ : m₁ ∈ Q.piece (a' + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, b' + 1)) (hu : IsUnit (Pb.eval (Q.generator h₁ * Q.generator h₂)))
    (hfl : Pb.eval (Q.generator (Q.piece_step 0 b' h₂)) = t * Pb.eval (Q.generator h₂)) :
    IsLocalization.Away.lift (S := Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂) hu (Q.chartParameter h₁ h₂) = t := by
  have hinv := congrArg (IsLocalization.Away.lift (S := Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂) hu)
    (IsLocalization.Away.mul_invSelf (S := Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂))
  rw [map_mul, map_one, IsLocalization.Away.lift_eq] at hinv
  unfold BigradedData.chartParameter
  rw [map_mul, IsLocalization.Away.lift_eq, map_mul, hfl]
  calc t * Pb.eval (Q.generator h₂) * Pb.eval (Q.generator h₁) *
        (IsLocalization.Away.lift (S := Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂) hu)
          (IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂))
      = t * (Pb.eval (Q.generator h₁ * Q.generator h₂) *
        (IsLocalization.Away.lift (S := Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂) hu)
          (IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂))) := by rw [map_mul]; ring
    _ = t := by rw [hinv, mul_one]

lemma ambientEvaluation_mod {κ : Type u} [Field κ] (σ' : powerSubalgebra k Q.baseIdeal q →+* HahnRing κ) (t : HahnRing κ) (x : Fin S.jetData.rank → HahnRing κ)
    (I : Ideal (HahnRing κ)) (Pb : Q.FibrePoint (HahnRing κ ⧸ I)) (hlev : Pb.LiesOnLevel m)
    (hbase : ∀ c, Pb.eval (algebraMap A Q.bigradedAlgebra (quotientLift _ (S.truncatedJetMap c))) = Ideal.Quotient.mk I (σ' c))
    (hx : ∀ l, Pb.eval (Q.generator (S.isJetOf.1 l)) = Ideal.Quotient.mk I (x l))
    {a' b' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (a' + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, b' + 1))
    (hu : IsUnit (Pb.eval (Q.generator h₁ * Q.generator h₂)))
    (hfl : Pb.eval (Q.generator (Q.piece_step 0 b' h₂)) = Ideal.Quotient.mk I t * Pb.eval (Q.generator h₂)) (z : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) :
    Ideal.Quotient.mk I (S.ambientEvaluation σ' t x z) =
      IsLocalization.Away.lift (S := Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂) hu (chartPolynomialEval Q S.jetLift.toRingHom S.jetElements S.jetData.degree S.isJetOf.1 h₁ h₂ z) := by
  have key : (Ideal.Quotient.mk I).comp (S.ambientEvaluation σ' t x) =
      (IsLocalization.Away.lift (S := Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂) hu).comp
        (chartPolynomialEval Q S.jetLift.toRingHom S.jetElements S.jetData.degree S.isJetOf.1 h₁ h₂) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, ambientEvaluation, chartPolynomialEval, MvPolynomial.eval₂Hom_C]
      rw [IsScalarTower.algebraMap_apply A Q.bigradedAlgebra (Q.Chart h₁ h₂),
        chartLift_algebraMap Pb h₁ h₂ hu]
      exact (S.eval_base_section ((Ideal.Quotient.mk I).comp σ') Pb hlev hbase c).symm
    · intro o
      cases o with
      | none =>
        simp only [RingHom.comp_apply, ambientEvaluation, chartPolynomialEval, MvPolynomial.eval₂Hom_X']
        exact (S.chartLift_parameter Pb _ h₁ h₂ hu hfl).symm
      | some l =>
        simp only [RingHom.comp_apply, ambientEvaluation, chartPolynomialEval, MvPolynomial.eval₂Hom_X']
        rw [chartLift_algebraMap Pb h₁ h₂ hu]
        exact (hx l).symm
  exact congrArg (fun F => F z) key

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
