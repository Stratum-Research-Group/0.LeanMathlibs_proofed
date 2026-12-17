import Desingularization.FunctorialResolution.SetupOverBase.BaseChangeConditions
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.SetupOverBase

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Polynomial

section

lemma subsingleton_of_ringHom_of_subsingleton {R S : Type*} [CommRing R] [CommRing S] [Subsingleton R] (f : R →+* S) :
    Subsingleton S := by
  have h10 : (1 : S) = 0 := by
    rw [← map_one f, ← map_zero f, Subsingleton.elim (1 : R) 0]
  exact subsingleton_of_zero_eq_one h10.symm

lemma isLocalization_away_zero_of_subsingleton (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] [Subsingleton S] :
    IsLocalization.Away (0 : R) S := by
  refine (isLocalization_iff _ _).mpr ⟨fun _ => isUnit_of_subsingleton _,
    fun z => ⟨(0, 1), Subsingleton.elim _ _⟩, fun {x y} _ => ⟨⟨0, 1, pow_one 0⟩, ?_⟩⟩
  simp

lemma intOver_map {A C KA KC : Type u} [CommRing A] [CommRing C] [CommRing KA] [CommRing KC]
    [Algebra A KA] [Algebra C KC] (f : A →+* C) (φ : KA →+* KC)
    (hφ : φ.comp (algebraMap A KA) = (algebraMap C KC).comp f) (I : Ideal A) (x : KA) (h : IsIntegralOverIdeal I x) :
    IsIntegralOverIdeal (I.map f) (φ x) := by
  have hc : ∀ c : A, φ (algebraMap A KA c) = algebraMap C KC (f c) := fun c => by
    simpa using DFunLike.congr_fun hφ c
  unfold IsIntegralOverIdeal at h ⊢
  obtain ⟨n, a, ha, hx⟩ := h
  refine ⟨n, fun i => f (a i), fun i => ?_, ?_⟩
  · rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem f (ha i)
  · have hx' := congrArg φ hx
    simpa [map_add, map_sum, map_mul, map_pow, hc] using hx'

end

theorem relDimOverZeroLocalization : RelDimOverZeroLocalization.{u} := by
  intro k _ A K _ _ _ _ Qe D n₁ n₁' m₁ m₂ h₁ h₂
  have h0 : Subsingleton (Localization.Away (0 : K)) := by
    have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (0 : K)) (0 : K)
    rw [map_zero, isUnit_zero_iff] at hu
    exact subsingleton_of_zero_eq_one hu
  have h1 : Subsingleton (AddMonoidAlgebra (Localization.Away (0 : K)) (ℕ × ℕ)) :=
    subsingleton_of_ringHom_of_subsingleton
      (algebraMap (Localization.Away (0 : K)) (AddMonoidAlgebra (Localization.Away (0 : K)) (ℕ × ℕ)))
  have h2 : Subsingleton Qe.bigradedAlgebra := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
  have h3 : Subsingleton (Qe.Chart h₁ h₂) :=
    subsingleton_of_ringHom_of_subsingleton (algebraMap Qe.bigradedAlgebra (Qe.Chart h₁ h₂))
  have hL : Subsingleton (Localization.Away (Qe.chartParameter h₁ h₂)) :=
    subsingleton_of_ringHom_of_subsingleton
      (algebraMap (Qe.Chart h₁ h₂) (Localization.Away (Qe.chartParameter h₁ h₂)))
  refine ⟨?_, fun P => ?_⟩
  · refine @Algebra.Smooth.of_isLocalization_Away k[X] _
      (Localization.Away (Qe.chartParameter h₁ h₂)) _ ?alg (0 : k[X]) ?loc
    exact @isLocalization_away_zero_of_subsingleton k[X]
      (Localization.Away (Qe.chartParameter h₁ h₂)) _ _ ?alg' hL
  · exact (P.isPrime.ne_top (P.asIdeal.eq_top_of_isUnit_mem P.asIdeal.zero_mem
      (isUnit_of_subsingleton 0))).elim

theorem reesDataMapsGraded : ReesDataMapsGraded.{u} := by
  intro A C _ _ _ 𝔠 IS Q QC hQ hQC φ hφ ν x hx
  have hx' : x ∈ (Q.piece ν : Set (FractionRing A)) := hx
  rw [hQ.2 ν] at hx'
  have hy := intOver_map (algebraMap A C) φ hφ _ x hx'
  rw [Ideal.map_mul, Ideal.map_pow, Ideal.map_pow] at hy
  have hy' : φ x ∈ (QC.piece ν : Set (FractionRing C)) := by
    rw [hQC.2 ν]
    exact hy
  exact hy'

theorem flatInducesFractionRingMap : FlatInducesFractionRingMap.{u} := by
  intro A C _ _ _ _
  have hle : nonZeroDivisors A ≤ (nonZeroDivisors C).comap (algebraMap A C) := by
    intro a ha
    have hr : IsSMulRegular C a := Module.Flat.isSMulRegular_of_nonZeroDivisors ha
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_right]
    intro y hy
    apply hr
    show a • y = a • (0 : C)
    rw [smul_zero, Algebra.smul_def, mul_comm]
    exact hy
  exact ⟨IsLocalization.map (S := FractionRing A) (FractionRing C) (algebraMap A C) hle,
    IsLocalization.map_comp hle⟩

end Desingularization.FunctorialResolution.SetupOverBase
