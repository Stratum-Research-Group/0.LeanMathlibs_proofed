import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.AdmissibleSequencePropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.SncAtIsoStalkMap
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution

namespace PrincipalTransformUniqueness

theorem le_of_span_singleton_mul_eq {R : Type u} [CommRing R] {e : R} (he : e ∈ nonZeroDivisors R) {I J : Ideal R}
    (h : Ideal.span ({e} : Set R) * I = Ideal.span ({e} : Set R) * J) : I ≤ J := by
  intro a ha
  have hmem : e * a ∈ Ideal.span ({e} : Set R) * J := by
    rw [← h]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self e) ha
  obtain ⟨b, hb, hba⟩ := Ideal.mem_span_singleton_mul.mp hmem
  have hz : (b - a) * e = 0 := by
    rw [sub_mul, mul_comm b e, mul_comm a e, hba, sub_self]
  have hba' : b - a = 0 := (mem_nonZeroDivisors_iff_right.mp he) _ hz
  rw [← sub_eq_zero.mp hba']
  exact hb

theorem eq_of_span_singleton_mul_eq {R : Type u} [CommRing R] {e : R} (he : e ∈ nonZeroDivisors R) {I J : Ideal R}
    (h : Ideal.span ({e} : Set R) * I = Ideal.span ({e} : Set R) * J) : I = J :=
  le_antisymm (le_of_span_singleton_mul_eq he h) (le_of_span_singleton_mul_eq he h.symm)

theorem exists_nonZeroDivisor_stalkIdeal_eq_span {Y : Scheme.{u}} {F : Y.IdealSheafData} (hF : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor F) (x : Y) :
    ∃ e ∈ nonZeroDivisors (Y.presheaf.stalk x), stalkIdeal F x = Ideal.span {e} := by
  obtain ⟨U, f, hxU, hf, hFU⟩ := hF x
  let _ : Algebra Γ(Y, U.1) (Y.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk Y.presheaf (⟨x, hxU⟩ : U.1)
  have : IsLocalization (U.2.primeIdealOf (⟨x, hxU⟩ : U.1)).asIdeal.primeCompl (Y.presheaf.stalk x) :=
    U.2.isLocalization_stalk (⟨x, hxU⟩ : U.1)
  refine ⟨(Y.presheaf.germ U.1 x hxU).hom f, ?_, ?_⟩
  · exact IsLocalization.map_nonZeroDivisors_le (U.2.primeIdealOf (⟨x, hxU⟩ : U.1)).asIdeal.primeCompl
      (Y.presheaf.stalk x) ⟨f, hf, rfl⟩
  · rw [Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.InvertibleIdealPullback.stalkIdeal_eq_map_germ F x U hxU, hFU, Ideal.map_span, Set.image_singleton]

theorem ext_of_stalkIdeal_eq {Y : Scheme.{u}} {A B : Y.IdealSheafData} (h : ∀ x, stalkIdeal A x = stalkIdeal B x) :
    A = B := by
  apply Scheme.IdealSheafData.ext
  funext U
  rw [U.2.ideal_ext_iff]
  intro x hx
  rw [← Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.InvertibleIdealPullback.stalkIdeal_eq_map_germ A x U hx, ← Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.InvertibleIdealPullback.stalkIdeal_eq_map_germ B x U hx, h]

end PrincipalTransformUniqueness

theorem principalTransformUnique : PrincipalTransformUnique.{u} := by
  intro X' X f C hf _ H H₁ H₂ h₁ h₂
  refine PrincipalTransformUniqueness.ext_of_stalkIdeal_eq fun x' => ?_
  have h := (h₁ x').symm.trans (h₂ x')
  by_cases hc : stalkIdeal H (f.base x') ≤ stalkIdeal C (f.base x')
  · rw [if_pos hc] at h
    obtain ⟨e, he, hE⟩ := PrincipalTransformUniqueness.exists_nonZeroDivisor_stalkIdeal_eq_span hf.1 x'
    rw [hE] at h
    exact PrincipalTransformUniqueness.eq_of_span_singleton_mul_eq he h
  · rw [if_neg hc] at h
    simpa using h

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
