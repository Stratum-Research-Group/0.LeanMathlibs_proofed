import Foliation.Curves.LocalToGlobal.UnitChangeOfGenerators
import Foliation.Curves.LocalToGlobal.KummerExtensionGalois
import Foliation.Curves.LocalToGlobal.ChartLocalization

universe u

namespace Foliation.Curves.LocalToGlobal

open Polynomial

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

def IsIntegralOverSubalgebra (y : Subalgebra k K) {L : Type*} [Field L] [Algebra K L] (x : L) : Prop :=
  ∃ p : K[X], p.Monic ∧ (∀ j, p.coeff j ∈ y) ∧ p.eval₂ (algebraMap K L) x = 0

theorem isIntegral_iff_isIntegralOverSubalgebra (y : Subalgebra k K) {L : Type*} [Field L] [Algebra K L] {R : Type*} [CommRing R]
    [Algebra R L] (ψ : R →+* K) (hψ : ∀ c : R, algebraMap K L (ψ c) = algebraMap R L c)
    (hrange : ∀ z : K, z ∈ y ↔ ∃ c : R, ψ c = z) (x : L) : IsIntegral R x ↔ IsIntegralOverSubalgebra y x := by
  have hcomp : (algebraMap K L).comp ψ = algebraMap R L := RingHom.ext hψ
  constructor
  · rintro ⟨q, hq, hqx⟩
    refine ⟨q.map ψ, hq.map ψ, fun j => ?_, ?_⟩
    · rw [coeff_map]; exact (hrange _).2 ⟨_, rfl⟩
    · rw [eval₂_map, hcomp]; exact hqx
  · rintro ⟨p, hp, hpy, hpx⟩
    have hl : p ∈ Polynomial.lifts ψ := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro j
      obtain ⟨c, hc⟩ := (hrange _).1 (hpy j)
      exact ⟨c, hc⟩
    obtain ⟨q, hqmap, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hp
    refine ⟨q, hqm, ?_⟩
    rw [← hcomp, ← eval₂_map, hqmap]; exact hpx

theorem isIntegralOverSubalgebra_map (y : Subalgebra k K) {L N : Type*} [Field L] [Algebra K L] [Field N] [Algebra K N]
    (φ : L →ₐ[K] N) {x : L} (hx : IsIntegralOverSubalgebra y x) : IsIntegralOverSubalgebra y (φ x) := by
  obtain ⟨p, hp, hpy, hpx⟩ := hx
  refine ⟨p, hp, hpy, ?_⟩
  have := Polynomial.hom_eval₂ p (algebraMap K L) (φ : L →+* N) x
  rw [hpx, _root_.map_zero] at this
  have hc : (φ : L →+* N).comp (algebraMap K L) = algebraMap K N := by ext c; simp
  rw [hc] at this
  exact this.symm

end Foliation.Curves.LocalToGlobal

namespace Foliation.Curves.LocalToGlobal

open Polynomial

section Inst

variable {k K : Type*} [Field k] [Field K] [Algebra k K] (y : Subalgebra k K)
  {L : Type*} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]

noncomputable abbrev subalgebraInExtension : Subalgebra k L := y.map (IsScalarTower.toAlgHom k K L)

noncomputable def normalizationInExtension : Subalgebra k L := (integralClosure (subalgebraInExtension (L := L) y) L).restrictScalars k

noncomputable def subalgebraInExtensionEquiv : y ≃ₐ[k] subalgebraInExtension (L := L) y :=
  Subalgebra.equivMapOfInjective y _ (algebraMap K L).injective

theorem isIntegral_subalgebraInExtension_iff (x : L) : IsIntegral (subalgebraInExtension (L := L) y) x ↔ IsIntegralOverSubalgebra y x := by
  refine isIntegral_iff_isIntegralOverSubalgebra y ((algebraMap y K).comp (subalgebraInExtensionEquiv (L := L) y).symm.toRingEquiv.toRingHom)
    (fun c => ?_) (fun z => ?_) x
  · have h := congrArg Subtype.val ((subalgebraInExtensionEquiv (L := L) y).apply_symm_apply c)
    simp only [RingHom.comp_apply]
    exact h
  · constructor
    · intro hz
      exact ⟨subalgebraInExtensionEquiv (L := L) y ⟨z, hz⟩, by simp⟩
    · rintro ⟨c, rfl⟩
      exact ((subalgebraInExtensionEquiv (L := L) y).symm c).2

theorem mem_normalizationInExtension_iff (x : L) : x ∈ normalizationInExtension (L := L) y ↔ IsIntegralOverSubalgebra y x := isIntegral_subalgebraInExtension_iff y x

theorem coe_normalizationInExtension : (normalizationInExtension (L := L) y : Set L) =
    {x | ∃ p : Polynomial K, p.Monic ∧ (∀ j, p.coeff j ∈ y) ∧ p.eval₂ (algebraMap K L) x = 0} := by
  ext x; exact mem_normalizationInExtension_iff y x

theorem isIntegral_subalgebra_iff_isIntegralOverSubalgebra [Algebra y L] (h : ∀ c : y, algebraMap y L c = algebraMap K L (c : K)) (x : L) :
    IsIntegral y x ↔ IsIntegralOverSubalgebra y x :=
  isIntegral_iff_isIntegralOverSubalgebra y (algebraMap y K) (fun c => (h c).symm)
    (fun z => ⟨fun hz => ⟨⟨z, hz⟩, rfl⟩, fun ⟨c, hc⟩ => hc ▸ c.2⟩) x

theorem isIntegralOverSubalgebra_algebraMap {z : K} (hz : z ∈ y) : IsIntegralOverSubalgebra y (algebraMap K L z) :=
  ⟨X - C z, monic_X_sub_C z, fun j => by
    rw [coeff_sub, coeff_X, coeff_C]
    split_ifs <;> simp_all [y.one_mem, y.zero_mem, y.neg_mem],
    by simp⟩

end Inst

end Foliation.Curves.LocalToGlobal
