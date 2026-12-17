import Foliation.Compat.Torification.ToricLogRegularity
import Mathlib

universe u

namespace Foliation.Curves.LocalToGlobal

open Desingularization.LogRegularModels

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem coe_ne_zero_of_not_mem_ideal {A : Subalgebra k K} {p : Ideal A} (b : A) (hb : b ∉ p) : (b : K) ≠ 0 := by
  intro h
  apply hb
  have : b = 0 := Subtype.ext h
  rw [this]; exact p.zero_mem

theorem le_localizationAt (A : Subalgebra k K) (p : Ideal A) : A ≤ Desingularization.LogRegularModels.localizationAt A p := fun x hx =>
  Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_localizationAt (A : Subalgebra k K) (p : Ideal A) (b : A) (hb : b ∉ p) : (b : K)⁻¹ ∈ Desingularization.LogRegularModels.localizationAt A p :=
  Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)

theorem coe_localizationAt_eq_fractions (A : Subalgebra k K) (p : Ideal A) [hp : p.IsPrime] :
    (Desingularization.LogRegularModels.localizationAt A p : Set K) = {z | ∃ a b : A, b ∉ p ∧ z = (a : K) / (b : K)} := by
  ext z
  constructor
  · intro hz
    refine Algebra.adjoin_induction (p := fun z _ => ∃ a b : A, b ∉ p ∧ z = (a : K) / (b : K))
      ?_ ?_ ?_ ?_ hz
    · rintro x (hx | ⟨b, hb, rfl⟩)
      · exact ⟨⟨x, hx⟩, 1, fun h => hp.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simp⟩
      · exact ⟨1, b, hb, by simp⟩
    · intro r
      exact ⟨algebraMap k A r, 1, fun h => hp.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simp⟩
    · rintro x y - - ⟨a, b, hb, rfl⟩ ⟨a', b', hb', rfl⟩
      refine ⟨a * b' + a' * b, b * b', fun h => (hp.mem_or_mem h).elim hb hb', ?_⟩
      have h1 := coe_ne_zero_of_not_mem_ideal b hb
      have h2 := coe_ne_zero_of_not_mem_ideal b' hb'
      push_cast
      field_simp
    · rintro x y - - ⟨a, b, hb, rfl⟩ ⟨a', b', hb', rfl⟩
      refine ⟨a * a', b * b', fun h => (hp.mem_or_mem h).elim hb hb', ?_⟩
      push_cast
      rw [div_mul_div_comm]
  · rintro ⟨a, b, hb, rfl⟩
    rw [div_eq_mul_inv]
    exact (Desingularization.LogRegularModels.localizationAt A p).mul_mem (le_localizationAt A p a.2) (inv_mem_localizationAt A p b hb)

noncomputable def locAtAlgebra (A : Subalgebra k K) (p : Ideal A) : Algebra A (Desingularization.LogRegularModels.localizationAt A p) :=
  (Subalgebra.inclusion (le_localizationAt A p)).toRingHom.toAlgebra

theorem isLocalization_localizationAt (A : Subalgebra k K) (p : Ideal A) [hp : p.IsPrime] :
    @IsLocalization A _ p.primeCompl (Desingularization.LogRegularModels.localizationAt A p) _ (locAtAlgebra A p) := by
  letI := locAtAlgebra A p
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨y, hy⟩
    refine IsUnit.of_mul_eq_one (⟨_, inv_mem_localizationAt A p y hy⟩ : Desingularization.LogRegularModels.localizationAt A p) (Subtype.ext ?_)
    show (y : K) * (y : K)⁻¹ = 1
    exact mul_inv_cancel₀ (coe_ne_zero_of_not_mem_ideal y hy)
  · intro z
    have hz : (z : K) ∈ (Desingularization.LogRegularModels.localizationAt A p : Set K) := z.2
    rw [coe_localizationAt_eq_fractions] at hz
    obtain ⟨a, b, hb, he⟩ := hz
    refine ⟨⟨a, ⟨b, hb⟩⟩, Subtype.ext ?_⟩
    show (z : K) * b = a
    rw [he, div_mul_cancel₀ _ (coe_ne_zero_of_not_mem_ideal b hb)]
  · intro x y hxy
    refine ⟨1, ?_⟩
    have : x = y := Subtype.ext (congrArg Subtype.val hxy : _)
    rw [this]

theorem isFractionRing_of_forall_eq_div (R : Subalgebra k K)
    (hfrac : ∀ x : K, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ x = a / b) : IsFractionRing R K := by
  refine IsFractionRing.of_field R K fun z => ?_
  obtain ⟨a, ha, b, hb, -, rfl⟩ := hfrac z
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩

theorem isIntegrallyClosed_localizationAt (A : Subalgebra k K) (hA : IsAffineChart A) (p : Ideal A) [hp : p.IsPrime] :
    IsIntegrallyClosed (Desingularization.LogRegularModels.localizationAt A p) := by
  letI := locAtAlgebra A p
  haveI := isLocalization_localizationAt A p
  haveI : IsFractionRing (Desingularization.LogRegularModels.localizationAt A p) K := isFractionRing_of_forall_eq_div _ fun x => by
    obtain ⟨a, ha, b, hb, hb0, he⟩ := hA.2.1 x
    exact ⟨a, le_localizationAt A p ha, b, le_localizationAt A p hb, hb0, he⟩
  haveI : IsScalarTower A (Desingularization.LogRegularModels.localizationAt A p) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  rw [isIntegrallyClosed_iff K]
  intro x hx
  obtain ⟨⟨m, hm⟩, hmi⟩ := IsIntegral.exists_multiple_integral_of_isLocalization p.primeCompl x hx
  have hmx : (m : K) * x ∈ A := hA.2.2 _ hmi
  refine ⟨⟨(m : K)⁻¹ * ((m : K) * x), (Desingularization.LogRegularModels.localizationAt A p).mul_mem (inv_mem_localizationAt A p m hm) (le_localizationAt A p hmx)⟩, ?_⟩
  show (m : K)⁻¹ * ((m : K) * x) = x
  rw [← mul_assoc, inv_mul_cancel₀ (coe_ne_zero_of_not_mem_ideal m hm), one_mul]

theorem isNoetherianRing_localizationAt (A : Subalgebra k K) (hA : IsAffineChart A) (p : Ideal A) [hp : p.IsPrime] :
    IsNoetherianRing (Desingularization.LogRegularModels.localizationAt A p) := by
  letI := locAtAlgebra A p
  haveI := isLocalization_localizationAt A p
  haveI : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).mp hA.1
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  exact IsLocalization.isNoetherianRing p.primeCompl (Desingularization.LogRegularModels.localizationAt A p) inferInstance

end Foliation.Curves.LocalToGlobal
