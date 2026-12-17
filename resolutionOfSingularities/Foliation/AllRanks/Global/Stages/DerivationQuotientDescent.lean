import Foliation.AllRanks.Global.Stages.LocalizedPresentationAdjoinVariable

noncomputable section

universe u v w

namespace Foliation.AllRanks.Global.Stages

open Resolution Stages MvPolynomial

set_option backward.isDefEq.respectTransparency false

section desc

variable {N : Type*} [CommRing N]

def quotientDerivationOfMapsTo (I : Ideal N) (D : IntDerivation N) (hD : ∀ x ∈ I, D x ∈ I) : IntDerivation (N ⧸ I) :=
  Presentation.derivationOfLeibniz (fun q => Ideal.Quotient.mk I (D (Ideal.Quotient.mk_surjective q).choose))
    (fun a b => by
      have ha := (Ideal.Quotient.mk_surjective a).choose_spec
      have hb := (Ideal.Quotient.mk_surjective b).choose_spec
      have hab := (Ideal.Quotient.mk_surjective (a + b)).choose_spec
      rw [← map_add, Ideal.Quotient.eq, ← map_add, ← map_sub]
      apply hD
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_add, hab, ha, hb, sub_self])
    (fun a b => by
      have ha := (Ideal.Quotient.mk_surjective a).choose_spec
      have hb := (Ideal.Quotient.mk_surjective b).choose_spec
      have hab := (Ideal.Quotient.mk_surjective (a * b)).choose_spec
      set a' := (Ideal.Quotient.mk_surjective a).choose
      set b' := (Ideal.Quotient.mk_surjective b).choose
      set c' := (Ideal.Quotient.mk_surjective (a * b)).choose
      have e : Ideal.Quotient.mk I (D c') = Ideal.Quotient.mk I (D (a' * b')) := by
        rw [Ideal.Quotient.eq, ← map_sub]
        apply hD
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hab, ha, hb, sub_self]
      rw [e, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, ha, hb])

theorem quotientDerivationOfMapsTo_mk (I : Ideal N) (D : IntDerivation N) (hD : ∀ x ∈ I, D x ∈ I) (x : N) :
    quotientDerivationOfMapsTo I D hD (Ideal.Quotient.mk I x) = Ideal.Quotient.mk I (D x) := by
  have hx := (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk I x)).choose_spec
  show Ideal.Quotient.mk I (D (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk I x)).choose) = _
  rw [Ideal.Quotient.eq, ← map_sub]
  apply hD
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hx, sub_self]

theorem derivation_mem_span_singleton_of_eq_zero (D : IntDerivation N) (y : N) (hy : D y = 0) : ∀ x ∈ Ideal.span {y}, D x ∈ Ideal.span {y} := by
  intro x hx
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  rw [Derivation.leibniz, hy, smul_zero, zero_add, smul_eq_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self y)

end desc

end Foliation.AllRanks.Global.Stages

end
