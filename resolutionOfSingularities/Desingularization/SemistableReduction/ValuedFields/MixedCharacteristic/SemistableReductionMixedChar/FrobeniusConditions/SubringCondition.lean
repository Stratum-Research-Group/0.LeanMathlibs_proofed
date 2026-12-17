import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.FrobeniusConditions.CenterCondition
open Algebra
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.AlgClosedReduction

theorem subring_satisfies_condition : CenterCondition.{u} := by
  intro O V _ _ _ R hR
  let j : R →ₐ[O] center R := Subalgebra.inclusion (le_subring R)
  letI : Algebra R (center R) := j.toRingHom.toAlgebra
  have : IsScalarTower O R (center R) := .of_algebraMap_eq fun a => rfl
  let M : Submonoid R :=
    { carrier := {b | IsUnit (b : V)}
      one_mem' := isUnit_one
      mul_mem' := fun {a b} ha hb => IsUnit.mul ha hb }
  have : IsLocalization M (center R) := by
    rw [isLocalization_iff]
    refine ⟨fun b => ?_, fun z => ?_, fun {a b} hab => ⟨1, ?_⟩⟩
    · obtain ⟨c, hc⟩ := (b.2 : IsUnit ((b : R) : V)).exists_right_inv
      have h2 : c ∈ center R := ⟨b, (b : R).2, b.2, by rw [mul_comm, hc]; exact R.one_mem⟩
      refine IsUnit.of_mul_eq_one (⟨c, h2⟩ : center R) ?_
      exact Subtype.ext hc
    · obtain ⟨b, hb, ub, hz⟩ := z.2
      exact ⟨(⟨_, hz⟩, ⟨⟨b, hb⟩, ub⟩), rfl⟩
    · have : a = b := Subtype.ext (congrArg (fun t : center R => (t : V)) hab)
      rw [this]
  exact CotangentHomology.firstCotangentHomology_subsingleton_localization O (center R) M hR

theorem polynomial_satisfies_condition : PolynomialCondition.{u} := by
  intro O V _ _ _ z hz
  have h1 : AlgebraicIndependent O (fun _ : Unit => z) :=
    (algebraicIndependent_unique_type_iff (ι := Unit)).2 hz
  have h2 : Algebra.FormallySmooth O (Algebra.adjoin O (Set.range fun _ : Unit => z)) :=
    .of_equiv h1.aevalEquiv
  rw [Set.range_const] at h2
  infer_instance

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.AlgClosedReduction
