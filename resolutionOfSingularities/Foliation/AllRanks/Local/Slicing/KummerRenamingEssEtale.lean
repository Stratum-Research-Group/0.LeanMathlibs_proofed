import Mathlib
import Foliation.AllRanks.Local.Slicing.KummerCoverEssEtale
import Foliation.AllRanks.Local.Slicing.StronglyGoodRenamingReduction
import Foliation.AllRanks.Local.Slicing.KummerSubfieldReduction
import Foliation.Curves.LocalToGlobal.RegularOfLocalIndEtale

universe u

set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing

variable {k E : Type u} [Field k] [CharZero k] [Field E] [Algebra k E]

theorem finiteDimensional_Kp (K : IntermediateField k E) [Algebra.IsAlgebraic K E] {r : ℕ} (n : Fin r → E) {m : ℕ}
    (hm : 0 < m) : FiniteDimensional K (kummerField K n m) := by
  have hp : (Polynomial.X ^ m - Polynomial.C (1 : K)) ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hm 1
  have hfin : (Set.range n ∪ {z : E | z ^ m = 1} : Set E).Finite := by
    refine (Set.finite_range n).union ?_
    refine ((Polynomial.X ^ m - Polynomial.C (1 : K)).rootSet_finite E).subset ?_
    intro z hz
    rw [Polynomial.mem_rootSet]
    refine ⟨hp, ?_⟩
    have hz' : z ^ m = 1 := hz
    simp [hz']
  haveI : Finite ↥(Set.range n ∪ {z : E | z ^ m = 1} : Set E) := hfin.to_subtype
  exact IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral

theorem isIntegral_normalizationIn_of_le (K : IntermediateField k E) (O : Subalgebra k E) (hOK : ∀ x ∈ O, x ∈ K)
    {F1 F2 : IntermediateField K E} (h : F1 ≤ F2) :
    @Algebra.IsIntegral (normalizationIn K O F1) (normalizationIn K O F2) _ _ (Subalgebra.inclusion (normalizationIn_mono K O h)).toRingHom.toAlgebra := by
  letI : Algebra (normalizationIn K O F1) (normalizationIn K O F2) := (Subalgebra.inclusion (normalizationIn_mono K O h)).toRingHom.toAlgebra
  letI iO1 : Algebra O (normalizationIn K O F1) :=
    (Subalgebra.inclusion (fun x hx => mem_normalizationIn_of_mem K O hOK F1 hx)).toRingHom.toAlgebra
  letI iO2 : Algebra O (normalizationIn K O F2) :=
    (Subalgebra.inclusion (fun x hx => mem_normalizationIn_of_mem K O hOK F2 hx)).toRingHom.toAlgebra
  haveI : IsScalarTower O (normalizationIn K O F1) (normalizationIn K O F2) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower O (normalizationIn K O F2) E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  refine ⟨fun z => ?_⟩
  have h1 := ((mem_normalizationIn_iff K O F2).1 z.2).1
  have h2 : IsIntegral O z :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom O (normalizationIn K O F2) E) Subtype.val_injective).1 h1
  exact h2.tower_top

theorem essFiniteType_localization_normalizationIn (K : IntermediateField k E) (O : Subalgebra k E) (hOK : ∀ x ∈ O, x ∈ K)
    (hfrac : ∀ x ∈ K, ∃ a ∈ O, ∃ b ∈ O, b ≠ 0 ∧ x = a / b) [IsNoetherianRing O] [IsIntegrallyClosed O]
    [Algebra.EssFiniteType k O] (F1 : IntermediateField K E) [FiniteDimensional K F1] (M : Ideal (normalizationIn K O F1))
    (hM : M.IsPrime) : Algebra.EssFiniteType k (localizationAt (normalizationIn K O F1) M) := by
  letI := algebraSubalgebraField K O hOK
  haveI := isFractionRing_subalgebra_field K O hOK hfrac
  haveI : IsScalarTower O K E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  haveI hfin := Algebra.integralClosureFiniteCharZero O K E F1
  letI iO1 : Algebra O (normalizationIn K O F1) :=
    (Subalgebra.inclusion (fun x hx => mem_normalizationIn_of_mem K O hOK F1 hx)).toRingHom.toAlgebra
  haveI : IsScalarTower k O (normalizationIn K O F1) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let e : Algebra.integralClosureIn O F1 ≃ₗ[O] normalizationIn K O F1 :=
    { toFun := fun z => ⟨z, (mem_normalizationIn_iff K O F1).2 (Algebra.mem_integralClosureIn.1 z.2)⟩
      invFun := fun w => ⟨w, Algebra.mem_integralClosureIn.2 ((mem_normalizationIn_iff K O F1).1 w.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  haveI : Module.Finite O (normalizationIn K O F1) := Module.Finite.equiv e
  haveI : Algebra.EssFiniteType k (normalizationIn K O F1) := Algebra.EssFiniteType.comp k O (normalizationIn K O F1)
  letI iL : Algebra (normalizationIn K O F1) (localizationAt (normalizationIn K O F1) M) :=
    (Subalgebra.inclusion (le_localizationAt _ M hM)).toRingHom.toAlgebra
  haveI hloc : IsLocalization.AtPrime (localizationAt (normalizationIn K O F1) M) M := isLocalization_localizationAt _ M hM
  haveI : IsScalarTower k (normalizationIn K O F1) (localizationAt (normalizationIn K O F1) M) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.EssFiniteType (normalizationIn K O F1) (localizationAt (normalizationIn K O F1) M) :=
    Algebra.EssFiniteType.of_isLocalization _ M.primeCompl
  exact Algebra.EssFiniteType.comp k (normalizationIn K O F1) _

theorem essFiniteType_localizationAt_of_fg (A : Subalgebra k E) (q : Ideal A) (hq : q.IsPrime) (hfg : A.FG) :
    Algebra.EssFiniteType k (localizationAt A q) := by
  haveI : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).mp hfg
  letI iL : Algebra A (localizationAt A q) := (Subalgebra.inclusion (le_localizationAt A q hq)).toRingHom.toAlgebra
  haveI hloc : IsLocalization.AtPrime (localizationAt A q) q := isLocalization_localizationAt A q hq
  haveI : IsScalarTower k A (localizationAt A q) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.EssFiniteType A (localizationAt A q) := Algebra.EssFiniteType.of_isLocalization _ q.primeCompl
  exact Algebra.EssFiniteType.comp k A _

end Foliation.AllRanks.Local.Slicing
