import Desingularization.WeakFactorization.BirationalCobordism.BirationalCobordisms
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.BirationalCobordism
open Desingularization.SemistableReduction.BallPresentations

universe u

section
variable (k : Type u) [Field k] (K : Type u) [Field K] [Algebra k K]

noncomputable def constants : K →ₐ[k] RatFunc K := IsScalarTower.toAlgHom k K (RatFunc K)

theorem constants_apply (g : K) : constants k K g = algebraMap K (RatFunc K) g := rfl

noncomputable def monomial (n : ℤ) : K →ₗ[k] RatFunc K :=
  (LinearMap.mulRight k ((RatFunc.X : RatFunc K) ^ n)).comp (constants k K).toLinearMap

theorem monomial_apply (n : ℤ) (g : K) :
    monomial k K n g = constants k K g * (RatFunc.X : RatFunc K) ^ n := rfl

noncomputable def degreeComponent (l : Fin 1 → ℤ) : Submodule k (RatFunc K) :=
  LinearMap.range (monomial k K (l 0))

theorem mem_degreeComponent (l : Fin 1 → ℤ) (x : RatFunc K) :
    x ∈ degreeComponent k K l ↔ ∃ g, x = constants k K g * (RatFunc.X : RatFunc K) ^ (l 0) := by
  unfold degreeComponent
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g, by rw [← hg, monomial_apply]⟩
  · rintro ⟨g, hg⟩
    exact ⟨g, by rw [hg, monomial_apply]⟩

theorem ratFunc_X_ne_zero : (RatFunc.X : RatFunc K) ≠ 0 := by
  exact RatFunc.X_ne_zero

open scoped RatFunc in
theorem algebraMap_laurentSeries_C (g : K) :
    algebraMap (RatFunc K) (LaurentSeries K) (algebraMap K (RatFunc K) g) = HahnSeries.C g := by
  rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, ← IsScalarTower.algebraMap_apply]
  rw [show (algebraMap (Polynomial K) (LaurentSeries K)) (Polynomial.C g) =
    ((Polynomial.C g : Polynomial K) : PowerSeries K) by rfl]
  simp

open scoped RatFunc in
noncomputable def laurentCoeff (n : ℤ) : RatFunc K →ₗ[k] K where
  toFun x := (algebraMap (RatFunc K) (LaurentSeries K) x).coeff n
  map_add' x y := by simp
  map_smul' c x := by
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply k K (RatFunc K), map_mul, algebraMap_laurentSeries_C,
      HahnSeries.C_mul_eq_smul]
    simp

open scoped RatFunc in
theorem laurentCoeff_monomial (n m : ℤ) (g : K) :
    laurentCoeff k K n (constants k K g * (RatFunc.X : RatFunc K) ^ m) = if m = n then g else 0 := by
  change (algebraMap (RatFunc K) (LaurentSeries K) (constants k K g * (RatFunc.X : RatFunc K) ^ m)).coeff n = _
  rw [map_mul, map_zpow₀, constants_apply, algebraMap_laurentSeries_C, RatFunc.coe_X, ← RatFunc.single_zpow,
    HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, HahnSeries.coeff_single]
  by_cases h : m = n
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h), smul_zero]

theorem polynomial_mem_iSup_degreeComponent (p : Polynomial K) :
    algebraMap (Polynomial K) (RatFunc K) p ∈ ⨆ l, degreeComponent k K l := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a =>
    apply Submodule.mem_iSup_of_mem (fun _ : Fin 1 => (n : ℤ))
    rw [mem_degreeComponent]
    refine ⟨a, ?_⟩
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
      constants_apply, RatFunc.algebraMap_eq_C, zpow_natCast]

noncomputable def degreeGrading : _root_.Desingularization.LogRegularModels.TorusGrading k (RatFunc K) 1 where
  pc := degreeComponent k K
  one := by
    rw [mem_degreeComponent]; exact ⟨1, by simp⟩
  mul := by
    intro l l' x y hx hy
    rw [mem_degreeComponent] at hx hy ⊢
    obtain ⟨g, rfl⟩ := hx
    obtain ⟨h, rfl⟩ := hy
    refine ⟨g * h, ?_⟩
    rw [Pi.add_apply, zpow_add₀ (ratFunc_X_ne_zero K), map_mul]; ring
  inv := by
    intro l x hx
    rw [mem_degreeComponent] at hx ⊢
    obtain ⟨g, rfl⟩ := hx
    refine ⟨g⁻¹, ?_⟩
    rw [Pi.neg_apply, zpow_neg, map_inv₀, mul_inv]
  indep := by
    rw [iSupIndep_def]
    intro i
    rw [Submodule.disjoint_def]
    intro x hx hx'
    have hle : (⨆ j, ⨆ (_ : j ≠ i), degreeComponent k K j) ≤ LinearMap.ker (laurentCoeff k K (i 0)) := by
      refine iSup_le fun j => iSup_le fun hj => ?_
      intro y hy
      rw [mem_degreeComponent] at hy
      obtain ⟨g, rfl⟩ := hy
      have hji : j 0 ≠ i 0 := by
        intro h; apply hj; funext a; rw [Subsingleton.elim a 0]; exact h
      rw [LinearMap.mem_ker, laurentCoeff_monomial, if_neg hji]
    have h0 := hle hx'
    rw [mem_degreeComponent] at hx
    obtain ⟨g, rfl⟩ := hx
    rw [LinearMap.mem_ker, laurentCoeff_monomial, if_pos rfl] at h0
    simp [h0]
  frac := by
    intro x
    refine ⟨algebraMap _ (RatFunc K) x.num, polynomial_mem_iSup_degreeComponent k K _, algebraMap _ (RatFunc K) x.denom,
      polynomial_mem_iSup_degreeComponent k K _, RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero x),
      (RatFunc.num_div_denom x).symm⟩

noncomputable def constantsToRange : K →+* (constants k K).fieldRange where
  toFun g := ⟨constants k K g, (AlgHom.mem_fieldRange).2 ⟨g, rfl⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a b)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a b)

theorem constantsToRange_bijective : Function.Bijective (constantsToRange k K) := by
  refine ⟨(constantsToRange k K).injective, ?_⟩
  rintro ⟨x, hx⟩
  obtain ⟨g, rfl⟩ := (AlgHom.mem_fieldRange).1 hx
  exact ⟨g, rfl⟩

theorem transcendental_ratFunc_X : Transcendental (constants k K).fieldRange (RatFunc.X : RatFunc K) := by
  have hX : Transcendental K (RatFunc.X : RatFunc K) := RatFunc.transcendental_X
  exact hX.ringHom_of_comp_eq (constantsToRange k K) (RingHom.id (RatFunc K))
    (constantsToRange_bijective k K).2 Function.injective_id (by ext g; rfl)

theorem adjoin_constants_X_eq_top :
    IntermediateField.adjoin k (Set.range (constants k K) ∪ {(RatFunc.X : RatFunc K)}) = ⊤ := by
  set E := IntermediateField.adjoin k (Set.range (constants k K) ∪ {(RatFunc.X : RatFunc K)}) with hE
  have hX : (RatFunc.X : RatFunc K) ∈ E :=
    IntermediateField.subset_adjoin k _ (Set.mem_union_right _ (Set.mem_singleton _))
  have hC : ∀ a : K, RatFunc.C a ∈ E := fun a =>
    IntermediateField.subset_adjoin k _ (Set.mem_union_left _ ⟨a, by rw [constants_apply, RatFunc.algebraMap_eq_C]⟩)
  have hpoly : ∀ p : Polynomial K, algebraMap (Polynomial K) (RatFunc K) p ∈ E := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
      exact mul_mem (hC a) (pow_mem hX n)
  rw [eq_top_iff]
  intro x _
  rw [← RatFunc.num_div_denom x]
  exact div_mem (hpoly _) (hpoly _)

end

theorem exists_transcendental_extension_field (k : Type u) [Field k] : CobordismFieldExists k := by
  intro K _ _
  refine ⟨RatFunc K, inferInstance, inferInstance, ⟨⟨constants k K, RatFunc.X, transcendental_ratFunc_X k K,
    adjoin_constants_X_eq_top k K, degreeGrading k K, ?_⟩⟩⟩
  intro n x
  change x ∈ degreeComponent k K (fun _ => n) ↔ _
  rw [mem_degreeComponent]
  exact Iff.rfl

end Desingularization.WeakFactorization.BirationalCobordism
