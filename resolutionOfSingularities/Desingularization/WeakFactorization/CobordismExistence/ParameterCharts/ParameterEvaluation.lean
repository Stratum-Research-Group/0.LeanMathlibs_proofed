import Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.AdjoinParameter
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.CobordismExistence.ParameterCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates Desingularization.WeakFactorization

universe u
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem range_singleton_vector (ν : L) : Set.range ![ν] = {ν} := by
  ext x
  simp [eq_comm]

theorem adjoinParameter_eq_adjoinFamily (i : K →ₐ[k] L) (A : Subalgebra k K) (ν : L) : adjoinParameter i A ν = Desingularization.SemistableReduction.BallFamilies.CubeGoodOfGood.adjoinVars i A ![ν] := by
  unfold adjoinParameter Desingularization.SemistableReduction.BallFamilies.CubeGoodOfGood.adjoinVars
  rw [range_singleton_vector]

theorem algebraicIndependent_parameter (i : K →ₐ[k] L) {ν : L} (ht : Transcendental i.fieldRange ν) :
    AlgebraicIndependent i.fieldRange ![ν] := by
  exact algebraicIndependent_unique_type_iff.mpr ht

theorem isChart_adjoinParameter (i : K →ₐ[k] L) {A : Subalgebra k K} (hA : Desingularization.LogRegularModels.IsAffineChart A) {ν : L} (ht : Transcendental i.fieldRange ν)
    (htop : IntermediateField.adjoin k (Set.range i ∪ {ν}) = ⊤) : Desingularization.LogRegularModels.IsAffineChart (adjoinParameter i A ν) := by
  rw [adjoinParameter_eq_adjoinFamily]
  refine Desingularization.SemistableReduction.BallFamilies.CubeGoodOfGood.isChart_adjoinVars i hA ![ν]
    (algebraicIndependent_parameter i ht) ?_
  rw [range_singleton_vector]
  exact htop

theorem adjoinParameter_invariant (hGr : Desingularization.SemistableReduction.BirationalAlgebra.GradingProperties k) (i : K →ₐ[k] L) (A : Subalgebra k K) (ν : L) (G : _root_.Desingularization.LogRegularModels.TorusGrading k L 1)
    (hG : ∀ x, _root_.Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G x ↔ Desingularization.SemistableReduction.BallFamilies.IsMuHomogeneous i ν x) : G.IsInvariant (adjoinParameter i A ν) := by
  have hbot : G.IsInvariant (⊥ : Subalgebra k L) := by
    intro x hx
    obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp hx
    have h1 : algebraMap k L c ∈ G.pc 0 := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ c G.one
    exact Submodule.mem_iSup_of_mem 0 ⟨h1, hx⟩
  have hS : ∀ f ∈ ((A.map i : Set L) ∪ {ν}), _root_.Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G f := by
    intro f hf
    rw [hG]
    rcases hf with ⟨a, _, rfl⟩ | hf
    · exact ⟨0, a, by simp⟩
    · rw [Set.mem_singleton_iff.mp hf]
      exact ⟨1, 1, by simp⟩
  have h := hGr.adjoin hbot hS
  have heq : Algebra.adjoin k (((⊥ : Subalgebra k L) : Set L) ∪ ((A.map i : Set L) ∪ {ν})) = adjoinParameter i A ν := by
    apply le_antisymm
    · refine Algebra.adjoin_le (Set.union_subset (fun x hx => (bot_le : (⊥ : Subalgebra k L) ≤ adjoinParameter i A ν) hx) Algebra.subset_adjoin)
    · exact Algebra.adjoin_mono Set.subset_union_right
  rw [heq] at h
  exact h

section
variable (i : K →ₐ[k] L) (A : Subalgebra k K) {ν : L} (ht : Transcendental i.fieldRange ν)

noncomputable def evalParameter (t : A) : adjoinParameter i A ν →+* A :=
  (MvPolynomial.eval (fun _ => t)).comp ((Desingularization.SemistableReduction.BallFamilies.CubeGoodOfGood.mvPolynomialEquivAdjoinVars i A ![ν] (algebraicIndependent_parameter i ht)).symm.toRingHom.comp
    (Subalgebra.equivOfEq _ _ (adjoinParameter_eq_adjoinFamily i A ν)).toRingEquiv.toRingHom)

theorem evalParameter_map (t : A) (a : A) : evalParameter i A ht t ⟨i a, map_mem_adjoinParameter i ν a.2⟩ = a := by
  have h : (Subalgebra.equivOfEq _ _ (adjoinParameter_eq_adjoinFamily i A ν)) ⟨i a, map_mem_adjoinParameter i ν a.2⟩ =
      Desingularization.SemistableReduction.BallFamilies.CubeGoodOfGood.mvPolynomialEquivAdjoinVars i A ![ν]
        (algebraicIndependent_parameter i ht) (MvPolynomial.C a) := by
    apply Subtype.ext
    rw [Desingularization.SemistableReduction.BallFamilies.CubeGoodOfGood.coe_mvPolynomialEquivAdjoinVars_apply,
      Desingularization.SemistableReduction.BallFamilies.CubeGoodOfGood.evalVars_C]
    rfl
  simp only [evalParameter, RingHom.comp_apply]
  erw [h, RingEquiv.symm_apply_apply, MvPolynomial.eval_C]

theorem evalParameter_parameter (t : A) : evalParameter i A ht t ⟨ν, parameter_mem_adjoinParameter i A ν⟩ = t := by
  have h : (Subalgebra.equivOfEq _ _ (adjoinParameter_eq_adjoinFamily i A ν)) ⟨ν, parameter_mem_adjoinParameter i A ν⟩ =
      Desingularization.SemistableReduction.BallFamilies.CubeGoodOfGood.mvPolynomialEquivAdjoinVars i A ![ν]
        (algebraicIndependent_parameter i ht) (MvPolynomial.X 0) := by
    apply Subtype.ext
    rw [Desingularization.SemistableReduction.BallFamilies.CubeGoodOfGood.coe_mvPolynomialEquivAdjoinVars_apply,
      Desingularization.SemistableReduction.BallFamilies.CubeGoodOfGood.evalVars_X]
    rfl
  simp only [evalParameter, RingHom.comp_apply]
  erw [h, RingEquiv.symm_apply_apply, MvPolynomial.eval_X]

end

theorem isUnitIn_mul {R : Subalgebra k K} {x y : K} (hx : _root_.Desingularization.LogRegularModels.IsUnitIn R x) (hy : _root_.Desingularization.LogRegularModels.IsUnitIn R y) : _root_.Desingularization.LogRegularModels.IsUnitIn R (x * y) := by
  refine ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, ?_⟩
  rw [mul_inv]
  exact R.mul_mem hx.2.2 hy.2.2

theorem isUnitIn_of_mul_left {R : Subalgebra k K} {x y : K} (hx : x ∈ R) (hy : y ∈ R) (h : _root_.Desingularization.LogRegularModels.IsUnitIn R (x * y)) : _root_.Desingularization.LogRegularModels.IsUnitIn R x := by
  have hx0 : x ≠ 0 := left_ne_zero_of_mul h.2.1
  have hy0 : y ≠ 0 := right_ne_zero_of_mul h.2.1
  refine ⟨hx, hx0, ?_⟩
  have e : x⁻¹ = y * (x * y)⁻¹ := by
    field_simp
  rw [e]
  exact R.mul_mem hy h.2.2

theorem isUnitIn_of_pow {R : Subalgebra k K} {x : K} (hx : x ∈ R) {d : ℕ} (hd : d ≠ 0) (h : _root_.Desingularization.LogRegularModels.IsUnitIn R (x ^ d)) : _root_.Desingularization.LogRegularModels.IsUnitIn R x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
  have hx0 : x ≠ 0 := by
    intro h0
    exact h.2.1 (by rw [h0]; exact zero_pow hd)
  refine ⟨hx, hx0, ?_⟩
  have e : x⁻¹ = x ^ n * (x ^ (n + 1))⁻¹ := by
    rw [pow_succ, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hx0), one_mul]
  rw [e]
  exact R.mul_mem (R.pow_mem hx n) h.2.2

theorem exists_point_over_of_mem_spec (i : K →ₐ[k] L) {A : Subalgebra k K} {ν : L} (ht : Transcendental i.fieldRange ν)
    {R : Subalgebra k K} (hR : R ∈ _root_.Desingularization.LogRegularModels.spec A) (t : A) :
    ∃ Z ∈ _root_.Desingularization.LogRegularModels.spec (adjoinParameter i A ν), BirationalCobordism.LiesOver i Z R ∧ ν ∈ Z ∧ (_root_.Desingularization.LogRegularModels.IsUnitIn Z ν ↔ _root_.Desingularization.LogRegularModels.IsUnitIn R (t : K)) := by
  obtain ⟨p, hp, rfl⟩ := hR
  have := hp
  let φ := evalParameter i A ht t
  let q : Ideal (adjoinParameter i A ν) := Ideal.comap φ p
  have hq : q.IsPrime := Ideal.comap_isPrime φ p
  have hmapq : ∀ a : A, (⟨i a, map_mem_adjoinParameter i ν a.2⟩ : adjoinParameter i A ν) ∈ q ↔ a ∈ p := by
    intro a
    show φ _ ∈ p ↔ a ∈ p
    rw [evalParameter_map]
  have hνq : (⟨ν, parameter_mem_adjoinParameter i A ν⟩ : adjoinParameter i A ν) ∈ q ↔ t ∈ p := by
    show φ _ ∈ p ↔ t ∈ p
    rw [evalParameter_parameter]
  have hne : ∀ b : A, b ∉ p → (b : K) ≠ 0 := by
    intro b hb h0
    apply hb
    have : b = 0 := Subtype.ext h0
    rw [this]
    exact p.zero_mem
  have hle : Subalgebra.map i (_root_.Desingularization.LogRegularModels.localizationAt A p) ≤
      _root_.Desingularization.LogRegularModels.localizationAt (adjoinParameter i A ν) q := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨a, b, hb, rfl⟩ := (Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.mem_localizationAt_iff hp).mp hy
    refine (Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.mem_localizationAt_iff hq).mpr
      ⟨⟨i a, map_mem_adjoinParameter i ν a.2⟩, ⟨i b, map_mem_adjoinParameter i ν b.2⟩, (hmapq b).not.mpr hb, ?_⟩
    simp [map_div₀]
  refine ⟨_root_.Desingularization.LogRegularModels.localizationAt (adjoinParameter i A ν) q,
    Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.localizationAt_mem_spec hq, ⟨hle, ?_⟩,
    Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.le_localizationAt _ q (parameter_mem_adjoinParameter i A ν), ?_⟩
  · rintro x ⟨hxm, hxu⟩
    refine ⟨hle hxm, ?_⟩
    obtain ⟨y, hy, rfl⟩ := hxm
    obtain ⟨a, b, hb, rfl⟩ := (Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.mem_localizationAt_iff hp).mp hy
    have ha : a ∈ p := by
      by_contra ha
      apply hxu
      have hab : ((b : K) / a) ∈ _root_.Desingularization.LogRegularModels.localizationAt A p :=
        (Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.mem_localizationAt_iff hp).mpr ⟨b, a, ha, rfl⟩
      refine ⟨⟨_, hy, rfl⟩, ?_, ?_⟩
      · rw [map_ne_zero]
        exact div_ne_zero (hne a ha) (hne b hb)
      · refine ⟨(b : K) / a, hab, ?_⟩
        rw [map_div₀, map_div₀, inv_div]
    intro hu
    have hbu : _root_.Desingularization.LogRegularModels.IsUnitIn
        (_root_.Desingularization.LogRegularModels.localizationAt (adjoinParameter i A ν) q) (i b) :=
      (Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.isUnit_localizationAt_iff hq
        ⟨i b, map_mem_adjoinParameter i ν b.2⟩).mpr ((hmapq b).not.mpr hb)
    have hau := isUnitIn_mul hu hbu
    have e : i ((a : K) / b) * i b = i a := by
      rw [← map_mul, div_mul_cancel₀ _ (hne b hb)]
    refine ((Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.isUnit_localizationAt_iff hq
      ⟨i a, map_mem_adjoinParameter i ν a.2⟩).mp ?_) ((hmapq a).mpr ha)
    convert hau using 1
    exact e.symm
  · have h1 := Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.isUnit_localizationAt_iff hq
      ⟨ν, parameter_mem_adjoinParameter i A ν⟩
    have h2 := Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.isUnit_localizationAt_iff hp t
    exact h1.trans (hνq.not.trans h2.symm)

end Desingularization.WeakFactorization.CobordismExistence.ParameterCharts
