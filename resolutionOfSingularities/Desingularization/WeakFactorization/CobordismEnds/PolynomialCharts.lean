import Desingularization.WeakFactorization.CobordismEnds.IdealsAtTheEnds
import Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.ParameterEvaluation
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.CobordismEnds
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism Polynomial

universe u

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

private theorem polyChart_mem_nonUnits_iff {M : Type u} [Field M] [Algebra k M] {Z : Subalgebra k M} {x : M} :
    x ∈ _root_.Desingularization.LogRegularModels.nonUnits Z ↔ x ∈ Z ∧ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn Z x := Iff.rfl

private theorem polyChart_isUnitIn_iff {M : Type u} [Field M] [Algebra k M] {Z : Subalgebra k M} {x : M} :
    _root_.Desingularization.LogRegularModels.IsUnitIn Z x ↔ x ∈ Z ∧ x ≠ 0 ∧ x⁻¹ ∈ Z := Iff.rfl

private theorem polyChart_mul_mem_nonUnits {M : Type u} [Field M] [Algebra k M] {Z : Subalgebra k M} {x y : M}
    (hx : x ∈ _root_.Desingularization.LogRegularModels.nonUnits Z) (hy : y ∈ Z) : y * x ∈ _root_.Desingularization.LogRegularModels.nonUnits Z := by
  rw [polyChart_mem_nonUnits_iff] at hx ⊢
  refine ⟨Z.mul_mem hy hx.1, fun hyx => hx.2 ?_⟩
  obtain ⟨-, h0, hinv⟩ := polyChart_isUnitIn_iff.1 hyx
  have hy0 : y ≠ 0 := left_ne_zero_of_mul h0
  have hx0 : x ≠ 0 := right_ne_zero_of_mul h0
  have hxinv : x⁻¹ = y * (y * x)⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hy0, one_mul]
  exact polyChart_isUnitIn_iff.2 ⟨hx.1, hx0, hxinv ▸ Z.mul_mem hy hinv⟩

private theorem polyChart_add_mem_nonUnits {M : Type u} [Field M] [Algebra k M] {Z : Subalgebra k M}
    (hZ : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra Z) {a b : M}
    (ha : a ∈ _root_.Desingularization.LogRegularModels.nonUnits Z) (hb : b ∈ _root_.Desingularization.LogRegularModels.nonUnits Z) : a + b ∈ _root_.Desingularization.LogRegularModels.nonUnits Z := by
  have ha' := polyChart_mem_nonUnits_iff.1 ha
  have hb' := polyChart_mem_nonUnits_iff.1 hb
  refine polyChart_mem_nonUnits_iff.2 ⟨Z.add_mem ha'.1 hb'.1, fun hs => ?_⟩
  obtain ⟨-, hs0, hsinv⟩ := polyChart_isUnitIn_iff.1 hs
  have hau : a * (a + b)⁻¹ ∈ _root_.Desingularization.LogRegularModels.nonUnits Z := by
    rw [mul_comm]; exact polyChart_mul_mem_nonUnits ha hsinv
  have hbu : b * (a + b)⁻¹ ∈ _root_.Desingularization.LogRegularModels.nonUnits Z := by
    rw [mul_comm]; exact polyChart_mul_mem_nonUnits hb hsinv
  have h1 : 1 - a * (a + b)⁻¹ = b * (a + b)⁻¹ := by
    rw [sub_eq_iff_eq_add, ← add_mul, add_comm b a, mul_inv_cancel₀ hs0]
  rcases hZ _ (polyChart_mem_nonUnits_iff.1 hau).1 with h | h
  · exact (polyChart_mem_nonUnits_iff.1 hau).2 h
  · rw [h1] at h
    exact (polyChart_mem_nonUnits_iff.1 hbu).2 h

private theorem polyChart_map_mem (i : K →ₐ[k] L) {R : Subalgebra k K} (ν : L) {c : K} (hc : c ∈ R) :
    i c ∈ Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.adjoinParameter i R ν := by
  rw [Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.adjoinParameter.eq_1]
  exact Algebra.subset_adjoin (Set.mem_union_left _ (Subalgebra.mem_map.2 ⟨c, hc, rfl⟩))

private theorem polyChart_param_mem (i : K →ₐ[k] L) (R : Subalgebra k K) (ν : L) :
    ν ∈ Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.adjoinParameter i R ν := by
  rw [Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.adjoinParameter.eq_1]
  exact Algebra.subset_adjoin (Set.mem_union_right _ rfl)

theorem eq_of_eval_eq_of_transcendental (i : K →ₐ[k] L) {ν : L} (ht : Transcendental i.fieldRange ν) {p q : K[X]}
    (h : p.eval₂ (i : K →+* L) ν = q.eval₂ (i : K →+* L) ν) : p = q := by
  have hsub : (p - q).eval₂ (i : K →+* L) ν = 0 := by
    rw [Polynomial.eval₂_sub, h, sub_self]
  by_contra hpq
  apply ht
  let e : K →+* i.fieldRange :=
    (i : K →+* L).codRestrict i.fieldRange (fun x => AlgHom.mem_fieldRange.2 ⟨x, rfl⟩)
  have he : (algebraMap i.fieldRange L).comp e = (i : K →+* L) := RingHom.ext fun _ => rfl
  refine ⟨(p - q).map e, (Polynomial.map_ne_zero_iff e.injective).2 (sub_ne_zero.2 hpq), ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, he]
  exact hsub

theorem exists_polynomial_of_mem_polynomialChart (i : K →ₐ[k] L) (R : Subalgebra k K) (ν : L) {x : L} (hx : x ∈ Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.adjoinParameter i R ν) :
    ∃ p : K[X], (∀ j, p.coeff j ∈ R) ∧ x = p.eval₂ (i : K →+* L) ν := by
  rw [Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.adjoinParameter.eq_1] at hx
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with hy | hy
    · obtain ⟨r, hr, rfl⟩ := Subalgebra.mem_map.1 hy
      refine ⟨Polynomial.C r, fun j => ?_, by simp⟩
      rw [Polynomial.coeff_C]
      split_ifs
      · exact hr
      · exact R.zero_mem
    · rw [Set.mem_singleton_iff.1 hy]
      refine ⟨Polynomial.X, fun j => ?_, by simp⟩
      rw [Polynomial.coeff_X]
      split_ifs
      · exact R.one_mem
      · exact R.zero_mem
  | algebraMap r =>
    refine ⟨Polynomial.C (algebraMap k K r), fun j => ?_, by simp⟩
    rw [Polynomial.coeff_C]
    split_ifs
    · exact R.algebraMap_mem r
    · exact R.zero_mem
  | add y z _ _ hy hz =>
    obtain ⟨p, hp, rfl⟩ := hy
    obtain ⟨q, hq, rfl⟩ := hz
    exact ⟨p + q, fun j => by rw [Polynomial.coeff_add]; exact R.add_mem (hp j) (hq j),
      by rw [Polynomial.eval₂_add]⟩
  | mul y z _ _ hy hz =>
    obtain ⟨p, hp, rfl⟩ := hy
    obtain ⟨q, hq, rfl⟩ := hz
    exact ⟨p * q, fun j => by
      rw [Polynomial.coeff_mul]
      exact Subalgebra.sum_mem _ fun x _ => R.mul_mem (hp _) (hq _), by rw [Polynomial.eval₂_mul]⟩

theorem eval_mem_polynomialChart (i : K →ₐ[k] L) {R : Subalgebra k K} {ν : L} {p : K[X]} (hp : ∀ j, p.coeff j ∈ R) :
    p.eval₂ (i : K →+* L) ν ∈ Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.adjoinParameter i R ν := by
  rw [Polynomial.eval₂_eq_sum_range]
  exact Subalgebra.sum_mem _ fun n _ =>
    Subalgebra.mul_mem _ (polyChart_map_mem i ν (hp n)) (Subalgebra.pow_mem _ (polyChart_param_mem i R ν) n)

theorem sum_mul_mem_nonunits {Z : Subalgebra k L} (hZ : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra Z) {ι' : Type*} (s : Finset ι') (x y : ι' → L)
    (hx : ∀ j ∈ s, x j ∈ _root_.Desingularization.LogRegularModels.nonUnits Z) (hy : ∀ j ∈ s, y j ∈ Z) : ∑ j ∈ s, y j * x j ∈ _root_.Desingularization.LogRegularModels.nonUnits Z := by
  classical
  revert hx hy
  refine Finset.induction_on s ?_ ?_
  · intro _ _
    rw [Finset.sum_empty]
    exact polyChart_mem_nonUnits_iff.2 ⟨Z.zero_mem, fun h => (polyChart_isUnitIn_iff.1 h).2.1 rfl⟩
  · intro a s ha ih hx hy
    rw [Finset.sum_insert ha]
    exact polyChart_add_mem_nonUnits hZ
      (polyChart_mul_mem_nonUnits (hx a (Finset.mem_insert_self a s)) (hy a (Finset.mem_insert_self a s)))
      (ih (fun j hj => hx j (Finset.mem_insert_of_mem hj)) (fun j hj => hy j (Finset.mem_insert_of_mem hj)))

theorem map_mem_nonunits_of_liesOver (i : K →ₐ[k] L) {Z : Subalgebra k L} {R : Subalgebra k K} (ho : LiesOver i Z R) {c : K}
    (hc : c ∈ R) (hu : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R c) : i c ∈ _root_.Desingularization.LogRegularModels.nonUnits Z := by
  obtain ⟨-, hsub⟩ := ho
  refine hsub (polyChart_mem_nonUnits_iff.2 ⟨Subalgebra.mem_map.2 ⟨c, hc, rfl⟩, fun hic => hu ?_⟩)
  obtain ⟨-, h0, hinv⟩ := polyChart_isUnitIn_iff.1 hic
  obtain ⟨d, hd, hdi⟩ := Subalgebra.mem_map.1 hinv
  have hc0 : c ≠ 0 := fun hc0 => h0 (by rw [hc0, map_zero])
  have hdc : d = c⁻¹ := by
    apply (i : K →+* L).injective
    simp only [AlgHom.coe_toRingHom, map_inv₀]
    exact hdi
  exact polyChart_isUnitIn_iff.2 ⟨hc, hc0, hdc ▸ hd⟩

theorem exists_isUnitIn_coeff_of_isUnitIn_eval (i : K →ₐ[k] L) {R : Subalgebra k K} {ν : L} {Z : Subalgebra k L}
    (hZ : Z ∈ _root_.Desingularization.LogRegularModels.spec (Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.adjoinParameter i R ν)) (ho : LiesOver i Z R) {p : K[X]} (hp : ∀ j, p.coeff j ∈ R)
    (hu : _root_.Desingularization.LogRegularModels.IsUnitIn Z (p.eval₂ (i : K →+* L) ν)) : ∃ j, _root_.Desingularization.LogRegularModels.IsUnitIn R (p.coeff j) := by
  by_contra hne
  push Not at hne
  obtain ⟨hloc, hle, -⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.1 hZ
  have hνZ : ν ∈ Z := hle (polyChart_param_mem i R ν)
  have hmem : p.eval₂ (i : K →+* L) ν ∈ _root_.Desingularization.LogRegularModels.nonUnits Z := by
    rw [Polynomial.eval₂_eq_sum_range]
    simp_rw [mul_comm _ (ν ^ _)]
    exact sum_mul_mem_nonunits hloc _ (fun n => (i : K →+* L) (p.coeff n)) (fun n => ν ^ n)
      (fun n _ => map_mem_nonunits_of_liesOver i ho (hp n) (hne n)) (fun n _ => Z.pow_mem hνZ n)
  exact (polyChart_mem_nonUnits_iff.1 hmem).2 hu

theorem isUnitIn_coeff_zero_of_isUnitIn_eval (i : K →ₐ[k] L) {R : Subalgebra k K} {ν : L} {Z : Subalgebra k L}
    (hZ : Z ∈ _root_.Desingularization.LogRegularModels.spec (Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.adjoinParameter i R ν)) (ho : LiesOver i Z R) (hν : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn Z ν) {p : K[X]}
    (hp : ∀ j, p.coeff j ∈ R) (hu : _root_.Desingularization.LogRegularModels.IsUnitIn Z (p.eval₂ (i : K →+* L) ν)) : _root_.Desingularization.LogRegularModels.IsUnitIn R (p.coeff 0) := by
  by_contra h0
  obtain ⟨hloc, hle, -⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.1 hZ
  have hνZ : ν ∈ Z := hle (polyChart_param_mem i R ν)
  have hνN : ν ∈ _root_.Desingularization.LogRegularModels.nonUnits Z := polyChart_mem_nonUnits_iff.2 ⟨hνZ, hν⟩
  have key : ∀ n, (i : K →+* L) (p.coeff n) * ν ^ n ∈ _root_.Desingularization.LogRegularModels.nonUnits Z := by
    intro n
    cases n with
    | zero =>
      rw [pow_zero, mul_one]
      exact map_mem_nonunits_of_liesOver i ho (hp 0) h0
    | succ n =>
      rw [pow_succ, ← mul_assoc]
      exact polyChart_mul_mem_nonUnits hνN
        (Z.mul_mem (hle (polyChart_map_mem i ν (hp (n + 1)))) (Z.pow_mem hνZ n))
  have hmem : p.eval₂ (i : K →+* L) ν ∈ _root_.Desingularization.LogRegularModels.nonUnits Z := by
    rw [Polynomial.eval₂_eq_sum_range]
    have := sum_mul_mem_nonunits hloc (Finset.range (p.natDegree + 1))
      (fun n => (i : K →+* L) (p.coeff n) * ν ^ n) (fun _ => 1) (fun n _ => key n) (fun _ _ => Z.one_mem)
    simpa only [one_mul] using this
  exact (polyChart_mem_nonUnits_iff.1 hmem).2 hu

theorem mem_of_map_mul_pow_mem (i : K →ₐ[k] L) {R : Subalgebra k K} {ν : L} (ht : Transcendental i.fieldRange ν)
    {Z : Subalgebra k L} (hZ : Z ∈ _root_.Desingularization.LogRegularModels.spec (Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.adjoinParameter i R ν)) (ho : LiesOver i Z R) {c : K} {m : ℕ}
    (h : i c * ν ^ m ∈ Z) : c ∈ R := by
  obtain ⟨-, -, hfrac⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.1 hZ
  obtain ⟨a, ha, b, hb, hbu, hab⟩ := hfrac _ h
  obtain ⟨f, hf, rfl⟩ := exists_polynomial_of_mem_polynomialChart i R ν ha
  obtain ⟨g, hg, rfl⟩ := exists_polynomial_of_mem_polynomialChart i R ν hb
  obtain ⟨j, hj⟩ := exists_isUnitIn_coeff_of_isUnitIn_eval i hZ ho hg hbu
  have hb0 : g.eval₂ (i : K →+* L) ν ≠ 0 := (polyChart_isUnitIn_iff.1 hbu).2.1
  obtain ⟨-, hj0, hjinv⟩ := polyChart_isUnitIn_iff.1 hj
  rw [eq_div_iff hb0] at hab
  have heq : Polynomial.C c * (g * Polynomial.X ^ m) = f := by
    apply eq_of_eval_eq_of_transcendental i ht
    rw [← hab]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, AlgHom.coe_toRingHom]
    ring
  have hcoeff := congrArg (fun r => r.coeff (j + m)) heq
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow] at hcoeff
  have hc : c = f.coeff (j + m) * (g.coeff j)⁻¹ := by
    rw [← hcoeff, mul_assoc, mul_inv_cancel₀ hj0, mul_one]
  rw [hc]
  exact R.mul_mem (hf _) hjinv

theorem coeff_eq_zero_of_nonunit_parameter (i : K →ₐ[k] L) {R : Subalgebra k K} {ν : L} (ht : Transcendental i.fieldRange ν)
    {Z : Subalgebra k L} (hZ : Z ∈ _root_.Desingularization.LogRegularModels.spec (Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.adjoinParameter i R ν)) (ho : LiesOver i Z R) (hν : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn Z ν) {c : K}
    {m : ℕ} (hm : 1 ≤ m) {r : L} (hr : r ∈ Z) (h : i c = ν ^ m * r) : c = 0 := by
  obtain ⟨-, -, hfrac⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.1 hZ
  obtain ⟨a, ha, b, hb, hbu, hab⟩ := hfrac _ hr
  obtain ⟨f, hf, rfl⟩ := exists_polynomial_of_mem_polynomialChart i R ν ha
  obtain ⟨g, hg, rfl⟩ := exists_polynomial_of_mem_polynomialChart i R ν hb
  have hg0 := isUnitIn_coeff_zero_of_isUnitIn_eval i hZ ho hν hg hbu
  have hb0 : g.eval₂ (i : K →+* L) ν ≠ 0 := (polyChart_isUnitIn_iff.1 hbu).2.1
  have heq : Polynomial.C c * g = Polynomial.X ^ m * f := by
    apply eq_of_eval_eq_of_transcendental i ht
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, AlgHom.coe_toRingHom]
    rw [h, hab, mul_assoc, div_mul_cancel₀ _ hb0]
  have hcoeff := congrArg (fun r => r.coeff 0) heq
  have hm0 : ¬ m ≤ 0 := by omega
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', hm0, if_false] at hcoeff
  exact (mul_eq_zero.1 hcoeff).resolve_right (polyChart_isUnitIn_iff.1 hg0).2.1

end Desingularization.WeakFactorization.CobordismEnds
