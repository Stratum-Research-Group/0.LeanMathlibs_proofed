import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.WeakFactorization.CobordismEnds.MaximalWeightQuotients
import Desingularization.WeakFactorization.InvariantCharts.DegreeZeroParts
import Desingularization.WeakFactorization.Cobordism.DegreeCharts.RatiosAndLocalization
import Desingularization.WeakFactorization.BirationalCobordism.Saturation.SectionGenerators
import Desingularization.WeakFactorization.BirationalCobordism.Saturation.DegreesOfChartAlgebra
import Desingularization.WeakFactorization.BirationalCobordism.Saturation.SectionsAway
import Desingularization.SemistableReduction.LogChartAlgebra.AwayLocalization
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.CobordismEnds
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism

universe u

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

section
variable (F : GradedExtension k K L) (V' : Subalgebra k K)

noncomputable abbrev constantTerm : Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.adjoinParameter F.embedding V' F.gradingElement →+* V' := Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.evalParameter F.embedding V' F.transcendental 0

private theorem eq_zero_of_eval₂_embedding (p : Polynomial K)
    (h : p.eval₂ (F.embedding : K →+* L) F.gradingElement = 0) : p = 0 := by
  by_contra hp
  apply F.transcendental
  let e : K →+* F.embedding.fieldRange :=
    (F.embedding : K →+* L).codRestrict F.embedding.fieldRange (fun a => AlgHom.mem_fieldRange.2 ⟨a, rfl⟩)
  refine ⟨p.map e, (Polynomial.map_ne_zero_iff e.injective).2 hp, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  exact h

private theorem constantTerm_eq_coeff_zero {x : L} (hxC : x ∈ Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.adjoinParameter F.embedding V' F.gradingElement) (q : Polynomial V')
    (hq : x = q.eval₂ ((F.embedding : K →+* L).comp V'.val.toRingHom) F.gradingElement) :
    constantTerm F V' ⟨x, hxC⟩ = q.coeff 0 := by
  let g : V' →+* Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.adjoinParameter F.embedding V' F.gradingElement :=
    ((F.embedding : K →+* L).comp V'.val.toRingHom).codRestrict _
      (fun a => Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.map_mem_adjoinParameter F.embedding F.gradingElement a.2)
  let y : Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.adjoinParameter F.embedding V' F.gradingElement := ⟨F.gradingElement, Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.parameter_mem_adjoinParameter F.embedding V' F.gradingElement⟩
  have e : (⟨x, hxC⟩ : Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.adjoinParameter F.embedding V' F.gradingElement) = q.eval₂ g y := by
    apply Subtype.ext
    subst hq
    have h := Polynomial.hom_eval₂ q g ((Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.adjoinParameter F.embedding V' F.gradingElement).val : Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.adjoinParameter F.embedding V' F.gradingElement →+* L) y
    exact h.symm
  have h1 : (constantTerm F V').comp g = RingHom.id V' :=
    RingHom.ext fun a => Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.evalParameter_map F.embedding V' F.transcendental 0 a
  have h2 : constantTerm F V' y = 0 :=
    Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.evalParameter_parameter F.embedding V' F.transcendental 0
  rw [e, Polynomial.hom_eval₂, h1, h2, Polynomial.coeff_zero_eq_eval_zero]
  rfl

private theorem map_constantTerm_of_mem_homogeneousPart {x : L} (hxC : x ∈ Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.adjoinParameter F.embedding V' F.gradingElement) {l : ℤ}
    (hx : x ∈ F.homogeneousPart l) :
    F.embedding (constantTerm F V' ⟨x, hxC⟩) = if l = 0 then x else 0 := by
  obtain ⟨q, hq⟩ := Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.exists_polynomial_of_mem_adjoinParameter F.embedding V' F.gradingElement hxC
  rw [constantTerm_eq_coeff_zero F V' hxC q hq]
  obtain ⟨c, hc⟩ := (InvariantCharts.mem_deg_iff F l x).1 hx
  have hq' : (q.map V'.val.toRingHom).eval₂ (F.embedding : K →+* L) F.gradingElement = x := by
    rw [Polynomial.eval₂_map]; exact hq.symm
  have hcoef : ((q.coeff 0 : V') : K) = (q.map V'.val.toRingHom).coeff 0 := by
    rw [Polynomial.coeff_map]; rfl
  rw [hcoef]
  have hν := InvariantCharts.parameter_ne_zero F
  rcases le_or_gt 0 l with hl | hl
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hl
    have hmap : q.map V'.val.toRingHom = Polynomial.C c * Polynomial.X ^ n := by
      apply sub_eq_zero.1
      apply eq_zero_of_eval₂_embedding F
      rw [Polynomial.eval₂_sub, hq', hc]
      simp
    rw [hmap, Polynomial.coeff_C_mul_X_pow, hc]
    by_cases hn : n = 0
    · subst hn; simp
    · simp [hn, Ne.symm hn]
  · have hm : ∃ m : ℕ, l = -(m : ℤ) ∧ 0 < m := ⟨l.natAbs, by omega, by omega⟩
    obtain ⟨m, hlm, hm0⟩ := hm
    have hmul : q.map V'.val.toRingHom * Polynomial.X ^ m = Polynomial.C c := by
      apply sub_eq_zero.1
      apply eq_zero_of_eval₂_embedding F
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_mul, hq', hc, hlm]
      simp [zpow_neg, hν]
    have hc0 : c = 0 := by
      have h0 := congrArg (fun p => Polynomial.coeff p 0) hmul
      simp [Polynomial.coeff_mul_X_pow', hm0, hm0.ne] at h0
      exact h0.symm
    have hx0 : x = 0 := by rw [hc, hc0]; simp
    have hmap : q.map V'.val.toRingHom = 0 := eq_zero_of_eval₂_embedding F _ (by rw [hq', hx0])
    rw [hmap, if_neg hl.ne]
    simp

theorem constantTerm_map {c : K} (hc : c ∈ V') :
    constantTerm F V' ⟨F.embedding c, Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.map_mem_adjoinParameter F.embedding F.gradingElement hc⟩ = ⟨c, hc⟩ := by
  exact Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.evalParameter_map F.embedding V' F.transcendental 0 ⟨c, hc⟩

theorem constantTerm_parameter : constantTerm F V' ⟨F.gradingElement, Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.parameter_mem_adjoinParameter F.embedding V' F.gradingElement⟩ = 0 := by
  exact Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.evalParameter_parameter F.embedding V' F.transcendental 0

theorem exists_eq_mul_parameter_pow_of_mem_degree {l : ℤ} {x : L} (hx : x ∈ F.homogeneousPart l) : ∃ c, x = F.embedding c * F.gradingElement ^ l := by
  exact (InvariantCharts.mem_deg_iff F l x).1 hx

theorem constantTerm_of_degree_ne_zero {x : L} (hxC : x ∈ Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.adjoinParameter F.embedding V' F.gradingElement) {l : ℤ} (hl : l ≠ 0) (hx : x ∈ F.homogeneousPart l) :
    constantTerm F V' ⟨x, hxC⟩ = 0 := by
  have h := map_constantTerm_of_mem_homogeneousPart F V' hxC hx
  rw [if_neg hl] at h
  apply Subtype.ext
  exact (F.embedding : K →+* L).injective (h.trans (map_zero _).symm)

theorem map_constantTerm_of_degree_zero {x : L} (hxC : x ∈ Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.adjoinParameter F.embedding V' F.gradingElement) (hx : x ∈ F.homogeneousPart 0) :
    F.embedding (constantTerm F V' ⟨x, hxC⟩) = x := by
  simpa using map_constantTerm_of_mem_homogeneousPart F V' hxC hx

theorem map_constantTerm_sum {A : Subalgebra k L} (hAC : A ≤ Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.adjoinParameter F.embedding V' F.gradingElement) (s : Finset (Fin 1 → ℤ))
    (c : (Fin 1 → ℤ) → L) (hc : ∀ l, c l ∈ F.grading.pc l ∧ c l ∈ A) (hx : (∑ l ∈ s, c l) ∈ A) :
    F.embedding (constantTerm F V' ⟨∑ l ∈ s, c l, hAC hx⟩) = if (fun _ => 0) ∈ s then c (fun _ => 0) else 0 := by
  have hterm : ∀ l ∈ s, F.embedding (constantTerm F V' ⟨c l, hAC (hc l).2⟩) =
      if l = (fun _ => 0) then c l else 0 := by
    intro l _
    rw [map_constantTerm_of_mem_homogeneousPart F V' (hAC (hc l).2) (l := l 0)
      (by rw [← InvariantCharts.component_eq_deg]; exact (hc l).1)]
    by_cases h0 : l = fun _ => 0
    · rw [if_pos h0, if_pos (by rw [h0])]
    · rw [if_neg h0, if_neg (fun h1 => h0 (funext fun j => by rw [Subsingleton.elim j 0]; exact h1))]
  have hsum : (⟨∑ l ∈ s, c l, hAC hx⟩ : Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.adjoinParameter F.embedding V' F.gradingElement) = ∑ l ∈ s, (⟨c l, hAC (hc l).2⟩ : Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.adjoinParameter F.embedding V' F.gradingElement) := by
    apply Subtype.ext
    simp
  rw [hsum, map_sum, AddSubmonoidClass.coe_finsetSum, map_sum, Finset.sum_congr rfl hterm,
    Finset.sum_ite_eq']

theorem map_constantTerm_mem {A : Subalgebra k L} (hInv : F.grading.IsInvariant A) (hAC : A ≤ Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.adjoinParameter F.embedding V' F.gradingElement) {a : L}
    (ha : a ∈ A) : F.embedding (constantTerm F V' ⟨a, hAC ha⟩) ∈ A := by
  have key : ∃ h : a ∈ Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.adjoinParameter F.embedding V' F.gradingElement, F.embedding (constantTerm F V' ⟨a, h⟩) ∈ A := by
    refine Submodule.iSup_induction _ (motive := fun x => ∃ h : x ∈ Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.adjoinParameter F.embedding V' F.gradingElement, F.embedding (constantTerm F V' ⟨x, h⟩) ∈ A) (hInv ha) ?_ ?_ ?_
    · intro l x hx
      obtain ⟨hxl, hxA⟩ := Submodule.mem_inf.1 hx
      refine ⟨hAC hxA, ?_⟩
      rw [map_constantTerm_of_mem_homogeneousPart F V' (hAC hxA) (l := l 0)
        (by rw [← InvariantCharts.component_eq_deg]; exact hxl)]
      split_ifs
      · exact hxA
      · exact A.zero_mem
    · refine ⟨zero_mem _, ?_⟩
      rw [show (⟨0, zero_mem _⟩ : Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.adjoinParameter F.embedding V' F.gradingElement) = 0 from rfl, map_zero]
      simp
    · rintro x y ⟨hx, hxA⟩ ⟨hy, hyA⟩
      refine ⟨add_mem hx hy, ?_⟩
      rw [show (⟨x + y, add_mem hx hy⟩ : Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.adjoinParameter F.embedding V' F.gradingElement) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl, map_add,
        Subalgebra.coe_add, map_add]
      exact add_mem hxA hyA
  obtain ⟨_, hmem⟩ := key
  exact hmem

noncomputable def constantTermEndomorphism {A : Subalgebra k L} (hInv : F.grading.IsInvariant A) (hAC : A ≤ Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.adjoinParameter F.embedding V' F.gradingElement) : A →+* A :=
  RingHom.codRestrict (((F.embedding : K →+* L).comp V'.val.toRingHom).comp
    ((constantTerm F V').comp (Subalgebra.inclusion hAC).toRingHom)) A
    (fun a => map_constantTerm_mem F V' hInv hAC a.2)

theorem coe_constantTermEndomorphism {A : Subalgebra k L} (hInv : F.grading.IsInvariant A) (hAC : A ≤ Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.adjoinParameter F.embedding V' F.gradingElement) (a : A) :
    ((constantTermEndomorphism F V' hInv hAC a : A) : L) = F.embedding (constantTerm F V' ⟨a, hAC a.2⟩) := rfl

end

end Desingularization.WeakFactorization.CobordismEnds
