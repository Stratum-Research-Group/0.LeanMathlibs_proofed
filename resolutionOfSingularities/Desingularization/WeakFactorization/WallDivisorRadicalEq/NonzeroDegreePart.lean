import Desingularization.WeakFactorization.WallDivisorRadicalEq.MonomialSpans
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.WallDivisorRadicalEq
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.RadicalsAndLocalization

universe u
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

def nonzeroDegreePart (F : GradedExtension k K L) : Submodule k L := ⨆ j, ⨆ (_ : j ≠ (fun _ : Fin 1 => (0 : ℤ))), F.grading.pc j

section
variable {F : GradedExtension k K L} {C : ToricChart k K} {R0 : Subalgebra k K}

theorem mem_nonzeroDegreePart_of_ne {n : ℤ} (hn : n ≠ 0) {x : L} (hx : x ∈ F.grading.pc (fun _ => n)) : x ∈ nonzeroDegreePart F := by
  have hne : (fun _ : Fin 1 => n) ≠ (fun _ : Fin 1 => (0 : ℤ)) := fun h => hn (congrFun h 0)
  exact Submodule.mem_iSup_of_mem (fun _ : Fin 1 => n) (Submodule.mem_iSup_of_mem hne hx)

theorem algebraMap_mem_degree_zero (x : K) : F.embedding x ∈ F.grading.pc (fun _ => 0) := by
  exact (F.mem_grading_iff 0 _).2 ⟨x, by rw [zpow_zero, mul_one]⟩

theorem eq_zero_of_degree_zero_of_mem_nonzeroDegreePart {x : L} (h0 : x ∈ F.grading.pc (fun _ => 0)) (hz : x ∈ nonzeroDegreePart F) : x = 0 := by
  have hd := F.grading.indep (fun _ : Fin 1 => (0 : ℤ))
  have hz' : x ∈ ⨆ j, ⨆ (_ : j ≠ (fun _ : Fin 1 => (0 : ℤ))), F.grading.pc j := hz
  exact Submodule.disjoint_def.1 hd x h0 hz'

def targetSpan (F : GradedExtension k K L) (C : ToricChart k K) (R0 : Subalgebra k K) : Submodule k L :=
  nonzeroDegreePart F ⊔ ((Submodule.span R0 (C.monomial '' C.boundaryExponents C.exponentCone)).restrictScalars k).map F.embedding.toLinearMap

theorem add_boundaryExponent_mem_boundary {m : Fin C.dim → ℤ} (hm : m ∈ C.exponentCone) (hw : C.weight (m + _root_.Desingularization.WeakFactorization.WallDivisorRadical.Chart.boundaryExponent C) = 0) :
    m + _root_.Desingularization.WeakFactorization.WallDivisorRadical.Chart.boundaryExponent C ∈ C.boundaryExponents C.exponentCone := by
  simp only [ToricChart.boundaryExponents, ToricChart.exponentCone, Set.mem_setOf_eq] at hm ⊢
  refine ⟨fun j hj => ?_, hw, fun i hi => ?_⟩
  · have h1 := hm j hj
    have h2 : (0 : ℤ) ≤ _root_.Desingularization.WeakFactorization.WallDivisorRadical.Chart.boundaryExponent C j := by
      simp only [_root_.Desingularization.WeakFactorization.WallDivisorRadical.Chart.boundaryExponent]
      split_ifs <;> norm_num
    rw [Pi.add_apply]
    omega
  · have h1 := hm i (lt_of_lt_of_le hi C.numBoundaryCoords_le)
    have h2 : _root_.Desingularization.WeakFactorization.WallDivisorRadical.Chart.boundaryExponent C i = 1 := by
      simp only [_root_.Desingularization.WeakFactorization.WallDivisorRadical.Chart.boundaryExponent, if_pos hi]
    rw [Pi.add_apply]
    omega

private theorem gradingElement_ne_zero' (F : GradedExtension k K L) : F.gradingElement ≠ 0 := by
  intro h
  apply F.transcendental
  rw [h]
  exact isAlgebraic_zero

private theorem monomial_add' (C : ToricChart k K) (a b : Fin C.dim → ℤ) :
    C.monomial (a + b) = C.monomial a * C.monomial b := by
  simp only [ToricChart.monomial, ofAdd_add, map_mul, Units.val_mul]

private theorem weight_add' (C : ToricChart k K) (a b : Fin C.dim → ℤ) :
    C.weight (a + b) = C.weight a + C.weight b := by
  unfold ToricChart.weight
  exact map_add _ _ _

theorem boundary_mul_mem_targetSpan {s : L} (hs : s ∈ monomialSpan F C R0) : liftedMonomial F C (_root_.Desingularization.WeakFactorization.WallDivisorRadical.Chart.boundaryExponent C) * s ∈ targetSpan F C R0 := by
  have hμ : F.gradingElement ≠ 0 := gradingElement_ne_zero' F
  have key : monomialSpan F C R0 ≤
      (targetSpan F C R0).comap (LinearMap.mulLeft k (liftedMonomial F C (_root_.Desingularization.WeakFactorization.WallDivisorRadical.Chart.boundaryExponent C))) := by
    unfold monomialSpan
    rw [Submodule.span_le]
    rintro x ⟨r, hr, m, hm, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply]
    have e : liftedMonomial F C (_root_.Desingularization.WeakFactorization.WallDivisorRadical.Chart.boundaryExponent C) * (F.embedding r * liftedMonomial F C m) =
        F.embedding (r * C.monomial (m + _root_.Desingularization.WeakFactorization.WallDivisorRadical.Chart.boundaryExponent C)) * F.gradingElement ^ C.weight (m + _root_.Desingularization.WeakFactorization.WallDivisorRadical.Chart.boundaryExponent C) := by
      simp only [liftedMonomial, map_mul, monomial_add', weight_add', zpow_add₀ hμ]
      ring
    rw [e]
    by_cases hw : C.weight (m + _root_.Desingularization.WeakFactorization.WallDivisorRadical.Chart.boundaryExponent C) = 0
    · rw [hw, zpow_zero, mul_one]
      apply Submodule.mem_sup_right
      refine Submodule.mem_map.2 ⟨r * C.monomial (m + _root_.Desingularization.WeakFactorization.WallDivisorRadical.Chart.boundaryExponent C), ?_, rfl⟩
      rw [Submodule.restrictScalars_mem]
      have hsm : r * C.monomial (m + _root_.Desingularization.WeakFactorization.WallDivisorRadical.Chart.boundaryExponent C) = (⟨r, hr⟩ : R0) • C.monomial (m + _root_.Desingularization.WeakFactorization.WallDivisorRadical.Chart.boundaryExponent C) := rfl
      rw [hsm]
      exact Submodule.smul_mem _ _
        (Submodule.subset_span ⟨m + _root_.Desingularization.WeakFactorization.WallDivisorRadical.Chart.boundaryExponent C, add_boundaryExponent_mem_boundary hm hw, rfl⟩)
    · apply Submodule.mem_sup_left
      exact mem_nonzeroDegreePart_of_ne hw ((F.mem_grading_iff _ _).2 ⟨_, rfl⟩)
  exact key hs

theorem pow_mem_span_boundary_of_eq {g : K} {n : ℕ} {s : L} (hs : s ∈ monomialSpan F C R0) (he : F.embedding g ^ n = liftedMonomial F C (_root_.Desingularization.WeakFactorization.WallDivisorRadical.Chart.boundaryExponent C) * s) :
    g ^ n ∈ _root_.Desingularization.LogRegularModels.spanIn R0 (C.monomial '' C.boundaryExponents C.exponentCone) := by
  have h2 : F.embedding (g ^ n) ∈ targetSpan F C R0 := by
    rw [map_pow, he]
    exact boundary_mul_mem_targetSpan hs
  obtain ⟨a, ha, c, hc, hac⟩ := Submodule.mem_sup.1 h2
  obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.1 hc
  have hae : a = F.embedding (g ^ n) - F.embedding z := eq_sub_of_add_eq hac
  have ha0 : a ∈ F.grading.pc (fun _ => 0) := by
    rw [hae]
    exact Submodule.sub_mem _ (algebraMap_mem_degree_zero _) (algebraMap_mem_degree_zero _)
  have a0 : a = 0 := eq_zero_of_degree_zero_of_mem_nonzeroDegreePart ha0 ha
  rw [a0, eq_comm, sub_eq_zero] at hae
  have hgz : g ^ n = z := RingHom.injective F.embedding.toRingHom hae
  rw [hgz]
  exact hz

end

end Desingularization.WeakFactorization.WallDivisorRadicalEq
