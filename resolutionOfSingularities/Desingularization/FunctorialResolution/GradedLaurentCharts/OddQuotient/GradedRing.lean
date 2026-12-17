import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.SubalgebraComponents
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.GradedRing
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {D : Fin r} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)}

attribute [local instance 2000] LinearOrder.toDecidableEq

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.isHomogeneousOfDegree_add {f g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} {m : Fin r → ℤ} (hf : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree f m) (hg : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree g m) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (f + g) m := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_iff] at hf hg
  rw [hf, hg, ← single_add]
  exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_single _ _

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.isHomogeneousOfDegree_smul (c : k) {f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} {m : Fin r → ℤ} (hf : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree f m) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (c • f) m := by
  intro n hn
  apply hf
  simp only [Finset.mem_coe, Finsupp.mem_support_iff, coeff_smul, Finsupp.smul_apply] at hn ⊢
  intro h
  exact hn (by rw [h, smul_zero])

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneousComponent (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (i : Lex (Fin r → ℤ)) : Submodule k R where
  carrier := {x | _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (ofLex i)}
  zero_mem' := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_zero _
  add_mem' := fun ha hb => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.isHomogeneousOfDegree_add ha hb
  smul_mem' := fun c _ hx => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.isHomogeneousOfDegree_smul c hx

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_homogeneousComponent (i : Lex (Fin r → ℤ)) (x : R) : x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneousComponent R i ↔ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (ofLex i) := Iff.rfl

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.coeffVanishing (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (n : Fin r → ℤ) : Submodule k R where
  carrier := {x | (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff n = 0}
  zero_mem' := by simp
  add_mem' := fun ha hb => by simp_all
  smul_mem' := fun c x hx => by
    simp only [Set.mem_ofPred_eq, SetLike.val_smul, coeff_smul, Finsupp.smul_apply] at hx ⊢
    rw [hx, smul_zero]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneousComponent_iSupIndep : iSupIndep (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneousComponent R) := by
  intro i
  rw [Submodule.disjoint_def]
  intro x hx hx'
  have hle : (⨆ (j) (_ : j ≠ i), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneousComponent R j) ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.coeffVanishing R (ofLex i) := by
    refine iSup_le fun j => iSup_le fun hj => fun y hy => ?_
    show (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff (ofLex i) = 0
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_homogeneousComponent, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_iff] at hy
    rw [hy, coeff_single, Finsupp.single_apply, if_neg]
    intro h
    exact hj (by rw [← toLex_ofLex j, h, toLex_ofLex])
  have h0 : (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff (ofLex i) = 0 := hle hx'
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_homogeneousComponent, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_iff, h0, single_zero] at hx
  exact Subtype.ext hx

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component_mem_homogeneousComponent (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (n : Fin r → ℤ) (x : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.subalgebraComponent hR n x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneousComponent R (toLex n) :=
  (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_homogeneousComponent _ _).2 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_component n (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.iSup_homogeneousComponent_eq_top (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) : iSup (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneousComponent R) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.sum_subalgebraComponent hR x]
  exact Submodule.sum_mem _ fun n _ => Submodule.mem_iSup_of_mem (toLex n) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component_mem_homogeneousComponent hR n x)

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.gradedRing (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) : GradedRing (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneousComponent R) :=
  { ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
      ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneousComponent_iSupIndep, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.iSup_homogeneousComponent_eq_top hR⟩).chooseDecomposition with
    one_mem := by
      show _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree ((1 : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) 0
      rw [Subalgebra.coe_one, one_def]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_single _ _
    mul_mem := fun i j a b ha hb => by
      show _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree ((a * b : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (ofLex i + ofLex j)
      exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_mul ha hb }

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.decompose_apply_eq_component (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (x : R) (i : Lex (Fin r → ℤ)) :
    letI := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.gradedRing hR
    ((DirectSum.decompose (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneousComponent R) x i : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneousComponent R i) : R) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.subalgebraComponent hR (ofLex i) x := by
  letI := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.gradedRing hR
  conv_lhs => rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.sum_subalgebraComponent hR x]
  rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum]
  by_cases hi : ofLex i ∈ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff.support
  · rw [Finset.sum_eq_single (ofLex i)]
    · exact DirectSum.decompose_of_mem_same _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component_mem_homogeneousComponent hR _ x)
    · intro b _ hbi
      exact DirectSum.decompose_of_mem_ne _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component_mem_homogeneousComponent hR b x) (fun h => hbi (by rw [← h, ofLex_toLex]))
    · intro h
      exact absurd hi h
  · rw [Finset.sum_eq_zero]
    · apply Subtype.ext
      rw [Finsupp.notMem_support_iff] at hi
      simp [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.subalgebraComponent, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component, hi]
    · intro b hb
      refine DirectSum.decompose_of_mem_ne _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component_mem_homogeneousComponent hR b x) (fun h => hi ?_)
      rw [← h, ofLex_toLex]
      exact hb

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.GradedRing
