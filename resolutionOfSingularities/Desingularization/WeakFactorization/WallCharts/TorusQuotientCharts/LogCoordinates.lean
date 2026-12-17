import Desingularization.WeakFactorization.WallCharts.TorusQuotientCharts.UnitBasisMonomials
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.WallCharts.TorusQuotientCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization
universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {C : ToricChart k K}
variable {r : ℕ} (ψ : C.weightHom.ker ≃+ (Fin r → ℤ))

noncomputable def logCoordinates {R0 : Subalgebra k K} {c' : ℕ} (v' : Fin c' → K) {d : ℕ} (W : Fin d → K)
    {a : Fin C.dim → ℤ} (haP : a ∈ C.exponentCone) (ha0 : C.weight a = 0) (ha : ∀ i : Fin C.dim, (i : ℕ) < C.numPolynomialCoords → 0 < a i)
    (hmax : _root_.Desingularization.LogRegularModels.nonUnits R0 = _root_.Desingularization.LogRegularModels.spanIn R0 ({f | ∃ m ∈ C.exponentCone, C.weight m = 0 ∧ m ≠ 0 ∧ f = C.monomial m} ∪ Set.range v'))
    (hres : _root_.Desingularization.LogRegularModels.IsResidueTranscendenceBasis R0 W) (hsep : Desingularization.SemistableReduction.BallFamilies.GoodDescendsFromGenericTranslate.IsResidueSeparating R0 W)
    (hdim : Algebra.trdeg k K = ((r + c' + d : ℕ) : Cardinal)) :
    _root_.Desingularization.LogRegularModels.LogCoordinates R0 (_root_.Desingularization.LogRegularModels.spanIn R0 {C.monomial a}) where
  r := r
  c := c'
  d := d
  e := unitBasis ψ
  Q := kernelCone C ψ
  y := v'
  W := W
  fg := kernelCone_fg ψ
  sat := kernelCone_saturated ψ
  gen := closure_kernelCone_eq_top ψ haP ha0 ha
  maxl := by rw [nonzero_kernelCone_monomials_eq ψ]; exact hmax
  res := hres
  sep := hsep
  dim := hdim
  bdry := ⟨ψ ⟨a, AddMonoidHom.mem_ker.2 ha0⟩, mem_kernelCone_of_mem ψ haP ha0, exists_nsmul_sub_mem_kernelCone ψ ha0 ha, by
    rw [Desingularization.SemistableReduction.BallFamilies.QuotientUnramifiedOverMonomials.radical_idealSpan_eq]
    show _root_.Desingularization.LogRegularModels.radical R0 {C.monomial a} = _root_.Desingularization.LogRegularModels.radical R0 {Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (unitBasis ψ) _}
    rw [laurentMonomial_unitBasis, AddEquiv.symm_apply_apply]⟩

theorem range_fin_append {c' d : ℕ} (v' : Fin c' → K) (W : Fin d → K) :
    Set.range (Fin.append v' W) = Set.range v' ∪ Set.range W := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left j => exact Or.inl ⟨j, (Fin.append_left v' W j).symm⟩
    | right j => exact Or.inr ⟨j, (Fin.append_right v' W j).symm⟩
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Fin.castAdd d j, Fin.append_left v' W j⟩
    · exact ⟨Fin.natAdd c' j, Fin.append_right v' W j⟩

theorem monomialAlgebra_eq {c' d : ℕ} (v' : Fin c' → K) (W : Fin d → K) :
    Desingularization.SemistableReduction.BallFamilies.monoidSubalgebra k (fun m : C.weightHom.ker => C.monomial m) {m | (m : Fin C.dim → ℤ) ∈ C.exponentCone} (Fin.append v' W) =
      Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.monomialSubalgebra (unitBasis ψ) (kernelCone C ψ) v' W := by
  simp only [Desingularization.SemistableReduction.BallFamilies.monoidSubalgebra,
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.monomialSubalgebra]
  rw [image_chartMonomial_eq ψ, range_fin_append, Set.union_assoc]

end Desingularization.WeakFactorization.WallCharts.TorusQuotientCharts
