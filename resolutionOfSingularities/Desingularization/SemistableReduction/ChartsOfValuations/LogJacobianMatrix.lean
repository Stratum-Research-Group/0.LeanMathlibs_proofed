import Desingularization.SemistableReduction.ChartsOfValuations.ProductCharts
import Desingularization.SemistableReduction.ChartsOfValuations.MonomialDomination
open IntermediateField Matrix
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts.LogJacobian
open Desingularization.SemistableReduction.LocalMonomialization

section
variable {R : Type*} [CommRing R]

theorem det_submatrix_eq_mul_of_entrywise_mul {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype μ] [DecidableEq μ] (T : Matrix ι μ R) (A : Matrix ι κ R) (B : Matrix κ μ R)
    (h : ∀ i m, T i m = ∑ j, A i j * B j m) (e₁ : ι ≃ κ) (e₂ : ι ≃ μ) :
    (T.submatrix id e₂).det = (A.submatrix id e₁).det * (B.submatrix e₁ e₂).det := by
  rw [← det_mul]
  congr 1
  ext i l
  simp only [submatrix_apply, id, mul_apply, h]
  exact (Fintype.sum_equiv e₁ _ _ (fun _ => rfl)).symm

theorem det_submatrix_eq_or_eq_neg {ι ι' κ κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (M : Matrix κ κ' R) (e₁ : ι ≃ κ) (e₂ : ι ≃ κ') (f₁ : ι' ≃ κ) (f₂ : ι' ≃ κ') :
    (M.submatrix e₁ e₂).det = (M.submatrix f₁ f₂).det ∨
      (M.submatrix e₁ e₂).det = -(M.submatrix f₁ f₂).det := by
  have h1 : (M.submatrix e₁ e₂).det =
      ((M.submatrix f₁ f₂).submatrix id ((f₁.trans e₁.symm).trans (e₂.trans f₂.symm))).det := by
    rw [← det_submatrix_equiv_self (f₁.trans e₁.symm) (M.submatrix e₁ e₂)]
    congr 1
    ext i j
    simp
  rw [h1, det_permute']
  rcases Int.units_eq_one_or (Equiv.Perm.sign ((f₁.trans e₁.symm).trans (e₂.trans f₂.symm))) with h | h <;>
    simp [h]

def optionBlockDiagonal {ι : Type*} (M : Matrix ι ι R) : Matrix (Option ι) (Option ι) R :=
  of fun i j => Option.elim i (Option.elim j 1 fun _ => 0) fun i₀ => Option.elim j 0 fun j₀ => M i₀ j₀

theorem det_optionBlockDiagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R) :
    (optionBlockDiagonal M).det = M.det := by
  rw [← det_reindex_self (Equiv.optionEquivSumPUnit.{0} ι)]
  have : reindex (Equiv.optionEquivSumPUnit.{0} ι) (Equiv.optionEquivSumPUnit.{0} ι) (optionBlockDiagonal M) =
      fromBlocks M 0 0 1 := by
    ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [optionBlockDiagonal]
  rw [this, det_fromBlocks_zero₂₁, det_one, mul_one]

end

theorem det_mem_of_forall_mem {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Subalgebra k Ω) (M : Matrix ι ι Ω) (h : ∀ i j, M i j ∈ S) : M.det ∈ S := by
  rw [det_apply]
  exact S.sum_mem fun σ _ => by
    rw [Units.smul_def]
    exact zsmul_mem (S.prod_mem fun i _ => h _ _) _

theorem valuation_eq_of_eq_or_eq_neg {Ω : Type*} [Field Ω] (w : Valuation Ω ℝ≥0) {a b : Ω} (h : a = b ∨ a = -b) :
    w a = w b := by
  rcases h with rfl | rfl
  · rfl
  · exact Valuation.map_neg w b

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

section
variable {K : IntermediateField k Ω}

theorem logNormalizer_ne_zero (C : MonomialChart w K) (i : C.CoordinateIndex) : C.logNormalizer i ≠ 0 := by
  rcases i with i | i
  · exact C.monomialCoordinates_ne_zero i
  · exact one_ne_zero

theorem isMonomial_logNormalizer (C : MonomialChart w K) (i : C.CoordinateIndex) : C.IsMonomial (C.logNormalizer i) := by
  rcases i with i | i
  · exact C.isMonomial_monomialCoordinates i
  · exact C.isMonomial_one

theorem numMonomialCoordinates_eq (C C' : MonomialChart w K) : C.r = C'.r := C.r_eq.trans C'.r_eq.symm
theorem numResidueCoordinates_eq (C C' : MonomialChart w K) : C.s = C'.s := C.s_eq.trans C'.s_eq.symm
theorem numParameters_eq (C C' : MonomialChart w K) : C.c = C'.c := by
  have h := C.dim_eq.trans C'.dim_eq.symm
  have h2 : C.r + C.c + C.s = C'.r + C'.c + C'.s := by exact_mod_cast h
  have := numMonomialCoordinates_eq C C'
  have := numResidueCoordinates_eq C C'
  omega

def indexEquiv (C C' : MonomialChart w K) : C.CoordinateIndex ≃ C'.CoordinateIndex :=
  Equiv.sumCongr (finCongr (numMonomialCoordinates_eq C C')) (Equiv.sumCongr (finCongr (numParameters_eq C C')) (finCongr (numResidueCoordinates_eq C C')))

def coordInField (C : MonomialChart w K) (i : C.CoordinateIndex) : K := ⟨C.coordinates i, C.mem_field_of_mem_localRing (C.coordinates_mem i)⟩

def jacobianMatrix (C : MonomialChart w K) {ι : Type} (d : ι → Derivation k K Ω) (τ : C.CoordinateIndex → K) :
    Matrix C.CoordinateIndex ι Ω := of fun i j => d j (τ i) / C.logNormalizer i

theorem of_div_logNormalizer_eq_jacobianMatrix_submatrix (C C' : MonomialChart w K) (e : C.CoordinateIndex ≃ C'.CoordinateIndex) (d : C'.CoordinateIndex → Derivation k K Ω) (τ : C.CoordinateIndex → K) :
    Matrix.of (fun i j => d (e j) (τ i) / C.logNormalizer i) = (jacobianMatrix C d τ).submatrix id e := rfl

end

def restrictDerivation {K L : IntermediateField k Ω} (h : K ≤ L) (D : Derivation k L Ω) : Derivation k K Ω :=
  Derivation.mk' (D.toLinearMap.comp (IntermediateField.inclusion h).toLinearMap) fun a b => by
    simp [Algebra.smul_def]

theorem restrictDerivation_apply {K L : IntermediateField k Ω} (h : K ≤ L) (D : Derivation k L Ω) (f : K) :
    restrictDerivation h D f = D (IntermediateField.inclusion h f) := rfl

end Desingularization.SemistableReduction.Charts.LogJacobian
