import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GaussExtensionProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ChartRefinementMonomial
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.ProductCharts
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem logDeriv_mul {L : IntermediateField k Ω} (D : Derivation k L Ω) {f g : L} (hf : f ≠ 0) (hg : g ≠ 0) :
    D (f * g) / ((f * g : L) : Ω) = D f / (f : Ω) + D g / (g : Ω) := by
  have hf' : (f : Ω) ≠ 0 := fun h => hf (Subtype.ext h)
  have hg' : (g : Ω) ≠ 0 := fun h => hg (Subtype.ext h)
  rw [Derivation.leibniz, Algebra.smul_def, Algebra.smul_def, IntermediateField.coe_mul]
  simp only [IntermediateField.algebraMap_apply]
  field_simp
  ring

theorem logDeriv_zpow {L : IntermediateField k Ω} (D : Derivation k L Ω) {f : L} (hf : f ≠ 0) (n : ℤ) :
    D (f ^ n) / ((f ^ n : L) : Ω) = (n : Ω) * (D f / (f : Ω)) := by
  have hf' : (f : Ω) ≠ 0 := fun h => hf (Subtype.ext h)
  rw [Derivation.leibniz_zpow, zsmul_eq_mul, Algebra.smul_def]
  have hz : ∀ m : ℤ, ((f ^ m : L) : Ω) = (f : Ω) ^ m := fun m => map_zpow₀ L.val f m
  simp only [IntermediateField.algebraMap_apply, hz]
  rw [zpow_sub_one₀ hf']
  field_simp

theorem logDeriv_prod_zpow {L : IntermediateField k Ω} (D : Derivation k L Ω) {κ : Type} [Fintype κ]
    (g : κ → L) (hg : ∀ l, g l ≠ 0) (β : κ → ℤ) :
    D (∏ l, g l ^ β l) / ((∏ l, g l ^ β l : L) : Ω) = ∑ l, (β l : Ω) * (D (g l) / (g l : Ω)) := by
  classical
  suffices h : ∀ s : Finset κ, D (∏ l ∈ s, g l ^ β l) / ((∏ l ∈ s, g l ^ β l : L) : Ω) =
      ∑ l ∈ s, (β l : Ω) * (D (g l) / (g l : Ω)) from h _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have h1 : g j ^ β j ≠ 0 := zpow_ne_zero _ (hg j)
    have h2 : ∏ l ∈ s, g l ^ β l ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => zpow_ne_zero _ (hg l)
    rw [Finset.prod_insert hj, Finset.sum_insert hj, logDeriv_mul D h1 h2, ih, logDeriv_zpow D (hg j)]

theorem valuation_det_dual_eq_one_of_isUnit_det {L : IntermediateField k Ω} (C' : ValuationChart w L) {n : Type} [Fintype n] [DecidableEq n]
    (E : n ≃ C'.CoordinateIndex) (A : Matrix n n ℤ) (hA : IsUnit A.det) (N : n → Ω) (σ : n → L)
    (hσ : ∀ l, (σ l : Ω) = C'.coord (E l)) (hN : ∀ l, w (C'.logScale (E l) / N l) = 1)
    (τ : n → L) (ν : n → Ω)
    (hD : ∀ (D : Derivation k L Ω) i, D (τ i) / ν i = ∑ l, (A i l : Ω) * (D (σ l) / N l))
    (d : C'.CoordinateIndex → Derivation k L Ω) (hd : C'.IsDualDerivationBasis d) :
    w (Matrix.det (Matrix.of fun i j => d (E j) (τ i) / ν i)) = 1 := by
  have hM : (Matrix.of fun i j => d (E j) (τ i) / ν i) =
      (A.map (Int.cast : ℤ → Ω)) * Matrix.diagonal (fun l => C'.logScale (E l) / N l) := by
    ext i j
    rw [Matrix.of_apply, hD, Matrix.mul_diagonal, Matrix.map_apply]
    rw [Finset.sum_eq_single j]
    · rw [hd (E j) (E j) (σ j) (hσ j), if_pos rfl]
    · intro l _ hl
      rw [hd (E j) (E l) (σ l) (hσ l), if_neg (fun h => hl (E.injective h).symm)]
      simp
    · simp
  rw [hM, Matrix.det_mul, Matrix.det_diagonal, map_mul, map_prod]
  have : (A.map (Int.cast : ℤ → Ω)).det = ((A.det : ℤ) : Ω) := by
    rw [show ((A.det : ℤ) : Ω) = Int.castRingHom Ω A.det from rfl, RingHom.map_det]; rfl
  rw [this]
  rcases Int.isUnit_iff.1 hA with h | h <;> simp [h, hN]

theorem isUnit_det_basis_repr_single {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ ℤ (ι → ℤ)) (ψ : ι ≃ κ) :
    IsUnit (Matrix.det (Matrix.of fun o o' : ι => b.repr (Pi.single o 1) (ψ o'))) := by
  have h := (b.reindex ψ.symm).isUnit_det (Pi.basisFun ℤ ι)
  rw [Module.Basis.det_apply] at h
  have e : (Matrix.of fun o o' : ι => b.repr (Pi.single o 1) (ψ o')) =
      ((b.reindex ψ.symm).toMatrix (Pi.basisFun ℤ ι)).transpose := by
    ext o o'
    simp [Module.Basis.toMatrix_apply]
  rw [e, Matrix.det_transpose]
  exact h

def prependFrame {K : IntermediateField k Ω} (C : ValuationChart w K) (a : Ω) : Option (Fin C.r) → Ω := fun o => Option.elim o a C.x

theorem prependFrame_ne_zero {K : IntermediateField k Ω} (C : ValuationChart w K) {a : Ω} (ha : a ≠ 0) (o : Option (Fin C.r)) :
    prependFrame C a o ≠ 0 := by
  cases o
  · exact ha
  · exact C.boundaryCoord_ne_zero _

def optionSumEquiv (r c s : ℕ) : Option (Fin r) ⊕ (Fin c ⊕ Fin s) ≃ Option (Fin r ⊕ Fin c ⊕ Fin s) where
  toFun := fun i => Sum.elim (fun o => o.map Sum.inl) (fun m => some (Sum.inr m)) i
  invFun := fun o => match o with
    | none => Sum.inl none
    | some (Sum.inl i) => Sum.inl (some i)
    | some (Sum.inr m) => Sum.inr m
  left_inv := by rintro ((_ | i) | m) <;> rfl
  right_inv := by rintro (_ | i | m) <;> rfl

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.ProductCharts
