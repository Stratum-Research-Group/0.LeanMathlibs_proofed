import Desingularization.SemistableReduction.ChartsOfValuations.ProductCharts
import Desingularization.SemistableReduction.ChartsOfValuations.MonomialDomination
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts.ProductChart
open Desingularization.SemistableReduction.LocalMonomialization

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem logDerivative_mul {L : IntermediateField k Ω} (D : Derivation k L Ω) {f g : L} (hf : f ≠ 0) (hg : g ≠ 0) :
    D (f * g) / ((f * g : L) : Ω) = D f / (f : Ω) + D g / (g : Ω) := by
  have hf' : (f : Ω) ≠ 0 := fun h => hf (Subtype.ext h)
  have hg' : (g : Ω) ≠ 0 := fun h => hg (Subtype.ext h)
  rw [Derivation.leibniz, Algebra.smul_def, Algebra.smul_def, IntermediateField.coe_mul]
  simp only [IntermediateField.algebraMap_apply]
  field_simp
  ring

theorem logDerivative_zpow {L : IntermediateField k Ω} (D : Derivation k L Ω) {f : L} (hf : f ≠ 0) (n : ℤ) :
    D (f ^ n) / ((f ^ n : L) : Ω) = (n : Ω) * (D f / (f : Ω)) := by
  have hf' : (f : Ω) ≠ 0 := fun h => hf (Subtype.ext h)
  rw [Derivation.leibniz_zpow, zsmul_eq_mul, Algebra.smul_def]
  have hz : ∀ m : ℤ, ((f ^ m : L) : Ω) = (f : Ω) ^ m := fun m => map_zpow₀ L.val f m
  simp only [IntermediateField.algebraMap_apply, hz]
  rw [zpow_sub_one₀ hf']
  field_simp

theorem logDerivative_prod_zpow {L : IntermediateField k Ω} (D : Derivation k L Ω) {κ : Type} [Fintype κ]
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
    rw [Finset.prod_insert hj, Finset.sum_insert hj, logDerivative_mul D h1 h2, ih, logDerivative_zpow D (hg j)]

theorem valuation_det_dualDerivation_eq_one_of_unimodular {L : IntermediateField k Ω} (C' : MonomialChart w L) {n : Type} [Fintype n] [DecidableEq n]
    (E : n ≃ C'.CoordinateIndex) (A : Matrix n n ℤ) (hA : IsUnit A.det) (N : n → Ω) (σ : n → L)
    (hσ : ∀ l, (σ l : Ω) = C'.coordinates (E l)) (hN : ∀ l, w (C'.logNormalizer (E l) / N l) = 1)
    (τ : n → L) (ν : n → Ω)
    (hD : ∀ (D : Derivation k L Ω) i, D (τ i) / ν i = ∑ l, (A i l : Ω) * (D (σ l) / N l))
    (d : C'.CoordinateIndex → Derivation k L Ω) (hd : C'.IsDualDerivationBasis d) :
    w (Matrix.det (Matrix.of fun i j => d (E j) (τ i) / ν i)) = 1 := by
  have hM : (Matrix.of fun i j => d (E j) (τ i) / ν i) =
      (A.map (Int.cast : ℤ → Ω)) * Matrix.diagonal (fun l => C'.logNormalizer (E l) / N l) := by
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

def optionFrame {K : IntermediateField k Ω} (C : MonomialChart w K) (a : Ω) : Option (Fin C.r) → Ω := fun o => Option.elim o a C.x

theorem optionFrame_ne_zero {K : IntermediateField k Ω} (C : MonomialChart w K) {a : Ω} (ha : a ≠ 0) (o : Option (Fin C.r)) :
    optionFrame C a o ≠ 0 := by
  cases o
  · exact ha
  · exact C.monomialCoordinates_ne_zero _

def optionSumEquiv (r c s : ℕ) : Option (Fin r) ⊕ (Fin c ⊕ Fin s) ≃ Option (Fin r ⊕ Fin c ⊕ Fin s) where
  toFun := fun i => Sum.elim (fun o => o.map Sum.inl) (fun m => some (Sum.inr m)) i
  invFun := fun o => match o with
    | none => Sum.inl none
    | some (Sum.inl i) => Sum.inl (some i)
    | some (Sum.inr m) => Sum.inr m
  left_inv := by rintro ((_ | i) | m) <;> rfl
  right_inv := by rintro (_ | i | m) <;> rfl

theorem exists_equiv_valuation_det_jacobian_eq_one_of_basis {K L : IntermediateField k Ω} (C : MonomialChart w K) (C' : MonomialChart w L) {a : Ω} (ha : a ≠ 0)
    {κ : Type} [Fintype κ] [DecidableEq κ] (ψ : Option (Fin C.r) ≃ κ)
    (b : Module.Basis κ ℤ (Option (Fin C.r) → ℤ))
    (hmon : ∀ α, laurentMonomial (optionFrame C a) α = laurentMonomial (fun q => laurentMonomial (optionFrame C a) (b q)) (b.repr α))
    (E : Option (Fin C.r) ⊕ (Fin C.c ⊕ Fin C.s) ≃ C'.CoordinateIndex)
    (hE1 : ∀ q, C'.coordinates (E (Sum.inl (ψ.symm q))) = laurentMonomial (optionFrame C a) (b q))
    (hE1' : ∀ q, w (C'.logNormalizer (E (Sum.inl (ψ.symm q))) / laurentMonomial (optionFrame C a) (b q)) = 1)
    (hE2 : ∀ m, C'.coordinates (E (Sum.inr m)) = Sum.elim C.y C.W m) (hE2' : ∀ m, C'.logNormalizer (E (Sum.inr m)) = 1) :
    ∃ e : Option C.CoordinateIndex ≃ C'.CoordinateIndex, ∀ d, C'.IsDualDerivationBasis d → ∀ τ : Option C.CoordinateIndex → L,
      (∀ o, (τ o : Ω) = Option.elim o a C.coordinates) →
      w (Matrix.det (Matrix.of fun i j => d (e j) (τ i) / Option.elim i a C.logNormalizer)) = 1 := by
  classical
  set u := optionFrame C a with hu
  refine ⟨(optionSumEquiv C.r C.c C.s).symm.trans E, fun d hd τ hτ => ?_⟩
  rw [← Matrix.det_submatrix_equiv_self (optionSumEquiv C.r C.c C.s)]
  let gL : κ → L := fun q => ⟨C'.coordinates (E (Sum.inl (ψ.symm q))), C'.mem_field_of_mem_localRing (C'.coordinates_mem _)⟩
  let σL : Option (Fin C.r) ⊕ (Fin C.c ⊕ Fin C.s) → L := fun l => ⟨C'.coordinates (E l), C'.mem_field_of_mem_localRing (C'.coordinates_mem _)⟩
  let N : Option (Fin C.r) ⊕ (Fin C.c ⊕ Fin C.s) → Ω := Sum.elim (fun o => laurentMonomial u (b (ψ o))) (fun _ => 1)
  let B : Matrix (Option (Fin C.r)) (Option (Fin C.r)) ℤ := Matrix.of fun o o' => b.repr (Pi.single o 1) (ψ o')
  let A : Matrix (Option (Fin C.r) ⊕ (Fin C.c ⊕ Fin C.s)) (Option (Fin C.r) ⊕ (Fin C.c ⊕ Fin C.s)) ℤ :=
    Matrix.fromBlocks B 0 0 1
  have hA : IsUnit A.det := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    exact isUnit_det_basis_repr_single b ψ
  have hgL : ∀ q, (gL q : Ω) = laurentMonomial u (b q) := hE1
  have hgL0 : ∀ q, gL q ≠ 0 := fun q h => by
    have := hgL q
    rw [h] at this
    exact laurentMonomial_ne_zero (optionFrame_ne_zero C ha) (b q) (by simpa using this.symm)
  have hN : ∀ l, w (C'.logNormalizer (E l) / N l) = 1 := by
    rintro (o | m)
    · have := hE1' (ψ o)
      rwa [ψ.symm_apply_apply] at this
    · simp [N, hE2' m]
  have key : ∀ o, τ (optionSumEquiv C.r C.c C.s (Sum.inl o)) = ∏ q, gL q ^ (b.repr (Pi.single o 1) q) := by
    intro o
    apply Subtype.ext
    rw [hτ]
    change _ = L.val _
    rw [map_prod]
    simp only [map_zpow₀]
    change _ = ∏ q, (gL q : Ω) ^ _
    simp only [hgL]
    change _ = laurentMonomial (fun q => laurentMonomial u (b q)) (b.repr (Pi.single o 1))
    rw [← hmon, laurentMonomial_single]
    cases o <;> rfl
  have hD : ∀ (D : Derivation k L Ω) i, D (τ (optionSumEquiv C.r C.c C.s i)) / Option.elim (optionSumEquiv C.r C.c C.s i) a C.logNormalizer =
      ∑ l, (A i l : Ω) * (D (σL l) / N l) := by
    intro D i
    rw [Fintype.sum_sum_type]
    rcases i with o | m
    · have hν : Option.elim (optionSumEquiv C.r C.c C.s (Sum.inl o)) a C.logNormalizer = ((∏ q, gL q ^ (b.repr (Pi.single o 1) q) : L) : Ω) := by
        rw [← key, hτ]; cases o <;> rfl
      rw [hν, key, logDerivative_prod_zpow D gL hgL0]
      simp only [A, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Int.cast_zero,
        zero_mul, Finset.sum_const_zero, add_zero]
      refine (Fintype.sum_equiv ψ.symm _ _ fun q => ?_)
      have e1 : σL (Sum.inl (ψ.symm q)) = gL q := rfl
      simp only [B, Matrix.of_apply, ψ.apply_symm_apply, e1, N, Sum.elim_inl, hgL]
    · have hτm : τ (optionSumEquiv C.r C.c C.s (Sum.inr m)) = σL (Sum.inr m) := by
        apply Subtype.ext; rw [hτ]; exact (hE2 m).symm
      have hνm : Option.elim (optionSumEquiv C.r C.c C.s (Sum.inr m)) a C.logNormalizer = 1 := rfl
      rw [hτm, hνm]
      simp only [A, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Int.cast_zero,
        zero_mul, Finset.sum_const_zero, zero_add, Matrix.one_apply, N, Sum.elim_inr, div_one]
      rw [Finset.sum_eq_single m (fun m' _ h => by simp [Ne.symm h]) (by simp)]
      simp
  have := valuation_det_dualDerivation_eq_one_of_unimodular C' E A hA N σL (fun l => rfl) hN (fun i => τ (optionSumEquiv C.r C.c C.s i))
    (fun i => Option.elim (optionSumEquiv C.r C.c C.s i) a C.logNormalizer) hD d hd
  convert this using 3
  ext i j
  simp

end Desingularization.SemistableReduction.Charts.ProductChart
