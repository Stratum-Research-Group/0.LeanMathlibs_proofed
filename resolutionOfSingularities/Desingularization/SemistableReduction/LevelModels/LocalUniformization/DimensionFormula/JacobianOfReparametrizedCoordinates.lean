import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.UnitJacobianParameters
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.DerivationsOfLaurentMonomials
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.MonomialExponentMatrix
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.JacobianParameters
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem coeff_reparametrizedCoordinates_inl {σ' : Type} {r' c' d' : ℕ} (τ : K →ₐ[k] MvPowerSeries σ' K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (e' : Fin r' → Kˣ) (y' : Fin c' → K) (W' : Fin d' → K) (j : Fin r') (m : σ') :
    coeff (Finsupp.single m 1) (reparametrizedCoordinates τ e' y' W' (Sum.inl j)) = linearCoeffDerivation τ h0 m (e' j) / e' j := by
  classical
  simp [reparametrizedCoordinates, coeff_mul_C, coeff_one, linearCoeffDerivation, div_eq_mul_inv]

theorem coeff_reparametrizedCoordinates_inr_inl {σ' : Type} {r' c' d' : ℕ} (τ : K →ₐ[k] MvPowerSeries σ' K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (e' : Fin r' → Kˣ) (y' : Fin c' → K) (W' : Fin d' → K) (j : Fin c') (m : σ') :
    coeff (Finsupp.single m 1) (reparametrizedCoordinates τ e' y' W' (Sum.inr (Sum.inl j))) = linearCoeffDerivation τ h0 m (y' j) := by
  classical
  simp [reparametrizedCoordinates, coeff_C, linearCoeffDerivation]

theorem coeff_reparametrizedCoordinates_inr_inr {σ' : Type} {r' c' d' : ℕ} (τ : K →ₐ[k] MvPowerSeries σ' K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (e' : Fin r' → Kˣ) (y' : Fin c' → K) (W' : Fin d' → K) (j : Fin d') (m : σ') :
    coeff (Finsupp.single m 1) (reparametrizedCoordinates τ e' y' W' (Sum.inr (Sum.inr j))) = linearCoeffDerivation τ h0 m (W' j) := by
  classical
  simp [reparametrizedCoordinates, coeff_C, linearCoeffDerivation]

theorem linearCoeffDerivation_laurentMonomial {r c d : ℕ} {e : Fin r → Kˣ} {y : Fin c → K} {W : Fin d → K}
    {τ : K →ₐ[k] MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K} (hτ : IsTaylorMap (k := k) e y W 1 τ)
    (a : Fin r → ℤ) (m : Fin r ⊕ Fin c ⊕ Fin d) :
    linearCoeffDerivation τ hτ.1 m (laurentMonomial e a) = laurentMonomial e a * (match m with | Sum.inl i => (a i : K) | Sum.inr _ => 0) := by
  classical
  rw [derivation_laurentMonomial]
  congr 1
  rcases m with i | t
  · rw [Finset.sum_eq_single i]
    · rw [linearCoeffDerivation_apply_e hτ, if_pos rfl, div_self (e i).ne_zero, mul_one]
    · intro i' _ hi'
      rw [linearCoeffDerivation_apply_e hτ, if_neg (by simpa [eq_comm] using hi'), zero_div, mul_zero]
    · simp
  · refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [linearCoeffDerivation_apply_e hτ, if_neg (by simp), zero_div, mul_zero]

theorem linearCoeffDerivation_monomialTerm {r c d : ℕ} {e : Fin r → Kˣ} {y : Fin c → K} {W : Fin d → K}
    {τ : K →ₐ[k] MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K} (hτ : IsTaylorMap (k := k) e y W 1 τ)
    (q : k × (Fin r → ℤ)) (m : Fin r ⊕ Fin c ⊕ Fin d) :
    linearCoeffDerivation τ hτ.1 m (monomialTerm e q) = monomialTerm e q * (match m with | Sum.inl i => (q.2 i : K) | Sum.inr _ => 0) := by
  have h : monomialTerm e q = q.1 • laurentMonomial e q.2 := by rw [Algebra.smul_def]; rfl
  rw [h, Derivation.map_smul, linearCoeffDerivation_laurentMonomial hτ, smul_mul_assoc]

theorem isUnitIn_det_of_eq_mul {R : Subalgebra vk.integer K} {σ σ' ι : Type} [Fintype σ] [Fintype σ'] [Fintype ι]
    [DecidableEq σ] [DecidableEq σ'] [DecidableEq ι]
    (M : Matrix σ σ' K) (X : Matrix σ ι K) (Y : Matrix ι σ' K) (hM : M = X * Y) (eι : σ ≃ ι) (ε : ι ≃ σ')
    (hX : IsUnitIn R (X.submatrix id eι).det) (hY : IsUnitIn R (Y.submatrix id ε).det) :
    IsUnitIn R (Matrix.det (Matrix.of fun i l => M i ((ε.symm.trans eι.symm).symm l))) := by
  have h1 : (Matrix.of fun i l => M i ((ε.symm.trans eι.symm).symm l)) =
      X.submatrix id eι * (Y.submatrix id ε).submatrix eι eι := by
    rw [hM]
    ext i l
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.submatrix_apply, id]
    exact (Fintype.sum_equiv eι _ _ (fun _ => rfl)).symm
  rw [h1, Matrix.det_mul, Matrix.det_submatrix_equiv_self]
  exact isUnitIn_mul hX hY

theorem isUnitIn_jacobian_reparametrizedCoordinates {π : IdealSheaf vk K} {A : Subalgebra vk.integer K} {r c d : ℕ} {e : Fin r → Kˣ}
    {Q : Set (k × (Fin r → ℤ))} {y : Fin c → K} {W : Fin d → K} {a₀ : k × (Fin r → ℤ)}
    (hL : IsLogChart π A e Q y W a₀) {τ : K →ₐ[k] MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K}
    (hτ : IsTaylorMap (k := k) e y W 1 τ) (R : Subalgebra vk.integer K) {r' s c' d' : ℕ} (b : Fin r' → Fin r → ℤ)
    (g : Fin s → k × (Fin r → ℤ)) (Pinv : Matrix (Fin r) (Fin r' ⊕ Fin s) ℤ) (eb : Fin r ≃ Fin r' ⊕ Fin s)
    (hP : (Matrix.of fun ρ i => Sum.elim b (fun l => (g l).2) ρ i) * Pinv = 1) (hv : ∀ l, IsUnitIn R (monomialTerm e (g l)))
    (G : Fin c' ⊕ Fin d' → MvPolynomial (Fin s ⊕ Fin c ⊕ Fin d) k)
    (hz : (Fin s ⊕ Fin c ⊕ Fin d) ≃ (Fin c' ⊕ Fin d'))
    (hJ : IsUnitIn R (MvPolynomial.aeval (Sum.elim (fun l => monomialTerm e (g l)) (Sum.elim y W))
      (Matrix.det (Matrix.of fun (i l : Fin c' ⊕ Fin d') => MvPolynomial.pderiv (hz.symm l) (G i))))) :
    IsUnitIn R (Matrix.det (Matrix.of fun i l => coeff (Finsupp.single
      ((((Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr eb.symm (Equiv.refl (Fin c ⊕ Fin d)))).symm.trans
        (Equiv.sumCongr (Equiv.refl (Fin r')) hz.symm).symm).symm l) 1)
      (reparametrizedCoordinates τ (fun j => ∏ i, e i ^ b j i)
        (fun j => MvPolynomial.aeval (Sum.elim (fun l => monomialTerm e (g l)) (Sum.elim y W)) (G (Sum.inl j)))
        (fun j => MvPolynomial.aeval (Sum.elim (fun l => monomialTerm e (g l)) (Sum.elim y W)) (G (Sum.inr j))) i))) := by
  classical
  set z : (Fin s ⊕ Fin c ⊕ Fin d) → K := Sum.elim (fun l => monomialTerm e (g l)) (Sum.elim y W) with hzdef
  set δ := linearCoeffDerivation τ hτ.1
  let Jz : Matrix (Fin c' ⊕ Fin d') (Fin s ⊕ Fin c ⊕ Fin d) K :=
    Matrix.of fun i t => MvPolynomial.aeval z (MvPolynomial.pderiv t (G i))
  let X : Matrix (Fin r' ⊕ (Fin c' ⊕ Fin d')) (Fin r' ⊕ (Fin s ⊕ Fin c ⊕ Fin d)) K := Matrix.fromBlocks 1 0 0 Jz
  let Y : Matrix (Fin r' ⊕ (Fin s ⊕ Fin c ⊕ Fin d)) (Fin r ⊕ Fin c ⊕ Fin d) K := Matrix.of fun ρ m =>
    match ρ with
    | Sum.inl j => δ m (laurentMonomial e (b j)) / laurentMonomial e (b j)
    | Sum.inr t => δ m (z t)
  refine isUnitIn_det_of_eq_mul (R := R) (Matrix.of fun i m => coeff (Finsupp.single m 1)
    (reparametrizedCoordinates τ (fun j => ∏ i, e i ^ b j i) (fun j => MvPolynomial.aeval z (G (Sum.inl j)))
      (fun j => MvPolynomial.aeval z (G (Sum.inr j))) i)) X Y ?_
    (Equiv.sumCongr (Equiv.refl (Fin r')) hz.symm)
    ((Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr eb.symm (Equiv.refl (Fin c ⊕ Fin d)))) ?_ ?_
  · ext i m
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    rcases i with j | j | j
    · simp only [X, Y, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.one_apply,
        Matrix.zero_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
        Finset.sum_const_zero, add_zero, Matrix.of_apply]
      rw [coeff_reparametrizedCoordinates_inl τ hτ.1]; rfl
    · simp only [X, Y, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
        Finset.sum_const_zero, zero_add, Matrix.of_apply, Jz]
      rw [coeff_reparametrizedCoordinates_inr_inl τ hτ.1, derivation_aeval]
    · simp only [X, Y, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
        Finset.sum_const_zero, zero_add, Matrix.of_apply, Jz]
      rw [coeff_reparametrizedCoordinates_inr_inr τ hτ.1, derivation_aeval]
  · have hXs : X.submatrix id (Equiv.sumCongr (Equiv.refl (Fin r')) hz.symm) =
        Matrix.fromBlocks 1 0 0 (Jz.submatrix id hz.symm) := by
      ext (i | i) (l | l) <;> simp [X, Matrix.fromBlocks, Matrix.submatrix]
    rw [hXs, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
    have := RingHom.map_det (MvPolynomial.aeval z).toRingHom
      (Matrix.of fun (i l : Fin c' ⊕ Fin d') => MvPolynomial.pderiv (hz.symm l) (G i))
    rw [show (Jz.submatrix id hz.symm) = (MvPolynomial.aeval z).toRingHom.mapMatrix
      (Matrix.of fun (i l : Fin c' ⊕ Fin d') => MvPolynomial.pderiv (hz.symm l) (G i)) by
        ext i l; simp [Jz], ← this]
    exact hJ
  · let P : Matrix (Fin r' ⊕ Fin s) (Fin r) ℤ := Matrix.of fun ρ i => Sum.elim b (fun l => (g l).2) ρ i
    let dv : (Fin r' ⊕ (Fin s ⊕ Fin c ⊕ Fin d)) → K := fun ρ =>
      match ρ with
      | Sum.inr (Sum.inl l) => monomialTerm e (g l)
      | _ => 1
    have hY : ∀ ρ m, Y ρ m = dv ρ * ((monomialExponentMatrix (T := Fin c ⊕ Fin d) P ρ m : ℤ) : K) := by
      intro ρ m
      rcases ρ with j | l | t
      · show δ m (laurentMonomial e (b j)) / laurentMonomial e (b j) = 1 * _
        rw [linearCoeffDerivation_laurentMonomial hτ, mul_div_cancel_left₀ _ (laurentMonomial_ne_zero _ _), one_mul]
        rcases m with i | t <;> simp [monomialExponentMatrix, P]
      · show δ m (monomialTerm e (g l)) = monomialTerm e (g l) * _
        rw [linearCoeffDerivation_monomialTerm hτ]
        rcases m with i | t <;> simp [monomialExponentMatrix, P]
      · show δ m (Sum.elim y W t) = 1 * _
        rw [one_mul]
        rcases t with i | i
        · rw [Sum.elim_inl, linearCoeffDerivation_apply_y hτ]
          rcases m with i' | t' <;> simp [monomialExponentMatrix, eq_comm]
        · rw [Sum.elim_inr, linearCoeffDerivation_apply_W hτ]
          rcases m with i' | t' <;> simp [monomialExponentMatrix, eq_comm]
    set ε := (Equiv.sumAssoc (Fin r') (Fin s) (Fin c ⊕ Fin d)).symm.trans
      (Equiv.sumCongr eb.symm (Equiv.refl (Fin c ⊕ Fin d)))
    have hYs : Y.submatrix id ε = Matrix.diagonal dv *
        (Int.castRingHom K).mapMatrix ((monomialExponentMatrix (T := Fin c ⊕ Fin d) P).submatrix id ε) := by
      ext ρ κ
      simp [Matrix.diagonal_mul, hY]
    rw [hYs, Matrix.det_mul, Matrix.det_diagonal, ← RingHom.map_det]
    refine isUnitIn_mul ?_ ?_
    · refine Finset.prod_induction _ (fun x => IsUnitIn R x) (fun x y hx hy => isUnitIn_mul hx hy) (isUnitIn_one R) ?_
      rintro (j | l | t) _
      · exact isUnitIn_one R
      · exact hv l
      · exact isUnitIn_one R
    · rcases Int.isUnit_iff.1 (isUnit_det_monomialExponentMatrix_submatrix P Pinv hP ε) with h1 | h1 <;> rw [h1]
      · simpa using isUnitIn_one R
      · simpa using isUnitIn_inv (R := R) (x := -1) ⟨R.neg_mem R.one_mem, by simp, by simpa using R.neg_mem R.one_mem⟩
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.JacobianParameters
