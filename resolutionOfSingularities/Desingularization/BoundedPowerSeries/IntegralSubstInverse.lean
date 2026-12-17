import Desingularization.BoundedPowerSeries.NewtonInverse
import Desingularization.CompleteValuedFields.RingOfIntegersResidue
open MvPowerSeries
open Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.PolydiscAutomorphisms.SubstitutionInverse

section
variable {R : Type u} [CommRing R] {σ : Type} [Fintype σ] [DecidableEq σ]

lemma subst_subst {a b : σ → MvPowerSeries σ R} (ha : ∀ i, constantCoeff (a i) = 0)
    (hb : ∀ i, constantCoeff (b i) = 0) (f : MvPowerSeries σ R) :
    subst b (subst a f) = subst (fun s => subst b (a s)) f :=
  subst_comp_subst_apply (hasSubst_of_constantCoeff_eq_zero ha) (hasSubst_of_constantCoeff_eq_zero hb) f

lemma subst_X (f : MvPowerSeries σ R) : subst (fun s => (X s : MvPowerSeries σ R)) f = f := by
  have := subst_self (R := R) (σ := σ); exact congrFun this f

theorem exists_subst_inverse_of_mul_eq_one (E : σ → MvPowerSeries σ R) (A B : Matrix σ σ R)
    (hE0 : ∀ m, constantCoeff (E m) = 0) (hE1 : ∀ m l, coeff (Finsupp.single l 1) (E m) = A m l)
    (hAB : A * B = 1) :
    ∃ G : σ → MvPowerSeries σ R, (∀ m, constantCoeff (G m) = 0) ∧
      (∀ f, subst G (subst E f) = f) ∧ ∀ f, subst E (subst G f) = f := by
  obtain ⟨G, hG0, hG1, hGE⟩ := exists_subst_eq_X_of_mul_eq_one E A B hE0 hE1 hAB
  have hBA : B * A = 1 := mul_eq_one_comm.1 hAB
  obtain ⟨G2, hG20, -, hG2G⟩ := exists_subst_eq_X_of_mul_eq_one G B A hG0 hG1 hBA
  have h1 : ∀ f, subst G (subst E f) = f := fun f => by
    rw [subst_subst hE0 hG0]; simp only [hGE]; exact subst_X f
  have h2 : ∀ f, subst G2 (subst G f) = f := fun f => by
    rw [subst_subst hG0 hG20]; simp only [hG2G]; exact subst_X f
  have hE : ∀ m, E m = G2 m := fun m => by
    have := h2 (E m); rw [hGE m, MvPowerSeries.subst_X (hasSubst_of_constantCoeff_eq_zero hG20)] at this; exact this.symm
  refine ⟨G, hG0, h1, fun f => ?_⟩
  have : E = G2 := funext hE
  rw [this]; exact h2 f

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {σ : Type} [Fintype σ] [DecidableEq σ]

def IsIntegralZeroConst (τ : σ → MvPowerSeries σ P) : Prop :=
  (∀ i I, ‖coeff I (τ i)‖ ≤ 1) ∧ ∀ i, constantCoeff (τ i) = 0

lemma norm_coeff_finsuppProd_pow_le_one {τ : σ → MvPowerSeries σ P} (hτ : ∀ i I, ‖coeff I (τ i)‖ ≤ 1)
    (d : σ →₀ ℕ) (e : σ →₀ ℕ) : ‖coeff e (d.prod fun s k => τ s ^ k)‖ ≤ 1 := by
  rw [finsuppProd_pow_eq_prod]
  revert e
  induction (Finset.univ : Finset σ) using Finset.induction_on with
  | empty => intro e; rw [Finset.prod_empty, coeff_one]; split_ifs <;> simp
  | insert a s ha ih =>
    intro e
    rw [Finset.prod_insert ha]
    have hp : ∀ k : ℕ, ∀ e, ‖coeff e (τ a ^ k)‖ ≤ 1 := by
      intro k
      induction k with
      | zero => intro e; rw [pow_zero, coeff_one]; split_ifs <;> simp
      | succ k ihk =>
        intro e
        rw [pow_succ]
        simpa using norm_coeff_mul_le zero_le_one zero_le_one ihk (hτ a) e
    simpa using norm_coeff_mul_le zero_le_one zero_le_one (hp (d a)) ih e

lemma norm_coeff_subst_le {τ : σ → MvPowerSeries σ P} (hτ : IsIntegralZeroConst τ) {f : MvPowerSeries σ P}
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ I, ‖coeff I f‖ ≤ C) (e : σ →₀ ℕ) :
    ‖coeff e (subst τ f)‖ ≤ C := by
  have hs := hasSubst_of_constantCoeff_eq_zero hτ.2
  rw [coeff_subst hs]
  have hfin := coeff_subst_finite hs f e
  rw [finsum_eq_sum _ hfin]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun d _ => ?_
  rw [smul_eq_mul, norm_mul]
  simpa using mul_le_mul (hf d) (norm_coeff_finsuppProd_pow_le_one hτ.1 d e) (norm_nonneg _) hC

lemma hasBoundedCoeffs_subst {τ : σ → MvPowerSeries σ P} (hτ : IsIntegralZeroConst τ) {f : MvPowerSeries σ P}
    (hf : HasBoundedCoeffs f) : HasBoundedCoeffs (subst τ f) :=
  ⟨supNorm f, norm_coeff_subst_le hτ (supNorm_nonneg f) (norm_coeff_le_supNorm hf)⟩

lemma supNorm_subst_le {τ : σ → MvPowerSeries σ P} (hτ : IsIntegralZeroConst τ) {f : MvPowerSeries σ P}
    (hf : HasBoundedCoeffs f) : supNorm (subst τ f) ≤ supNorm f :=
  supNorm_le (supNorm_nonneg f) (norm_coeff_subst_le hτ (supNorm_nonneg f) (norm_coeff_le_supNorm hf))

end
end Desingularization.PolydiscAutomorphisms.SubstitutionInverse

namespace Desingularization.PolydiscAutomorphisms.SubstitutionInverse
section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {σ : Type} [Fintype σ] [DecidableEq σ]

def liftIntegers (f : MvPowerSeries σ P) (hf : ∀ I, ‖coeff I f‖ ≤ 1) : MvPowerSeries σ (ringOfIntegers P) :=
  fun I => ⟨coeff I f, mem_ringOfIntegers.2 (hf I)⟩

lemma coeff_liftIntegers (f : MvPowerSeries σ P) (hf : ∀ I, ‖coeff I f‖ ≤ 1) (I : σ →₀ ℕ) :
    ((coeff I (liftIntegers f hf) : ringOfIntegers P) : P) = coeff I f := rfl

lemma map_subtype_liftIntegers (f : MvPowerSeries σ P) (hf : ∀ I, ‖coeff I f‖ ≤ 1) :
    map (ringOfIntegers P).subtype (liftIntegers f hf) = f := by
  ext I; rw [coeff_map]; rfl

noncomputable def linearPartMatrix (τ : σ → MvPowerSeries σ P) : Matrix σ σ P :=
  Matrix.of fun l m => coeff (Finsupp.single m 1) (τ l)

theorem exists_integral_subst_inverse_of_norm_det_eq_one (τ : σ → MvPowerSeries σ P) (hτ : IsIntegralZeroConst τ) (hdet : ‖(linearPartMatrix τ).det‖ = 1) :
    ∃ G : σ → MvPowerSeries σ P, IsIntegralZeroConst G ∧ (∀ f, subst G (subst τ f) = f) ∧ ∀ f, subst τ (subst G f) = f := by
  classical
  set ι : ringOfIntegers P →+* P := (ringOfIntegers P).subtype
  let τ0 : σ → MvPowerSeries σ (ringOfIntegers P) := fun i => liftIntegers (τ i) (hτ.1 i)
  have hτ0 : ∀ i, map ι (τ0 i) = τ i := fun i => map_subtype_liftIntegers _ _
  let integralLinearPart : Matrix σ σ (ringOfIntegers P) := Matrix.of fun m l => coeff (Finsupp.single l 1) (τ0 m)
  have hmap : ι.mapMatrix integralLinearPart = linearPartMatrix τ := by ext a b; rfl
  have hunit : IsUnit integralLinearPart.det := by
    rw [isUnit_ringOfIntegers_iff]
    have : ι integralLinearPart.det = (linearPartMatrix τ).det := by rw [RingHom.map_det, hmap]
    rw [show ((integralLinearPart.det : ringOfIntegers P) : P) = ι integralLinearPart.det from rfl, this, hdet]
  have hE0 : ∀ m, constantCoeff (τ0 m) = 0 := fun m => by
    apply Subtype.ext
    show coeff 0 (τ m) = 0
    rw [coeff_zero_eq_constantCoeff_apply, hτ.2 m]
  obtain ⟨G0, hG00, h1, h2⟩ := exists_subst_inverse_of_mul_eq_one τ0 integralLinearPart integralLinearPart⁻¹ hE0 (fun m l => rfl) (Matrix.mul_nonsing_inv integralLinearPart hunit)
  let G : σ → MvPowerSeries σ P := fun m => map ι (G0 m)
  have hG : IsIntegralZeroConst G := ⟨fun i I => by
    show ‖((coeff I (G0 i) : ringOfIntegers P) : P)‖ ≤ 1
    exact mem_ringOfIntegers.1 (coeff I (G0 i)).2, fun i => by
    show constantCoeff (map ι (G0 i)) = 0
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hG00 i,
      map_zero]⟩
  have hs0 := hasSubst_of_constantCoeff_eq_zero hG00
  have hsτ0 := hasSubst_of_constantCoeff_eq_zero hE0
  have k1 : ∀ s, subst G (τ s) = X s := fun s => by
    have e1 : subst G0 (τ0 s) = X s := by
      have := h1 (X s); rwa [MvPowerSeries.subst_X hsτ0] at this
    rw [← hτ0 s]
    have := map_subst (h := ι) hs0 (τ0 s)
    rw [e1, map_X] at this
    exact this.symm
  have k2 : ∀ s, subst τ (G s) = X s := fun s => by
    have e1 : subst τ0 (G0 s) = X s := by
      have := h2 (X s); rwa [MvPowerSeries.subst_X hs0] at this
    have := map_subst (h := ι) hsτ0 (G0 s)
    rw [e1, map_X] at this
    simp only [hτ0] at this
    exact this.symm
  refine ⟨G, hG, fun f => ?_, fun f => ?_⟩
  · rw [subst_subst hτ.2 hG.2]; simp only [k1]; exact subst_X f
  · rw [subst_subst hG.2 hτ.2]; simp only [k2]; exact subst_X f

theorem supNorm_subst_eq {τ : σ → MvPowerSeries σ P} (hτ : IsIntegralZeroConst τ) (hdet : ‖(linearPartMatrix τ).det‖ = 1)
    {f : MvPowerSeries σ P} (hf : HasBoundedCoeffs f) : supNorm (subst τ f) = supNorm f := by
  obtain ⟨G, hG, h1, -⟩ := exists_integral_subst_inverse_of_norm_det_eq_one τ hτ hdet
  refine le_antisymm (supNorm_subst_le hτ hf) ?_
  have := supNorm_subst_le hG (hasBoundedCoeffs_subst hτ hf)
  rwa [h1] at this

theorem exists_hasBoundedCoeffs_subst_eq {τ : σ → MvPowerSeries σ P} (hτ : IsIntegralZeroConst τ) (hdet : ‖(linearPartMatrix τ).det‖ = 1)
    {f : MvPowerSeries σ P} (hf : HasBoundedCoeffs f) : ∃ g : MvPowerSeries σ P, HasBoundedCoeffs g ∧ subst τ g = f := by
  obtain ⟨G, hG, -, h2⟩ := exists_integral_subst_inverse_of_norm_det_eq_one τ hτ hdet
  exact ⟨subst G f, hasBoundedCoeffs_subst hG hf, h2 f⟩

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

lemma isIntegralZeroConst_of_isPolydiscAutomorphism {σ' : Fin j → Polydisc.PolydiscSeries j P} (h : Polydisc.IsPolydiscAutomorphism σ') (h0 : ∀ i, constantCoeff (σ' i) = 0) :
    IsIntegralZeroConst σ' ∧ ‖(linearPartMatrix σ').det‖ = 1 := by
  refine ⟨⟨fun i I => (h.1 i).1 I, h0⟩, ?_⟩
  have := h.2
  unfold Polydisc.jacobian at this
  rw [RingHom.map_det] at this
  convert this using 3
  ext a b
  simp only [linearPartMatrix, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_formalPartialDeriv]
  simp

end
end Desingularization.PolydiscAutomorphisms.SubstitutionInverse
