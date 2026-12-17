import Desingularization.CompleteValuedFields.RingOfIntegersResidue
import Desingularization.CompleteValuedFields.VanishesBelowDegree
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P]

def integralSeries : Subring (Polydisc.PolydiscSeries j P) where
  carrier := {f | Polydisc.HasIntegralCoeffs f}
  mul_mem' {f g} hf hg := fun I => by
    have := norm_coeff_mul_le zero_le_one zero_le_one hf hg I; rwa [one_mul] at this
  one_mem' := fun I => by rw [coeff_one]; split_ifs <;> simp
  add_mem' {f g} hf hg := fun I => by
    rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf I) (hg I))
  zero_mem' := fun I => by simp
  neg_mem' {f} hf := fun I => by rw [map_neg, norm_neg]; exact hf I

variable {j P}

lemma hasIntegralCoeffs_det (M : Matrix (Fin j) (Fin j) (Polydisc.PolydiscSeries j P)) (h : ∀ a b, Polydisc.HasIntegralCoeffs (M a b)) :
    Polydisc.HasIntegralCoeffs M.det := by
  let M' : Matrix (Fin j) (Fin j) (integralSeries j P) := Matrix.of fun a b => ⟨M a b, h a b⟩
  have : M.det = (integralSeries j P).subtype M'.det := by rw [RingHom.map_det]; rfl
  rw [this]; exact (M'.det).2

lemma hasIntegralCoeffs_jacobian {τ : Fin j → Polydisc.PolydiscSeries j P} (h : ∀ m, Polydisc.HasIntegralCoeffs (τ m)) : Polydisc.HasIntegralCoeffs (Polydisc.jacobian τ) :=
  hasIntegralCoeffs_det _ fun a b => hasIntegralCoeffs_formalPartialDeriv (h a) b

lemma jacobian_X : Polydisc.jacobian (fun m => (X m : Polydisc.PolydiscSeries j P)) = 1 := by
  unfold Polydisc.jacobian
  have : (Matrix.of fun a b => formalPartialDeriv b (X a : Polydisc.PolydiscSeries j P)) = 1 := by
    ext a b
    rw [Matrix.of_apply, formalPartialDeriv_eq_pderiv, MvPowerSeries.pderiv_X, Pi.single_apply, Matrix.one_apply]
  rw [this, Matrix.det_one]

lemma hasIntegralCoeffs_iff_isCoeffBoundedPow {f : Polydisc.PolydiscSeries j P} : Polydisc.HasIntegralCoeffs f ↔ IsCoeffBoundedPow 0 1 0 f := isCoeffBoundedPow_exponent_zero_iff.symm

lemma norm_constantCoeff_le_one_of_hasIntegralCoeffs {f : Polydisc.PolydiscSeries j P} (hf : Polydisc.HasIntegralCoeffs f) :
    ‖constantCoeff f‖ ≤ 1 := by
  have := hf 0; rwa [coeff_zero_eq_constantCoeff_apply] at this

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma isAdmissibleSubst_of_le {ρ ρ' : ℝ} {τ : Fin j → Polydisc.PolydiscSeries j P} (h : IsAdmissibleSubst ρ τ) (hρ : ρ ≤ ρ') : IsAdmissibleSubst ρ' τ :=
  fun m => ⟨(h m).1, (h m).2.trans hρ⟩

def liftToIntegers (f : Polydisc.PolydiscSeries j P) (hf : Polydisc.HasIntegralCoeffs f) : MvPowerSeries (Fin j) (ringOfIntegers P) :=
  fun I => ⟨coeff I f, mem_ringOfIntegers.2 (hf I)⟩

lemma map_subtype_liftToIntegers (f : Polydisc.PolydiscSeries j P) (hf : Polydisc.HasIntegralCoeffs f) : map (ringOfIntegers P).subtype (liftToIntegers f hf) = f := by
  ext I; rfl

lemma hasIntegralCoeffs_map_subtype (g : MvPowerSeries (Fin j) (ringOfIntegers P)) : Polydisc.HasIntegralCoeffs (map (ringOfIntegers P).subtype g) :=
  fun I => by rw [coeff_map]; exact mem_ringOfIntegers.1 (coeff I g).2

lemma exists_isAdmissibleSubst_inverse_of_constantCoeff_eq_zero {τ0 : Fin j → Polydisc.PolydiscSeries j P} (hint : ∀ m, Polydisc.HasIntegralCoeffs (τ0 m))
    (h0 : ∀ m, constantCoeff (τ0 m) = 0)
    (hdet : ‖(Matrix.of fun a b => coeff (Finsupp.single b 1) (τ0 a)).det‖ = 1) :
    ∃ G : Fin j → Polydisc.PolydiscSeries j P, IsAdmissibleSubst 0 G ∧ (∀ m, Polydisc.comp τ0 (G m) = X m) ∧
      ∀ m, Polydisc.comp G (τ0 m) = X m := by
  classical
  let E : Fin j → MvPowerSeries (Fin j) (ringOfIntegers P) := fun m => liftToIntegers (τ0 m) (hint m)
  let A : Matrix (Fin j) (Fin j) (ringOfIntegers P) := Matrix.of fun m l => coeff (Finsupp.single l 1) (E m)
  have hA : IsUnit A.det := by
    rw [isUnit_ringOfIntegers_iff]
    have : ((A.det : ringOfIntegers P) : P) = (Matrix.of fun a b => coeff (Finsupp.single b 1) (τ0 a)).det := by
      rw [show ((A.det : ringOfIntegers P) : P) = (ringOfIntegers P).subtype A.det from rfl, RingHom.map_det]; rfl
    rw [this, hdet]
  have hE0 : ∀ m, constantCoeff (E m) = 0 := fun m => Subtype.ext (by
    show constantCoeff (τ0 m) = 0; exact h0 m)
  obtain ⟨G, hG0, hG1, hGE⟩ := LinearPartSeminorm.exists_subst_inverse_of_mul_eq_one E A A⁻¹ hE0 (fun m l => rfl)
    (Matrix.mul_nonsing_inv A hA)
  obtain ⟨H, hH0, hH1, hHG⟩ := LinearPartSeminorm.exists_subst_inverse_of_mul_eq_one G A⁻¹ A hG0 hG1 (Matrix.nonsing_inv_mul A hA)
  let G' : Fin j → Polydisc.PolydiscSeries j P := fun m => map (ringOfIntegers P).subtype (G m)
  let H' : Fin j → Polydisc.PolydiscSeries j P := fun m => map (ringOfIntegers P).subtype (H m)
  have hG'0 : ∀ m, constantCoeff (G' m) = 0 := fun m => by
    simp only [G', constantCoeff_map, hG0, map_zero]
  have hH'0 : ∀ m, constantCoeff (H' m) = 0 := fun m => by
    simp only [H', constantCoeff_map, hH0, map_zero]
  have hG'A : IsAdmissibleSubst 0 G' := fun m => ⟨hasIntegralCoeffs_map_subtype _, by rw [hG'0, norm_zero]⟩
  have hH'A : IsAdmissibleSubst 0 H' := fun m => ⟨hasIntegralCoeffs_map_subtype _, by rw [hH'0, norm_zero]⟩
  have e1 : ∀ m, Polydisc.comp G' (τ0 m) = X m := fun m => by
    rw [comp_eq_subst hG'0, ← map_subtype_liftToIntegers (τ0 m) (hint m)]
    have := congrArg (MvPowerSeries.map (ringOfIntegers P).subtype) (hGE m)
    rw [map_subst (hasSubst_of_constantCoeff_zero hG0), map_X] at this
    exact this
  have e2 : ∀ m, Polydisc.comp H' (G' m) = X m := fun m => by
    rw [comp_eq_subst hH'0]
    have := congrArg (MvPowerSeries.map (ringOfIntegers P).subtype) (hHG m)
    rw [map_subst (hasSubst_of_constantCoeff_zero hH0), map_X] at this
    exact this
  have hτH : τ0 = H' := by
    funext m
    have := comp_comp hH'A hG'A le_rfl zero_lt_one (⟨1, hint m⟩ : HasBoundedCoeffs (τ0 m))
    rw [e1, comp_X, funext e2, comp_X_self] at this
    exact this.symm
  refine ⟨G', hG'A, fun m => ?_, e1⟩
  rw [hτH]; exact e2 m

end

end Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition
