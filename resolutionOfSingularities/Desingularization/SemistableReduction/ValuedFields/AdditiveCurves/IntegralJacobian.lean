import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.InfiniteResidueField
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.NonlinearPartOrder
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P]

def integralSubring : Subring (GlobalFrames.series j P) where
  carrier := {f | GlobalFrames.IsIntegral f}
  mul_mem' {f g} hf hg := fun I => by
    have := norm_coeff_mul_le zero_le_one zero_le_one hf hg I; rwa [one_mul] at this
  one_mem' := fun I => by rw [coeff_one]; split_ifs <;> simp
  add_mem' {f g} hf hg := fun I => by
    rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf I) (hg I))
  zero_mem' := fun I => by simp
  neg_mem' {f} hf := fun I => by rw [map_neg, norm_neg]; exact hf I

variable {j P}

lemma isIntegral_det (M : Matrix (Fin j) (Fin j) (GlobalFrames.series j P)) (h : ∀ a b, GlobalFrames.IsIntegral (M a b)) :
    GlobalFrames.IsIntegral M.det := by
  let M' : Matrix (Fin j) (Fin j) (integralSubring j P) := Matrix.of fun a b => ⟨M a b, h a b⟩
  have : M.det = (integralSubring j P).subtype M'.det := by rw [RingHom.map_det]; rfl
  rw [this]; exact (M'.det).2

lemma isIntegral_jacobian {τ : Fin j → GlobalFrames.series j P} (h : ∀ m, GlobalFrames.IsIntegral (τ m)) : GlobalFrames.IsIntegral (GlobalFrames.jacobian τ) :=
  isIntegral_det _ fun a b => isIntegral_pderiv (h a) b

lemma jacobian_X : GlobalFrames.jacobian (fun m => (X m : GlobalFrames.series j P)) = 1 := by
  unfold GlobalFrames.jacobian
  have : (Matrix.of fun a b => pairing b (X a : GlobalFrames.series j P)) = 1 := by
    ext a b
    rw [Matrix.of_apply, pderiv_eq, MvPowerSeries.pderiv_X, Pi.single_apply, Matrix.one_apply]
  rw [this, Matrix.det_one]

lemma isIntegral_iff_mem_filtration {f : GlobalFrames.series j P} : GlobalFrames.IsIntegral f ↔ filtration 0 1 0 f := mem_filtration_zero_iff.symm

lemma norm_constantCoeff_le_of_isIntegral {f : GlobalFrames.series j P} (hf : GlobalFrames.IsIntegral f) :
    ‖constantCoeff f‖ ≤ 1 := by
  have := hf 0; rwa [coeff_zero_eq_constantCoeff_apply] at this

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma isAdmissible_mono {ρ ρ' : ℝ} {τ : Fin j → GlobalFrames.series j P} (h : IsAdmissible ρ τ) (hρ : ρ ≤ ρ') : IsAdmissible ρ' τ :=
  fun m => ⟨(h m).1, (h m).2.trans hρ⟩

def liftToIntegers (f : GlobalFrames.series j P) (hf : GlobalFrames.IsIntegral f) : MvPowerSeries (Fin j) (stalk P) :=
  fun I => ⟨coeff I f, mem_integers.2 (hf I)⟩

lemma map_liftIntegers (f : GlobalFrames.series j P) (hf : GlobalFrames.IsIntegral f) : map (stalk P).subtype (liftToIntegers f hf) = f := by
  ext I; rfl

lemma isIntegral_map (g : MvPowerSeries (Fin j) (stalk P)) : GlobalFrames.IsIntegral (map (stalk P).subtype g) :=
  fun I => by rw [coeff_map]; exact mem_integers.1 (coeff I g).2

lemma inv_zero {τ0 : Fin j → GlobalFrames.series j P} (hint : ∀ m, GlobalFrames.IsIntegral (τ0 m))
    (h0 : ∀ m, constantCoeff (τ0 m) = 0)
    (hdet : ‖(Matrix.of fun a b => coeff (Finsupp.single b 1) (τ0 a)).det‖ = 1) :
    ∃ G : Fin j → GlobalFrames.series j P, IsAdmissible 0 G ∧ (∀ m, GlobalFrames.comparison τ0 (G m) = X m) ∧
      ∀ m, GlobalFrames.comparison G (τ0 m) = X m := by
  classical
  let E : Fin j → MvPowerSeries (Fin j) (stalk P) := fun m => liftToIntegers (τ0 m) (hint m)
  let A : Matrix (Fin j) (Fin j) (stalk P) := Matrix.of fun m l => coeff (Finsupp.single l 1) (E m)
  have hA : IsUnit A.det := by
    rw [isUnit_integers_iff]
    have : ((A.det : stalk P) : P) = (Matrix.of fun a b => coeff (Finsupp.single b 1) (τ0 a)).det := by
      rw [show ((A.det : stalk P) : P) = (stalk P).subtype A.det from rfl, RingHom.map_det]; rfl
    rw [this, hdet]
  have hE0 : ∀ m, constantCoeff (E m) = 0 := fun m => Subtype.ext (by
    show constantCoeff (τ0 m) = 0; exact h0 m)
  obtain ⟨G, hG0, hG1, hGE⟩ := WeightedBoxes.exists_inv E A A⁻¹ hE0 (fun m l => rfl)
    (Matrix.mul_nonsing_inv A hA)
  obtain ⟨H, hH0, hH1, hHG⟩ := WeightedBoxes.exists_inv G A⁻¹ A hG0 hG1 (Matrix.nonsing_inv_mul A hA)
  let G' : Fin j → GlobalFrames.series j P := fun m => map (stalk P).subtype (G m)
  let H' : Fin j → GlobalFrames.series j P := fun m => map (stalk P).subtype (H m)
  have hG'0 : ∀ m, constantCoeff (G' m) = 0 := fun m => by
    simp only [G', constantCoeff_map, hG0, map_zero]
  have hH'0 : ∀ m, constantCoeff (H' m) = 0 := fun m => by
    simp only [H', constantCoeff_map, hH0, map_zero]
  have hG'A : IsAdmissible 0 G' := fun m => ⟨isIntegral_map _, by rw [hG'0, norm_zero]⟩
  have hH'A : IsAdmissible 0 H' := fun m => ⟨isIntegral_map _, by rw [hH'0, norm_zero]⟩
  have e1 : ∀ m, GlobalFrames.comparison G' (τ0 m) = X m := fun m => by
    rw [comp_eq_subst hG'0, ← map_liftIntegers (τ0 m) (hint m)]
    have := congrArg (MvPowerSeries.map (stalk P).subtype) (hGE m)
    rw [map_subst (hasSubst_of_constantCoeff_zero hG0), map_X] at this
    exact this
  have e2 : ∀ m, GlobalFrames.comparison H' (G' m) = X m := fun m => by
    rw [comp_eq_subst hH'0]
    have := congrArg (MvPowerSeries.map (stalk P).subtype) (hHG m)
    rw [map_subst (hasSubst_of_constantCoeff_zero hH0), map_X] at this
    exact this
  have hτH : τ0 = H' := by
    funext m
    have := comp_comp hH'A hG'A le_rfl zero_lt_one (⟨1, hint m⟩ : IsBounded (τ0 m))
    rw [e1, comp_X, funext e2, comp_X_eq_self] at this
    exact this.symm
  refine ⟨G', hG'A, fun m => ?_, e1⟩
  rw [hτH]; exact e2 m

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition
