import Desingularization.SemistableReduction.EquivariantFamilies.StartFamilyGoodRadius
open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.CoordinateSubstitution
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.AbsorbingWords.HahnSeriesApproximation Desingularization.SemistableReduction.EquivariantActions.ShiftAction

universe u

variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]

theorem prod_zpow_eq_zpow_sum {ι : Type*} (s : Finset ι) {Z : Desingularization.AbsorbingWords.RealHahnSeries κ} (hZ : Z ≠ 0) (f : ι → ℤ) :
    ∏ i ∈ s, Z ^ f i = Z ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hZ]

theorem prod_zpow_mul_prod_zpow_mem {E : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (f : ι → Desingularization.AbsorbingWords.RealHahnSeries κ) (g : ι' → Desingularization.AbsorbingWords.RealHahnSeries κ) (hf : ∀ i, f i ∈ E) (hg : ∀ i, g i ∈ E) (a : ι → ℤ) (b : ι' → ℤ) :
    (∏ i, f i ^ a i) * ∏ i, g i ^ b i ∈ E :=
  mul_mem (prod_mem fun i _ => zpow_mem (hf i) _) (prod_mem fun i _ => zpow_mem (hg i) _)

theorem norm_laurentMonomial_term_le_sum {K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {jT : ℕ} {T : Fin jT → Desingularization.AbsorbingWords.RealHahnSeries κ}
    (hT0 : ∀ i, T i ≠ 0) (hG : IsGaussTuple (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K₀.val T (fun i => ‖T i‖₊))
    {ι : Type*} (M : Finset ι) (c : ι → K₀) (β : ι → Fin jT → ℤ) (hβ : Set.InjOn β M) (m₀ : ι)
    (hm₀ : m₀ ∈ M) :
    ‖(c m₀ : Desingularization.AbsorbingWords.RealHahnSeries κ) * laurentMonomial T (β m₀)‖ ≤ ‖∑ m ∈ M, (c m : Desingularization.AbsorbingWords.RealHahnSeries κ) * laurentMonomial T (β m)‖ := by
  classical
  let γ : Fin jT → ℤ := fun i => ∑ m ∈ M, |β m i|
  have hγ : ∀ m ∈ M, ∀ i, 0 ≤ β m i + γ i := fun m hm i => by
    have : |β m i| ≤ γ i := Finset.single_le_sum (f := fun m => |β m i|) (fun _ _ => abs_nonneg _) hm
    have := neg_abs_le (β m i)
    linarith
  let d : ι → Fin jT →₀ ℕ := fun m => Finsupp.equivFunOnFinite.symm fun i => (β m i + γ i).toNat
  have hd : Set.InjOn d M := fun m hm m' hm' h => by
    apply hβ hm hm'
    funext i
    have := congrArg (fun f : Fin jT →₀ ℕ => (f i : ℤ)) h
    simp only [d, Finsupp.coe_equivFunOnFinite_symm] at this
    rw [Int.toNat_of_nonneg (hγ m hm i), Int.toNat_of_nonneg (hγ m' hm' i)] at this
    linarith
  let p : MvPolynomial (Fin jT) K₀ := ∑ m ∈ M, monomial (d m) (c m)
  have hcoeff : p.coeff (d m₀) = c m₀ := by
    simp only [p, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single m₀]
    · simp
    · intro m hm hne; rw [if_neg]; exact fun h => hne (hd hm hm₀ h)
    · intro h; exact absurd hm₀ h
  have hmon : ∀ m ∈ M, ∏ i, T i ^ (d m) i = laurentMonomial T (β m) * laurentMonomial T γ := fun m hm => by
    rw [← laurentMonomial_add hT0]
    simp only [laurentMonomial, d, Finsupp.coe_equivFunOnFinite_symm]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← zpow_natCast, Int.toNat_of_nonneg (hγ m hm i), Pi.add_apply]
  have heval : eval₂ (K₀.val : K₀ →+* Desingularization.AbsorbingWords.RealHahnSeries κ) T p =
      (∑ m ∈ M, (c m : Desingularization.AbsorbingWords.RealHahnSeries κ) * laurentMonomial T (β m)) * laurentMonomial T γ := by
    simp only [p, eval₂_sum, eval₂_monomial, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), hmon m hm, mul_assoc]
    rfl
  have h1 := (norm_eq_and_norm_coeff_le_of_isGaussTuple hG).2 p (d m₀)
  rw [hcoeff, heval, hmon m₀ hm₀, norm_mul, norm_mul] at h1
  have hγ0 : 0 < ‖laurentMonomial T γ‖ := norm_pos_iff.2 (laurentMonomial_ne_zero hT0 γ)
  rw [norm_mul]
  rw [← mul_assoc] at h1
  exact le_of_mul_le_mul_right h1 hγ0

end Desingularization.SemistableReduction.EquivariantActions.CoordinateSubstitution
