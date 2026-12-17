import Desingularization.LogResolution.OrthonormalFrames.PBasisDigitExpansion
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.SeriesFieldCompletion
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {N : Type u}
  [NormedField N] [IsUltrametricDist N] {p : ℕ} [hp : Fact p.Prime] [CharP N p]

lemma prod_monomial_single (J : σ → ℕ) (s : Finset σ) :
    ∏ m ∈ s, (monomial (Finsupp.single m (J m)) (1 : N) : MvPowerSeries σ N) =
      monomial (∑ m ∈ s, Finsupp.single m (J m)) 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, monomial_mul_monomial, one_mul]

lemma prod_X_pow_eq_monomial (J : σ → Fin p) :
    ∏ m, (X m : MvPowerSeries σ N) ^ (J m : ℕ) = monomial (exponentOfDigits J) 1 := by
  simp_rw [X_pow_eq]
  rw [prod_monomial_single (fun m => (J m : ℕ)), exponentOfDigits, Finsupp.equivFunOnFinite_symm_eq_sum]

lemma sum_sumElim {M : Type*} [AddCommMonoid M] (g : (τ ⊕ σ → Fin p) → M) :
    ∑ I, g I = ∑ I : τ → Fin p, ∑ J : σ → Fin p, g (Sum.elim I J) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow τ σ (Fin p)).symm _ _ fun x => rfl).symm

variable (σ N) in
noncomputable def constBounded : N →+* boundedSubring σ N where
  toFun a := ⟨C a, mem_boundedSubring.2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C a)⟩
  map_one' := Subtype.ext (map_one (C (σ := σ) (R := N)))
  map_mul' a b := Subtype.ext (map_mul (C (σ := σ) (R := N)) a b)
  map_zero' := Subtype.ext (map_zero (C (σ := σ) (R := N)))
  map_add' a b := Subtype.ext (map_add (C (σ := σ) (R := N)) a b)

lemma norm_toCompletion_constBounded (a : N) : ‖toCompletion σ N (constBounded σ N a)‖ = ‖a‖ := by
  rw [norm_toCompletion]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C a

lemma charP_completion : CharP (completion σ N) p := by
  have hinj : Function.Injective ((toCompletion σ N).comp (constBounded σ N)) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have h := norm_toCompletion_constBounded (σ := σ) a
    rw [show toCompletion σ N (constBounded σ N a) = 0 from ha, norm_zero] at h
    exact norm_eq_zero.1 h.symm
  exact charP_of_injective_ringHom hinj p

noncomputable def boundedX (m : σ) : boundedSubring σ N := ⟨X m, mem_boundedSubring.2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)⟩

variable (σ N) in
noncomputable def basisFamily (u : τ → N) : τ ⊕ σ → completion σ N :=
  Sum.elim (fun i => toCompletion σ N (constBounded σ N (u i))) fun m => toCompletion σ N (boundedX m)

variable (σ N p) in
noncomputable def pBasisSum (u : τ → N) (a : (τ ⊕ σ → Fin p) → completion σ N) : completion σ N :=
  ∑ I, (∏ m, basisFamily σ N u m ^ (I m : ℕ)) * a I ^ p

lemma prod_basisFamily_pow (u : τ → N) (I : τ → Fin p) (J : σ → Fin p) :
    ∏ m, basisFamily σ N u m ^ ((Sum.elim I J m : Fin p) : ℕ) =
      toCompletion σ N ⟨C (digitMonomial u I) * monomial (exponentOfDigits J) (1 : N), mem_boundedSubring.2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (hasBoundedCoeffs_monomial _))⟩ := by
  rw [Fintype.prod_sum_type]
  simp only [basisFamily, Sum.elim_inl, Sum.elim_inr]
  have h1 : ∏ i, toCompletion σ N (constBounded σ N (u i)) ^ (I i : ℕ) = toCompletion σ N (constBounded σ N (digitMonomial u I)) := by
    rw [digitMonomial, map_prod, map_prod]; simp [map_pow]
  have h2 : ∏ m, toCompletion σ N (boundedX m) ^ (J m : ℕ) =
      toCompletion σ N ⟨monomial (exponentOfDigits J) (1 : N), mem_boundedSubring.2 (hasBoundedCoeffs_monomial _)⟩ := by
    simp_rw [← map_pow, ← map_prod]
    congr 1; apply Subtype.ext
    have hx := prod_X_pow_eq_monomial (N := N) J
    show (boundedSubring σ N).subtype (∏ m, boundedX m ^ (J m : ℕ)) = monomial (exponentOfDigits J) (1 : N)
    rw [map_prod]; simp only [map_pow]; exact hx
  rw [h1, h2, ← map_mul]; rfl

lemma pBasisSum_toCompletion (u : τ → N) (a : (τ ⊕ σ → Fin p) → boundedSubring σ N) :
    pBasisSum σ N p u (fun I => toCompletion σ N (a I)) =
      toCompletion σ N ⟨pBasisExpansion u (fun I J => (a (Sum.elim I J) : MvPowerSeries σ N)),
        mem_boundedSubring.2 (hasBoundedCoeffs_pBasisExpansion u _ fun _ _ => hasBoundedCoeffs_coe _)⟩ := by
  rw [pBasisSum, sum_sumElim]
  simp only [prod_basisFamily_pow]
  simp_rw [← map_pow, ← map_mul, ← map_sum]
  congr 1; apply Subtype.ext
  simp [pBasisExpansion, mul_assoc]

lemma pBasisSum_mul_right (u : τ → N) (a : (τ ⊕ σ → Fin p) → completion σ N) (y : completion σ N) :
    pBasisSum σ N p u (fun I => a I * y) = pBasisSum σ N p u a * y ^ p := by
  simp only [pBasisSum, mul_pow, Finset.sum_mul, mul_assoc]

end
end Desingularization.LogResolution.DeckTransformations.SeriesFieldCompletion
