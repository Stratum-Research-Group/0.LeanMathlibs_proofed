import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.SeriesDigits
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.SeriesFields
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {N : Type u}
  [NormedField N] [IsUltrametricDist N] {p : ℕ} [hp : Fact p.Prime] [CharP N p]

lemma prod_monomial_single (J : σ → ℕ) (s : Finset σ) :
    ∏ m ∈ s, (MvPowerSeries.monomial (Finsupp.single m (J m)) (1 : N) : MvPowerSeries σ N) =
      MvPowerSeries.monomial (∑ m ∈ s, Finsupp.single m (J m)) 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, monomial_mul_monomial, one_mul]

lemma prod_X_pow (J : σ → Fin p) :
    ∏ m, (X m : MvPowerSeries σ N) ^ (J m : ℕ) = MvPowerSeries.monomial (maximalIdeal J) 1 := by
  simp_rw [X_pow_eq]
  rw [prod_monomial_single (fun m => (J m : ℕ)), maximalIdeal, Finsupp.equivFunOnFinite_symm_eq_sum]

lemma sum_sum_pi {M : Type*} [AddCommMonoid M] (g : (τ ⊕ σ → Fin p) → M) :
    ∑ I, g I = ∑ I : τ → Fin p, ∑ J : σ → Fin p, g (Sum.elim I J) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow τ σ (Fin p)).symm _ _ fun x => rfl).symm

variable (σ N) in
noncomputable def coeffInIntegers : N →+* BoundedIntegers σ N where
  toFun a := ⟨C a, mem_integers_iff.2 (hasBoundedCoeffs_C a)⟩
  map_one' := Subtype.ext (map_one (C (σ := σ) (R := N)))
  map_mul' a b := Subtype.ext (map_mul (C (σ := σ) (R := N)) a b)
  map_zero' := Subtype.ext (map_zero (C (σ := σ) (R := N)))
  map_add' a b := Subtype.ext (map_add (C (σ := σ) (R := N)) a b)

lemma norm_embedding_integers (a : N) : ‖zeta σ N (coeffInIntegers σ N a)‖ = ‖a‖ := by
  rw [norm_embedding]
  exact supNorm_C a

lemma charP_residueField : CharP (SeriesField σ N) p := by
  have hinj : Function.Injective ((zeta σ N).comp (coeffInIntegers σ N)) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have h := norm_embedding_integers (σ := σ) a
    rw [show zeta σ N (coeffInIntegers σ N a) = 0 from ha, norm_zero] at h
    exact norm_eq_zero.1 h.symm
  exact charP_of_injective_ringHom hinj p

noncomputable def variableX (m : σ) : BoundedIntegers σ N := ⟨X m, mem_integers_iff.2 (hasBoundedCoeffs_X m)⟩

variable (σ N) in
noncomputable def embedding (u : τ → N) : τ ⊕ σ → SeriesField σ N :=
  Sum.elim (fun i => zeta σ N (coeffInIntegers σ N (u i))) fun m => zeta σ N (variableX m)

variable (σ N p) in
noncomputable def phi (u : τ → N) (a : (τ ⊕ σ → Fin p) → SeriesField σ N) : SeriesField σ N :=
  ∑ I, (∏ m, embedding σ N u m ^ (I m : ℕ)) * a I ^ p

lemma exponent_mono (u : τ → N) (I : τ → Fin p) (J : σ → Fin p) :
    ∏ m, embedding σ N u m ^ ((Sum.elim I J m : Fin p) : ℕ) =
      zeta σ N ⟨C (unitMonomial u I) * MvPowerSeries.monomial (maximalIdeal J) (1 : N), mem_integers_iff.2 (hasBoundedCoeffs_mul (hasBoundedCoeffs_C _) (hasBoundedCoeffs_monomial _))⟩ := by
  rw [Fintype.prod_sum_type]
  simp only [embedding, Sum.elim_inl, Sum.elim_inr]
  have h1 : ∏ i, zeta σ N (coeffInIntegers σ N (u i)) ^ (I i : ℕ) = zeta σ N (coeffInIntegers σ N (unitMonomial u I)) := by
    rw [unitMonomial, map_prod, map_prod]
    simp [map_pow]
  have h2 : ∏ m, zeta σ N (variableX m) ^ (J m : ℕ) =
      zeta σ N ⟨MvPowerSeries.monomial (maximalIdeal J) (1 : N), mem_integers_iff.2 (hasBoundedCoeffs_monomial _)⟩ := by
    simp_rw [← map_pow, ← map_prod]
    congr 1
    apply Subtype.ext
    have h := prod_X_pow (N := N) J
    show (BoundedIntegers σ N).subtype (∏ m, variableX m ^ (J m : ℕ)) = MvPowerSeries.monomial (maximalIdeal J) (1 : N)
    rw [map_prod]
    simp only [map_pow]
    exact h
  rw [h1, h2, ← map_mul]
  rfl

lemma comparisonMap_embedding (u : τ → N) (a : (τ ⊕ σ → Fin p) → BoundedIntegers σ N) :
    phi σ N p u (fun I => zeta σ N (a I)) =
      zeta σ N ⟨seriesSupport u (fun I J => (a (Sum.elim I J) : MvPowerSeries σ N)),
        mem_integers_iff.2 (isBounded_seriesSupport u _ fun _ _ => hasBoundedCoeffs_coe _)⟩ := by
  rw [phi, sum_sum_pi]
  simp only [exponent_mono]
  simp_rw [← map_pow, ← map_mul, ← map_sum]
  congr 1
  apply Subtype.ext
  simp [seriesSupport, mul_assoc]

lemma comparisonMap_smul (u : τ → N) (a : (τ ⊕ σ → Fin p) → SeriesField σ N) (y : SeriesField σ N) :
    phi σ N p u (fun I => a I * y) = phi σ N p u a * y ^ p := by
  simp only [phi, mul_pow, Finset.sum_mul, mul_assoc]

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.SeriesFields
