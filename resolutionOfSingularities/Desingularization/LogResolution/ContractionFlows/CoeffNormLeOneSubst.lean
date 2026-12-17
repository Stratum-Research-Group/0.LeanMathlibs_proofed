import Desingularization.LogResolution.ContractionFlows.RadicialFibrations
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems

universe u

namespace Desingularization.LogResolution.ArtinSchreierFlows.CoefficientNormSubstitution

variable {σ τ : Type} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma coeffNormLeOne_one : CoeffNormLeOne (1 : MvPowerSeries σ P) := by
  classical
  intro I
  rw [coeff_one]
  split_ifs <;> simp

lemma coeffNormLeOne_mul {f g : MvPowerSeries σ P} (hf : CoeffNormLeOne f) (hg : CoeffNormLeOne g) : CoeffNormLeOne (f * g) := by
  classical
  intro I
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => ?_
  rw [norm_mul]
  exact mul_le_one₀ (hf _) (norm_nonneg _) (hg _)

lemma coeffNormLeOne_pow {f : MvPowerSeries σ P} (hf : CoeffNormLeOne f) (n : ℕ) : CoeffNormLeOne (f ^ n) := by
  induction n with
  | zero => simpa using (coeffNormLeOne_one (σ := σ) (P := P))
  | succ n ih =>
    rw [pow_succ]
    exact coeffNormLeOne_mul ih hf

lemma coeffNormLeOne_finsuppProd_pow (a : σ → MvPowerSeries τ P) (ha : ∀ s, CoeffNormLeOne (a s)) (d : σ →₀ ℕ) :
    CoeffNormLeOne (d.prod fun s e => (a s) ^ e) := by
  unfold Finsupp.prod
  exact Finset.prod_induction _ (fun f => CoeffNormLeOne f) (fun _ _ h1 h2 => coeffNormLeOne_mul h1 h2) coeffNormLeOne_one
    (fun s _ => coeffNormLeOne_pow (ha s) _)

lemma exists_norm_coeff_subst_le_of_hasSubst (a : σ → MvPowerSeries τ P) (ha : HasSubst a)
    (hint : ∀ s, CoeffNormLeOne (a s)) (F : MvPowerSeries σ P) (I : τ →₀ ℕ) :
    ∃ K : σ →₀ ℕ, ‖coeff I (subst a F)‖ ≤ ‖coeff K F‖ := by
  classical
  rw [coeff_subst ha]
  have hfin := coeff_subst_finite ha F I
  rw [finsum_eq_sum _ hfin]
  rcases hfin.toFinset.eq_empty_or_nonempty with h | h
  · exact ⟨0, by rw [h, Finset.sum_empty, norm_zero]; exact norm_nonneg _⟩
  · obtain ⟨K, -, hK⟩ := Finset.exists_max_image _ (fun d => ‖coeff d F‖) h
    refine ⟨K, IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
      fun d hd => ?_⟩
    rw [smul_eq_mul, norm_mul]
    calc ‖coeff d F‖ * ‖coeff I (d.prod fun s e => (a s) ^ e)‖ ≤ ‖coeff d F‖ * 1 :=
          mul_le_mul_of_nonneg_left (coeffNormLeOne_finsuppProd_pow a hint d I) (norm_nonneg _)
      _ ≤ ‖coeff K F‖ := by rw [mul_one]; exact hK d hd

end Desingularization.LogResolution.ArtinSchreierFlows.CoefficientNormSubstitution

namespace Desingularization.LogResolution.ArtinSchreierFlows.HasseDerivativeAlong

theorem exists_norm_coeff_subst_le {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
    (Λ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (hΛ : ∀ m, CoeffNormLeOne (Λ m) ∧ constantCoeff (Λ m) = 0) (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin j →₀ ℕ) :
    ∃ K : Fin j →₀ ℕ, ‖coeff I (subst Λ F)‖ ≤ ‖coeff K F‖ :=
  CoefficientNormSubstitution.exists_norm_coeff_subst_le_of_hasSubst Λ
    (hasSubst_of_constantCoeff_zero fun m => (hΛ m).2) (fun m => (hΛ m).1) F I

theorem coeffNormLeOne_subst {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
    (Λ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (hΛ : ∀ m, CoeffNormLeOne (Λ m) ∧ constantCoeff (Λ m) = 0) (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hF : CoeffNormLeOne F) :
    CoeffNormLeOne (subst Λ F) := by
  intro I
  obtain ⟨K, hK⟩ := exists_norm_coeff_subst_le Λ hΛ F I
  exact hK.trans (hF K)

theorem isCoeffwiseInjectiveSubst_of_leftInverse {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
    (c Λ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (hc : ∀ m, CoeffNormLeOne (c m) ∧ constantCoeff (c m) = 0)
    (hΛ : ∀ m, CoeffNormLeOne (Λ m) ∧ constantCoeff (Λ m) = 0)
    (hinv : ∀ m, subst Λ (c m) = (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) : Desingularization.LogResolution.ArtinSchreierFlows.IsCoeffwiseInjectiveSubst c := by
  have hc' : HasSubst c := hasSubst_of_constantCoeff_zero fun m => (hc m).2
  have hΛ' : HasSubst Λ := hasSubst_of_constantCoeff_zero fun m => (hΛ m).2
  refine ⟨hc, fun g _ I => ?_⟩
  have hg : subst Λ (subst c g) = g := by
    rw [subst_comp_subst_apply hc' hΛ',
      show (fun s => subst Λ (c s)) = (X : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) from funext hinv, subst_self]
    rfl
  obtain ⟨K, hK⟩ := exists_norm_coeff_subst_le Λ hΛ (subst c g) I
  rw [hg] at hK
  exact ⟨K, hK⟩

end Desingularization.LogResolution.ArtinSchreierFlows.HasseDerivativeAlong
