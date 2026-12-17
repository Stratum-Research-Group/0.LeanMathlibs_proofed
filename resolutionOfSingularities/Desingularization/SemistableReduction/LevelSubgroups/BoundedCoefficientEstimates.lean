import Desingularization.CompleteValuedFields.SupNormEvalTsum
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.PowerSeriesModels
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.TaylorSubstitutionLift
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {σ τ : Type} {P : Type u} [NormedField P] [IsUltrametricDist P]

theorem isBounded_of_isRestricted {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := by
  classical
  refine ⟨max 1 (∑ I ∈ (hf 1 one_pos).toFinset, ‖coeff I f‖), fun I => ?_⟩
  by_cases hI : 1 ≤ ‖coeff I f‖
  · refine le_max_of_le_right ?_
    exact Finset.single_le_sum (f := fun I => ‖coeff I f‖) (fun _ _ => norm_nonneg _)
      ((hf 1 one_pos).mem_toFinset.2 hI)
  · exact le_max_of_le_left (not_le.1 hI).le

theorem norm_finsum_le {ι : Type*} {g : ι → P} {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, ‖g i‖ ≤ B) :
    ‖∑ᶠ i, g i‖ ≤ B := by
  classical
  by_cases hs : (Function.support g).Finite
  · rw [finsum_eq_sum g hs]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB fun i _ => h i
  · rw [finsum_of_infinite_support hs, norm_zero]
    exact hB

theorem coeffsNormLeOne_mul {f g : MvPowerSeries τ P} (hf : CoeffsNormLeOne f) (hg : CoeffsNormLeOne g) : CoeffsNormLeOne (f * g) := by
  classical
  intro I
  simpa using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_le zero_le_one zero_le_one hf hg I

theorem coeffsNormLeOne_one : CoeffsNormLeOne (1 : MvPowerSeries τ P) := by
  intro I
  classical
  rw [coeff_one]
  split_ifs <;> simp

theorem coeffsNormLeOne_finsuppProd (a : σ → MvPowerSeries τ P) (ha : ∀ s, CoeffsNormLeOne (a s)) (d : σ →₀ ℕ) :
    CoeffsNormLeOne (d.prod fun s e => a s ^ e) := by
  classical
  unfold Finsupp.prod
  refine Finset.prod_induction _ (fun f => CoeffsNormLeOne f) (fun f g hf hg => coeffsNormLeOne_mul hf hg) coeffsNormLeOne_one ?_
  intro s _
  induction d s with
  | zero => simpa using coeffsNormLeOne_one
  | succ n ih =>
    simp only [pow_succ] at ih ⊢
    exact coeffsNormLeOne_mul ih (ha s)

theorem norm_coeff_subst_le [Finite σ] {a : σ → MvPowerSeries τ P} (ha0 : ∀ s, constantCoeff (a s) = 0)
    (ha : ∀ s, CoeffsNormLeOne (a s)) {f : MvPowerSeries σ P} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ I, ‖coeff I f‖ ≤ B)
    (e : τ →₀ ℕ) : ‖coeff e (subst a f)‖ ≤ B := by
  rw [coeff_subst (hasSubst_of_constantCoeff_zero ha0)]
  refine norm_finsum_le hB fun d => ?_
  rw [smul_eq_mul, norm_mul]
  simpa using mul_le_mul (hf d) (coeffsNormLeOne_finsuppProd a ha d e) (norm_nonneg _) hB

theorem supNorm_map_eq_of_isometry {Q : Type u} [NormedField Q] (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖)
    (f : MvPowerSeries σ P) : Desingularization.NonarchimedeanAnalysis.supNorm (map i f) = Desingularization.NonarchimedeanAnalysis.supNorm f := by
  unfold Desingularization.NonarchimedeanAnalysis.supNorm
  simp [coeff_map, hi]

theorem isBounded_map_of_isometry {Q : Type u} [NormedField Q] (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖)
    {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map i f) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun I => by simpa [coeff_map, hi] using hC I⟩

variable [LinearOrder σ] [Finite σ] [CompleteSpace P]

theorem norm_evalAt_sub_constantCoeff_le {a : σ → P} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (ha : ∀ m, ‖a m‖ ≤ ρ)
    {f : MvPowerSeries σ P} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ I, ‖coeff I f‖ ≤ B) :
    ‖Desingularization.NonarchimedeanAnalysis.evalTsum a f - constantCoeff f‖ ≤ ρ * B := by
  classical
  have ha' : ∀ m, ‖a m‖ < 1 := fun m => (ha m).trans_lt hρ1
  have hbf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨B, hf⟩
  have e1 : Desingularization.NonarchimedeanAnalysis.evalTsum a f - constantCoeff f = Desingularization.NonarchimedeanAnalysis.evalTsum a (f - C (constantCoeff f)) := by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub ha' hbf (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]
  rw [e1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (mul_nonneg hρ0 hB) fun I => ?_
  by_cases hI : I = 0
  · subst hI
    simpa using mul_nonneg hρ0 hB
  · have hd : 1 ≤ I.degree := by
      rcases Nat.eq_zero_or_pos I.degree with h | h
      · exact absurd ((Finsupp.degree_eq_zero_iff I).1 h) hI
      · exact h
    have h1 : ‖coeff I (f - C (constantCoeff f))‖ ≤ B := by
      rw [map_sub, coeff_C, if_neg hI, sub_zero]
      exact hf I
    rw [norm_mul, mul_comm ρ B]
    refine mul_le_mul h1 ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree hρ0 ha I).trans ?_) (norm_nonneg _) hB
    calc ρ ^ I.degree ≤ ρ ^ 1 := pow_le_pow_of_le_one hρ0 hρ1.le hd
      _ = ρ := pow_one ρ

end

section
variable {p : ℕ} [hp : Fact p.Prime] {τ : Type} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [CharP P p]

theorem supp_finset_sum {ι : Type*} (s : Finset ι) {n : ℕ} (g : ι → MvPowerSeries τ P)
    (h : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast n (g i)) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast n (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro J _; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem charP_mvPowerSeries : CharP (MvPowerSeries τ P) p := by
  refine charP_of_injective_algebraMap (R := P) ?_ p
  intro a b h
  have := congrArg (constantCoeff (σ := τ) (R := P)) h
  simpa [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C] using this

theorem eq_C_of_pBasis {E : Type u} [Field E] {j : ℕ} (u : Fin j → E)
    (hpb : ∀ x : E, ∃ a : (Fin j → Fin p) → E, x = ∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p)
    (ι : E →+* P) (Λ : E →+* MvPowerSeries τ P) (hu : ∀ i, Λ (u i) = C (ι (u i)))
    (hc : ∀ x, constantCoeff (Λ x) = ι x) (x : E) : Λ x = C (ι x) := by
  classical
  have := charP_mvPowerSeries (p := p) (τ := τ) (P := P)
  have key : ∀ N (x : E), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (p ^ N) (Λ x - C (ι x)) := by
    intro N
    induction N with
    | zero =>
      intro x J hJ
      have hJ0 : J = 0 := (Finsupp.degree_eq_zero_iff J).1 (by simpa using hJ)
      subst hJ0
      rw [coeff_zero_eq_constantCoeff_apply, map_sub, hc, constantCoeff_C, sub_self]
    | succ N ih =>
      intro x
      obtain ⟨a, rfl⟩ := hpb x
      have e : Λ (∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p) - C (ι (∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p)) =
          ∑ I, C (ι (∏ m, u m ^ (I m : ℕ))) * (Λ (a I) - C (ι (a I))) ^ p := by
        rw [map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [sub_pow_char, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_prod, map_prod,
          map_prod, mul_sub]
        congr 1
        congr 1
        refine Finset.prod_congr rfl fun m _ => ?_
        rw [map_pow, map_pow, hu, map_pow]
      rw [e]
      refine supp_finset_sum _ _ fun I _ => ?_
      refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast.mul_left ?_ _
      have := (ih (a I)).pow p
      rwa [← pow_succ] at this
  ext J
  have h := key J.degree x J (Nat.lt_pow_self hp.out.one_lt)
  rwa [map_sub, sub_eq_zero] at h

end

end Desingularization.SemistableReduction.AnalyticFrames.TaylorSubstitutionLift
