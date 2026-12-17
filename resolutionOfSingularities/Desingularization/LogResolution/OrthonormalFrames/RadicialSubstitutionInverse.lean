import Desingularization.LogResolution.OrthonormalFrames.CoeffVanishInBox
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.TaylorCoordinates
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations.RestrictTaylor

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma norm_coeff_subst_lt {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ Q} (ha : ∀ s, CoeffNormLeOne (a s))
    (ha0 : ∀ s, constantCoeff (a s) = 0) {f : MvPowerSeries σ Q} {r : ℝ} (hr : 0 < r)
    (hf : ∀ I, ‖coeff I f‖ < r) (J : τ →₀ ℕ) : ‖coeff J (subst a f)‖ < r := by
  have hs : HasSubst a := hasSubst_of_constantCoeff_zero ha0
  rw [coeff_subst hs, finsum_eq_sum _ (coeff_subst_finite hs f J)]
  rcases (coeff_subst_finite hs f J).toFinset.eq_empty_or_nonempty with h | h
  · rw [h, Finset.sum_empty, norm_zero]; exact hr
  · obtain ⟨d, _, hd⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty h
      (fun d => coeff d f • coeff J (d.prod fun s e => a s ^ e))
    refine lt_of_le_of_lt hd ?_
    rw [smul_eq_mul, norm_mul]
    have h1 : ‖coeff J (d.prod fun s e => a s ^ e)‖ ≤ 1 :=
      coeffNormLeOne_prod _ _ (fun s _ => coeffNormLeOne_pow (ha s) _) J
    calc _ ≤ ‖coeff d f‖ * 1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ < r := by rw [mul_one]; exact hf d

lemma hasBoundedCoeffs_subst_and_supNorm_le {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ Q} (ha : ∀ s, CoeffNormLeOne (a s))
    (ha0 : ∀ s, constantCoeff (a s) = 0) {f : MvPowerSeries σ Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst a f) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (subst a f) ≤ Desingularization.NonarchimedeanAnalysis.supNorm f := by
  have hb : ∀ J, ‖coeff J (subst a f)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm f :=
    norm_coeff_subst_le ha ha0 (fun I => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf I)
  exact ⟨⟨_, hb⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f) hb⟩

lemma norm_coeff_subst_le_one {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ Q} (ha : ∀ s, CoeffNormLeOne (a s))
    (ha0 : ∀ s, constantCoeff (a s) = 0) {f : MvPowerSeries σ Q} (hf : ∀ I, ‖coeff I f‖ ≤ 1) :
    ∀ J, ‖coeff J (subst a f)‖ ≤ 1 :=
  norm_coeff_subst_le ha ha0 hf

variable {n : ℕ} {p : ℕ}

theorem isRadicialSubst_subst_of_subst_inverse {c τ τ' : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q} (hc : ArtinSchreierFlows.IsRadicialSubst p c)
    (hτ : ∀ m, CoeffNormLeOne (τ m) ∧ constantCoeff (τ m) = 0) (hτ' : ∀ m, CoeffNormLeOne (τ' m) ∧ constantCoeff (τ' m) = 0)
    (hinv : ∀ m, subst τ (τ' m) = X m) (hinv' : ∀ m, subst τ' (τ m) = X m) :
    ArtinSchreierFlows.IsRadicialSubst p (fun m => subst τ (c m)) := by
  obtain ⟨⟨hc1, hc2⟩, ⟨e, he⟩, ⟨d, bas, hbi, hbs, hbo⟩⟩ := hc
  have hτs : HasSubst τ := hasSubst_of_constantCoeff_zero (fun m => (hτ m).2)
  have hτ's : HasSubst τ' := hasSubst_of_constantCoeff_zero (fun m => (hτ' m).2)
  have hcs : HasSubst c := hasSubst_of_constantCoeff_zero (fun m => (hc1 m).2)
  have hτi : ∀ m, CoeffNormLeOne (τ m) := fun m => (hτ m).1
  have hτ0 : ∀ m, constantCoeff (τ m) = 0 := fun m => (hτ m).2
  have hτ'i : ∀ m, CoeffNormLeOne (τ' m) := fun m => (hτ' m).1
  have hτ'0 : ∀ m, constantCoeff (τ' m) = 0 := fun m => (hτ' m).2
  have hid : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q, subst τ (subst τ' f) = f := by
    intro f
    rw [subst_comp_subst_apply hτ's hτs]
    simp only [hinv]
    show subst X f = f
    rw [subst_self]; rfl
  have hid' : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q, subst τ' (subst τ f) = f := by
    intro f
    rw [subst_comp_subst_apply hτs hτ's]
    simp only [hinv']
    show subst X f = f
    rw [subst_self]; rfl
  have hcomp : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q, subst (fun m => subst τ (c m)) g = subst τ (subst c g) :=
    fun g => (subst_comp_subst_apply hcs hτs g).symm
  have hmap : ∀ (b : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) (hb : HasSubst b) (a bs : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q),
      subst b (∑ i, a i * bs i) = ∑ i, subst b (a i) * subst b (bs i) := by
    intro b hb a bs
    rw [← coe_substAlgHom hb, map_sum]
    simp only [map_mul]
  refine ⟨⟨fun m => ⟨norm_coeff_subst_le_one hτi hτ0 (hc1 m).1, ?_⟩, fun g hg I => ?_⟩, ⟨e, fun f hf => ?_⟩,
    ⟨d, fun i => subst τ (bas i), fun i => norm_coeff_subst_le_one hτi hτ0 (hbi i), fun f hf => ?_, fun a ha i => ?_⟩⟩
  · rw [constantCoeff_subst_of_constantCoeff_eq_zero hτ0, (hc1 m).2]
  · obtain ⟨I1, hI1⟩ := hc2 g hg I
    by_cases hz : coeff I g = 0
    · exact ⟨I, by rw [hz, norm_zero]; exact norm_nonneg _⟩
    by_contra hcon
    push Not at hcon
    have hr : 0 < ‖coeff I g‖ := norm_pos_iff.2 hz
    have hlt := norm_coeff_subst_lt hτ'i hτ'0 hr (f := subst τ (subst c g))
      (fun I' => by rw [← hcomp]; exact hcon I') I1
    rw [hid'] at hlt
    exact absurd (lt_of_lt_of_le hlt hI1) (lt_irrefl _)
  · have hf' : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (subst τ' f) := norm_coeff_subst_le_one hτ'i hτ'0 hf
    obtain ⟨g, hg, hfg⟩ := he _ hf'
    refine ⟨g, hg, ?_⟩
    rw [hcomp, ← hfg, subst_pow hτs, hid]
  · have hf' : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst τ' f) := (hasBoundedCoeffs_subst_and_supNorm_le hτ'i hτ'0 hf).1
    obtain ⟨a, ha, hfa⟩ := hbs _ hf'
    refine ⟨a, ha, ?_⟩
    have := congrArg (subst τ) hfa
    rw [hid, hmap τ hτs] at this
    rw [this]
    simp only [hcomp]
  · have h1 := hbo a ha i
    have hF : (∑ i', subst c (a i') * bas i') =
        subst τ' (∑ i', subst (fun m => subst τ (c m)) (a i') * subst τ (bas i')) := by
      rw [hmap τ' hτ's]
      simp only [hcomp, hid']
    have hFb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ i', subst (fun m => subst τ (c m)) (a i') * subst τ (bas i')) := by
      apply Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum
      intro i' _
      apply Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul
      · rw [hcomp]
        exact (hasBoundedCoeffs_subst_and_supNorm_le hτi hτ0 (hasBoundedCoeffs_subst_and_supNorm_le (fun m => (hc1 m).1) (fun m => (hc1 m).2) (ha i')).1).1
      · exact ⟨1, norm_coeff_subst_le_one hτi hτ0 (hbi i')⟩
    rw [hF] at h1
    exact le_trans h1 (hasBoundedCoeffs_subst_and_supNorm_le hτ'i hτ'0 hFb).2
end

end Desingularization.LogResolution.DeckTransformations.TaylorCoordinates
