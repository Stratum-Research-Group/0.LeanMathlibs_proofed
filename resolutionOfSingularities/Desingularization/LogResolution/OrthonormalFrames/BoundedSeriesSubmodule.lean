import Desingularization.LogResolution.PurelyInseparableApproximation.TaylorPointTransfer
import Desingularization.LogResolution.OrthonormalFrames.ExpansionNormBound
import Desingularization.LogResolution.OrthonormalFrames.OrthonormalTaylorExpansion
import Desingularization.LogResolution.PurelyInseparableApproximation.TaylorPointEvaluation
import Desingularization.LogResolution.OrthonormalFrames.GluePoint
import Desingularization.LogResolution.AdditivePolynomials.TaylorHasseDeriv
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.HasseDerivativeBlocks
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations.FiberSeries Desingularization.FiniteGeneration.UltrametricBestApproximation

section
variable {F V : Type*} [NormedField F] [IsUltrametricDist F] [AddCommGroup V] [Module F V]
  {N : V → ℝ}

theorem exists_orthonormal_span_of_sphericallyComplete (hadd : ∀ x y : V, N (x + y) ≤ max (N x) (N y))
    (hsmul : ∀ (c : F) (x : V), N (c • x) = ‖c‖ * N x) (hdef : ∀ x, N x = 0 → x = 0)
    (hsph : Desingularization.AbsorbingWords.SphericallyComplete F) (hval : ∀ d : ℝ, 0 < d → ∃ μ : F, ‖μ‖ = d) :
    ∀ (r : ℕ) (x : Fin r → V), ∃ (m : ℕ) (z : Fin m → V),
      (∀ b, x b ∈ Submodule.span F (Set.range z)) ∧ (∀ i, N (z i) ≤ 1) ∧
      ∀ (d : Fin m → F) i, ‖d i‖ ≤ N (∑ i, d i • z i) := by
  intro r
  induction r with
  | zero => intro x; exact ⟨0, Fin.elim0, fun b => b.elim0, fun i => i.elim0, fun _ i => i.elim0⟩
  | succ r ih =>
    intro x
    obtain ⟨m, z', hxz', hz'1, hz'on⟩ := ih (fun i => x (Fin.castSucc i))
    obtain ⟨c, hc⟩ := Desingularization.FiniteGeneration.UltrametricBestApproximation.exists_best_approximation_span hadd hsmul hsph z' hz'1 hz'on (x (Fin.last r))
    set u := x (Fin.last r) - ∑ i, c i • z' i with hu
    have hsum_mem : ∀ c' : Fin m → F, ∑ i, c' i • z' i ∈ Submodule.span F (Set.range z') :=
      fun c' => Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    by_cases hN : N u = 0
    · refine ⟨m, z', fun b => ?_, hz'1, hz'on⟩
      refine Fin.lastCases ?_ (fun b => ?_) b
      · have h0 := hdef u hN
        rw [hu, sub_eq_zero] at h0
        rw [h0]; exact hsum_mem c
      · exact hxz' b
    have hNu0 : 0 < N u := lt_of_le_of_ne (Desingularization.FiniteGeneration.UltrametricBestApproximation.apply_nonneg hadd hsmul u) (Ne.symm hN)
    obtain ⟨μ, hμ⟩ := hval (N u)⁻¹ (inv_pos.2 hNu0)
    have hμ0 : μ ≠ 0 := by
      intro h; rw [h, norm_zero] at hμ; exact (inv_pos.2 hNu0).ne' hμ.symm
    have hsub : Set.range z' ⊆ Set.range (Fin.snoc (α := fun _ => V) z' (μ • u)) := by
      rintro _ ⟨j, rfl⟩; exact ⟨Fin.castSucc j, Fin.snoc_castSucc _ _ _⟩
    refine ⟨m + 1, Fin.snoc (α := fun _ => V) z' (μ • u), ?_, ?_, ?_⟩
    · intro b
      refine Fin.lastCases ?_ (fun b => ?_) b
      · have e : x (Fin.last r) = μ⁻¹ • (μ • u) + ∑ i, c i • z' i := by
          rw [smul_smul, inv_mul_cancel₀ hμ0, one_smul, hu, sub_add_cancel]
        rw [e]
        refine Submodule.add_mem _ (Submodule.smul_mem _ _
          (Submodule.subset_span ⟨Fin.last m, Fin.snoc_last _ _⟩)) ?_
        exact Submodule.span_mono hsub (hsum_mem c)
      · exact Submodule.span_mono hsub (hxz' b)
    · intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last, hsmul, hμ, inv_mul_cancel₀ hNu0.ne']
      · rw [Fin.snoc_castSucc]; exact hz'1 i
    · intro d i
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      set s := ∑ i : Fin m, d (Fin.castSucc i) • z' i with hs
      set t := d (Fin.last m) • μ • u with ht
      have hNt : N t = ‖d (Fin.last m)‖ := by
        rw [ht, hsmul, hsmul, hμ, inv_mul_cancel₀ hNu0.ne', mul_one]
      have hNormLastLe : ‖d (Fin.last m)‖ ≤ N (s + t) := by
        by_cases hd : d (Fin.last m) = 0
        · rw [hd, norm_zero]; exact Desingularization.FiniteGeneration.UltrametricBestApproximation.apply_nonneg hadd hsmul _
        · have hl : d (Fin.last m) * μ ≠ 0 := mul_ne_zero hd hμ0
          have hst : s + t = (d (Fin.last m) * μ) • (x (Fin.last r) -
              ∑ i, (c i - (d (Fin.last m) * μ)⁻¹ * d (Fin.castSucc i)) • z' i) := by
            have e1 : (d (Fin.last m) * μ) • ∑ i, (c i - (d (Fin.last m) * μ)⁻¹ * d (Fin.castSucc i)) • z' i
                = (d (Fin.last m) * μ) • ∑ i, c i • z' i - s := by
              rw [Finset.smul_sum, Finset.smul_sum, hs, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [smul_smul, smul_smul, mul_sub, ← mul_assoc, mul_inv_cancel₀ hl, one_mul, sub_smul]
            rw [smul_sub, e1, ht, hu, smul_sub, smul_sub, smul_smul, smul_smul]
            abel
          rw [hst, hsmul, norm_mul, hμ]
          calc ‖d (Fin.last m)‖ = ‖d (Fin.last m)‖ * (N u)⁻¹ * N u := by
                field_simp
            _ ≤ ‖d (Fin.last m)‖ * (N u)⁻¹ * N (x (Fin.last r) -
                ∑ i, (c i - (d (Fin.last m) * μ)⁻¹ * d (Fin.castSucc i)) • z' i) :=
                mul_le_mul_of_nonneg_left (hc _) (by positivity)
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using hNormLastLe
      · calc ‖d (Fin.castSucc i)‖ ≤ N s := hz'on (fun i => d (Fin.castSucc i)) i
          _ ≤ N (s + t) := by
            have h1 := Desingularization.FiniteGeneration.UltrametricBestApproximation.apply_sub_le_max hadd hsmul (s + t) t
            rw [add_sub_cancel_right] at h1
            exact h1.trans (max_le le_rfl (hNt ▸ hNormLastLe))
end

def boundedSeriesSubmodule (F : Type u) [NormedField F] [IsUltrametricDist F] (σ : Type) :
    Submodule F (MvPowerSeries σ F) where
  carrier := {f | HasBoundedCoeffs f}
  add_mem' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add
  zero_mem' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero
  smul_mem' c _ hf := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul c hf

section
variable {F Q : Type u} [NormedField F] [IsUltrametricDist F] [NormedField Q] [IsUltrametricDist Q]
  {σ : Type}

lemma norm_le_of_forall_norm_sum_mul_map_coeff_le (Ψ : F →+* Q) (hΨ : ∀ x, ‖Ψ x‖ = ‖x‖) {m : ℕ} (z : Fin m → MvPowerSeries σ F)
    (hz : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (z i) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (z i) ≤ 1)
    (horth : ∀ (d : Fin m → F) i, ‖d i‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ i', d i' • z i'))
    (y : Fin m → Q) {ρ : ℝ} (hρ : 0 ≤ ρ) (hy : ∀ I, ‖∑ i, y i * Ψ (coeff I (z i))‖ ≤ ρ)
    (i : Fin m) : ‖y i‖ ≤ ρ := by
  classical
  have hr : ∀ (c : Fin m → F) i (ε : ℝ), 0 < ε →
      ∃ I : σ →₀ ℕ, ‖c i‖ ≤ ‖∑ i', c i' * coeff I (z i')‖ + ε := by
    intro c i ε hε
    have hbd : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ i', c i' • z i') :=
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun i' _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hz i').1
    obtain ⟨I, hI⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_norm_coeff_of_lt_supNorm hbd (c := Desingularization.NonarchimedeanAnalysis.supNorm (∑ i', c i' • z i') - ε) (by linarith)
    refine ⟨I, ?_⟩
    have e : coeff I (∑ i', c i' • z i') = ∑ i', c i' * coeff I (z i') := by
      simp [map_sum]
    rw [e] at hI
    linarith [horth c i]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨θ, h0, h1, hθ⟩ := HasseDerivativeBounds.exists_pos_lt_one_lt_mul_pow_add m (norm_nonneg (y i)) hε
  obtain ⟨f, hf⟩ := HasseDerivativeBounds.exists_pow_le_norm_det m (fun (I : σ →₀ ℕ) i => coeff I (z i)) hr θ h0 h1
  let Nm : Matrix (Fin m) (Fin m) Q := Ψ.mapMatrix (Matrix.of fun l i => coeff (f l) (z i))
  have hNm : ∀ l i, Nm l i = Ψ (coeff (f l) (z i)) := fun _ _ => rfl
  have hdet : ‖Nm.det‖ = ‖Matrix.det (Matrix.of fun l i => coeff (f l) (z i))‖ := by
    rw [← RingHom.map_det, hΨ]
  have hent : ∀ l i, ‖Nm l i‖ ≤ 1 := by
    intro l i
    rw [hNm, hΨ]; exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hz i).1 _).trans (hz i).2
  have hcr := HasseDerivativeBounds.norm_det_mul_norm_le_of_norm_sum_mul_le Nm hent y i hρ fun l => by
    simp only [hNm]; exact hy (f l)
  rw [hdet] at hcr
  have h2 : θ ^ m * ‖y i‖ ≤ ‖Matrix.det (Matrix.of fun l i => coeff (f l) (z i))‖ * ‖y i‖ :=
    mul_le_mul_of_nonneg_right hf (norm_nonneg _)
  nlinarith [mul_comm (θ ^ m) ‖y i‖]
end

section
variable {P : Type u} [NormedField P] {σ : Type} [Fintype σ]

lemma hasseDeriv_hasseDeriv_of_disjoint (K L : σ →₀ ℕ) (hKL : ∀ t, K t = 0 ∨ L t = 0) (f : MvPowerSeries σ P) :
    hasseDeriv K (hasseDeriv L f) = hasseDeriv (K + L) f := by
  ext C
  show (∏ s, ((C s + K s).choose (K s) : P)) * ((∏ s, (((C + K) s + L s).choose (L s) : P)) *
      coeff (C + K + L) f) = (∏ s, ((C s + (K + L) s).choose ((K + L) s) : P)) * coeff (C + (K + L)) f
  rw [← mul_assoc, ← Finset.prod_mul_distrib, add_assoc]
  congr 1
  refine Finset.prod_congr rfl fun s _ => ?_
  rcases hKL s with h | h <;> simp [h]

lemma monomialEval_zero_of_ne_zero (I : σ →₀ ℕ) (hI : I ≠ 0) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (0 : σ → P) I = 0 := by
  classical
  obtain ⟨m, hm⟩ := Finsupp.ne_iff.1 hI
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod]
  apply Finset.prod_eq_zero (i := m) (Finsupp.mem_support_iff.2 (by simpa using hm))
  simp only [Pi.zero_apply]
  exact zero_pow (by simpa using hm)

lemma evalTsum_zero (f : MvPowerSeries σ P) : Desingularization.NonarchimedeanAnalysis.evalTsum (0 : σ → P) f = constantCoeff f := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, tsum_eq_single 0 (fun I hI => by rw [monomialEval_zero_of_ne_zero I hI, mul_zero])]
  simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, coeff_zero_eq_constantCoeff_apply]
end

end Desingularization.LogResolution.DeckTransformations.HasseDerivativeBlocks
