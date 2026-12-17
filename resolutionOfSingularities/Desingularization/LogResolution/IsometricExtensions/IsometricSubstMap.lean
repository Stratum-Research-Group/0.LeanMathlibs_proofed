import Desingularization.LogResolution.IsometricExtensions.PartialDerivation
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.PartialDerivativeLeibniz

variable {p : ℕ} [hp : Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [CharP P p] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P}

variable (G) in
def IsIsometricSubstMap (W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (σ : G.E →+* G.E) : Prop :=
  (∀ x, ‖σ x‖ = ‖x‖) ∧ ∀ f f' : G.O, (f' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = subst W (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) → σ (G.ψ f) = G.ψ f'

section
variable {a : Fin j} {π : P} {σ : G.E →+* G.E}

lemma hasBoundedCoeffs_artinSchreierSubst (m : Fin j) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (artinSchreierSubst p a π m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  unfold artinSchreierSubst
  split_ifs
  · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _) _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _))
  · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _

lemma map_coordinate_of_artinSchreierSubst (hσ : IsIsometricSubstMap G (artinSchreierSubst p a π) σ) (b : Fin j) :
    σ (G.ψ (G.u b)) = if b = a then G.ψ (G.u a) ^ p - constantToField G π ^ (p - 1) * G.ψ (G.u a)
      else G.ψ (G.u b) := by
  have h0 := constantCoeff_artinSchreierSubst (p := p) a π
  have h := hσ.2 (G.u b) ⟨artinSchreierSubst p a π b, (G.O_eq _).2 (hasBoundedCoeffs_artinSchreierSubst b)⟩
    (by rw [G.u_eq, subst_X (hasSubst_of_constantCoeff_zero h0)])
  rw [h]
  split_ifs with hb
  · subst hb
    have : (⟨artinSchreierSubst p b π b, (G.O_eq _).2 (hasBoundedCoeffs_artinSchreierSubst b)⟩ : G.O) =
        G.u b ^ p - algebraMap P G.O (π ^ (p - 1)) * G.u b := by
      apply Subtype.ext
      simp [artinSchreierSubst, G.u_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C]
    rw [this, map_sub, map_mul, map_pow]
    simp only [constantToField, map_pow]
  · congr 1
    apply Subtype.ext
    simp [artinSchreierSubst, hb, G.u_eq]

lemma taylor_map_coordinate_sub_C_of_artinSchreierSubst [PerfectRing P p] (hσ : IsIsometricSubstMap G (artinSchreierSubst p a π) σ) (b : Fin j) :
    G.taylor (σ (G.ψ (G.u b))) - C (σ (G.ψ (G.u b))) = artinSchreierSubst p a (constantToField G π) b := by
  have := charP_field G
  have := charP_mvPowerSeries (j := j) (E := G.E) (p := p)
  rw [map_coordinate_of_artinSchreierSubst hσ b]
  unfold artinSchreierSubst
  split_ifs with hb
  · subst hb
    rw [map_sub, map_mul, map_pow, map_pow, taylor_constantToField, G.taylor_coordinate, add_pow_char]
    simp only [map_sub, map_mul, map_pow]
    ring
  · rw [G.taylor_coordinate]
    ring

lemma partialDeriv_map_of_artinSchreierSubst [PerfectRing P p] (hσ : IsIsometricSubstMap G (artinSchreierSubst p a π) σ) (y : G.E) :
    partialDeriv G a (σ y) = σ (partialDeriv G a y) * -(constantToField G π ^ (p - 1)) := by
  classical
  rw [partialDeriv_apply, taylor_map_eq_subst σ y, coeff_single_one_subst]
  · simp only [taylor_map_coordinate_sub_C_of_artinSchreierSubst hσ, coeff_single_one_artinSchreierSubst, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, coeff_map, partialDeriv_apply]
  · intro m
    rw [taylor_map_coordinate_sub_C_of_artinSchreierSubst hσ]
    exact constantCoeff_artinSchreierSubst a _ m

lemma coeff_eq_zero_of_sum_mul_pow_coordinate_eq_zero [PerfectRing P p] (hσ : IsIsometricSubstMap G (artinSchreierSubst p a π) σ) (hπ : ‖π‖ < 1) :
    ∀ n, n ≤ p → ∀ d : ℕ → G.E, (∀ i, d i ∈ σ.fieldRange) →
      ∑ i ∈ Finset.range n, d i * G.ψ (G.u a) ^ i = 0 → ∀ i < n, d i = 0 := by
  have := charP_field G
  have hcst : σ (constantToField G π) = constantToField G π := apply_constantToField hσ.2 π
  have hp1 : p - 1 ≠ 0 := by
    have := hp.out.two_le
    omega
  refine coeff_eq_zero_of_sum_mul_pow_eq_zero_of_leibniz (δ := partialDeriv G a) (r := ‖π‖ ^ (p - 1)) (partialDeriv_mul a) (partialDeriv_embedding_coordinate a) ?_ ?_ (by positivity)
    (pow_lt_one₀ (norm_nonneg _) hπ hp1) (norm_embedding_coordinate_le_one G a)
  · rintro s ⟨y, rfl⟩
    rw [partialDeriv_map_of_artinSchreierSubst hσ]
    exact ⟨partialDeriv G a y * -(constantToField G π ^ (p - 1)), by rw [map_mul, map_neg, map_pow, hcst]⟩
  · rintro s ⟨y, rfl⟩
    rw [partialDeriv_map_of_artinSchreierSubst hσ, norm_mul, norm_neg, norm_pow, norm_constantToField, hσ.1, hσ.1, mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_partialDeriv_le a y) (by positivity)

end

end Desingularization.LogResolution.FiberSystems.PartialDerivativeLeibniz
