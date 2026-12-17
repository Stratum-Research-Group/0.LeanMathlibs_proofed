import Desingularization.SemistableReduction.LevelSubgroups.BoundedSeriesEvaluation
open MvPowerSeries Filter Topology
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.ClosePairExtension
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

section
variable {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]

noncomputable def compRingHom {ρ : ℝ} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) Q →+* Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) Q where
  toFun g := ⟨Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ g.1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hτ hρ0 hρ1.le g.2⟩
  map_one' := Subtype.ext (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_one τ)
  map_mul' a b := Subtype.ext (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_mul hτ hρ0 hρ1 a.2 b.2)
  map_zero' := Subtype.ext (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero τ)
  map_add' a b := Subtype.ext (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hτ hρ0 hρ1 a.2 b.2)

lemma coe_compRingHom {ρ : ℝ} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (g : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) Q) : (compRingHom hτ hρ0 hρ1 g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ g.1 := rfl
end

section
variable {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {p : ℕ} [hp : Fact p.Prime]
  [CharP Q p] {E : Type*} [NormedField E] [IsUltrametricDist E] [CharP E p]

noncomputable def boundedX (m : Fin j) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) Q := ⟨X m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m⟩

theorem eq_of_norm_sub_le_mul_supNorm (root : ∀ a : Q, ∃ b : Q, b ^ p = a) (ψ₁ ψ₂ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) Q →+* E)
    (hX : ∀ m, ψ₁ (boundedX m) = ψ₂ (boundedX m)) (hX1 : ∀ m, ‖ψ₁ (boundedX m)‖ ≤ 1) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hbase : ∀ g, ‖ψ₁ g - ψ₂ g‖ ≤ c * Desingularization.NonarchimedeanAnalysis.supNorm g.1) : ψ₁ = ψ₂ := by
  classical
  set mono : (Fin j → ℕ) → Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) Q := fun e => ∏ m, boundedX m ^ e m with hmono
  have hm1 : ∀ e, ψ₁ (mono e) = ψ₂ (mono e) := fun e => by
    simp only [hmono, map_prod, map_pow, hX]
  have hm2 : ∀ e, ‖ψ₁ (mono e)‖ ≤ 1 := fun e => by
    simp only [hmono, map_prod, map_pow, norm_prod, norm_pow]
    exact Finset.prod_le_one₀ (fun m _ => by positivity) fun m _ => pow_le_one₀ (norm_nonneg _) (hX1 m)
  have hmv : ∀ e, (mono e : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) = ∏ m, (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) ^ e m := fun e => by
    simp only [hmono, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow]; rfl
  have step : ∀ N : ℕ, ∀ g, ‖ψ₁ g - ψ₂ g‖ ≤ c ^ (p ^ N) * Desingularization.NonarchimedeanAnalysis.supNorm g.1 := by
    intro N
    induction N with
    | zero => intro g; simpa using hbase g
    | succ N ih =>
      intro g
      obtain ⟨h, hg, hco⟩ := exists_frobenius_decomposition root g.1
      have hS := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg g.1
      have hhb : ∀ I, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (h I) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (h I) ^ p ≤ Desingularization.NonarchimedeanAnalysis.supNorm g.1 := fun I =>
        isBounded_and_supNorm_pow_le_of_coeff_pow hS fun K => by
          rcases hco I K with h0 | ⟨K', hK'⟩
          · rw [h0, norm_zero]; exact hS
          · rw [hK']; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm g.2 K'
      set hb : (Fin j → Fin p) → Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) Q := fun I => ⟨h I, (hhb I).1⟩ with hhbdef
      have hgeq : g = ∑ I, mono (fun m => (I m : ℕ)) * hb I ^ p := by
        apply Subtype.ext
        simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, SubmonoidClass.coe_pow, hmv]
        exact hg
      have e1 : ψ₁ g - ψ₂ g = ∑ I, ψ₁ (mono fun m => (I m : ℕ)) * (ψ₁ (hb I) - ψ₂ (hb I)) ^ p := by
        conv_lhs => rw [hgeq]
        simp only [map_sum, map_mul, map_pow, ← Finset.sum_sub_distrib, sub_pow_char, hm1, mul_sub]
      rw [e1]
      refine norm_sum_le_of_forall_le _ _ (mul_nonneg (pow_nonneg hc0 _) hS) fun I _ => ?_
      rw [norm_mul, norm_pow]
      have h1 := ih (hb I)
      have h2 := (hhb I).2
      have h3 : ‖ψ₁ (hb I) - ψ₂ (hb I)‖ ^ p ≤ (c ^ p ^ N * Desingularization.NonarchimedeanAnalysis.supNorm (h I)) ^ p :=
        pow_le_pow_left₀ (norm_nonneg _) h1 p
      rw [mul_pow, ← pow_mul, ← pow_succ] at h3
      calc ‖ψ₁ (mono fun m => (I m : ℕ))‖ * ‖ψ₁ (hb I) - ψ₂ (hb I)‖ ^ p
          ≤ 1 * (c ^ p ^ (N + 1) * Desingularization.NonarchimedeanAnalysis.supNorm (h I) ^ p) :=
            mul_le_mul (hm2 _) h3 (by positivity) zero_le_one
        _ ≤ c ^ p ^ (N + 1) * Desingularization.NonarchimedeanAnalysis.supNorm g.1 := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left h2 (pow_nonneg hc0 _)
  ext g
  rw [← sub_eq_zero]
  refine eq_zero_of_norm_le_mul_pow (A := Desingularization.NonarchimedeanAnalysis.supNorm g.1) hc0 hc1 fun N => ?_
  refine (step N g).trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)
  exact pow_le_pow_of_le_one hc0 hc1.le (Nat.lt_pow_self hp.out.one_lt).le

end
end Desingularization.SemistableReduction.AnalyticFrames.ClosePairExtension
