import Desingularization.CompleteValuedFields.FrobeniusRootComponent
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents

section
variable {E : Type u} [NormedField E] {j : ℕ}

noncomputable def rescale (π : E) (g : MvPowerSeries (Fin j) E) : MvPowerSeries (Fin j) E :=
  fun I => π ^ I.degree * coeff I g

lemma coeff_rescale (π : E) (g : MvPowerSeries (Fin j) E) (I : Fin j →₀ ℕ) :
    coeff I (rescale π g) = π ^ I.degree * coeff I g := rfl

lemma pderiv_rescale (π : E) (g : MvPowerSeries (Fin j) E) (m : Fin j) :
    MvPowerSeries.pderiv (R := E) m (rescale π g) = C π * rescale π (MvPowerSeries.pderiv (R := E) m g) := by
  ext n
  rw [coeff_pderiv, coeff_C_mul, coeff_rescale, coeff_rescale, coeff_pderiv, map_add]
  have : Finsupp.degree (Finsupp.single m 1) = 1 := by
    show ∑ i ∈ (Finsupp.single m 1).support, (Finsupp.single m 1) i = 1
    rw [Finsupp.support_single_ne_zero _ one_ne_zero]; simp
  rw [this, pow_succ]
  ring

lemma map_rescale {H : Type u} [NormedField H] (S : E →+* H) (π : E) (g : MvPowerSeries (Fin j) E) :
    map S (rescale π g) = rescale (S π) (map S g) := by
  ext I; simp [coeff_rescale, coeff_map]

lemma monomialEval_const_mul (c : E) (z : Fin j → E) (I : Fin j →₀ ℕ) :
    PolydiscSeriesComposition.monomialEval (fun m => c * z m) I = c ^ I.degree * PolydiscSeriesComposition.monomialEval z I := by
  simp only [PolydiscSeriesComposition.monomialEval, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finsupp.degree]
  rfl

lemma evalTsum_rescale (c : E) (g : MvPowerSeries (Fin j) E) (z : Fin j → E) :
    evalTsum z (rescale c g) = evalTsum (fun m => c * z m) g := by
  rw [PolydiscSeriesComposition.evalTsum_eq, PolydiscSeriesComposition.evalTsum_eq]
  congr 1; ext I; rw [coeff_rescale, monomialEval_const_mul]; ring

lemma evalTsum_C_mul (c : E) (g : MvPowerSeries (Fin j) E) (z : Fin j → E) :
    evalTsum z (C c * g) = c * evalTsum z g := by
  rw [PolydiscSeriesComposition.evalTsum_eq, PolydiscSeriesComposition.evalTsum_eq, ← tsum_mul_left]
  congr 1; ext I; rw [coeff_C_mul]; ring

end

section
open Desingularization.NonarchimedeanAnalysis.Polydisc
variable {p j : ℕ} [Fact p.Prime] {P : Type u} [NormedField P] [IsUltrametricDist P] [CharP P p]
  [PerfectRing P p] (G : GaussField p j P) (β : Fin j → G.O)
  {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]

noncomputable def differenceSystem (π : G.E) (i : Fin j) : MvPowerSeries (Fin j) G.E :=
  rescale π (G.taylor (G.ψ (β i)) - C (G.ψ (β i)))

variable {G} {S : G.E →+* Q} (hS : ∀ x, ‖S x‖ = ‖x‖)
include hS

lemma evalTsum_map_differenceSystem (π : G.E) {z : Fin j → Q} (hz : ∀ m, ‖S π * z m‖ < 1) (i : Fin j) :
    evalTsum z (map S (differenceSystem G β π i)) = taylorPointHom G.norm_coeff_taylor_le hS hz (G.ψ (β i)) - S (G.ψ (β i)) := by
  rw [differenceSystem, map_rescale, evalTsum_rescale, map_sub, map_C,
    PolydiscSeriesComposition.evalTsum_sub hz (hasBoundedCoeffs_map G.norm_coeff_taylor_le hS _) (PolydiscSeriesComposition.hasBoundedCoeffs_C _), PolydiscSeriesComposition.evalTsum_C, taylorPointHom_apply]

lemma formalPartialDeriv_differenceSystem (π : G.E) (i m : Fin j) :
    formalPartialDeriv m (differenceSystem G β π i) = C π * rescale π (G.taylor (firstHasseDeriv G.taylor m (G.ψ (β i)))) := by
  have := charP_field G
  rw [formalPartialDeriv_eq_pderiv, differenceSystem, pderiv_rescale, map_sub, pderiv_C, sub_zero,
    pderiv_taylor_eq_taylor_firstHasseDeriv G.constantCoeff_taylor (u := fun m => G.ψ (G.u m)) G.taylor_coordinate G.opb]

lemma evalTsum_map_formalPartialDeriv_differenceSystem (π : G.E) {z : Fin j → Q} (i m : Fin j) :
    evalTsum z (map S (formalPartialDeriv m (differenceSystem G β π i))) =
      S π * evalTsum (fun m => S π * z m) (map S (G.taylor (firstHasseDeriv G.taylor m (G.ψ (β i))))) := by
  rw [show formalPartialDeriv m (differenceSystem G β π i) = _ from formalPartialDeriv_differenceSystem β hS π i m, map_mul, map_C, evalTsum_C_mul, map_rescale,
    evalTsum_rescale]

lemma isRestricted_differenceSystem (π : G.E) (hπ1 : ‖π‖ < 1) (i : Fin j) : IsRestricted (differenceSystem G β π i) := by
  classical
  intro ε hε
  refine PolydiscSeriesComposition.finite_setOf_le_norm_of_norm_le_geometric (C := ‖G.ψ (β i)‖) (norm_nonneg π) hπ1 (fun I => ?_) ε hε
  rw [differenceSystem, coeff_rescale, norm_mul, norm_pow, mul_comm, map_sub]
  refine mul_le_mul_of_nonneg_right ((norm_sub_le_max _ _).trans (max_le (G.norm_coeff_taylor_le _ _) ?_)) (by positivity)
  rw [coeff_C]; split_ifs <;> simp

lemma zeros_differenceSystem_finite_and_isSeparable (hFZ : FiniteSeparableCommonZeros.{u}) (hj : HasConstantNorm (jacobian fun m => (β m : MvPowerSeries (Fin j) P)))
    (π : G.E) (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1) :
    {z : Fin j → Q | (∀ m, ‖z m‖ ≤ 1) ∧ ∀ i, evalTsum z (map S (differenceSystem G β π i)) = 0}.Finite ∧
    ∀ z : Fin j → Q, (∀ m, ‖z m‖ ≤ 1) → (∀ i, evalTsum z (map S (differenceSystem G β π i)) = 0) →
      ∀ m, @IsSeparable G.E Q _ _ S.toAlgebra (z m) := by
  letI : Algebra G.E Q := S.toAlgebra
  letI : NormedAlgebra G.E Q :=
    { norm_smul_le := fun r x => by
        rw [Algebra.smul_def, norm_mul]; exact le_of_eq (by rw [RingHom.algebraMap_toAlgebra, hS]) }
  have hmap : (algebraMap G.E Q) = S := rfl
  set δ := Matrix.det (Matrix.of fun i m => firstHasseDeriv G.taylor m (G.ψ (β i)))
  have hδ : δ ≠ 0 := det_firstHasseDeriv_embedding_ne_zero G β hj
  have hc : 0 < ‖π‖ ^ j * ‖δ‖ := by positivity
  have hjac : ∀ a : Fin j → Q, (∀ m, ‖a m‖ ≤ 1) → ‖π‖ ^ j * ‖δ‖ ≤ ‖Matrix.det (Matrix.of fun i m =>
      evalTsum a (MvPowerSeries.map (algebraMap G.E Q) (formalPartialDeriv m (differenceSystem G β π i))))‖ := by
    intro a ha
    rw [hmap]
    have hz : ∀ m, ‖S π * a m‖ < 1 := fun m => by
      rw [norm_mul, hS]
      exact (mul_le_of_le_one_right (norm_nonneg _) (ha m)).trans_lt hπ1
    have hzρ : ∀ m, ‖S π * a m‖ ≤ ‖π‖ := fun m => by
      rw [norm_mul, hS]; exact mul_le_of_le_one_right (norm_nonneg _) (ha m)
    have e1 : (Matrix.of fun i m =>
        evalTsum a (MvPowerSeries.map S (formalPartialDeriv m (differenceSystem G β π i)))) =
        S π • (taylorPointHom G.norm_coeff_taylor_le hS hz).mapMatrix (Matrix.of fun i m => firstHasseDeriv G.taylor m (G.ψ (β i))) := by
      ext i m
      rw [Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
        Matrix.of_apply, smul_eq_mul, taylorPointHom_apply]
      exact evalTsum_map_formalPartialDeriv_differenceSystem β hS π i m
    rw [e1, Matrix.det_smul, ← RingHom.map_det, Fintype.card_fin, norm_mul, norm_pow, hS]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 := norm_taylorPointHom_sub_le G.norm_coeff_taylor_le hS hz G.constantCoeff_taylor hπ0.le hπ1.le hzρ δ
    have h2 : ‖S δ‖ ≤ max ‖taylorPointHom G.norm_coeff_taylor_le hS hz δ‖ ‖S δ - taylorPointHom G.norm_coeff_taylor_le hS hz δ‖ := by
      simpa using IsUltrametricDist.norm_add_le_max (taylorPointHom G.norm_coeff_taylor_le hS hz δ)
        (S δ - taylorPointHom G.norm_coeff_taylor_le hS hz δ)
    rw [hS] at h2
    rw [norm_sub_rev] at h1
    rcases le_max_iff.mp h2 with h | h
    · exact h
    · exfalso
      have : ‖π‖ * ‖δ‖ < ‖δ‖ := by
        have := norm_pos_iff.mpr hδ; nlinarith
      linarith
  have := hFZ G.E Q j (differenceSystem G β π) (‖π‖ ^ j * ‖δ‖) hc (fun i => isRestricted_differenceSystem β hS π hπ1 i) hjac
  rw [hmap] at this
  exact this

end

end Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents
