import Desingularization.SemistableReduction.InitialFrames.AdjoinPoints
import Desingularization.SemistableReduction.InitialFrames.FullHullExpansionNorm
import Desingularization.SemistableReduction.InitialFrames.PolynomialReduction
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.OrthonormalFamilies
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs.MaximalIsometricGraphs

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {m : ℕ}

noncomputable def reductionRingHom (m : ℕ) (Q : Type u) [NormedField Q] [IsUltrametricDist Q] :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries m Q →+* MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField Q) where
  toFun F := reduction (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q)
  map_one' := by
    have := reduction_C (σ := Fin m) (Q := Q) (a := 1) (by simp)
    rw [map_one, residue_one, map_one] at this; exact this
  map_mul' F G := by
    classical
    exact reduction_mul (fun I => F.2 I) (fun I => G.2 I)
  map_zero' := by
    have := reduction_C (σ := Fin m) (Q := Q) (a := 0) (by simp)
    rw [map_zero, residue_zero, map_zero] at this; exact this
  map_add' F G := reduction_add (fun I => F.2 I) (fun I => G.2 I)

theorem reductionRingHom_apply (F : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries m Q) : reductionRingHom m Q F = reduction (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) := rfl

theorem isInt_aeval_and_reduction_aeval {s : ℕ} (T : Fin s → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) (hT : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (T l))
    (G : MvPolynomial (Fin s) Q) (hG : ∀ d, ‖G.coeff d‖ ≤ 1) (Gb : MvPolynomial (Fin s) (Desingularization.NonarchimedeanAnalysis.NormResidueField Q))
    (hGb : ∀ d, Gb.coeff d = residue (G.coeff d)) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (MvPolynomial.aeval T G) ∧
      reduction (MvPolynomial.aeval T G) = MvPolynomial.aeval (fun l => reduction (T l)) Gb := by
  classical
  let c' : (Fin s →₀ ℕ) → Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries m Q := fun d => ⟨C (G.coeff d), fun I => by
      rw [coeff_C]; split_ifs
      · exact hG d
      · simp⟩
  let T' : Fin s → Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries m Q := fun l => ⟨T l, hT l⟩
  let E' : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries m Q := ∑ d ∈ G.support, c' d * ∏ i ∈ d.support, T' i ^ d i
  have hE : (E' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) = MvPolynomial.aeval T G := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    simp only [E', c', T', AddSubmonoidClass.coe_finsetSum, Subring.coe_mul,
      SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow, MvPowerSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
  refine ⟨hE ▸ E'.2, ?_⟩
  rw [← hE, ← reductionRingHom_apply, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  simp only [E', map_sum, map_mul, map_prod, map_pow]
  rw [Finset.sum_subset (s₁ := Gb.support) (s₂ := G.support)]
  · refine Finset.sum_congr rfl fun d _ => ?_
    congr 1
    · rw [reductionRingHom_apply, reduction_C (hG d), hGb, MvPowerSeries.algebraMap_apply]; rfl
  · intro d hd
    rw [MvPolynomial.mem_support_iff] at hd ⊢
    intro h0; apply hd; rw [hGb, h0, residue_zero]
  · intro d _ hd
    rw [MvPolynomial.notMem_support_iff] at hd
    rw [hd, map_zero, zero_mul]
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : PowerSeriesModel p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E} {Y : TaylorData L}

theorem substTaylor_eval_eq_aeval (Z : Y.FullHull) {s : ℕ} (y : Fin s → E.Q) (hy : ∀ l, y l ∈ L.KK)
    (G : MvPolynomial (Fin s) E.Q) (hG : ∀ d, G.coeff d ∈ L.K') (h : MvPolynomial.eval y G ∈ L.KK) :
    substTaylor Z ⟨_, h⟩ = MvPolynomial.aeval (fun l => substTaylor Z ⟨y l, hy l⟩) G := by
  classical
  have e : (⟨_, h⟩ : L.KK) = ∑ d ∈ G.support, (⟨G.coeff d, L.le₂ (hG d)⟩ : L.KK) *
      ∏ i ∈ d.support, (⟨y i, hy i⟩ : L.KK) ^ d i := by
    apply Subtype.ext
    simp only [MvPolynomial.eval_eq, AddSubmonoidClass.coe_finsetSum, Subfield.coe_mul,
      SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow]
  rw [e, ← substTaylorRingHom_apply, map_sum, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_mul, map_prod, substTaylorRingHom_apply, substTaylor_baseField Z ⟨G.coeff d, hG d⟩, MvPowerSeries.algebraMap_apply]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, substTaylorRingHom_apply]
end
end Desingularization.SemistableReduction.AffinoidFrames.OrthonormalFamilies
