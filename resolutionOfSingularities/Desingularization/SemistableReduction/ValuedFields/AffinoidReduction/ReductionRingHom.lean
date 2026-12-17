import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.WeightedAlgebra
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.NormLowerBound
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.OrthonormalReduction
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.LayerInduction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics.MaximalImmediateExtension

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {m : ℕ}

noncomputable def reductionRingHom (m : ℕ) (Q : Type u) [NormedField Q] [IsUltrametricDist Q] :
    SeriesComposition.integralSubring m Q →+* MvPowerSeries (Fin m) (residue Q) where
  toFun F := reduction (F : series m Q)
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

theorem reductionHom_apply (F : SeriesComposition.integralSubring m Q) : reductionRingHom m Q F = reduction (F : series m Q) := rfl

theorem map_aeval {s : ℕ} (T : Fin s → series m Q) (hT : ∀ l, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (T l))
    (G : MvPolynomial (Fin s) Q) (hG : ∀ d, ‖G.coeff d‖ ≤ 1) (Gb : MvPolynomial (Fin s) (residue Q))
    (hGb : ∀ d, Gb.coeff d = residuePolynomial (G.coeff d)) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (MvPolynomial.aeval T G) ∧
      reduction (MvPolynomial.aeval T G) = MvPolynomial.aeval (fun l => reduction (T l)) Gb := by
  classical
  let c' : (Fin s →₀ ℕ) → SeriesComposition.integralSubring m Q := fun d => ⟨C (G.coeff d), fun I => by
      rw [coeff_C]; split_ifs
      · exact hG d
      · simp⟩
  let T' : Fin s → SeriesComposition.integralSubring m Q := fun l => ⟨T l, hT l⟩
  let E' : SeriesComposition.integralSubring m Q := ∑ d ∈ G.support, c' d * ∏ i ∈ d.support, T' i ^ d i
  have hE : (E' : series m Q) = MvPolynomial.aeval T G := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    simp only [E', c', T', AddSubmonoidClass.coe_finsetSum, Subring.coe_mul,
      SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow, MvPowerSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
  refine ⟨hE ▸ E'.2, ?_⟩
  rw [← hE, ← reductionHom_apply, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  simp only [E', map_sum, map_mul, map_prod, map_pow]
  rw [Finset.sum_subset (s₁ := Gb.support) (s₂ := G.support)]
  · refine Finset.sum_congr rfl fun d _ => ?_
    congr 1
    · rw [reductionHom_apply, reduction_C (hG d), hGb, MvPowerSeries.algebraMap_apply]; rfl
  · intro d hd
    rw [MvPolynomial.mem_support_iff] at hd ⊢
    intro h0; apply hd; rw [hGb, h0, residue_zero]
  · intro d _ hd
    rw [MvPolynomial.notMem_support_iff] at hd
    rw [hd, map_zero, zero_mul]
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : ChartPredatum p ι t j} {hj : j ≤ n} {w₀ : Fin j → series j P}
  {E : FieldExtensionData k P} {L : FieldTower S₀ hj w₀ E} {Y : TowerLayer L}

theorem eval_eq (Z : Y.BaseHull) {s : ℕ} (y : Fin s → E.Q) (hy : ∀ l, y l ∈ L.KK)
    (G : MvPolynomial (Fin s) E.Q) (hG : ∀ d, G.coeff d ∈ L.K') (h : MvPolynomial.eval y G ∈ L.KK) :
    theta Z ⟨_, h⟩ = MvPolynomial.aeval (fun l => theta Z ⟨y l, hy l⟩) G := by
  classical
  have e : (⟨_, h⟩ : L.KK) = ∑ d ∈ G.support, (⟨G.coeff d, L.le₂ (hG d)⟩ : L.KK) *
      ∏ i ∈ d.support, (⟨y i, hy i⟩ : L.KK) ^ d i := by
    apply Subtype.ext
    simp only [MvPolynomial.eval_eq, AddSubmonoidClass.coe_finsetSum, Subfield.coe_mul,
      SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow]
  rw [e, ← thetaHom_apply, map_sum, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_mul, map_prod, thetaHom_apply, theta_mem_baseField Z ⟨G.coeff d, hG d⟩, MvPowerSeries.algebraMap_apply]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, thetaHom_apply]
end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.LayerInduction
