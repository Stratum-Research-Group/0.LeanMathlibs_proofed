import Desingularization.SemistableReduction.LevelSubgroups.ContractiveMapsBoundedSeries
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.ContractiveEvaluation
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

def closedUnitBall : Subring P where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, norm_mul] at *; exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq] at *
    exact (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

lemma norm_adjugate_apply_le_one {n : Type} [Fintype n] [DecidableEq n] (L : Matrix n n P)
    (hL : ∀ a b, ‖L a b‖ ≤ 1) (a b : n) : ‖L.adjugate a b‖ ≤ 1 := by
  let L' : Matrix n n (closedUnitBall (P := P)) := fun a b => ⟨L a b, hL a b⟩
  have hL' : L = (closedUnitBall (P := P)).subtype.mapMatrix L' := by ext a b; rfl
  rw [hL', ← RingHom.map_adjugate]
  exact (L'.adjugate a b).2
end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  {O : Subalgebra P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f)

lemma constantCoeff_jacobianDet (σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian σ) = Matrix.det (Matrix.of fun a b => coeff (Finsupp.single b 1) (σ a)) := by
  rw [Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian, RingHom.map_det]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv]
  simp

include hO in
theorem map_X_eq_zero_of_map_eq_zero {ψ : O →+* P} (hψ : IsContractive ψ) (σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hσ : ∀ i, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (σ i))
    (h0 : ∀ i, constantCoeff (σ i) = 0) (hjac : ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian σ)‖ = 1)
    (hσO : ∀ i, σ i ∈ O) (hz : ∀ i, ψ ⟨σ i, hσO i⟩ = 0) (l : Fin j) :
    ψ ⟨X l, (hO _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X l)⟩ = 0 := by
  have : Nonempty (Fin j) := ⟨l⟩
  set a : Fin j → P := fun m => ψ ⟨X m, (hO _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)⟩ with ha
  obtain ⟨l0, hl0⟩ := Finite.exists_max fun m => ‖a m‖
  set r := ‖a l0‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr1 : r < 1 := norm_map_X_lt_one_of_map_algebraMap hO hψ.2 l0
  have hX : ∀ m, ‖a m‖ ≤ r := hl0
  set L : Matrix (Fin j) (Fin j) P := Matrix.of fun a b => coeff (Finsupp.single b 1) (σ a)
  have hLa : ∀ i, ‖(L.mulVec a) i‖ ≤ r ^ 2 := by
    intro i
    have h2 := norm_map_sub_linear_part_le_sq hO hψ hr0 hX ⟨σ i, hσO i⟩
    simp only at h2
    rw [hz i, h0 i, sub_zero, zero_sub, norm_neg] at h2
    have hs : Desingularization.NonarchimedeanAnalysis.supNorm (σ i) ≤ 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (hσ i)
    refine le_trans ?_ ((h2.trans (mul_le_mul_of_nonneg_left hs (sq_nonneg r))).trans (by rw [mul_one]))
    rfl
  have hdet : ‖L.det‖ = 1 := by rw [← hjac, constantCoeff_jacobianDet]
  have hLle : ∀ a b, ‖L a b‖ ≤ 1 := fun a b => hσ a _
  have key : L.det • a = L.adjugate.mulVec (L.mulVec a) := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hbound : ∀ m, ‖a m‖ ≤ r ^ 2 := by
    intro m
    have := congrFun key m
    rw [Pi.smul_apply, smul_eq_mul] at this
    rw [← one_mul ‖a m‖, ← hdet, ← norm_mul, this]
    show ‖∑ i, L.adjugate m i * (L.mulVec a) i‖ ≤ _
    refine norm_sum_le_of_forall_le _ _ (sq_nonneg r) fun i _ => ?_
    rw [norm_mul]
    calc _ ≤ 1 * r ^ 2 := mul_le_mul (norm_adjugate_apply_le_one L hLle _ _) (hLa i) (norm_nonneg _) zero_le_one
      _ = r ^ 2 := one_mul _
  have hr : r = 0 := by
    have := hbound l0
    nlinarith
  have := hX l
  rw [hr] at this
  exact norm_le_zero_iff.1 this
end

end Desingularization.SemistableReduction.AnalyticFrames.ContractiveEvaluation
