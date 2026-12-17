import Desingularization.LogResolution.AdditivePolynomials.IntegralCoefficientSubring
universe u
namespace Desingularization.LogResolution.AnalyticFrames.HasseTaylorTransport
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j)

def frameMatrix : Matrix (Fin U.M) (Fin U.M) U.K' := fun a l => ⟨U.A a l, U.A_mem a l⟩

def basisElement (m : Fin U.M) : U.AA := ⟨η (U.h m), U.hL _⟩

lemma frameAffinoid_eq_sum (a : Fin U.M) : frameAffinoid U a = ∑ m, subfieldToAffinoid U (frameMatrix U a m) * basisElement U m := by
  apply Subtype.ext
  simp only [frameAffinoid, U.x_eq a, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, coe_subfieldToAffinoid, frameMatrix, basisElement]

lemma det_frameMatrix_ne_zero : (frameMatrix U).det ≠ 0 := by
  have hT : (frameMatrix U).BlockTriangular OrderDual.toDual := by
    intro i l hil
    exact Subtype.ext (U.tri i l hil)
  rw [Matrix.det_of_lowerTriangular _ hT, Finset.prod_ne_zero_iff]
  intro a _ h0
  exact (U.diag a).2 (congrArg Subtype.val h0)

lemma basisElement_eq_sum (m : Fin U.M) : basisElement U m = ∑ l, subfieldToAffinoid U ((frameMatrix U)⁻¹ m l) * frameAffinoid U l := by
  have hinv : (frameMatrix U)⁻¹ * frameMatrix U = 1 := Matrix.nonsing_inv_mul _ (Ne.isUnit (det_frameMatrix_ne_zero U))
  apply Subtype.ext
  simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, coe_subfieldToAffinoid]
  simp only [frameAffinoid, U.x_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 : ∀ k : Fin U.M, ∑ l, (((frameMatrix U)⁻¹ m l : U.K') : P) * (U.A l k * η (U.h k)) =
      ((((frameMatrix U)⁻¹ * frameMatrix U) m k : U.K') : P) * η (U.h k) := by
    intro k
    rw [Matrix.mul_apply, ← Subfield.coe_subtype, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul]; simp only [Subfield.coe_subtype, frameMatrix]; ring
  simp only [h1, hinv, Matrix.one_apply]
  rw [Finset.sum_eq_single m (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp [basisElement]

lemma coeffs_eq_zero_of_sum_basisElement_eq_zero {D : Fin U.M → U.O} (h : ∑ m, U.jO (D m) * U.jA (basisElement U m) = 0) : D = 0 := by
  set B := (frameMatrix U)⁻¹
  have hinv : B * frameMatrix U = 1 := Matrix.nonsing_inv_mul _ (Ne.isUnit (det_frameMatrix_ne_zero U))
  have h2 : ∑ l, U.jO (∑ m, D m * U.taylor (B m l)) * U.jA (frameAffinoid U l) = 0 := by
    rw [← h]
    simp only [basisElement_eq_sum U, map_sum, map_mul, ofAdjoinRange_subfieldToAffinoid, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have hz : ∀ l, ∑ m, D m * U.taylor (B m l) = 0 := by
    have := (U.orthO U.M (frameAffinoid U) (fun a => (U.aff.1 a).2) (fun c hc a => U.orth c hc a)
      (fun l => ∑ m, D m * U.taylor (B m l)) 0 le_rfl).1 (by rw [h2, norm_zero])
    intro l
    have hs := le_antisymm (this l) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)
    exact Subtype.ext (by simpa using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero (hasBoundedCoeffs_coe_boundedSeries U _) hs)
  funext k
  have e : D k = ∑ l, (∑ m, D m * U.taylor (B m l)) * U.taylor (frameMatrix U l k) := by
    simp only [Finset.sum_mul, mul_assoc, ← map_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ← map_sum]
    have : ∀ m, ∑ l, B m l * frameMatrix U l k = (1 : Matrix (Fin U.M) (Fin U.M) U.K') m k := by
      intro m; rw [← hinv, Matrix.mul_apply]
    simp only [this, Matrix.one_apply]
    rw [Finset.sum_eq_single k (fun b _ hb => by simp [hb]) (by simp)]
    simp
  rw [e]; simp [hz]

variable (H : U.OO ≃+* U.OO)
  (hT : ∀ a : U.K', ∃ c : U.O, U.jO c = H (U.jO (U.taylor a)) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = ‖(a : P)‖)
  {h : P ≃ₐ[k] P} {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}

lemma sum_mul_taylor_frameMatrix_eq_transportedTaylor (hact : U.IsInducedAction h H σ) (Θ : Matrix (Fin U.M) (Fin U.M) U.O)
    (hΘ : ∀ a, H (U.jA (frameAffinoid U a)) = ∑ l, U.jO (Θ a l) * U.jA (frameAffinoid U l)) (a m : Fin U.M) :
    ∑ l, Θ a l * U.taylor (frameMatrix U l m) = transportedTaylor U H hT (frameMatrix U a m) := by
  have hfix : ∀ m, H (U.jA (basisElement U m)) = U.jA (basisElement U m) := fun m => hact.2.1 (U.h m)
  have h1 : H (U.jA (frameAffinoid U a)) = ∑ m, U.jO (transportedTaylor U H hT (frameMatrix U a m)) * U.jA (basisElement U m) := by
    rw [frameAffinoid_eq_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, map_mul, ofAdjoinRange_subfieldToAffinoid, hfix, ofBoundedSeries_transportedTaylor]
  have h2 : H (U.jA (frameAffinoid U a)) = ∑ m, U.jO (∑ l, Θ a l * U.taylor (frameMatrix U l m)) * U.jA (basisElement U m) := by
    rw [hΘ]
    simp only [frameAffinoid_eq_sum U, map_sum, map_mul, ofAdjoinRange_subfieldToAffinoid, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have hD := coeffs_eq_zero_of_sum_basisElement_eq_zero U (D := fun m => transportedTaylor U H hT (frameMatrix U a m) - ∑ l, Θ a l * U.taylor (frameMatrix U l m))
    (by simp only [map_sub, sub_mul, Finset.sum_sub_distrib, ← h1, ← h2, sub_self])
  have := congrFun hD m
  simp only [Pi.zero_apply, sub_eq_zero] at this
  exact this.symm

end

end Desingularization.LogResolution.AnalyticFrames.HasseTaylorTransport
