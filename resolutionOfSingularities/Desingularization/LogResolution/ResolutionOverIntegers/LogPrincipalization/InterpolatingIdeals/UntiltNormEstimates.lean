import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.InterpolatingIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.JacobianDeterminantComposition
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianNormBound
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.UntiltNormJacobian
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization MvPowerSeries
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (V : PerfectCompleteValuation p O)

theorem untiltNorm_neg {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (x : WittVector p O) : untiltNorm V ξ (-x) = untiltNorm V ξ x := by
  obtain ⟨-, hmul, -, -, -, -, -, -, -, hunit, -⟩ := ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  rw [show -x = (-1) * x by ring, hmul, hunit _ isUnit_one.neg, one_mul]

theorem untiltNorm_one_add_of_lt_one {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (x : WittVector p O) (hx : untiltNorm V ξ x < 1) :
    untiltNorm V ξ (1 + x) = 1 := by
  obtain ⟨-, -, hadd, -, -, hle1, -, -, -, hunit, -⟩ := ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  apply le_antisymm (hle1 _)
  have h1 : untiltNorm V ξ (1 : WittVector p O) = 1 := hunit _ isUnit_one
  have key := hadd (1 + x) (-x)
  rw [show 1 + x + -x = (1 : WittVector p O) by ring, h1, untiltNorm_neg V hξ] at key
  by_contra hlt
  push Not at hlt
  exact absurd key (not_le.mpr (max_lt hlt hx))

theorem untiltNorm_sum_le {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {ι : Type*} (s : Finset ι) (f : ι → WittVector p O)
    (r : NNReal) (hf : ∀ i ∈ s, untiltNorm V ξ (f i) ≤ r) : untiltNorm V ξ (∑ i ∈ s, f i) ≤ r := by
  classical
  obtain ⟨-, -, hadd, -, hzero, -, -, -, -, -, -⟩ := ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, (hzero 0).2 (zero_mem _)]; exact (zero_le : (0 : NNReal) ≤ r)
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    exact (hadd _ _).trans (max_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem untiltNorm_jacobianDet_eq_of_congr {n : ℕ} {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (E E' : Fin n → MvPowerSeries (Fin n) (WittVector p O))
    (N N' k z H G : Fin n → WittVector p O) (v0 : WittVector p O) (π₀ : O) (hv : IsUnit v0) (hπ : V.v π₀ < 1)
    (h1 : ∀ i l, N' i * coeff (Finsupp.single l 1) (E' i) -
      (N i * coeff (Finsupp.single l 1) (E i) + G l * k i) ∈ Ideal.span {ξ})
    (h2 : ∀ i, N' i - N i ∈ Ideal.span {ξ})
    (h3 : ∀ l, v0 * G l + WittVector.teichmuller p π₀ * ∑ m, H m * coeff (Finsupp.single l 1) (E m) ∈ Ideal.span {ξ})
    (h4 : ∀ i, k i - N i * z i ∈ Ideal.span {ξ})
    (h5 : ∀ i, N i ∉ Ideal.span {ξ}) :
    untiltNorm V ξ (jacobianDet E') = untiltNorm V ξ (jacobianDet E) := by
  classical
  obtain ⟨hTm, hmul, -, -, -, hle1, hcong, -, -, hunit, -⟩ := ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  have : IsDomain (WittVector p O ⧸ Ideal.span {ξ}) := (ChartDistanceProperties.untiltFieldIsValued V ξ hξ).2.1
  set q := Ideal.Quotient.mk (Ideal.span {ξ})
  have hq : ∀ {x y : WittVector p O}, x - y ∈ Ideal.span {ξ} → q x = q y := fun h => Ideal.Quotient.eq.mpr h
  obtain ⟨u0, rfl⟩ := hv
  set w : Fin n → WittVector p O := fun m => -((↑u0⁻¹ : WittVector p O) * WittVector.teichmuller p π₀ * H m)
  set Mq : Matrix (Fin n) (Fin n) (WittVector p O ⧸ Ideal.span {ξ}) :=
    Matrix.of fun i l => q (coeff (Finsupp.single l 1) (E i))
  set Mq' : Matrix (Fin n) (Fin n) (WittVector p O ⧸ Ideal.span {ξ}) :=
    Matrix.of fun i l => q (coeff (Finsupp.single l 1) (E' i))
  have hG : ∀ l, q (G l) = ∑ m, q (w m) * Mq m l := by
    intro l
    have e : q ((↑u0⁻¹ : WittVector p O) * (↑u0 * G l + WittVector.teichmuller p π₀ *
        ∑ m, H m * coeff (Finsupp.single l 1) (E m))) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_left _ _ (h3 l))
    have e2 : (↑u0⁻¹ : WittVector p O) * (↑u0 * G l + WittVector.teichmuller p π₀ *
        ∑ m, H m * coeff (Finsupp.single l 1) (E m)) = G l - ∑ m, w m * coeff (Finsupp.single l 1) (E m) := by
      rw [mul_add, ← mul_assoc, Units.inv_mul, one_mul, Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg,
        ← Finset.sum_neg_distrib]
      congr 1; refine Finset.sum_congr rfl fun m _ => ?_; simp only [w]; ring
    rw [e2, map_sub, sub_eq_zero, map_sum] at e
    rw [e]; refine Finset.sum_congr rfl fun m _ => ?_; rw [map_mul]; rfl
  have hent : ∀ i l, Mq' i l = Mq i l + q (z i) * ∑ m, q (w m) * Mq m l := by
    intro i l
    have e1 := hq (h1 i l); rw [map_add, map_mul, map_mul, map_mul, hq (h2 i), hq (h4 i), map_mul, hG l] at e1
    have hN : q (N i) ≠ 0 := fun h => h5 i (Ideal.Quotient.eq_zero_iff_mem.mp h)
    apply mul_left_cancel₀ hN
    show q (N i) * q (coeff (Finsupp.single l 1) (E' i)) = _
    rw [e1]; simp only [Mq, Matrix.of_apply]; ring
  have hmat : Mq' = (1 + Matrix.replicateCol Unit (fun i => q (z i)) * Matrix.replicateRow Unit (fun m => q (w m))) * Mq := by
    ext i l
    rw [hent, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply]
    ring
  have hdet : ∀ F : Fin n → MvPowerSeries (Fin n) (WittVector p O),
      q (jacobianDet F) = (Matrix.of fun i l => q (coeff (Finsupp.single l 1) (F i))).det := by
    intro F
    unfold jacobianDet
    rw [RingHom.map_det]; congr 1
  have hfin : q (jacobianDet E') = q ((1 + ∑ m, w m * z m) * jacobianDet E) := by
    rw [hdet E', map_mul, hdet E]
    show Mq'.det = _
    rw [hmat, Matrix.det_mul, Matrix.det_one_add_replicateCol_mul_replicateRow]
    simp [dotProduct, map_sum, Mq]
  rw [hcong _ _ (Ideal.Quotient.eq.mp hfin), hmul]
  rw [untiltNorm_one_add_of_lt_one V hξ, one_mul]
  refine lt_of_le_of_lt (untiltNorm_sum_le V hξ _ _ (V.v π₀) fun m _ => ?_) hπ
  rw [hmul, untiltNorm_neg V hξ, hmul, hmul, hunit _ (Units.isUnit _), hTm, one_mul]
  calc V.v π₀ * untiltNorm V ξ (H m) * untiltNorm V ξ (z m) ≤ V.v π₀ * 1 * 1 :=
        mul_le_mul' (mul_le_mul' le_rfl (hle1 _)) (hle1 _)
    _ = V.v π₀ := by ring

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.UntiltNormJacobian
