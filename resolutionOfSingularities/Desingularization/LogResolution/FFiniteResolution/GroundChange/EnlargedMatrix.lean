import Desingularization.LogResolution.FFiniteResolution.GroundChange.ClosedSubring
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameEnlargementMatrix
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan

section
variable {E : Type u} [Field E] {m M1 : ℕ}

noncomputable def enlargedMatrix (M : Matrix (Fin m) (Fin m) E) (β : Fin m → E) (c : E) : Matrix (Fin (m + 1)) (Fin (m + 1)) E :=
  fun i j => Fin.lastCases (Fin.lastCases c⁻¹ (fun j0 => -(c⁻¹ * ∑ l, β l * M l j0)) j)
    (fun i0 => Fin.lastCases 0 (fun j0 => M i0 j0) j) i

noncomputable def enlargedMatrixInv (N : Matrix (Fin m) (Fin m) E) (β : Fin m → E) (c : E) : Matrix (Fin (m + 1)) (Fin (m + 1)) E :=
  fun i j => Fin.lastCases (Fin.lastCases c (fun j0 => β j0) j) (fun i0 => Fin.lastCases 0 (fun j0 => N i0 j0) j) i

noncomputable def relCoeffAddZeroColumn (a : Matrix (Fin M1) (Fin m) E) : Matrix (Fin M1) (Fin (m + 1)) E :=
  fun r j => Fin.lastCases 0 (fun j0 => a r j0) j

@[simp] lemma enlargedMatrix_castSucc_castSucc (M : Matrix (Fin m) (Fin m) E) (β : Fin m → E) (c : E) (i j : Fin m) :
    enlargedMatrix M β c (Fin.castSucc i) (Fin.castSucc j) = M i j := by simp [enlargedMatrix]
@[simp] lemma enlargedMatrix_castSucc_last (M : Matrix (Fin m) (Fin m) E) (β : Fin m → E) (c : E) (i : Fin m) :
    enlargedMatrix M β c (Fin.castSucc i) (Fin.last m) = 0 := by simp [enlargedMatrix]
@[simp] lemma enlargedMatrix_last_castSucc (M : Matrix (Fin m) (Fin m) E) (β : Fin m → E) (c : E) (j : Fin m) :
    enlargedMatrix M β c (Fin.last m) (Fin.castSucc j) = -(c⁻¹ * ∑ l, β l * M l j) := by simp [enlargedMatrix]
@[simp] lemma enlargedMatrix_last_last (M : Matrix (Fin m) (Fin m) E) (β : Fin m → E) (c : E) :
    enlargedMatrix M β c (Fin.last m) (Fin.last m) = c⁻¹ := by simp [enlargedMatrix]
@[simp] lemma enlargedMatrixInv_castSucc_castSucc (N : Matrix (Fin m) (Fin m) E) (β : Fin m → E) (c : E) (i j : Fin m) :
    enlargedMatrixInv N β c (Fin.castSucc i) (Fin.castSucc j) = N i j := by simp [enlargedMatrixInv]
@[simp] lemma enlargedMatrixInv_castSucc_last (N : Matrix (Fin m) (Fin m) E) (β : Fin m → E) (c : E) (i : Fin m) :
    enlargedMatrixInv N β c (Fin.castSucc i) (Fin.last m) = 0 := by simp [enlargedMatrixInv]
@[simp] lemma enlargedMatrixInv_last_castSucc (N : Matrix (Fin m) (Fin m) E) (β : Fin m → E) (c : E) (j : Fin m) :
    enlargedMatrixInv N β c (Fin.last m) (Fin.castSucc j) = β j := by simp [enlargedMatrixInv]
@[simp] lemma enlargedMatrixInv_last_last (N : Matrix (Fin m) (Fin m) E) (β : Fin m → E) (c : E) :
    enlargedMatrixInv N β c (Fin.last m) (Fin.last m) = c := by simp [enlargedMatrixInv]
@[simp] lemma relCoeffAddZeroColumn_castSucc (a : Matrix (Fin M1) (Fin m) E) (r : Fin M1) (j : Fin m) : relCoeffAddZeroColumn a r (Fin.castSucc j) = a r j := by
  simp [relCoeffAddZeroColumn]
@[simp] lemma relCoeffAddZeroColumn_last (a : Matrix (Fin M1) (Fin m) E) (r : Fin M1) : relCoeffAddZeroColumn a r (Fin.last m) = 0 := by simp [relCoeffAddZeroColumn]

lemma enlargedMatrix_mul_enlargedMatrixInv {M N : Matrix (Fin m) (Fin m) E} (hM : M * N = 1) (β : Fin m → E) {c : E} (hc : c ≠ 0) :
    enlargedMatrix M β c * enlargedMatrixInv N β c = 1 := by
  have hsum : ∀ j0, ∑ k, (∑ l, β l * M l k) * N k j0 = β j0 := by
    intro j0
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ← Matrix.mul_apply, hM, Matrix.one_apply]
    simp
  ext i j
  refine Fin.lastCases ?_ (fun i0 => ?_) i <;> refine Fin.lastCases ?_ (fun j0 => ?_) j
  · simp [Matrix.mul_apply, Fin.sum_univ_castSucc, hc]
  · simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, enlargedMatrix_last_castSucc, enlargedMatrixInv_castSucc_castSucc, enlargedMatrix_last_last, enlargedMatrixInv_last_castSucc, Matrix.one_apply,
      if_neg (Fin.castSucc_lt_last j0).ne']
    simp only [neg_mul, mul_assoc, Finset.sum_neg_distrib, ← Finset.mul_sum, hsum]
    ring
  · simp [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.one_apply]
  · simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, enlargedMatrix_castSucc_castSucc, enlargedMatrixInv_castSucc_castSucc, enlargedMatrix_castSucc_last, enlargedMatrixInv_last_castSucc, zero_mul, add_zero,
      Matrix.one_apply, Fin.castSucc_inj]
    rw [← Matrix.mul_apply, hM, Matrix.one_apply]

end

section
variable {E : Type u} [NormedField E]

lemma rename_frameCoordInl {m M1 m' M1' : ℕ} (e : Fin m ↪ Fin m') (e1 : Fin M1 ↪ Fin M1') (l : Fin m)
    (h0 : ((e l : ℕ) = 0 ↔ (l : ℕ) = 0)) :
    rename (e.sumMap e1) (frameCoordInl (E := E) (M1 := M1) l) = frameCoordInl (M1 := M1') (e l) := by
  unfold frameCoordInl
  by_cases hl : (l : ℕ) = 0
  · rw [if_pos hl, if_pos (h0.2 hl), map_one]
  · rw [if_neg hl, if_neg (fun h => hl (h0.1 h)), rename_X]
    rfl

lemma frameLinearForms_enlargedMatrix_inl_castSucc {m M1 : ℕ} (M : Matrix (Fin m) (Fin m) E) (a : Matrix (Fin M1) (Fin m) E) (β : Fin m → E) (c : E)
    (hinv : (enlargedMatrix M β c)⁻¹ = enlargedMatrixInv M⁻¹ β c) (l : Fin m) :
    frameLinearForms (enlargedMatrix M β c) (relCoeffAddZeroColumn a) (Sum.inl (Fin.castSucc l)) =
      rename ((Fin.castSuccEmb : Fin m ↪ Fin (m + 1)).sumMap (Function.Embedding.refl (Fin M1))) (frameLinearForms M a (Sum.inl l)) := by
  simp only [frameLinearForms, Sum.elim_inl, hinv, Fin.sum_univ_castSucc, enlargedMatrixInv_castSucc_castSucc, enlargedMatrixInv_castSucc_last, map_zero, zero_mul, add_zero,
    map_sum, map_mul, rename_C]
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [rename_frameCoordInl _ _ _ (by simp)]
  rfl

lemma frameLinearForms_enlargedMatrix_sumMap {m M1 : ℕ} (M : Matrix (Fin m) (Fin m) E) (a : Matrix (Fin M1) (Fin m) E) (β : Fin m → E) (c : E)
    (hinv : (enlargedMatrix M β c)⁻¹ = enlargedMatrixInv M⁻¹ β c) (i : Fin m ⊕ Fin M1) :
    frameLinearForms (enlargedMatrix M β c) (relCoeffAddZeroColumn a) (Sum.map (Fin.castSuccEmb : Fin m ↪ Fin (m + 1)) (Function.Embedding.refl (Fin M1)) i) =
      rename ((Fin.castSuccEmb : Fin m ↪ Fin (m + 1)).sumMap (Function.Embedding.refl (Fin M1))) (frameLinearForms M a i) := by
  rcases i with l | r
  · exact frameLinearForms_enlargedMatrix_inl_castSucc M a β c hinv l
  · change X (Sum.inr r) + ∑ l', C (relCoeffAddZeroColumn a r l') * frameLinearForms (enlargedMatrix M β c) (relCoeffAddZeroColumn a) (Sum.inl l') =
      rename _ (X (Sum.inr r) + ∑ l, C (a r l) * frameLinearForms M a (Sum.inl l))
    rw [Fin.sum_univ_castSucc, relCoeffAddZeroColumn_last, map_zero, zero_mul, add_zero, map_add, rename_X, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [relCoeffAddZeroColumn_castSucc, frameLinearForms_enlargedMatrix_inl_castSucc M a β c hinv l, map_mul, rename_C]

end

section
variable {p : ℕ} {E Pf κ : Type u} [NormedField E] [IsUltrametricDist E] [NormedField Pf] [IsUltrametricDist Pf]
  [Field κ]

lemma norm_le_norm_sum_lastCases {m : ℕ} (ι : E →+* Pf) (hι : ∀ y, ‖ι y‖ = ‖y‖) (x : Fin m → Pf)
    (hon : ∀ b : Fin m → E, ∀ l, ‖b l‖ ≤ ‖∑ l', ι (b l') * x l'‖) (y : Pf) (β : Fin m → E)
    (hβ : ∀ γ : Fin m → E, ‖y - ∑ l, ι (β l) * x l‖ ≤ ‖y - ∑ l, ι (γ l) * x l‖) (c : E) (hc0 : c ≠ 0)
    (hcn : ‖c‖ = ‖y - ∑ l, ι (β l) * x l‖) (b : Fin (m + 1) → E) (l : Fin (m + 1)) :
    ‖b l‖ ≤ ‖∑ l', ι (b l') * Fin.lastCases ((y - ∑ l, ι (β l) * x l) * ι c⁻¹) x l'‖ := by
  have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc0
  have hxn : ‖(y - ∑ l, ι (β l) * x l) * ι c⁻¹‖ = 1 := by
    rw [norm_mul, hι, norm_inv, ← hcn]; field_simp
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
  have h1 : ‖b (Fin.last m)‖ ≤ ‖∑ l0, ι (b (Fin.castSucc l0)) * x l0 +
      ι (b (Fin.last m)) * ((y - ∑ l, ι (β l) * x l) * ι c⁻¹)‖ := by
    by_cases hb : b (Fin.last m) = 0
    · rw [hb, norm_zero]; exact norm_nonneg _
    have hγ : ∑ l, ι (β l - c * (b (Fin.last m))⁻¹ * b (Fin.castSucc l)) * x l =
        ∑ l, ι (β l) * x l - ι (c * (b (Fin.last m))⁻¹) * ∑ l0, ι (b (Fin.castSucc l0)) * x l0 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_sub, map_mul, map_mul]; ring
    have hu : ι (b (Fin.last m)) * ι c⁻¹ * ι (c * (b (Fin.last m))⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, show b (Fin.last m) * c⁻¹ * (c * (b (Fin.last m))⁻¹) = 1 by field_simp, map_one]
    have hS : ∑ l0, ι (b (Fin.castSucc l0)) * x l0 + ι (b (Fin.last m)) * ((y - ∑ l, ι (β l) * x l) * ι c⁻¹) =
        ι (b (Fin.last m)) * ι c⁻¹ *
          (y - ∑ l, ι (β l - c * (b (Fin.last m))⁻¹ * b (Fin.castSucc l)) * x l) := by
      rw [hγ]
      linear_combination (-(∑ l0, ι (b (Fin.castSucc l0)) * x l0)) * hu
    rw [hS, norm_mul, norm_mul, hι, hι, norm_inv]
    have := hβ fun l => β l - c * (b (Fin.last m))⁻¹ * b (Fin.castSucc l)
    rw [← hcn] at this
    calc ‖b (Fin.last m)‖ = ‖b (Fin.last m)‖ * ‖c‖⁻¹ * ‖c‖ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  have h2 : ‖∑ l0, ι (b (Fin.castSucc l0)) * x l0‖ ≤ ‖∑ l0, ι (b (Fin.castSucc l0)) * x l0 +
      ι (b (Fin.last m)) * ((y - ∑ l, ι (β l) * x l) * ι c⁻¹)‖ := by
    have : ∑ l0, ι (b (Fin.castSucc l0)) * x l0 = (∑ l0, ι (b (Fin.castSucc l0)) * x l0 +
        ι (b (Fin.last m)) * ((y - ∑ l, ι (β l) * x l) * ι c⁻¹)) +
        -(ι (b (Fin.last m)) * ((y - ∑ l, ι (β l) * x l) * ι c⁻¹)) := by ring
    conv_lhs => rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl ?_)
    rw [norm_neg, norm_mul, hxn, mul_one, hι]
    exact h1
  refine Fin.lastCases ?_ (fun l0 => ?_) l
  · exact h1
  · exact (hon (fun l => b (Fin.castSucc l)) l0).trans h2

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameEnlargementMatrix
