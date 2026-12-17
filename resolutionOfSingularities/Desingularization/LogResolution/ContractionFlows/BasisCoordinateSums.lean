import Desingularization.LogResolution.ContractionFlows.CompositumSubfield
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.DoubleTaylorSubstitution

lemma sum_mul_apply_mul_eq_sum_mul_sum {Q : Type u} [Field Q] (S : Subfield Q) {m : ℕ} (A B : Matrix (Fin m) (Fin m) S)
    (v : Fin m → Q) (a : Fin m) :
    ∑ l, (((A * B) a l : S) : Q) * v l = ∑ b, ((A a b : S) : Q) * ∑ l, ((B b l : S) : Q) * v l := by
  simp only [Matrix.mul_apply]
  push_cast
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y}

theorem exists_coords_basis_eq_sum_mul (Z : FlowStartData W) (F : OrthonormalFlagFrame Y.T.toUltrametricSetting) (Δ : FrobeniusFiniteFrameDatum F)
    (M' : Matrix (Fin Δ.Fr.m) (Fin Δ.Fr.m) Z.Kb) (hMu : IsUnit M'.det)
    (hMW : WoundFrames.IsFrameDistLE M' (Δ.Fr.M.map (embeddingHom Z)) 1)
    (halg : ∀ a l, IsAlgebraic (compositumClosure Z) ((M' a l : Z.Kb) : Z.E.Q)) :
    ∃ (x : Fin Δ.Fr.m → Z.N) (V : Matrix (Fin Δ.Fr.m) (Fin Δ.Fr.m) Z.Kb), (∀ a b, ‖V a b‖ ≤ 1) ∧
      (∀ a, ‖x a‖ ≤ 1 ∧ ∃ x' : Z.E.Q, ‖x' - x a‖ < 1 ∧ IsAlgebraic (compositumSubfield Z) x') ∧
      ∀ b, Z.E.i (F.x (Fin.cast Δ.em b)) = ∑ a, ((V b a : Z.Kb) : Z.E.Q) * x a := by
  classical
  have : IsAlgClosed Z.E.Q := Z.E.big.ac
  set A' := Δ.Fr.M.map (embeddingHom Z) with hA'
  have hAu : IsUnit A'.det := isUnit_det_of_lowerTriangular A' (fun a => by
      show embeddingHom Z (Δ.Fr.M a a) ≠ 0
      exact (map_ne_zero _).2 (Δ.Fr.diag a).2) (fun a l h => by
      show embeddingHom Z (Δ.Fr.M a l) = 0
      rw [Δ.Fr.tri a l h, map_zero])
  let hv : Fin Δ.Fr.m → Z.E.Q := fun l => Z.E.i (η (F.h (Fin.cast Δ.em l)))
  have hvN : ∀ l, hv l ∈ Z.N := fun l => embedding_mem_ambientField Z (Y.T.L_le _)
  let ix : Fin Δ.Fr.m → Z.E.Q := fun b => Z.E.i (F.x (Fin.cast Δ.em b))
  have hix : ∀ b, ix b = ∑ l, ((A' b l : Z.Kb) : Z.E.Q) * hv l := by
    intro b
    show Z.E.i (F.x (Fin.cast Δ.em b)) = _
    rw [F.x_eq, map_sum]
    refine (Fintype.sum_equiv (finCongr Δ.em.symm) _ _ fun l => ?_)
    simp only [hA', Matrix.map_apply, coe_embeddingHom, map_mul, hv]
    congr 2
    rw [Δ.M_eq]; simp
  let xq : Fin Δ.Fr.m → Z.E.Q := fun a => ∑ l, ((M' a l : Z.Kb) : Z.E.Q) * hv l
  have hxN : ∀ a, xq a ∈ Z.N := fun a =>
    Z.N.sum_mem fun l _ => Z.N.mul_mem (Z.Kb_le (M' a l).2) (hvN l)
  have hxU : ∀ a, xq a = ∑ b, (((M' * A'⁻¹) a b : Z.Kb) : Z.E.Q) * ix b := by
    intro a
    have e := sum_mul_apply_mul_eq_sum_mul_sum Z.Kb (M' * A'⁻¹) A' hv a
    rw [Matrix.nonsing_inv_mul_cancel_right _ _ hAu] at e
    show ∑ l, ((M' a l : Z.Kb) : Z.E.Q) * hv l = _
    rw [e]; simp only [hix]
  have hxV : ∀ b, ix b = ∑ a, (((A' * M'⁻¹) b a : Z.Kb) : Z.E.Q) * xq a := by
    intro b
    have e := sum_mul_apply_mul_eq_sum_mul_sum Z.Kb (A' * M'⁻¹) M' hv b
    rw [Matrix.nonsing_inv_mul_cancel_right _ _ hMu] at e
    rw [hix b, e]
  refine ⟨fun a => ⟨xq a, hxN a⟩, A' * M'⁻¹, fun a b => (hMW a b).2, fun a => ⟨?_, ?_⟩, fun b => hxV b⟩
  · show ‖xq a‖ ≤ 1
    rw [hxU a]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun b _ => ?_
    rw [norm_mul]
    have h1 : ‖(((M' * A'⁻¹) a b : Z.Kb) : Z.E.Q)‖ ≤ 1 := (hMW a b).1
    have h2 : ‖ix b‖ ≤ 1 := by
      show ‖Z.E.i (F.x (Fin.cast Δ.em b))‖ ≤ 1
      rw [Z.E.iso]; exact F.x_le _
    exact mul_le_one₀ h1 (norm_nonneg _) h2
  · let S := (algebraicClosure (compositumClosure Z) Z.E.Q).toSubfield
    have hS : ∀ w ∈ compositumClosure Z, w ∈ S := fun w hw =>
      mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨w, hw⟩ : compositumClosure Z))
    have hxS : xq a ∈ S := S.sum_mem fun l _ => S.mul_mem (mem_algebraicClosure_iff.2 (halg a l))
      (hS _ (Subfield.le_topologicalClosure _ (embedding_eta_mem_compositumSubfield Z _)))
    have hxa : IsAlgebraic (compositumSubfield Z).topologicalClosure (xq a) := mem_algebraicClosure_iff.1 hxS
    obtain ⟨w, hw, hwd⟩ := exists_isAlgebraic_norm_sub_lt_of_isAlgebraic_closure (compositumSubfield Z) (xq a) hxa one_pos
    exact ⟨w, hwd, hw⟩

end

end Desingularization.LogResolution.ArtinSchreierFlows.DoubleTaylorSubstitution
