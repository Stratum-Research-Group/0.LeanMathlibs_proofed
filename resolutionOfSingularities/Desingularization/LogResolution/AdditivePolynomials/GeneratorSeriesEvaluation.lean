import Desingularization.LogResolution.AdditivePolynomials.WeightedSpace
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.WoundSpanEvaluation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ThickLocalUniformization

namespace GeneratorSeriesEvaluation
section
variable {p : ℕ} {E Pf κ : Type u} [NormedField E] [IsUltrametricDist E] [NormedField Pf] [IsUltrametricDist Pf]
  [CompleteSpace Pf] [Field κ]

lemma isRestricted_map (ι : E →+* Pf) (hι : ∀ y, ‖ι y‖ = ‖y‖) {σ : Type} {G : MvPowerSeries σ E} (hG : Desingularization.NonarchimedeanAnalysis.IsRestricted G) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (MvPowerSeries.map ι G) := by
  intro δ hδ
  refine (hG δ hδ).subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq, coeff_map, hι] at hI ⊢
  exact hI

variable (ι : E →+* Pf) (hι : ∀ y, ‖ι y‖ = ‖y‖) {m : ℕ} (x : Fin m → Pf) (hx : ∀ l, ‖x l‖ ≤ 1)
include hι hx

lemma evalMap_add {G H : MvPowerSeries (Fin m) E} (hG : Desingularization.NonarchimedeanAnalysis.IsRestricted G) (hH : Desingularization.NonarchimedeanAnalysis.IsRestricted H) :
    evalMap ι x (G + H) = evalMap ι x G + evalMap ι x H := by
  unfold evalMap; rw [map_add]
  exact Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_add hx (isRestricted_map ι hι hG) (isRestricted_map ι hι hH)

lemma evalMap_mul {G H : MvPowerSeries (Fin m) E} (hG : Desingularization.NonarchimedeanAnalysis.IsRestricted G) (hH : Desingularization.NonarchimedeanAnalysis.IsRestricted H) :
    evalMap ι x (G * H) = evalMap ι x G * evalMap ι x H := by
  unfold evalMap; rw [map_mul]
  exact Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_mul hx (isRestricted_map ι hι hG) (isRestricted_map ι hι hH)

lemma evalMap_sub {G H : MvPowerSeries (Fin m) E} (hG : Desingularization.NonarchimedeanAnalysis.IsRestricted G) (hH : Desingularization.NonarchimedeanAnalysis.IsRestricted H) :
    evalMap ι x (G - H) = evalMap ι x G - evalMap ι x H := by
  unfold evalMap; rw [map_sub]
  exact Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_sub hx (isRestricted_map ι hι hG) (isRestricted_map ι hι hH)

omit hι hx in
lemma evalMap_C (c : E) : evalMap ι x (C c) = ι c := by
  unfold evalMap; rw [map_C]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C x (ι c)

lemma evalMap_sum {β : Type*} (s : Finset β) (f : β → MvPowerSeries (Fin m) E) (hf : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.IsRestricted (f i)) :
    evalMap ι x (∑ i ∈ s, f i) = ∑ i ∈ s, evalMap ι x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; unfold evalMap; rw [map_zero]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero x
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb,
      evalMap_add ι hι x hx (hf b (Finset.mem_insert_self _ _))
        (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_sum _ _ fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma norm_evalMap_le {G : MvPowerSeries (Fin m) E} {B : ℝ} (hB : 0 ≤ B) (h : ∀ I, ‖coeff I G‖ ≤ B) : ‖evalMap ι x G‖ ≤ B := by
  unfold evalMap
  exact Desingularization.LogResolution.AnalyticFrames.AffinoidGeneration.norm_evalTsum_le hx hB fun I => by rw [coeff_map, hι]; exact h I

end
end GeneratorSeriesEvaluation

namespace GeneratorSeriesEvaluation
section
variable {p : ℕ} {E Pf κ : Type u} [NormedField E] [IsUltrametricDist E] [NormedField Pf] [IsUltrametricDist Pf]
  [CompleteSpace Pf] [Field κ] (F : FFiniteGroundFrame p E κ)

lemma memWeightedSpace_groundTaylorHom (c : κ) : WeightedEvaluation.WeightedSpace.MemWeightedSpace 1 (1 / 2) (F.alT c) :=
  (WeightedEvaluation.WeightedSpace.memWeightedTate_iff_memWeightedSpace 1 (1 / 2) _).1 (F.alT_in 1 (1 / 2) le_rfl (by norm_num) (by norm_num) (by simpa using F.ρ_lt) c)

lemma memWeightedSpace_generatorSeries (q : Fin F.m ⊕ Fin F.M1) : WeightedEvaluation.WeightedSpace.MemWeightedSpace 1 (1 / 2) (generatorSeries F.M F.a q) :=
  Desingularization.LogResolution.AnalyticFrames.WoundSpanEvaluation.WeightedEvaluation.WeightedSpace.memWeightedSpace_generatorSeries zero_le_one (by norm_num) _ _ q

lemma memWeightedSpace_eval₂_generatorSeries (P : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) :
    WeightedEvaluation.WeightedSpace.MemWeightedSpace 1 (1 / 2) (MvPolynomial.eval₂ F.alT (generatorSeries F.M F.a) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.eval₂_C]; exact memWeightedSpace_groundTaylorHom F c
  | add P Q hP hQ => rw [MvPolynomial.eval₂_add]; exact hP.add zero_le_one (by norm_num) hQ
  | mul_X P q hP =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    exact hP.mul zero_le_one (by norm_num) (memWeightedSpace_generatorSeries F q)

omit [CompleteSpace Pf] in
lemma isRestricted_setYZero {f : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E} (hf : WeightedEvaluation.WeightedSpace.MemWeightedSpace 1 (1 / 2) f) : Desingularization.NonarchimedeanAnalysis.IsRestricted (setYZero f) :=
  WeightedEvaluation.WeightedSpace.isRestricted_setYZero_of_memWeightedSpace le_rfl hf

omit [IsUltrametricDist E] in
lemma setYZero_zero {m M1 : ℕ} : setYZero (0 : MvPowerSeries (Fin m ⊕ Fin M1) E) = 0 := by
  ext J; rfl

omit [IsUltrametricDist E] in
lemma setYZero_C {m M1 : ℕ} (c : E) : setYZero (C c : MvPowerSeries (Fin m ⊕ Fin M1) E) = C c := by
  classical
  ext J
  rw [WeightedEvaluation.WeightedSpace.coeff_setYZero, coeff_C, coeff_C]
  by_cases hJ : J = 0
  · subst hJ; simp [WeightedEvaluation.WeightedSpace.inlExponent]
  · have : WeightedEvaluation.WeightedSpace.inlExponent (M1 := M1) J ≠ 0 := fun h =>
      hJ (WeightedEvaluation.WeightedSpace.inlExponent_injective (h.trans (by simp [WeightedEvaluation.WeightedSpace.inlExponent])))
    rw [if_neg hJ, if_neg this]

omit [IsUltrametricDist E] in
lemma setYZero_X_inr {m M1 : ℕ} (r : Fin M1) : setYZero (X (Sum.inr r) : MvPowerSeries (Fin m ⊕ Fin M1) E) = 0 := by
  classical
  ext J
  rw [WeightedEvaluation.WeightedSpace.coeff_setYZero, coeff_X, if_neg]
  · rfl
  · intro h
    have := congrArg (fun I : Fin m ⊕ Fin M1 →₀ ℕ => I (Sum.inr r)) h
    simp [WeightedEvaluation.WeightedSpace.inlExponent_apply_inr] at this

omit [IsUltrametricDist E] in
lemma setYZero_frameCoordXY {m M1 : ℕ} (l : Fin m) : setYZero (frameCoordXY (E := E) (M1 := M1) l) = frameCoord l := by
  unfold frameCoordXY frameCoord; split_ifs
  · exact WeightedEvaluation.WeightedSpace.setYZero_one
  · exact WeightedEvaluation.WeightedSpace.setYZero_X_inl l

omit [IsUltrametricDist E] in
lemma isRestricted_X {m : ℕ} (l : Fin m) : Desingularization.NonarchimedeanAnalysis.IsRestricted (X l : MvPowerSeries (Fin m) E) := by
  classical
  intro δ hδ
  apply (Set.finite_singleton (Finsupp.single l 1)).subset
  intro I hI
  simp only [Set.mem_ofPred_eq] at hI
  by_contra h
  rw [coeff_X, if_neg (by simpa using h), norm_zero] at hI; linarith

lemma isRestricted_frameCoord {m : ℕ} (l : Fin m) : Desingularization.NonarchimedeanAnalysis.IsRestricted (frameCoord (H := E) l) := by
  unfold frameCoord; split_ifs
  · exact WeightedEvaluation.WeightedSpace.isRestricted_one
  · exact isRestricted_X l

variable (ι : E →+* Pf) (hι : ∀ y, ‖ι y‖ = ‖y‖) (x : Fin F.m → Pf) (hx : ∀ l, ‖x l‖ ≤ 1)
include hι hx

noncomputable def groundEvalHom : κ →+* Pf where
  toFun c := evalMap ι x (setYZero (F.alT c))
  map_one' := by
    simp only [map_one, WeightedEvaluation.WeightedSpace.setYZero_one]
    unfold evalMap; rw [map_one]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one x
  map_mul' c d := by
    simp only [map_mul, WeightedEvaluation.WeightedSpace.setYZero_mul]
    exact evalMap_mul ι hι x hx (isRestricted_setYZero F (memWeightedSpace_groundTaylorHom F c)) (isRestricted_setYZero F (memWeightedSpace_groundTaylorHom F d))
  map_zero' := by
    simp only [map_zero, setYZero_zero]
    unfold evalMap; rw [map_zero]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero x
  map_add' c d := by
    simp only [map_add, WeightedEvaluation.WeightedSpace.setYZero_add]
    exact evalMap_add ι hι x hx (isRestricted_setYZero F (memWeightedSpace_groundTaylorHom F c)) (isRestricted_setYZero F (memWeightedSpace_groundTaylorHom F d))

lemma groundEvalHom_apply (c : κ) : groundEvalHom F ι hι x hx c = evalMap ι x (setYZero (F.alT c)) := rfl

lemma evalMap_setYZero_eval₂_generatorSeries (P : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) :
    evalMap ι x (setYZero (MvPolynomial.eval₂ F.alT (generatorSeries F.M F.a) P)) =
      MvPolynomial.eval₂ (groundEvalHom F ι hι x hx) (fun q => evalMap ι x (setYZero (generatorSeries F.M F.a q))) P := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.eval₂_C, MvPolynomial.eval₂_C]; rfl
  | add P Q hP hQ =>
    rw [MvPolynomial.eval₂_add, WeightedEvaluation.WeightedSpace.setYZero_add,
      evalMap_add ι hι x hx (isRestricted_setYZero F (memWeightedSpace_eval₂_generatorSeries F P)) (isRestricted_setYZero F (memWeightedSpace_eval₂_generatorSeries F Q)), hP, hQ, MvPolynomial.eval₂_add]
  | mul_X P q hP =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, WeightedEvaluation.WeightedSpace.setYZero_mul,
      evalMap_mul ι hι x hx (isRestricted_setYZero F (memWeightedSpace_eval₂_generatorSeries F P)) (isRestricted_setYZero F (memWeightedSpace_generatorSeries F q)), hP, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_X]

lemma evalMap_sum_C_mul_frameCoord (hx0 : x ⟨0, F.m_pos⟩ = 1) (c : Fin F.m → E) :
    evalMap ι x (∑ l', C (c l') * frameCoord (H := E) l') = ∑ l', ι (c l') * x l' := by
  rw [evalMap_sum ι hι x hx _ _ fun l' _ => Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_mul (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _) (isRestricted_frameCoord l')]
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [evalMap_mul ι hι x hx (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _) (isRestricted_frameCoord l'), evalMap_C]
  congr 1
  unfold evalMap frameCoord; split_ifs with h
  · have : l' = ⟨0, F.m_pos⟩ := Fin.ext h
    rw [map_one, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one, this, hx0]
  · rw [map_X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]

lemma evalMap_setYZero_generatorSeries_inl (hx0 : x ⟨0, F.m_pos⟩ = 1) (l : Fin F.m) :
    evalMap ι x (setYZero (generatorSeries F.M F.a (Sum.inl l))) = ∑ l', ι (F.M⁻¹ l l') * x l' := by
  have : setYZero (generatorSeries F.M F.a (Sum.inl l)) = ∑ l', C (F.M⁻¹ l l') * frameCoord (H := E) l' := by
    show setYZero (∑ l', C (F.M⁻¹ l l') * frameCoordXY l') = _
    rw [WeightedEvaluation.WeightedSpace.setYZero_sum]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [WeightedEvaluation.WeightedSpace.setYZero_mul, setYZero_C, setYZero_frameCoordXY]
  rw [this, evalMap_sum_C_mul_frameCoord F ι hι x hx hx0]

lemma evalMap_setYZero_generatorSeries_inr (r : Fin F.M1) :
    evalMap ι x (setYZero (generatorSeries F.M F.a (Sum.inr r))) = ∑ l, ι (F.a r l) * evalMap ι x (setYZero (generatorSeries F.M F.a (Sum.inl l))) := by
  have : setYZero (generatorSeries F.M F.a (Sum.inr r)) = ∑ l, C (F.a r l) * setYZero (generatorSeries F.M F.a (Sum.inl l)) := by
    show setYZero (X (Sum.inr r) + ∑ l, C (F.a r l) * generatorSeries F.M F.a (Sum.inl l)) = _
    rw [WeightedEvaluation.WeightedSpace.setYZero_add, setYZero_X_inr, zero_add, WeightedEvaluation.WeightedSpace.setYZero_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [WeightedEvaluation.WeightedSpace.setYZero_mul, setYZero_C]
  rw [this, evalMap_sum ι hι x hx _ _ fun l _ => Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_mul (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _)
    (isRestricted_setYZero F (memWeightedSpace_generatorSeries F _))]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [evalMap_mul ι hι x hx (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _) (isRestricted_setYZero F (memWeightedSpace_generatorSeries F _)), evalMap_C]

end
end GeneratorSeriesEvaluation

namespace GeneratorSeriesEvaluation
section
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [Algebra k P] [IsUltrametricDist P] {η : K →ₐ[k] P} {n n' j : ℕ}
  {T : UltrametricSetting p η n n' j} (F : OrthonormalFlagFrame T) (Δ : FrobeniusFiniteFrameDatum F)

lemma norm_coeffField_subtype (y : T.K') : ‖T.K'.subtype y‖ = ‖y‖ := rfl

lemma norm_basis_le_one (l : Fin Δ.Fr.m) : ‖F.x (Fin.cast Δ.em l)‖ ≤ 1 := F.x_le _

lemma basis_zero_eq_one : F.x (Fin.cast Δ.em ⟨0, Δ.Fr.m_pos⟩) = 1 := by
  obtain ⟨a0, ha0, hh0⟩ := F.one
  have hl0 : Fin.cast Δ.em ⟨0, Δ.Fr.m_pos⟩ = a0 := Fin.ext (by simp [ha0])
  rw [hl0, F.x_eq, Finset.sum_eq_single a0]
  · rw [hh0, map_one, mul_one, ← hl0, ← Δ.M_eq, Δ.Fr.M00]; rfl
  · intro l _ hl
    rw [F.tri a0 l (by
      rw [Fin.lt_def, ha0]; exact Nat.pos_of_ne_zero fun h => hl (Fin.ext (by rw [h, ha0]))), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma basis_eq_sum_frameMatrix_mul_generators (l : Fin Δ.Fr.m) : F.x (Fin.cast Δ.em l) =
    ∑ l'' : Fin Δ.Fr.m, ((Δ.Fr.M l l'' : T.K') : P) * η (F.h (Fin.cast Δ.em l'')) := by
  rw [F.x_eq]
  refine Fintype.sum_equiv (finCongr Δ.em.symm) _ _ fun a => ?_
  have h1 : Fin.cast Δ.em ((finCongr Δ.em.symm) a) = a := Fin.ext rfl
  rw [Δ.M_eq, h1]

lemma isUnit_det_frameMatrix : IsUnit Δ.Fr.M.det := by
  rw [Matrix.det_of_isLowerTriangular Δ.Fr.M (fun i j h => Δ.Fr.tri i j h)]
  exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun a _ => (Δ.Fr.diag a).2)

def generatorValue (q : Fin Δ.Fr.m ⊕ Fin Δ.Fr.M1) : K := Sum.elim F.h F.h1 (Sum.map (Fin.cast Δ.em) (Fin.cast Δ.M1_eq) q)

variable [CompleteSpace P]

lemma evalMap_basis_setYZero_generatorSeries_inl (l : Fin Δ.Fr.m) :
    evalMap T.K'.subtype (fun l => F.x (Fin.cast Δ.em l)) (setYZero (generatorSeries Δ.Fr.M Δ.Fr.a (Sum.inl l))) =
      η (F.h (Fin.cast Δ.em l)) := by
  rw [evalMap_setYZero_generatorSeries_inl Δ.Fr T.K'.subtype norm_coeffField_subtype _ (norm_basis_le_one F Δ) (basis_zero_eq_one F Δ)]
  simp_rw [basis_eq_sum_frameMatrix_mul_generators F Δ, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  have hinv := Matrix.nonsing_inv_mul Δ.Fr.M (isUnit_det_frameMatrix F Δ)
  have hc : ∀ l'', ∑ l', T.K'.subtype (Δ.Fr.M⁻¹ l l') * ((Δ.Fr.M l' l'' : T.K') : P) =
      if l = l'' then 1 else 0 := by
    intro l''
    have := congrArg (fun N : Matrix (Fin Δ.Fr.m) (Fin Δ.Fr.m) T.K' => ((N l l'' : T.K') : P)) hinv
    simp only [Matrix.mul_apply, Matrix.one_apply] at this
    calc _ = ((∑ l', Δ.Fr.M⁻¹ l l' * Δ.Fr.M l' l'' : T.K') : P) := by push_cast; rfl
      _ = _ := by rw [this]; split_ifs <;> rfl
  simp_rw [← Finset.sum_mul, hc]
  simp

lemma evalMap_basis_setYZero_generatorSeries (q : Fin Δ.Fr.m ⊕ Fin Δ.Fr.M1) :
    evalMap T.K'.subtype (fun l => F.x (Fin.cast Δ.em l)) (setYZero (generatorSeries Δ.Fr.M Δ.Fr.a q)) = η (generatorValue F Δ q) := by
  cases q with
  | inl l => exact evalMap_basis_setYZero_generatorSeries_inl F Δ l
  | inr r =>
    rw [evalMap_setYZero_generatorSeries_inr Δ.Fr T.K'.subtype norm_coeffField_subtype _ (norm_basis_le_one F Δ)]
    simp_rw [evalMap_basis_setYZero_generatorSeries_inl F Δ]
    show _ = η (F.h1 (Fin.cast Δ.M1_eq r))
    rw [F.a_eq]
    refine (Fintype.sum_equiv (finCongr Δ.em) _ _ fun l => ?_)
    rw [show T.K'.subtype (Δ.Fr.a r l) = ((Δ.Fr.a r l : T.K') : P) from rfl, Δ.a_eq]; rfl

end
end GeneratorSeriesEvaluation

namespace GeneratorSeriesEvaluation
section
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [Algebra k P] [IsUltrametricDist P] [CompleteSpace P] {η : K →ₐ[k] P} {n n' j : ℕ}
  {T : UltrametricSetting p η n n' j} (F : OrthonormalFlagFrame T) (Δ : FrobeniusFiniteFrameDatum F)

lemma groundEvalHom_subground_eq [CharP K p] [CharP P p] (c : T.an.kst) :
    groundEvalHom Δ.Fr T.K'.subtype norm_coeffField_subtype (fun l => F.x (Fin.cast Δ.em l)) (norm_basis_le_one F Δ) c = η (c : K) := by
  have : CharP T.an.kst p := RingHom.charP T.an.kst.subtype Subtype.val_injective p
  set ψ := groundEvalHom Δ.Fr T.K'.subtype norm_coeffField_subtype (fun l => F.x (Fin.cast Δ.em l)) (norm_basis_le_one F Δ) with hψdef
  let φ : T.an.kst →+* P := η.toRingHom.comp T.an.kst.subtype
  obtain ⟨r, hr1, hr⟩ := Δ.Fr.alT_cong 1 0 le_rfl le_rfl zero_lt_one (by simpa using Δ.Fr.ρ_lt)
  let ρ : NNReal := ⟨max (max T.an.ρ0 r) 0, le_max_right _ _⟩
  have hρ : ρ < 1 := by
    rw [← NNReal.coe_lt_coe]
    exact max_lt (max_lt T.an.ρ0_lt hr1) one_pos
  have hadd : ∀ a b : P, ‖a + b‖₊ ≤ max ‖a‖₊ ‖b‖₊ := fun a b => by
    rw [← NNReal.coe_le_coe, NNReal.coe_max]
    simpa using IsUltrametricDist.norm_add_le_max a b
  have hφ : ∀ g, ‖φ g‖₊ ≤ 1 := fun g => by
    rw [← NNReal.coe_le_coe]
    show ‖η.toRingHom (g : K)‖ ≤ 1
    by_cases hg : (g : K) = 0
    · rw [hg, map_zero, norm_zero]; exact zero_le_one
    · rw [T.an.triv _ g.2 hg]
  have hψ : ∀ g, ‖ψ g‖₊ ≤ 1 := fun g => by
    rw [← NNReal.coe_le_coe]
    refine norm_evalMap_le T.K'.subtype norm_coeffField_subtype _ (norm_basis_le_one F Δ) zero_le_one fun J => ?_
    rw [WeightedEvaluation.WeightedSpace.coeff_setYZero]
    exact Δ.Fr.alT_le g _
  have hd : ∀ g, ‖φ g - ψ g‖₊ ≤ ρ := fun g => by
    rw [← NNReal.coe_le_coe]
    show ‖η.toRingHom (g : K) - ψ g‖ ≤ max (max T.an.ρ0 r) 0
    have h1 : ‖η.toRingHom (g : K) - ((Δ.Fr.al g : T.K') : P)‖ ≤ T.an.ρ0 := by
      rw [Δ.al_eq]; exact T.an.al_lnk g
    have h2 : ‖((Δ.Fr.al g : T.K') : P) - ψ g‖ ≤ max r 0 := by
      rw [← norm_neg, neg_sub, hψdef, groundEvalHom_apply]
      have e1 : ((Δ.Fr.al g : T.K') : P) = evalMap T.K'.subtype (fun l => F.x (Fin.cast Δ.em l)) (C (Δ.Fr.al g)) :=
        (evalMap_C T.K'.subtype (fun l => F.x (Fin.cast Δ.em l)) (Δ.Fr.al g)).symm
      rw [e1, ← evalMap_sub T.K'.subtype norm_coeffField_subtype _ (norm_basis_le_one F Δ) (isRestricted_setYZero _ (memWeightedSpace_groundTaylorHom _ g)) (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _),
        ← setYZero_C (M1 := Δ.Fr.M1), ← WeightedEvaluation.WeightedSpace.setYZero_sub]
      refine norm_evalMap_le T.K'.subtype norm_coeffField_subtype _ (norm_basis_le_one F Δ) (le_max_right _ _) fun J => ?_
      rw [WeightedEvaluation.WeightedSpace.coeff_setYZero]
      have := hr g (WeightedEvaluation.WeightedSpace.inlExponent J)
      change ‖_‖ * 1 ^ WeightedEvaluation.WeightedSpace.degreeX (WeightedEvaluation.WeightedSpace.inlExponent J) * 0 ^ WeightedEvaluation.WeightedSpace.degreeY (WeightedEvaluation.WeightedSpace.inlExponent J) ≤ r at this
      rw [one_pow, mul_one, WeightedEvaluation.WeightedSpace.degreeY_inlExponent, pow_zero, mul_one] at this
      exact this.trans (le_max_left _ _)
    calc ‖η.toRingHom (g : K) - ψ g‖
        = ‖(η.toRingHom (g : K) - ((Δ.Fr.al g : T.K') : P)) + (((Δ.Fr.al g : T.K') : P) - ψ g)‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ max ‖η.toRingHom (g : K) - ((Δ.Fr.al g : T.K') : P)‖ ‖((Δ.Fr.al g : T.K') : P) - ψ g‖ :=
          IsUltrametricDist.norm_add_le_max _ _
      _ ≤ max (max T.an.ρ0 r) 0 := by
          refine max_le (h1.trans ((le_max_left _ _).trans (le_max_left _ _))) (h2.trans (max_le ?_ ?_))
          · exact (le_max_right _ _).trans (le_max_left _ _)
          · exact le_max_right _ _
  have hag : ∀ i, φ (Sum.elim Δ.Fr.s0 Δ.Fr.ss i) = ψ (Sum.elim Δ.Fr.s0 Δ.Fr.ss i) := by
    intro i
    cases i with
    | inl i =>
      have hs : Δ.Fr.s0 i = T.an.s0 (Fin.cast Δ.e0_eq i) := by
        have := Δ.s0_eq (Fin.cast Δ.e0_eq i)
        rwa [show Fin.cast Δ.e0_eq.symm (Fin.cast Δ.e0_eq i) = i from Fin.ext rfl] at this
      show η.toRingHom (Δ.Fr.s0 i : K) = ψ (Δ.Fr.s0 i)
      rw [hψdef, groundEvalHom_apply, Δ.Fr.alT_s0, setYZero_C, evalMap_C]
      show _ = ((Δ.Fr.al (Δ.Fr.s0 i) : T.K') : P)
      rw [Δ.al_eq, hs, T.an.al_s0]
    | inr b =>
      have hs : Δ.Fr.ss b = T.an.ss (Fin.cast Δ.e''_eq b) := by
        have := Δ.ss_eq (Fin.cast Δ.e''_eq b)
        rwa [show Fin.cast Δ.e''_eq.symm (Fin.cast Δ.e''_eq b) = b from Fin.ext rfl] at this
      show η.toRingHom (Δ.Fr.ss b : K) = ψ (Δ.Fr.ss b)
      rw [hψdef, groundEvalHom_apply, Δ.Fr.alT_ss, evalMap_basis_setYZero_generatorSeries F Δ, generatorValue, Δ.ss_idx, hs]
      rfl
  have key := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.ringHomEqOfUltrametricNormCloseOnPBasis p T.an.kst P (Sum.elim Δ.Fr.s0 Δ.Fr.ss) Δ.Fr.pbst (fun y => ‖y‖₊)
    hadd (fun a b => (nnnorm_mul a b).le) (fun a => (nnnorm_pow a p).le) (fun a h => nnnorm_eq_zero.1 h)
    φ ψ ρ hρ hφ hψ hd hag
  exact (RingHom.congr_fun key c).symm

end
end GeneratorSeriesEvaluation

namespace GeneratorSeriesEvaluation
section
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [Algebra k P] [IsUltrametricDist P] [CompleteSpace P] {η : K →ₐ[k] P} {n n' j : ℕ}
  {T : UltrametricSetting p η n n' j} (F : OrthonormalFlagFrame T) (Δ : FrobeniusFiniteFrameDatum F)

lemma isRestricted_relationSeriesAtYZero (i : Fin Δ.Fr.nf) : Desingularization.NonarchimedeanAnalysis.IsRestricted (Δ.Fr.relationSeriesAtYZero i) :=
  isRestricted_setYZero Δ.Fr (memWeightedSpace_eval₂_generatorSeries Δ.Fr (Δ.Fr.f i))

omit [CompleteSpace P] in
lemma eval₂_generatorValue_relations (i : Fin Δ.Fr.nf) : MvPolynomial.eval₂ T.an.kst.subtype (generatorValue F Δ) (Δ.Fr.f i) = 0 := by
  rw [Δ.f_eq, MvPolynomial.eval₂_rename]
  have h3 : generatorValue F Δ ∘ Sum.map (Fin.cast Δ.em.symm) (Fin.cast Δ.M1_eq.symm) = Sum.elim F.h F.h1 := by
    funext q
    cases q with
    | inl a => show F.h (Fin.cast Δ.em (Fin.cast Δ.em.symm a)) = F.h a; rfl
    | inr r => show F.h1 (Fin.cast Δ.M1_eq (Fin.cast Δ.M1_eq.symm r)) = F.h1 r; rfl
  rw [h3, (F.f_ker _).2 (Ideal.subset_span ⟨_, rfl⟩)]

lemma evalMap_basis_setYZero_eval₂_generatorSeries [CharP K p] [CharP P p] (Q : MvPolynomial (Fin Δ.Fr.m ⊕ Fin Δ.Fr.M1) T.an.kst) :
    evalMap T.K'.subtype (fun l => F.x (Fin.cast Δ.em l)) (setYZero (MvPolynomial.eval₂ Δ.Fr.alT (generatorSeries Δ.Fr.M Δ.Fr.a) Q)) =
      η (MvPolynomial.eval₂ T.an.kst.subtype (generatorValue F Δ) Q) := by
  rw [evalMap_setYZero_eval₂_generatorSeries Δ.Fr T.K'.subtype norm_coeffField_subtype _ (norm_basis_le_one F Δ)]
  have h1 : groundEvalHom Δ.Fr T.K'.subtype norm_coeffField_subtype (fun l => F.x (Fin.cast Δ.em l)) (norm_basis_le_one F Δ) =
      η.toRingHom.comp T.an.kst.subtype := RingHom.ext (groundEvalHom_subground_eq F Δ)
  have h2 : (fun q => evalMap T.K'.subtype (fun l => F.x (Fin.cast Δ.em l)) (setYZero (generatorSeries Δ.Fr.M Δ.Fr.a q))) =
      η.toRingHom ∘ generatorValue F Δ := funext (evalMap_basis_setYZero_generatorSeries F Δ)
  rw [h1, h2, ← MvPolynomial.eval₂_comp_left]
  rfl

lemma evalMap_relationSeriesAtYZero_eq_zero [CharP K p] [CharP P p] (i : Fin Δ.Fr.nf) :
    evalMap T.K'.subtype (fun l => F.x (Fin.cast Δ.em l)) (Δ.Fr.relationSeriesAtYZero i) = 0 := by
  show evalMap T.K'.subtype (fun l => F.x (Fin.cast Δ.em l))
    (setYZero (MvPolynomial.eval₂ Δ.Fr.alT (generatorSeries Δ.Fr.M Δ.Fr.a) (Δ.Fr.f i))) = 0
  rw [evalMap_basis_setYZero_eval₂_generatorSeries F Δ, eval₂_generatorValue_relations F Δ, map_zero]

lemma evalMap_X (l : Fin Δ.Fr.m) :
    evalMap T.K'.subtype (fun l => F.x (Fin.cast Δ.em l)) (X l) = F.x (Fin.cast Δ.em l) := by
  unfold evalMap; rw [map_X]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X _ l

lemma evalMap_eq_zero_of_memRelationIdealAtYZero [CharP K p] [CharP P p] (G' : MvPowerSeries (Fin Δ.Fr.m) T.K') (hG : Δ.Fr.MemRelationIdealAtYZero G') :
    evalMap T.K'.subtype (fun l => F.x (Fin.cast Δ.em l)) G' = 0 := by
  obtain ⟨q, q0, hq, hq0, rfl⟩ := hG
  have hX : Desingularization.NonarchimedeanAnalysis.IsRestricted (X ⟨0, Δ.Fr.m_pos⟩ - 1 : MvPowerSeries (Fin Δ.Fr.m) T.K') :=
    Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_sub (isRestricted_X _) WeightedEvaluation.WeightedSpace.isRestricted_one
  have hterm : ∀ i ∈ Finset.univ, Desingularization.NonarchimedeanAnalysis.IsRestricted (q i * Δ.Fr.relationSeriesAtYZero i) := fun i _ =>
    Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_mul (hq i) (isRestricted_relationSeriesAtYZero F Δ i)
  rw [evalMap_add T.K'.subtype norm_coeffField_subtype _ (norm_basis_le_one F Δ) (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_sum _ _ hterm)
      (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_mul hq0 hX), evalMap_sum T.K'.subtype norm_coeffField_subtype _ (norm_basis_le_one F Δ) _ _ hterm,
    evalMap_mul T.K'.subtype norm_coeffField_subtype _ (norm_basis_le_one F Δ) hq0 hX,
    evalMap_sub T.K'.subtype norm_coeffField_subtype _ (norm_basis_le_one F Δ) (isRestricted_X _) WeightedEvaluation.WeightedSpace.isRestricted_one, evalMap_X, basis_zero_eq_one F Δ]
  have h1 : evalMap T.K'.subtype (fun l => F.x (Fin.cast Δ.em l)) (1 : MvPowerSeries (Fin Δ.Fr.m) T.K') = 1 := by
    unfold evalMap; rw [map_one]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one _
  rw [h1, sub_self, mul_zero, add_zero]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [evalMap_mul T.K'.subtype norm_coeffField_subtype _ (norm_basis_le_one F Δ) (hq i) (isRestricted_relationSeriesAtYZero F Δ i), evalMap_relationSeriesAtYZero_eq_zero F Δ i, mul_zero]
end
end GeneratorSeriesEvaluation

end Desingularization.LogResolution.AnalyticFrames.WoundSpanEvaluation
