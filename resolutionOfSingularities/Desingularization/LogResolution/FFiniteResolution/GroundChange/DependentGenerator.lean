import Desingularization.LogResolution.FFiniteResolution.GroundChange.IndependentGenerator
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameEnlargementMatrix
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan

section
variable {E : Type u} [NormedField E] {m M1 : ℕ}

noncomputable def relCoeffAddRow (a : Matrix (Fin M1) (Fin m) E) (w : Fin m → E) : Matrix (Fin (M1 + 1)) (Fin m) E :=
  fun r l => Fin.lastCases (w l) (fun r0 => a r0 l) r

@[simp] lemma relCoeffAddRow_castSucc (a : Matrix (Fin M1) (Fin m) E) (w : Fin m → E) (r : Fin M1) (l : Fin m) :
    relCoeffAddRow a w (Fin.castSucc r) l = a r l := by simp [relCoeffAddRow]
@[simp] lemma relCoeffAddRow_last (a : Matrix (Fin M1) (Fin m) E) (w : Fin m → E) (l : Fin m) :
    relCoeffAddRow a w (Fin.last M1) l = w l := by simp [relCoeffAddRow]

lemma frameLinearForms_relCoeffAddRow_inl (M : Matrix (Fin m) (Fin m) E) (a : Matrix (Fin M1) (Fin m) E) (w : Fin m → E) (l : Fin m) :
    frameLinearForms M (relCoeffAddRow a w) (Sum.inl l) =
      rename ((Function.Embedding.refl (Fin m)).sumMap (Fin.castSuccEmb : Fin M1 ↪ Fin (M1 + 1))) (frameLinearForms M a (Sum.inl l)) := by
  simp only [frameLinearForms, Sum.elim_inl, map_sum, map_mul, rename_C]
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [rename_frameCoordInl _ _ _ (by simp)]
  rfl

lemma frameLinearForms_relCoeffAddRow_sumMap (M : Matrix (Fin m) (Fin m) E) (a : Matrix (Fin M1) (Fin m) E) (w : Fin m → E) (i : Fin m ⊕ Fin M1) :
    frameLinearForms M (relCoeffAddRow a w) (Sum.map (Function.Embedding.refl (Fin m)) (Fin.castSuccEmb : Fin M1 ↪ Fin (M1 + 1)) i) =
      rename ((Function.Embedding.refl (Fin m)).sumMap (Fin.castSuccEmb : Fin M1 ↪ Fin (M1 + 1))) (frameLinearForms M a i) := by
  rcases i with l | r
  · exact frameLinearForms_relCoeffAddRow_inl M a w l
  · change X (Sum.inr (Fin.castSucc r)) + ∑ l, C (relCoeffAddRow a w (Fin.castSucc r) l) * frameLinearForms M (relCoeffAddRow a w) (Sum.inl l) =
      rename _ (X (Sum.inr r) + ∑ l, C (a r l) * frameLinearForms M a (Sum.inl l))
    rw [map_add, rename_X, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [relCoeffAddRow_castSucc, frameLinearForms_relCoeffAddRow_inl M a w l, map_mul, rename_C]

end

section
variable {p : ℕ} {E κ : Type u} [NormedField E] [IsUltrametricDist E] [Field κ]

lemma relCoeffAddRow_constRowIndex_eq_zero (F : FrobeniusFiniteFrame p E κ) (w : Fin F.m → E) : ∀ i (l : Fin F.m), (l : ℕ) ≠ 0 →
    relCoeffAddRow F.a w ((Fin.castSuccEmb : Fin F.M1 ↪ Fin (F.M1 + 1)) (F.tIdx i)) l = 0 := by
  intro i l h
  change relCoeffAddRow F.a w (Fin.castSucc (F.tIdx i)) l = 0
  rw [relCoeffAddRow_castSucc]; exact F.t_row i l h

lemma exists_approxHom_constPBasis_eq_relCoeffAddRow (F : FrobeniusFiniteFrame p E κ) (w : Fin F.m → E) : ∀ i, ∃ i', F.al (F.s0 i) =
    relCoeffAddRow F.a w ((Fin.castSuccEmb : Fin F.M1 ↪ Fin (F.M1 + 1)) (F.tIdx i')) ⟨0, F.m_pos⟩ := by
  intro i
  obtain ⟨i', hi'⟩ := F.s0_t i
  exact ⟨i', by change _ = relCoeffAddRow F.a w (Fin.castSucc (F.tIdx i')) _; rw [relCoeffAddRow_castSucc]; exact hi'⟩

noncomputable def dependentRelation (F : FrobeniusFiniteFrame p E κ) (g : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) :
    MvPolynomial (Fin F.m ⊕ Fin (F.M1 + 1)) κ :=
  MvPolynomial.X (Sum.inr (Fin.last F.M1)) -
    MvPolynomial.rename (Sum.map (Function.Embedding.refl (Fin F.m)) (Fin.castSuccEmb : Fin F.M1 ↪ Fin (F.M1 + 1))) g

noncomputable def dependentSubst (F : FrobeniusFiniteFrame p E κ) (g : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) :
    Fin F.m ⊕ Fin (F.M1 + 1) → MvPolynomial (Fin F.m ⊕ Fin F.M1) κ :=
  Sum.elim (fun l => MvPolynomial.X (Sum.inl l)) (Fin.lastCases g (fun r => MvPolynomial.X (Sum.inr r)))

lemma dependentSubst_inr_last (F : FrobeniusFiniteFrame p E κ) (g : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) : dependentSubst F g (Sum.inr (Fin.last F.M1)) = g := by
  simp [dependentSubst]
lemma dependentSubst_inr_castSucc (F : FrobeniusFiniteFrame p E κ) (g : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) (r : Fin F.M1) :
    dependentSubst F g (Sum.inr (Fin.castSucc r)) = MvPolynomial.X (Sum.inr r) := by simp [dependentSubst]
lemma dependentSubst_inl (F : FrobeniusFiniteFrame p E κ) (g : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) (l : Fin F.m) :
    dependentSubst F g (Sum.inl l) = MvPolynomial.X (Sum.inl l) := by simp [dependentSubst]

lemma dependentSubst_sumMap_castSucc (F : FrobeniusFiniteFrame p E κ) (g : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) (i : Fin F.m ⊕ Fin F.M1) :
    dependentSubst F g (Sum.map (Function.Embedding.refl (Fin F.m)) (Fin.castSuccEmb : Fin F.M1 ↪ Fin (F.M1 + 1)) i) =
      MvPolynomial.X i := by
  rcases i with l | r
  · exact dependentSubst_inl F g l
  · exact dependentSubst_inr_castSucc F g r

lemma X_sub_rename_dependentSubst_mem_span (F : FrobeniusFiniteFrame p E κ) (g : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) (i : Fin F.m ⊕ Fin (F.M1 + 1)) :
    MvPolynomial.X i - MvPolynomial.rename (Sum.map (Function.Embedding.refl (Fin F.m))
      (Fin.castSuccEmb : Fin F.M1 ↪ Fin (F.M1 + 1))) (dependentSubst F g i) ∈
      Ideal.span (Set.range (enlargedRelations F (Function.Embedding.refl _) Fin.castSuccEmb (dependentRelation F g))) := by
  rcases i with l | j
  · rw [dependentSubst_inl, MvPolynomial.rename_X]
    convert Ideal.zero_mem _ using 1; exact sub_eq_zero.2 rfl
  · refine Fin.lastCases ?_ (fun r => ?_) j
    · rw [dependentSubst_inr_last]
      exact Ideal.subset_span ⟨Fin.last _, enlargedRelations_last F _ _ _⟩
    · rw [dependentSubst_inr_castSucc, MvPolynomial.rename_X]
      convert Ideal.zero_mem _ using 1; exact sub_eq_zero.2 rfl

noncomputable def addDependentGenerator (F : FrobeniusFiniteFrame p E κ) (w : Fin F.m → E) (g : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) : FrobeniusFiniteFrame p E κ :=
  enlarge F F.M (relCoeffAddRow F.a w) (Function.Embedding.refl _) Fin.castSuccEmb F.m_pos F.diag F.tri F.M00 (relCoeffAddRow_constRowIndex_eq_zero F w)
    (exists_approxHom_constPBasis_eq_relCoeffAddRow F w) (frameLinearForms_relCoeffAddRow_sumMap F.M F.a w) (dependentRelation F g)
    (fun P => ⟨MvPolynomial.aeval (dependentSubst F g) P, sub_rename_aeval_mem _ _ _ (X_sub_rename_dependentSubst_mem_span F g) P⟩)

end

section
variable {E Pf : Type u} [NormedField E] [IsUltrametricDist E] [NormedField Pf] [IsUltrametricDist Pf]
  [CompleteSpace Pf]

lemma evalFrame_restrictYZero_relCoeffAddRow_last {m M1 : ℕ} (M : Matrix (Fin m) (Fin m) E) (hM : M * M⁻¹ = 1) (a : Matrix (Fin M1) (Fin m) E)
    (β : Fin m → E) (ι : E →+* Pf) (hι : ∀ y, ‖ι y‖ ≤ ‖y‖) (x : Fin m → Pf) (hm : 0 < m)
    (hx1 : ∀ l, ‖x l‖ ≤ 1) (hx0 : x ⟨0, hm⟩ = 1) :
    evalFrame ι x (restrictYZero (frameLinearForms M (relCoeffAddRow a fun l => ∑ k, β k * M k l) (Sum.inr (Fin.last M1)))) =
      ∑ k, ι (β k) * x k := by
  have hE : ∀ l', ∑ l, (∑ k, β k * M k l) * M⁻¹ l l' = β l' := by
    intro l'
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, ← Matrix.mul_apply, hM, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hP : ∀ l', ∑ l, ι (∑ k, β k * M k l) * ι (M⁻¹ l l') = ι (β l') := by
    intro l'; rw [← hE l', map_sum]; simp only [map_mul]
  change evalFrame ι x (restrictYZero ((X (Sum.inr (Fin.last M1)) : MvPowerSeries (Fin m ⊕ Fin (M1 + 1)) E) +
    ∑ l, C (relCoeffAddRow a (fun l => ∑ k, β k * M k l) (Fin.last M1) l) *
      frameLinearForms M (relCoeffAddRow a fun l => ∑ k, β k * M k l) (Sum.inl l))) = _
  have hr : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (restrictYZero (frameLinearForms M (relCoeffAddRow a fun l => ∑ k, β k * M k l) (Sum.inl l))) := by
    intro l
    rw [restrictYZero_eq_setYZeroRingHom]
    simp only [frameLinearForms, Sum.elim_inl, map_sum, map_mul, setYZeroRingHom_C, setYZeroRingHom_frameCoordInl]
    exact isRestricted_sum _ _ fun l' _ => isRestricted_mul (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _) (isRestricted_frameCoord l')
  rw [restrictYZero_add, restrictYZero_eq_setYZeroRingHom (X _), setYZeroRingHom_X_inr, zero_add, restrictYZero_eq_setYZeroRingHom, map_sum]
  simp only [map_mul, setYZeroRingHom_C, relCoeffAddRow_last]
  have hr' : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (setYZeroRingHom (frameLinearForms M (relCoeffAddRow a fun l => ∑ k, β k * M k l) (Sum.inl l))) := fun l => by
    rw [← restrictYZero_eq_setYZeroRingHom]; exact hr l
  have hv' : ∀ l, evalFrame ι x (setYZeroRingHom (frameLinearForms M (relCoeffAddRow a fun l => ∑ k, β k * M k l) (Sum.inl l))) =
      ∑ l', ι ((M)⁻¹ l l') * x l' := fun l => by
    rw [← restrictYZero_eq_setYZeroRingHom]; exact evalFrame_restrictYZero_frameLinearForms_inl M (relCoeffAddRow a fun l => ∑ k, β k * M k l) ι x hm hι hx1 hx0 l
  rw [evalFrame_sum hι hx1 _ _ fun l _ => isRestricted_mul (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _) (hr' l)]
  calc ∑ l, evalFrame ι x (C (∑ k, β k * M k l) * setYZeroRingHom (frameLinearForms M (relCoeffAddRow a fun l => ∑ k, β k * M k l) (Sum.inl l)))
      = ∑ l, ι (∑ k, β k * M k l) * ∑ l', ι (M⁻¹ l l') * x l' :=
        Finset.sum_congr rfl fun l _ => by rw [evalFrame_mul hι hx1 (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _) (hr' l), evalFrame_C, hv' l]
    _ = ∑ l, ∑ l', ι (∑ k, β k * M k l) * (ι (M⁻¹ l l') * x l') :=
        Finset.sum_congr rfl fun l _ => Finset.mul_sum _ _ _
    _ = ∑ l', ∑ l, ι (∑ k, β k * M k l) * (ι (M⁻¹ l l') * x l') := Finset.sum_comm
    _ = ∑ l', ι (β l') * x l' := Finset.sum_congr rfl fun l' _ => by
        rw [← hP l', Finset.sum_mul]
        exact Finset.sum_congr rfl fun l _ => by ring

end

section
variable {p : ℕ} {E Pf κ : Type u} [NormedField E] [IsUltrametricDist E] [NormedField Pf] [IsUltrametricDist Pf]
  [Field κ] [CompleteSpace Pf]

theorem exists_frameEnlargement_of_eval_eq_linear (F : FrobeniusFiniteFrame p E κ) (ι : E →+* Pf) (hι : ∀ y, ‖ι y‖ = ‖y‖) (x : Fin F.m → Pf)
    (hfv : IsFrameValues p F ι x) (hind : IsPIndependentOverClosure p F ι x) (g : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ)
    (β : Fin F.m → E) (hd : evalPolynomialAtGenerators F ι x g = ∑ l, ι (β l) * x l) :
    ∃ (F' : FrobeniusFiniteFrame p E κ) (x' : Fin F'.m → Pf) (e : Fin F.m ↪ Fin F'.m) (e1 : Fin F.M1 ↪ Fin F'.M1)
      (ψ : Fin F'.m ⊕ Fin F'.M1 → MvPolynomial (Fin F.m ⊕ Fin F.M1) κ),
      FrameEnlargement F ι x F' x' e e1 ψ ∧ IsPIndependentOverClosure p F' ι x' ∧ ∃ i, ψ i = g := by
  classical
  have hι' : ∀ y, ‖ι y‖ ≤ ‖y‖ := fun y => (hι y).le
  obtain ⟨hx0, hx1, hon⟩ := hfv
  set w : Fin F.m → E := fun l => ∑ k, β k * F.M k l with hw
  have hM : F.M * F.M⁻¹ = 1 := WeightedRelationIdeal.matrix_mul_inv (F := F)
  have hh := frameLinearForms_relCoeffAddRow_sumMap F.M F.a w
  have hψ' : dependentSubst F g ∘ Sum.map (Function.Embedding.refl (Fin F.m)) (Fin.castSuccEmb : Fin F.M1 ↪ Fin (F.M1 + 1)) =
      MvPolynomial.X := funext (dependentSubst_sumMap_castSucc F g)
  have hxe : ∀ l, x ((Function.Embedding.refl (Fin F.m)) l) = x l := fun _ => rfl
  have hval : ∀ i : Fin F.m ⊕ Fin (F.M1 + 1), generatorValue (addDependentGenerator F w g) ι x i = evalPolynomialAtGenerators F ι x (dependentSubst F g i) := by
    intro i
    rcases i with l | j
    · rw [dependentSubst_inl, evalPolynomialAtGenerators_X]
      exact generatorValue_sumMap (F' := addDependentGenerator F w g) hh hxe (Sum.inl l)
    · induction j using Fin.lastCases with
      | last =>
        rw [dependentSubst_inr_last, hd]
        exact evalFrame_restrictYZero_relCoeffAddRow_last F.M hM F.a β ι hι' x F.m_pos hx1 hx0
      | cast r =>
        rw [dependentSubst_inr_castSucc, evalPolynomialAtGenerators_X]
        exact generatorValue_sumMap (F' := addDependentGenerator F w g) hh hxe (Sum.inr r)
  have hExt : FrameEnlargement F ι x (addDependentGenerator F w g) x (Function.Embedding.refl _) Fin.castSuccEmb (dependentSubst F g) := {
    xe := hxe
    fv := ⟨hx0, hx1, hon⟩
    aacl := fun _ h => h
    eP := rfl
    eρ := rfl
    eal := rfl
    ej := ⟨rfl, fun _ => rfl⟩
    es0 := ⟨rfl, fun _ => rfl⟩
    ess := ⟨rfl, fun _ => rfl, fun _ => rfl⟩
    ent := ⟨rfl, fun _ => rfl⟩
    ezero := rfl
    eM := fun _ _ => rfl
    eM0 := fun l l'' hl => absurd ⟨l'', rfl⟩ hl
    ea := fun r l => relCoeffAddRow_castSucc F.a w r l
    ea0 := fun r l'' hl => absurd ⟨l'', rfl⟩ hl
    eτ := ⟨rfl, fun _ => rfl⟩
    ψX := dependentSubst_sumMap_castSucc F g
    ideal := aeval_mem_span_iff_mem_span _ (dependentSubst F g) F.f (enlargedRelations F (Function.Embedding.refl _) Fin.castSuccEmb (dependentRelation F g))
      (fun i => Ideal.subset_span ⟨Fin.castSucc i, enlargedRelations_castSucc F _ _ _ i⟩)
      (fun k => by
        induction k using Fin.lastCases with
        | last =>
          rw [enlargedRelations_last, dependentRelation, map_sub, MvPolynomial.aeval_X, dependentSubst_inr_last, MvPolynomial.aeval_rename, hψ',
            MvPolynomial.aeval_X_left_apply, sub_self]
          exact Ideal.zero_mem _
        | cast i =>
          rw [enlargedRelations_castSucc, MvPolynomial.aeval_rename, hψ', MvPolynomial.aeval_X_left_apply]
          exact Ideal.subset_span ⟨i, rfl⟩)
      (X_sub_rename_dependentSubst_mem_span F g)
    ealT := fun _ => rfl
    ehXY := hh
    val := hval }
  exact ⟨addDependentGenerator F w g, x, _, _, _, hExt, isPIndependentOverClosure_enlarge hExt hι' hx1 hind, ⟨Sum.inr (Fin.last _), dependentSubst_inr_last F g⟩⟩

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameEnlargementMatrix
