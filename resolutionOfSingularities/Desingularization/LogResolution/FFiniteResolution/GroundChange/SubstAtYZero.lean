import Desingularization.LogResolution.FFiniteResolution.GroundChange.ClosedSubring
import Desingularization.LogResolution.PurelyInseparableApproximation.PolynomialCoefficientApproximation
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameEnlargementMatrix
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan

section
variable {p : ℕ} {E κ : Type u} [NormedField E] [IsUltrametricDist E] [Field κ]

noncomputable def substAtYZero (F : FrobeniusFiniteFrame p E κ) (Q : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) : MvPowerSeries (Fin F.m) E :=
  restrictYZero (MvPolynomial.eval₂ F.alT (frameLinearForms F.M F.a) Q)

lemma substAtYZero_mul (F : FrobeniusFiniteFrame p E κ) (Q Q' : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) : substAtYZero F (Q * Q') = substAtYZero F Q * substAtYZero F Q' := by
  unfold substAtYZero; rw [MvPolynomial.eval₂_mul, restrictYZero_mul]

lemma substAtYZero_one (F : FrobeniusFiniteFrame p E κ) : substAtYZero F 1 = 1 := by
  unfold substAtYZero; rw [MvPolynomial.eval₂_one, restrictYZero_eq_setYZeroRingHom, map_one]

lemma substAtYZero_X (F : FrobeniusFiniteFrame p E κ) (i) : substAtYZero F (MvPolynomial.X i) = restrictYZero (frameLinearForms F.M F.a i) := by
  unfold substAtYZero; rw [MvPolynomial.eval₂_X]

lemma isRestricted_substAtYZero (F : FrobeniusFiniteFrame p E κ) (Q) : Desingularization.NonarchimedeanAnalysis.IsRestricted (substAtYZero F Q) := isRestricted_restrictYZero_eval₂ F Q

lemma restrictYZero_frameLinearForms_inl {m M1 : ℕ} (M : Matrix (Fin m) (Fin m) E) (a : Matrix (Fin M1) (Fin m) E) (l : Fin m) :
    restrictYZero (frameLinearForms M a (Sum.inl l)) = ∑ l', C (M⁻¹ l l') * frameCoord l' := by
  rw [restrictYZero_eq_setYZeroRingHom]
  simp only [frameLinearForms, Sum.elim_inl, map_sum, map_mul, setYZeroRingHom_C, setYZeroRingHom_frameCoordInl]

lemma exists_restrictYZero_frameLinearForms_eq_linear {m M1 : ℕ} (M : Matrix (Fin m) (Fin m) E) (a : Matrix (Fin M1) (Fin m) E) (i : Fin m ⊕ Fin M1) :
    ∃ b : Fin m → E, restrictYZero (frameLinearForms M a i) = ∑ l', C (b l') * frameCoord l' := by
  rcases i with l | r
  · exact ⟨_, restrictYZero_frameLinearForms_inl M a l⟩
  · refine ⟨fun l' => ∑ l, a r l * M⁻¹ l l', ?_⟩
    rw [restrictYZero_eq_setYZeroRingHom]
    simp only [frameLinearForms, Sum.elim_inr, map_add, map_sum, map_mul, setYZeroRingHom_C, setYZeroRingHom_frameCoordInl, setYZeroRingHom_X_inr, zero_add, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma frameCoord_eq_sum (F : FrobeniusFiniteFrame p E κ) (l : Fin F.m) :
    (frameCoord l : MvPowerSeries (Fin F.m) E) = ∑ l', C (F.M l l') * restrictYZero (frameLinearForms F.M F.a (Sum.inl l')) := by
  classical
  simp only [restrictYZero_frameLinearForms_inl, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h := WeightedRelationIdeal.matrix_mul_inv (F := F)
  have : ∀ k, ∑ l', C (F.M l l') * (C (F.M⁻¹ l' k) * (frameCoord k : MvPowerSeries (Fin F.m) E)) =
      C ((1 : Matrix (Fin F.m) (Fin F.m) E) l k) * frameCoord k := fun k => by
    rw [← h, Matrix.mul_apply, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_mul, mul_assoc]
  simp only [this, Matrix.one_apply]
  rw [Finset.sum_eq_single l]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

lemma memSpanRestrictedMultipliers_X_sub_frameCoord (F : FrobeniusFiniteFrame p E κ) (l : Fin F.m) : MemSpanRestrictedMultipliers (idealGenerators F) (X l - frameCoord l) := by
  unfold frameCoord
  split_ifs with h
  · have : l = ⟨0, F.m_pos⟩ := Fin.ext h
    subst this
    have := memSpanRestrictedMultipliers_generator (g := idealGenerators F) (Fin.last F.nf)
    simpa [idealGenerators] using this
  · rw [sub_self]; exact memSpanRestrictedMultipliers_zero

def IsLinearCombinationModIdeal (F : FrobeniusFiniteFrame p E κ) (G : MvPowerSeries (Fin F.m) E) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (c : ι → E) (Q : ι → MvPolynomial (Fin F.m ⊕ Fin F.M1) κ),
    MemSpanRestrictedMultipliers (idealGenerators F) (G - ∑ i, C (c i) * substAtYZero F (Q i))

lemma isRestricted_sum_C_mul_substAtYZero (F : FrobeniusFiniteFrame p E κ) {ι : Type} [Fintype ι] (c : ι → E) (Q : ι → MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (∑ i, C (c i) * substAtYZero F (Q i)) :=
  isRestricted_sum _ _ fun i _ => isRestricted_mul (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _) (isRestricted_substAtYZero F _)

lemma isLinearCombinationModIdeal_coe (F : FrobeniusFiniteFrame p E κ) (P : MvPolynomial (Fin F.m) E) : IsLinearCombinationModIdeal F (P : MvPowerSeries (Fin F.m) E) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨Unit, inferInstance, fun _ => a, fun _ => 1, ?_⟩
    simp only [Finset.univ_unique, Finset.sum_singleton, substAtYZero_one, mul_one, MvPolynomial.coe_C, sub_self]
    exact memSpanRestrictedMultipliers_zero
  | add P Q hP hQ =>
    obtain ⟨ι, _, c, R, h⟩ := hP
    obtain ⟨ι', _, c', R', h'⟩ := hQ
    refine ⟨ι ⊕ ι', inferInstance, Sum.elim c c', Sum.elim R R', ?_⟩
    have := memSpanRestrictedMultipliers_add h h'
    rw [Fintype.sum_sum_type, MvPolynomial.coe_add]
    simp only [Sum.elim_inl, Sum.elim_inr]
    convert this using 1; ring
  | mul_X P l hP =>
    obtain ⟨ι, _, c, R, h⟩ := hP
    refine ⟨ι × Fin F.m, inferInstance, fun z => c z.1 * F.M l z.2,
      fun z => R z.1 * MvPolynomial.X (Sum.inl z.2), ?_⟩
    have e1 : ∑ z : ι × Fin F.m, C (c z.1 * F.M l z.2) * substAtYZero F (R z.1 * MvPolynomial.X (Sum.inl z.2)) =
        (∑ i, C (c i) * substAtYZero F (R i)) * frameCoord l := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [frameCoord_eq_sum F l, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [substAtYZero_mul, substAtYZero_X, map_mul]; ring
    rw [e1, MvPolynomial.coe_mul, MvPolynomial.coe_X]
    have h1 := memSpanRestrictedMultipliers_mul (X l) (isRestricted_X l) h
    have h2 := memSpanRestrictedMultipliers_mul _ (isRestricted_sum_C_mul_substAtYZero F c R) (memSpanRestrictedMultipliers_X_sub_frameCoord F l)
    convert memSpanRestrictedMultipliers_add h1 h2 using 1; ring

lemma supNorm_rename_le {m m' : ℕ} (e : Fin m ↪ Fin m') {G : MvPowerSeries (Fin m) E} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ I, ‖coeff I G‖ ≤ c) : Desingularization.NonarchimedeanAnalysis.supNorm (rename e G) ≤ c :=
  supNorm_le_of_forall_norm_coeff_le fun K => by
    rw [coeff_rename_of_embedding]; split_ifs
    · exact h _
    · simpa using hc

lemma supNorm_sum_C_mul_frameCoord_le {m : ℕ} (b : Fin m → E) {c : ℝ} (hc : 0 ≤ c) (h : ∀ l, ‖b l‖ ≤ c) :
    Desingularization.NonarchimedeanAnalysis.supNorm (∑ l, C (b l) * (frameCoord l : MvPowerSeries (Fin m) E)) ≤ c :=
  supNorm_le_of_forall_norm_coeff_le fun I => by
    classical
    rw [map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc fun l _ => ?_
    rw [coeff_C_mul, norm_mul]
    have : ‖coeff I (frameCoord l : MvPowerSeries (Fin m) E)‖ ≤ 1 := by
      unfold frameCoord; split_ifs
      · rw [coeff_one]; split_ifs <;> simp
      · rw [coeff_X]; split_ifs <;> simp
    calc _ ≤ c * 1 := mul_le_mul (h l) this (norm_nonneg _) hc
      _ = c := mul_one c

lemma restrictYZero_rename_inl {m M1 : ℕ} (G : MvPowerSeries (Fin m) E) :
    restrictYZero (rename (⟨Sum.inl, Sum.inl_injective⟩ : Fin m ↪ Fin m ⊕ Fin M1) G) = G := by
  ext J
  change coeff (Finsupp.mapDomain Sum.inl J) (rename _ G) = _
  rw [coeff_rename_of_embedding, if_pos]
  · congr 2
    ext l
    simp [Finsupp.comapDomain_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
  · intro t ht
    exact Finsupp.mapDomain_notin_range _ _ ht

lemma isWeightedRestricted_rename_inl {m M1 : ℕ} {G : MvPowerSeries (Fin m) E} (hG : Desingularization.NonarchimedeanAnalysis.IsRestricted G) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    IsWeightedRestricted 1 ε (rename (⟨Sum.inl, Sum.inl_injective⟩ : Fin m ↪ Fin m ⊕ Fin M1) G) := by
  classical
  intro δ hδ
  apply ((hG δ hδ).image (Finsupp.mapDomain Sum.inl)).subset
  intro K hK
  simp only [Set.mem_setOf_eq, one_pow, mul_one] at hK
  have hle : δ ≤ ‖coeff K (rename (⟨Sum.inl, Sum.inl_injective⟩ : Fin m ↪ Fin m ⊕ Fin M1) G)‖ :=
    hK.trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ h0 h1))
  rw [coeff_rename_of_embedding] at hle
  split_ifs at hle with h
  · refine ⟨_, hle, ?_⟩
    ext t
    rcases t with l | r
    · simp [Finsupp.mapDomain_apply_of_injective Sum.inl_injective, Finsupp.comapDomain_apply]
    · rw [Finsupp.mapDomain_notin_range _ _ (by rintro ⟨l, hl⟩; cases hl)]
      exact (h _ (by rintro ⟨l, hl⟩; cases hl)).symm
  · simp at hle; linarith

lemma memIdealRelationsAtZeroWithUnit_restrictYZero (F : FrobeniusFiniteFrame p E κ) {ε : ℝ} {G : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E} (h : F.MemRelationIdealWithUnit 1 ε G) :
    F.MemIdealRelationsAtZeroWithUnit (restrictYZero G) := by
  obtain ⟨q, q', q0, hq, -, hq0, rfl⟩ := h
  refine ⟨fun i => restrictYZero (q i), restrictYZero q0, fun i => isRestricted_restrictYZero le_rfl (hq i), isRestricted_restrictYZero le_rfl hq0, ?_⟩
  have hX : setYZeroRingHom (M1 := F.M1) (X (Sum.inl ⟨0, F.m_pos⟩) : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E) = X ⟨0, F.m_pos⟩ :=
    killCompl_X (R := E) (e := (⟨Sum.inl, Sum.inl_injective⟩ : Fin F.m ↪ Fin F.m ⊕ Fin F.M1)) _
  simp only [FrobeniusFiniteFrame.relationsAtZero, restrictYZero_eq_setYZeroRingHom, map_add, map_sum, map_mul, map_sub, map_one, setYZeroRingHom_X_inr, mul_zero, Finset.sum_const_zero,
    add_zero, hX]

end

section
variable {p : ℕ} {E Pf κ : Type u} [NormedField E] [IsUltrametricDist E] [NormedField Pf] [IsUltrametricDist Pf]
  [CompleteSpace Pf] [Field κ]

theorem exists_unit_mul_mem_of_evalFrame_eq_zero [CharP E p] [CompleteSpace E] (F : FrobeniusFiniteFrame p E κ) (ι : E →+* Pf) (x : Fin F.m → Pf) (hι : ∀ y, ‖ι y‖ = ‖y‖)
    (hfv : IsFrameValues p F ι x) (hind : IsPIndependentOverClosure p F ι x) (h0 : ∀ i, evalFrame ι x (F.relationsAtZero i) = 0) :
    ∃ ε₀ : MvPowerSeries (Fin F.m) E, Desingularization.NonarchimedeanAnalysis.IsRestricted ε₀ ∧ evalFrame ι x ε₀ = 1 ∧
      ∀ G, Desingularization.NonarchimedeanAnalysis.IsRestricted G → evalFrame ι x G = 0 → F.MemIdealRelationsAtZeroWithUnit (ε₀ * G) := by
  obtain ⟨e, he, h1, hG⟩ := existsIdempotentPIndepClosure_of_values p (existsIdempotentPIndepValues p) E Pf κ F ι x 1 (1 / 2) hι hfv le_rfl (by norm_num) (by norm_num)
    (by rw [mul_one]; exact F.ρ_lt) hind h0
  refine ⟨restrictYZero e, isRestricted_restrictYZero le_rfl he, h1, fun G hr hz => ?_⟩
  have := memIdealRelationsAtZeroWithUnit_restrictYZero F (hG _ (isWeightedRestricted_rename_inl hr (by norm_num) (by norm_num)) (by rw [restrictYZero_rename_inl]; exact hz))
  rwa [restrictYZero_mul, restrictYZero_rename_inl] at this

lemma evalFrame_eq_zero_of_memSpanRestrictedMultipliers (F : FrobeniusFiniteFrame p E κ) (ι : E →+* Pf) (x : Fin F.m → Pf) (hι : ∀ y, ‖ι y‖ ≤ ‖y‖) (hfv : IsFrameValues p F ι x)
    (h0 : ∀ i, evalFrame ι x (F.relationsAtZero i) = 0) {A : MvPowerSeries (Fin F.m) E} (hA : MemSpanRestrictedMultipliers (idealGenerators F) A) : evalFrame ι x A = 0 := by
  obtain ⟨q, hq, rfl⟩ := hA
  rw [evalFrame_sum hι hfv.2.1 _ _ fun i _ => isRestricted_mul (hq i) (isRestricted_idealGenerators F i)]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [evalFrame_mul hι hfv.2.1 (hq i) (isRestricted_idealGenerators F i)]
  have : evalFrame ι x (idealGenerators F i) = 0 := by
    unfold idealGenerators; split_ifs
    · exact h0 _
    · rw [evalFrame_sub hι hfv.2.1 (isRestricted_X _) isRestricted_one, evalFrame_X, evalFrame_one, hfv.1, sub_self]
  rw [this, mul_zero]

lemma evalFrame_sum_C_mul_substAtYZero (F : FrobeniusFiniteFrame p E κ) (ι : E →+* Pf) (x : Fin F.m → Pf) (hι : ∀ y, ‖ι y‖ ≤ ‖y‖) (hx : ∀ l, ‖x l‖ ≤ 1)
    {ι' : Type} [Fintype ι'] (c : ι' → E) (Q : ι' → MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) :
    evalFrame ι x (∑ i, C (c i) * substAtYZero F (Q i)) = ∑ i, ι (c i) * evalPolynomialAtGenerators F ι x (Q i) := by
  rw [evalFrame_sum hι hx _ _ fun i _ => isRestricted_mul (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _) (isRestricted_substAtYZero F _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [evalFrame_mul hι hx (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _) (isRestricted_substAtYZero F _), evalFrame_C]
  exact congrArg _ (isRestricted_and_evalFrame_restrictYZero_eq F ι x hι hx (Q i)).2

lemma evalFrame_sum_C_mul_frameCoord {m : ℕ} (ι : E →+* Pf) (x : Fin m → Pf) (hm : 0 < m) (hι : ∀ y, ‖ι y‖ ≤ ‖y‖) (hx : ∀ l, ‖x l‖ ≤ 1)
    (hx0 : x ⟨0, hm⟩ = 1) (b : Fin m → E) : evalFrame ι x (∑ l, C (b l) * frameCoord l) = ∑ l, ι (b l) * x l := by
  rw [evalFrame_sum hι hx _ _ fun l' _ => isRestricted_mul (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _) (isRestricted_frameCoord l')]
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [evalFrame_mul hι hx (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _) (isRestricted_frameCoord l'), evalFrame_C, evalFrame_frameCoord ι x hm hx0]

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameEnlargementMatrix
