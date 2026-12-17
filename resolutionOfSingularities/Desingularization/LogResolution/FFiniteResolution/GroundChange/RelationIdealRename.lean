import Desingularization.LogResolution.FFiniteResolution.GroundChange.FrameEnlargement
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameEnlargementMatrix
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan

section
variable {p : ℕ} {E κ : Type u} [NormedField E] [IsUltrametricDist E] [Field κ]

lemma isRestricted_restrictYZero_eval₂ (F : FrobeniusFiniteFrame p E κ) (Q : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (restrictYZero (MvPolynomial.eval₂ F.alT (frameLinearForms F.M F.a) Q)) := by
  induction Q using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.eval₂_C]; exact isRestricted_restrictYZero_approxHomTaylor F c
  | add P Q hP hQ => rw [MvPolynomial.eval₂_add, restrictYZero_add]; exact isRestricted_add hP hQ
  | mul_X P i hP =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, restrictYZero_mul]; exact isRestricted_mul hP (isRestricted_restrictYZero_frameLinearForms F i)

lemma isRestricted_relationsAtZero (F : FrobeniusFiniteFrame p E κ) (i : Fin F.nf) : Desingularization.NonarchimedeanAnalysis.IsRestricted (F.relationsAtZero i) := isRestricted_restrictYZero_eval₂ F (F.f i)

noncomputable def idealGenerators (F : FrobeniusFiniteFrame p E κ) : Fin (F.nf + 1) → MvPowerSeries (Fin F.m) E :=
  fun k => if h : (k : ℕ) < F.nf then F.relationsAtZero ⟨k, h⟩ else X ⟨0, F.m_pos⟩ - 1

lemma isRestricted_idealGenerators (F : FrobeniusFiniteFrame p E κ) (k : Fin (F.nf + 1)) : Desingularization.NonarchimedeanAnalysis.IsRestricted (idealGenerators F k) := by
  unfold idealGenerators; split_ifs
  · exact isRestricted_relationsAtZero F _
  · exact isRestricted_sub (isRestricted_X _) isRestricted_one

lemma memIdealRelationsAtZeroWithUnit_iff_memSpanRestrictedMultipliers (F : FrobeniusFiniteFrame p E κ) (G : MvPowerSeries (Fin F.m) E) : F.MemIdealRelationsAtZeroWithUnit G ↔ MemSpanRestrictedMultipliers (idealGenerators F) G := by
  constructor
  · rintro ⟨q, q0, hq, hq0, rfl⟩
    refine ⟨fun k => if h : (k : ℕ) < F.nf then q ⟨k, h⟩ else q0, fun k => ?_, ?_⟩
    · dsimp only; split_ifs
      · exact hq _
      · exact hq0
    · rw [Fin.sum_univ_castSucc]
      simp [idealGenerators]
  · rintro ⟨q, hq, rfl⟩
    refine ⟨fun i => q (Fin.castSucc i), q (Fin.last _), fun i => hq _, hq _, ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp [idealGenerators]

lemma memIdealRelationsAtZeroWithUnit_of_mem_span (F : FrobeniusFiniteFrame p E κ) {Q : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ}
    (hQ : Q ∈ Ideal.span (Set.range F.f)) : F.MemIdealRelationsAtZeroWithUnit (restrictYZero (MvPolynomial.eval₂ F.alT (frameLinearForms F.M F.a) Q)) := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hQ
  refine ⟨fun i => restrictYZero (MvPolynomial.eval₂ F.alT (frameLinearForms F.M F.a) (c i)), 0, fun i => isRestricted_restrictYZero_eval₂ F _,
    Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_zero, ?_⟩
  rw [zero_mul, add_zero]
  change restrictYZero (MvPolynomial.eval₂Hom F.alT (frameLinearForms F.M F.a) _) = _
  rw [map_sum, restrictYZero_eq_setYZeroRingHom, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_mul, ← restrictYZero_eq_setYZeroRingHom, ← restrictYZero_eq_setYZeroRingHom]
  rfl

lemma isRestricted_rename {m m' : ℕ} (f : Fin m ↪ Fin m') {G : MvPowerSeries (Fin m) E} (hG : Desingularization.NonarchimedeanAnalysis.IsRestricted G) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (rename f G) := by
  intro δ hδ
  apply ((hG δ hδ).image (Finsupp.mapDomain f)).subset
  intro K hK
  simp only [Set.mem_ofPred_eq] at hK
  by_contra hn
  have hK0 : K ∉ Set.range (Finsupp.mapDomain f) := by
    rintro ⟨I, rfl⟩
    refine hn ⟨I, ?_, rfl⟩
    simp only [Set.mem_ofPred_eq]
    rwa [← Finsupp.embDomain_eq_mapDomain, coeff_embDomain_rename] at hK
  rw [coeff_rename_eq_zero _ _ hK0, norm_zero] at hK
  linarith

end

section
variable {p : ℕ} {E Pf κ : Type u} [NormedField E] [IsUltrametricDist E] [NormedField Pf] [IsUltrametricDist Pf]
  [Field κ] [CompleteSpace Pf]
variable {F : FrobeniusFiniteFrame p E κ} {ι : E →+* Pf} {x : Fin F.m → Pf} {F' : FrobeniusFiniteFrame p E κ} {x' : Fin F'.m → Pf}
  {e : Fin F.m ↪ Fin F'.m} {e1 : Fin F.M1 ↪ Fin F'.M1}
  {ψ : Fin F'.m ⊕ Fin F'.M1 → MvPolynomial (Fin F.m ⊕ Fin F.M1) κ}

lemma sumMap_comp_sumMap {a b c d g h : ℕ} (e : Fin a ↪ Fin b) (e1 : Fin c ↪ Fin d) (e' : Fin b ↪ Fin g)
    (e1' : Fin d ↪ Fin h) : (⇑(e'.sumMap e1') ∘ ⇑(e.sumMap e1)) = ⇑((e.trans e').sumMap (e1.trans e1')) := by
  funext i; rcases i with i | i <;> rfl

theorem FrameEnlargement.trans {F'' : FrobeniusFiniteFrame p E κ} {x'' : Fin F''.m → Pf} {e' : Fin F'.m ↪ Fin F''.m}
    {e1' : Fin F'.M1 ↪ Fin F''.M1} {ψ' : Fin F''.m ⊕ Fin F''.M1 → MvPolynomial (Fin F'.m ⊕ Fin F'.M1) κ}
    (h : FrameEnlargement F ι x F' x' e e1 ψ) (h' : FrameEnlargement F' ι x' F'' x'' e' e1' ψ') (hι : ∀ y, ‖ι y‖ ≤ ‖y‖)
    (hx : ∀ l, ‖x l‖ ≤ 1) :
    FrameEnlargement F ι x F'' x'' (e.trans e') (e1.trans e1') (fun i => MvPolynomial.aeval ψ (ψ' i)) where
  xe l := by simp only [Function.Embedding.trans_apply, h'.xe, h.xe]
  fv := h'.fv
  aacl := h'.aacl.trans h.aacl
  eP := h'.eP.trans h.eP
  eρ := h'.eρ.trans h.eρ
  eal := h'.eal.trans h.eal
  ej := by
    obtain ⟨hj, hu⟩ := h.ej
    obtain ⟨hj', hu'⟩ := h'.ej
    exact ⟨hj'.trans hj, fun s => by rw [← hu s, ← hu' (Fin.cast hj.symm s)]; rfl⟩
  es0 := by
    obtain ⟨hj, hu⟩ := h.es0
    obtain ⟨hj', hu'⟩ := h'.es0
    exact ⟨hj'.trans hj, fun s => by rw [← hu s, ← hu' (Fin.cast hj.symm s)]; rfl⟩
  ess := by
    obtain ⟨h1, hs, hi⟩ := h.ess
    obtain ⟨h1', hs', hi'⟩ := h'.ess
    refine ⟨h1'.trans h1, fun b => ?_, fun b => ?_⟩
    · rw [← hs b, ← hs' (Fin.cast h1.symm b)]; rfl
    · rw [show Fin.cast (h1'.trans h1).symm b = Fin.cast h1'.symm (Fin.cast h1.symm b) from rfl, hi', hi,
        Sum.map_map]
      rfl
  ent := by
    obtain ⟨hn, ht⟩ := h.ent
    obtain ⟨hn', ht'⟩ := h'.ent
    refine ⟨hn'.trans hn, fun i => ?_⟩
    rw [show Fin.cast (hn'.trans hn).symm i = Fin.cast hn'.symm (Fin.cast hn.symm i) from rfl, ht', ht]
    rfl
  ezero := by simp only [Function.Embedding.trans_apply, h.ezero, h'.ezero]
  eM l l' := by simp only [Function.Embedding.trans_apply, h'.eM, h.eM]
  eM0 l l'' hl := by
    by_cases hr : l'' ∈ Set.range e'
    · obtain ⟨k, rfl⟩ := hr
      have hk : k ∉ Set.range e := fun ⟨j, hj⟩ => hl ⟨j, by simp [hj]⟩
      simp only [Function.Embedding.trans_apply, h'.eM, h.eM0 l k hk]
    · exact h'.eM0 (e l) l'' hr
  ea r l := by simp only [Function.Embedding.trans_apply, h'.ea, h.ea]
  ea0 r l'' hl := by
    by_cases hr : l'' ∈ Set.range e'
    · obtain ⟨k, rfl⟩ := hr
      have hk : k ∉ Set.range e := fun ⟨j, hj⟩ => hl ⟨j, by simp [hj]⟩
      simp only [Function.Embedding.trans_apply, h'.ea, h.ea0 r k hk]
    · exact h'.ea0 (e1 r) l'' hr
  eτ := by
    obtain ⟨hτ, ht⟩ := h.eτ
    obtain ⟨hτ', ht'⟩ := h'.eτ
    refine ⟨hτ'.trans hτ, fun b => ?_⟩
    rw [show Fin.cast (hτ'.trans hτ).symm b = Fin.cast hτ'.symm (Fin.cast hτ.symm b) from rfl, ht', ht,
      MvPolynomial.rename_rename]
    rw [show (Sum.map ⇑e' ⇑e1' ∘ Sum.map ⇑e ⇑e1) = Sum.map ⇑(e.trans e') ⇑(e1.trans e1') from
      funext fun i => by rcases i with i | i <;> rfl]
  ψX i := by
    have : Sum.map (⇑(e.trans e')) (⇑(e1.trans e1')) i = Sum.map e' e1' (Sum.map e e1 i) := by
      rcases i with i | i <;> rfl
    simp only [this, h'.ψX, MvPolynomial.aeval_X, h.ψX]
  ideal Q := by
    have : MvPolynomial.aeval (fun i => MvPolynomial.aeval ψ (ψ' i)) Q =
        MvPolynomial.aeval ψ (MvPolynomial.aeval ψ' Q) := by
      rw [← MvPolynomial.comp_aeval]; rfl
    rw [this, h.ideal, h'.ideal]
  ealT c := by
    rw [h'.ealT, h.ealT]
    simp only [rename_rename, sumMap_comp_sumMap]
  ehXY i := by
    have : Sum.map (⇑(e.trans e')) (⇑(e1.trans e1')) i = Sum.map e' e1' (Sum.map e e1 i) := by
      rcases i with i | i <;> rfl
    rw [this, h'.ehXY, h.ehXY]
    simp only [rename_rename, sumMap_comp_sumMap]
  val i := by rw [h'.val i, evalPolynomialAtGenerators_eq_aeval_of_frameEnlargement h hι hx]

lemma rename_eval₂_of_frameEnlargement (h : FrameEnlargement F ι x F' x' e e1 ψ) (Q : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) :
    rename (e.sumMap e1) (MvPolynomial.eval₂ F.alT (frameLinearForms F.M F.a) Q) =
      MvPolynomial.eval₂ F'.alT (frameLinearForms F'.M F'.a) (MvPolynomial.rename (Sum.map e e1) Q) := by
  rw [MvPolynomial.eval₂_rename]
  induction Q using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval₂_C, h.ealT]
  | add P Q hP hQ => simp only [MvPolynomial.eval₂_add, map_add, hP, hQ]
  | mul_X P i hP =>
    simp only [MvPolynomial.eval₂_mul, map_mul, hP, MvPolynomial.eval₂_X, Function.comp_apply, h.ehXY]

lemma memIdealRelationsAtZeroWithUnit_rename_relationsAtZero (h : FrameEnlargement F ι x F' x' e e1 ψ) (i : Fin F.nf) : F'.MemIdealRelationsAtZeroWithUnit (rename e (F.relationsAtZero i)) := by
  change F'.MemIdealRelationsAtZeroWithUnit (rename e (restrictYZero (MvPolynomial.eval₂ F.alT (frameLinearForms F.M F.a) (F.f i))))
  rw [← restrictYZero_rename e e1, rename_eval₂_of_frameEnlargement h]
  refine memIdealRelationsAtZeroWithUnit_of_mem_span F' ((h.ideal _).1 ?_)
  rw [aeval_rename_of_frameEnlargement h]
  exact Ideal.subset_span ⟨i, rfl⟩

lemma memIdealRelationsAtZeroWithUnit_rename (h : FrameEnlargement F ι x F' x' e e1 ψ) {G : MvPowerSeries (Fin F.m) E} (hG : F.MemIdealRelationsAtZeroWithUnit G) :
    F'.MemIdealRelationsAtZeroWithUnit (rename e G) := by
  obtain ⟨q, q0, hq, hq0, rfl⟩ := hG
  rw [memIdealRelationsAtZeroWithUnit_iff_memSpanRestrictedMultipliers]
  rw [map_add, map_sum, map_mul, map_sub, map_one, rename_X, h.ezero]
  refine memSpanRestrictedMultipliers_add (memSpanRestrictedMultipliers_sum _ _ fun i _ => ?_) ?_
  · rw [map_mul]
    exact memSpanRestrictedMultipliers_mul _ (isRestricted_rename e (hq i)) ((memIdealRelationsAtZeroWithUnit_iff_memSpanRestrictedMultipliers F' _).1 (memIdealRelationsAtZeroWithUnit_rename_relationsAtZero h i))
  · refine memSpanRestrictedMultipliers_mul _ (isRestricted_rename e hq0) ((memIdealRelationsAtZeroWithUnit_iff_memSpanRestrictedMultipliers F' _).1 ⟨fun _ => 0, 1, fun _ => Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_zero,
      isRestricted_one, by simp⟩)

lemma memIdealRelationsAtZeroWithUnit_frameLinearForms_sub_rename (h : FrameEnlargement F ι x F' x' e e1 ψ) (i : Fin F'.m ⊕ Fin F'.M1) :
    F'.MemIdealRelationsAtZeroWithUnit (restrictYZero (frameLinearForms F'.M F'.a i) - rename e (restrictYZero (MvPolynomial.eval₂ F.alT (frameLinearForms F.M F.a) (ψ i)))) := by
  have hQ : (MvPolynomial.X i - MvPolynomial.rename (Sum.map e e1) (ψ i)) ∈ Ideal.span (Set.range F'.f) := by
    refine (h.ideal _).1 ?_
    rw [map_sub, MvPolynomial.aeval_X, aeval_rename_of_frameEnlargement h, sub_self]
    exact Ideal.zero_mem _
  have := memIdealRelationsAtZeroWithUnit_of_mem_span F' hQ
  rwa [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X, ← rename_eval₂_of_frameEnlargement h, restrictYZero_sub, restrictYZero_rename] at this

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameEnlargementMatrix
