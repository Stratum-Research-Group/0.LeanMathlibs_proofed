import Desingularization.LogResolution.FFiniteResolution.GroundChange.FrameEvaluation
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameEnlargementMatrix
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan

section
variable {p : ℕ} {E Pf κ : Type u} [NormedField E] [IsUltrametricDist E] [NormedField Pf] [IsUltrametricDist Pf]
  [Field κ]

noncomputable def generatorValue (F : FrobeniusFiniteFrame p E κ) (ι : E →+* Pf) (x : Fin F.m → Pf) (i : Fin F.m ⊕ Fin F.M1) : Pf :=
  evalFrame ι x (restrictYZero (frameLinearForms F.M F.a i))

noncomputable def coeffValue (F : FrobeniusFiniteFrame p E κ) (ι : E →+* Pf) (x : Fin F.m → Pf) (c : κ) : Pf := evalFrame ι x (restrictYZero (F.alT c))

noncomputable def evalPolynomialAtGenerators (F : FrobeniusFiniteFrame p E κ) (ι : E →+* Pf) (x : Fin F.m → Pf) (Q : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) :
    Pf := ∑ s ∈ Q.support, coeffValue F ι x (Q.coeff s) * s.prod fun j n => generatorValue F ι x j ^ n

lemma isRestricted_restrictYZero_approxHomTaylor (F : FrobeniusFiniteFrame p E κ) (c : κ) : Desingularization.NonarchimedeanAnalysis.IsRestricted (restrictYZero (F.alT c)) :=
  isRestricted_restrictYZero le_rfl (F.alT_in 1 0 le_rfl le_rfl (by norm_num) (by rw [mul_one]; exact F.ρ_lt) c)

lemma isRestricted_restrictYZero_frameLinearForms (F : FrobeniusFiniteFrame p E κ) (i : Fin F.m ⊕ Fin F.M1) : Desingularization.NonarchimedeanAnalysis.IsRestricted (restrictYZero (frameLinearForms F.M F.a i)) := by
  rw [restrictYZero_eq_setYZeroRingHom]
  rcases i with l | r
  · simp only [frameLinearForms, Sum.elim_inl, map_sum, map_mul, setYZeroRingHom_C, setYZeroRingHom_frameCoordInl]
    exact isRestricted_sum _ _ fun l' _ => isRestricted_mul (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _) (isRestricted_frameCoord l')
  · simp only [frameLinearForms, Sum.elim_inr, map_sum, map_mul, map_add, setYZeroRingHom_C, setYZeroRingHom_frameCoordInl, setYZeroRingHom_X_inr, zero_add]
    exact isRestricted_sum _ _ fun l _ => isRestricted_mul (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _)
      (isRestricted_sum _ _ fun l' _ => isRestricted_mul (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _) (isRestricted_frameCoord l'))

lemma restrictYZero_add {m M1 : ℕ} (a b : MvPowerSeries (Fin m ⊕ Fin M1) E) : restrictYZero (a + b) = restrictYZero a + restrictYZero b := by
  simp only [restrictYZero_eq_setYZeroRingHom, map_add]

lemma restrictYZero_mul {m M1 : ℕ} (a b : MvPowerSeries (Fin m ⊕ Fin M1) E) : restrictYZero (a * b) = restrictYZero a * restrictYZero b := by
  simp only [restrictYZero_eq_setYZeroRingHom, map_mul]

lemma restrictYZero_sub {m M1 : ℕ} (a b : MvPowerSeries (Fin m ⊕ Fin M1) E) : restrictYZero (a - b) = restrictYZero a - restrictYZero b := by
  simp only [restrictYZero_eq_setYZeroRingHom, map_sub]

variable [CompleteSpace Pf]

noncomputable def coeffValueRingHom (F : FrobeniusFiniteFrame p E κ) (ι : E →+* Pf) (x : Fin F.m → Pf) (hι : ∀ y, ‖ι y‖ ≤ ‖y‖)
    (hx : ∀ l, ‖x l‖ ≤ 1) : κ →+* Pf where
  toFun := coeffValue F ι x
  map_one' := by simp only [coeffValue, map_one, restrictYZero_eq_setYZeroRingHom, evalFrame_one]
  map_mul' c d := by
    simp only [coeffValue, map_mul, restrictYZero_eq_setYZeroRingHom]
    rw [← restrictYZero_eq_setYZeroRingHom, ← restrictYZero_eq_setYZeroRingHom]
    exact evalFrame_mul hι hx (isRestricted_restrictYZero_approxHomTaylor F c) (isRestricted_restrictYZero_approxHomTaylor F d)
  map_zero' := by simp only [coeffValue, map_zero, restrictYZero_eq_setYZeroRingHom, evalFrame_eq_evalSeriesVia, evalSeriesVia_zero]
  map_add' c d := by
    simp only [coeffValue, map_add, restrictYZero_eq_setYZeroRingHom]
    rw [← restrictYZero_eq_setYZeroRingHom, ← restrictYZero_eq_setYZeroRingHom]
    exact evalFrame_add hι hx (isRestricted_restrictYZero_approxHomTaylor F c) (isRestricted_restrictYZero_approxHomTaylor F d)

lemma evalPolynomialAtGenerators_eq_eval₂ (F : FrobeniusFiniteFrame p E κ) (ι : E →+* Pf) (x : Fin F.m → Pf) (hι : ∀ y, ‖ι y‖ ≤ ‖y‖)
    (hx : ∀ l, ‖x l‖ ≤ 1) (Q : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) :
    evalPolynomialAtGenerators F ι x Q = MvPolynomial.eval₂ (coeffValueRingHom F ι x hι hx) (generatorValue F ι x) Q := by
  rw [MvPolynomial.eval₂_eq]; rfl

lemma isRestricted_and_evalFrame_restrictYZero_eq (F : FrobeniusFiniteFrame p E κ) (ι : E →+* Pf) (x : Fin F.m → Pf) (hι : ∀ y, ‖ι y‖ ≤ ‖y‖)
    (hx : ∀ l, ‖x l‖ ≤ 1) (Q : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (restrictYZero (MvPolynomial.eval₂ F.alT (frameLinearForms F.M F.a) Q)) ∧
      evalFrame ι x (restrictYZero (MvPolynomial.eval₂ F.alT (frameLinearForms F.M F.a) Q)) = evalPolynomialAtGenerators F ι x Q := by
  rw [evalPolynomialAtGenerators_eq_eval₂ F ι x hι hx]
  induction Q using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.eval₂_C]
    exact ⟨isRestricted_restrictYZero_approxHomTaylor F c, rfl⟩
  | add P Q hP hQ =>
    rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_add, restrictYZero_add]
    refine ⟨isRestricted_add hP.1 hQ.1, ?_⟩
    rw [evalFrame_add hι hx hP.1 hQ.1, hP.2, hQ.2]
  | mul_X P i hP =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X, restrictYZero_mul]
    refine ⟨isRestricted_mul hP.1 (isRestricted_restrictYZero_frameLinearForms F i), ?_⟩
    rw [evalFrame_mul hι hx hP.1 (isRestricted_restrictYZero_frameLinearForms F i), hP.2]
    rfl

structure FrameEnlargement (F : FrobeniusFiniteFrame p E κ) (ι : E →+* Pf) (x : Fin F.m → Pf) (F' : FrobeniusFiniteFrame p E κ) (x' : Fin F'.m → Pf)
    (e : Fin F.m ↪ Fin F'.m) (e1 : Fin F.M1 ↪ Fin F'.M1)
    (ψ : Fin F'.m ⊕ Fin F'.M1 → MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) : Prop where
  xe : ∀ l, x' (e l) = x l
  fv : IsFrameValues p F' ι x'
  aacl : closureAdjoinRange ι x' ⊆ closureAdjoinRange ι x
  eP : F'.P = F.P
  eρ : F'.ρ = F.ρ
  eal : F'.al = F.al
  ej : ∃ hj : F'.j = F.j, ∀ s, F'.u (Fin.cast hj.symm s) = F.u s
  es0 : ∃ h0 : F'.e0 = F.e0, ∀ i, F'.s0 (Fin.cast h0.symm i) = F.s0 i
  ess : ∃ h1 : F'.e'' = F.e'', (∀ b, F'.ss (Fin.cast h1.symm b) = F.ss b) ∧
    ∀ b, F'.ssIdx (Fin.cast h1.symm b) = Sum.map e e1 (F.ssIdx b)
  ent : ∃ hnt : F'.nt = F.nt, ∀ i, F'.tIdx (Fin.cast hnt.symm i) = e1 (F.tIdx i)
  ezero : e ⟨0, F.m_pos⟩ = ⟨0, F'.m_pos⟩
  eM : ∀ l l', F'.M (e l) (e l') = F.M l l'
  eM0 : ∀ l (l'' : Fin F'.m), l'' ∉ Set.range e → F'.M (e l) l'' = 0
  ea : ∀ r l, F'.a (e1 r) (e l) = F.a r l
  ea0 : ∀ r (l'' : Fin F'.m), l'' ∉ Set.range e → F'.a (e1 r) l'' = 0
  eτ : ∃ hτ : F'.mτ = F.mτ, ∀ b, F'.Tpol (Fin.cast hτ.symm b) = MvPolynomial.rename (Sum.map e e1) (F.Tpol b)
  ψX : ∀ i, ψ (Sum.map e e1 i) = MvPolynomial.X i
  ideal : ∀ Q : MvPolynomial (Fin F'.m ⊕ Fin F'.M1) κ,
    MvPolynomial.aeval ψ Q ∈ Ideal.span (Set.range F.f) ↔ Q ∈ Ideal.span (Set.range F'.f)
  ealT : ∀ c, F'.alT c = rename (e.sumMap e1) (F.alT c)
  ehXY : ∀ i, frameLinearForms F'.M F'.a (Sum.map e e1 i) = rename (e.sumMap e1) (frameLinearForms F.M F.a i)
  val : ∀ i, generatorValue F' ι x' i = evalPolynomialAtGenerators F ι x (ψ i)

variable {F : FrobeniusFiniteFrame p E κ} {ι : E →+* Pf} {x : Fin F.m → Pf} {F' : FrobeniusFiniteFrame p E κ} {x' : Fin F'.m → Pf}
  {e : Fin F.m ↪ Fin F'.m} {e1 : Fin F.M1 ↪ Fin F'.M1}
  {ψ : Fin F'.m ⊕ Fin F'.M1 → MvPolynomial (Fin F.m ⊕ Fin F.M1) κ}

lemma coeffValue_eq_of_frameEnlargement (h : FrameEnlargement F ι x F' x' e e1 ψ) (c : κ) : coeffValue F' ι x' c = coeffValue F ι x c := by
  unfold coeffValue
  rw [h.ealT, restrictYZero_rename, evalFrame_rename ι e x x' h.xe]

lemma aeval_rename_of_frameEnlargement (h : FrameEnlargement F ι x F' x' e e1 ψ) (Q : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) :
    MvPolynomial.aeval ψ (MvPolynomial.rename (Sum.map e e1) Q) = Q := by
  rw [MvPolynomial.aeval_rename]
  have : ψ ∘ Sum.map e e1 = MvPolynomial.X := funext h.ψX
  rw [this, MvPolynomial.aeval_X_left_apply]

lemma evalPolynomialAtGenerators_eq_aeval_of_frameEnlargement (h : FrameEnlargement F ι x F' x' e e1 ψ) (hι : ∀ y, ‖ι y‖ ≤ ‖y‖) (hx : ∀ l, ‖x l‖ ≤ 1)
    (Q : MvPolynomial (Fin F'.m ⊕ Fin F'.M1) κ) : evalPolynomialAtGenerators F' ι x' Q = evalPolynomialAtGenerators F ι x (MvPolynomial.aeval ψ Q) := by
  have hx' : ∀ l, ‖x' l‖ ≤ 1 := h.fv.2.1
  rw [evalPolynomialAtGenerators_eq_eval₂ F' ι x' hι hx', evalPolynomialAtGenerators_eq_eval₂ F ι x hι hx]
  change MvPolynomial.eval₂Hom (coeffValueRingHom F' ι x' hι hx') (generatorValue F' ι x') Q =
    ((MvPolynomial.eval₂Hom (coeffValueRingHom F ι x hι hx) (generatorValue F ι x)).comp (MvPolynomial.aeval ψ).toRingHom) Q
  congr 1
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
  · simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, RingHom.coe_comp, Function.comp_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    exact coeffValue_eq_of_frameEnlargement h c
  · simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, RingHom.coe_comp, Function.comp_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
    rw [h.val i, evalPolynomialAtGenerators_eq_eval₂ F ι x hι hx]

lemma evalPolynomialAtGenerators_eq_zero_of_mem_span (F : FrobeniusFiniteFrame p E κ) (ι : E →+* Pf) (x : Fin F.m → Pf) (hι : ∀ y, ‖ι y‖ ≤ ‖y‖)
    (hx : ∀ l, ‖x l‖ ≤ 1) (h0 : ∀ i, evalFrame ι x (F.relationsAtZero i) = 0) {Q : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ}
    (hQ : Q ∈ Ideal.span (Set.range F.f)) : evalPolynomialAtGenerators F ι x Q = 0 := by
  rw [evalPolynomialAtGenerators_eq_eval₂ F ι x hι hx]
  change Q ∈ RingHom.ker (MvPolynomial.eval₂Hom (coeffValueRingHom F ι x hι hx) (generatorValue F ι x))
  refine (Ideal.span_le.2 ?_) hQ
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker, MvPolynomial.coe_eval₂Hom, ← evalPolynomialAtGenerators_eq_eval₂ F ι x hι hx,
    ← (isRestricted_and_evalFrame_restrictYZero_eq F ι x hι hx (F.f i)).2]
  exact h0 i

lemma evalFrame_relationsAtZero_eq_zero_of_frameEnlargement (h : FrameEnlargement F ι x F' x' e e1 ψ) (hι : ∀ y, ‖ι y‖ ≤ ‖y‖) (hx : ∀ l, ‖x l‖ ≤ 1)
    (h0 : ∀ i, evalFrame ι x (F.relationsAtZero i) = 0) (i : Fin F'.nf) : evalFrame ι x' (F'.relationsAtZero i) = 0 := by
  have hx' : ∀ l, ‖x' l‖ ≤ 1 := h.fv.2.1
  change evalFrame ι x' (restrictYZero (MvPolynomial.eval₂ F'.alT (frameLinearForms F'.M F'.a) (F'.f i))) = 0
  rw [(isRestricted_and_evalFrame_restrictYZero_eq F' ι x' hι hx' (F'.f i)).2, evalPolynomialAtGenerators_eq_aeval_of_frameEnlargement h hι hx]
  exact evalPolynomialAtGenerators_eq_zero_of_mem_span F ι x hι hx h0 ((h.ideal _).2 (Ideal.subset_span ⟨i, rfl⟩))

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameEnlargementMatrix
