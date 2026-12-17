import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.ModelControlsIdeal
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IdealControl
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem log_sub_log_le_iff_le_exp_mul {α β t : ℝ} (ha : 0 < α) (hb : 0 < β) : Real.log α - Real.log β ≤ t ↔ α ≤ Real.exp t * β := by
  rw [sub_le_iff_le_add, Real.log_le_iff_le_exp ha, Real.exp_add, Real.exp_log hb]

theorem idealNorm_pos (L : CommutativeAlgebraHypotheses k) {A : LocalizedFrame k} {J : IdealSheaf k A.K} (hJ : A.F.IsAdmissibleIdeal A.space J) {w : A.Point} (hw : w ∈ A.F.tube A.space) :
    0 < A.idealNorm J w := by
  obtain ⟨R₀, C⟩ := exists_hasUniqueCenter L.localResolutionHypotheses hw
  exact (C.exists_eq_idealNorm_and_pos_and_le L.localResolutionHypotheses hJ).2.1

theorem isDominatedAt_powIdeal (C : OrderCalculus k) {A : LocalizedFrame k} {s a : IdealSheaf k A.K} (hs : A.F.IsAdmissibleIdeal A.space s) (ha : A.F.IsAdmissibleIdeal A.space a) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) (h : A.IsDominatedAt s a w) (n : ℕ) : A.IsDominatedAt s (powIdeal a n) w := by
  have o := C.see.ops A s a a hs ha ha w hw
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [powIdeal_zero]
    exact o.2.2.2.1.2 (o.2.2.2.2.1 h)
  · exact (o.2.2.1 n hn).2 h

theorem isDominatedAt_powMulBoundaryPow (C : OrderCalculus k) {A : LocalizedFrame k} {s a : IdealSheaf k A.K} (hs : A.IsStable s) (ha : A.IsStable a) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) (h : A.IsDominatedAt s a w) (N U : ℕ) : A.IsDominatedAt s (powMulBoundaryPow A.F a N U) w := by
  have st := C.see.st A
  have hπ := st.2.1
  have gd := (C.see.ops A s a a hs.1 ha.1 ha.1 w hw).2.2.2.2.1 h
  have sπ := ((C.see.ops A s a a hs.1 ha.1 ha.1 w hw).2.2.2.2.2 gd).2
  exact ((C.see.ops A s _ _ hs.1 ((st.2.2 a a ha ha).2.2 N).1 ((st.2.2 _ _ hπ hπ).2.2 U).1 w hw).1).2
    ⟨isDominatedAt_powIdeal C hs.1 ha.1 hw h N, isDominatedAt_powIdeal C hs.1 hπ.1 hw sπ U⟩

def localizingOpen (A : LocalizedFrame k) (s₂ E a' b' : IdealSheaf k A.K) : BirationalSpace k A.K :=
  {R ∈ normalizedBlowup A.space s₂ | pullback A.space b' R ⊆ pullback A.space a' R} ∪
    ({R ∈ normalizedBlowup A.space s₂ | IsLogRegular A.boundaryIdeal R} ∩ {R ∈ normalizedBlowup A.space s₂ | IsPrincipalAt (pullback A.space E) R})

theorem mem_tube_singleton {A : LocalizedFrame k} {w : A.Point} (hw : w ∈ A.F.tube A.space) {R} (c : w.HasCenterOn R) : w ∈ A.F.tube {R} :=
  ⟨hw.1, hw.2.1, R, rfl, c⟩

theorem exists_mem_localizingOpen_isCenterOnModel (L : CommutativeAlgebraHypotheses k) (C : OrderCalculus k) {A : LocalizedFrame k} {J a b I₀ s₁ : IdealSheaf k A.K} {x : ℝ} {N U U' : ℕ}
    (hJ : A.IsStable J) (ha : A.IsStable a) (hb : A.IsStable b) (h₀ : A.IsStable I₀) (h₁ : A.IsStable s₁) (hr : IsLogRefinement A.F I₀ s₁)
    (hst : ∀ w ∈ A.F.tube A.space, A.IsDominatedAt I₀ (mulIdeal (mulIdeal J (mulIdeal a b)) (addIdeal (powMulBoundaryPow A.F a N U') (powMulBoundaryPow A.F b N U))) w →
      IsPrincipalAtCenter A.F s₁ (mulIdeal (mulIdeal J (mulIdeal a b)) (addIdeal (powMulBoundaryPow A.F a N U') (powMulBoundaryPow A.F b N U))) w)
    (n₂ : Real.exp (-1) ^ U ≤ Real.exp x ^ N * Real.exp (-1) ^ U' * Real.exp (-1))
    {w : A.Point} (hw : w ∈ A.F.normalizedTube) (hyp : A.logIdealNorm a w - A.logIdealNorm b w ≤ x → A.IsDominatedAt I₀ J w ∧ A.IsDominatedAt I₀ a w ∧ A.IsDominatedAt I₀ b w) :
    ∃ R ∈ localizingOpen A (mulIdeal s₁ (addIdeal (powMulBoundaryPow A.F a N U') (powMulBoundaryPow A.F b N U))) (mulIdeal J (mulIdeal a b)) (powMulBoundaryPow A.F a N U') (powMulBoundaryPow A.F b N U),
      IsCenterOnBlowup A.F (mulIdeal s₁ (addIdeal (powMulBoundaryPow A.F a N U') (powMulBoundaryPow A.F b N U))) w R := by
  have st := (C.see.st A).2.2
  have ha' := isStableIdeal_powMulBoundaryPow L.localResolutionHypotheses A.c ha N U'
  have hb' := isStableIdeal_powMulBoundaryPow L.localResolutionHypotheses A.c hb N U
  have he := (st _ _ ha' hb').2.1
  have hE := (st _ _ hJ (st _ _ ha hb).1).1
  have h₂ := (st _ _ h₁ he).1
  obtain ⟨R₂, c₂, -⟩ := C.cn.ex h₂.1 hw.1
  have pe : IsPrincipalAt (pullback A.space (addIdeal (powMulBoundaryPow A.F a N U') (powMulBoundaryPow A.F b N U))) R₂ :=
    ((C.cn.pr_mul h₂.1 h₁.1 he.1 c₂.1).1 (isPrincipalAt_pullback_of_mem_normalizedBlowup L h₂.1 c₂.1)).2
  by_cases hc : A.idealNorm (powMulBoundaryPow A.F b N U) w ≤ A.idealNorm (powMulBoundaryPow A.F a N U') w
  · refine ⟨R₂, Or.inl ⟨c₂.1, ?_⟩, c₂⟩
    exact (C.cn.level h₂.1 ha'.1 hb'.1 c₂.1 pe (mem_tube_singleton hw.1 c₂.2)).2 hc
  · replace hc := not_le.1 hc
    rw [idealNorm_powMulBoundaryPow L ha.1.1 hw, idealNorm_powMulBoundaryPow L hb.1.1 hw] at hc
    have pa := idealNorm_pos L ha.1 hw.1
    have pb := idealNorm_pos L hb.1 hw.1
    have lt := lt_mul_of_pow_mul_exp_lt pb (Real.exp_pos x) n₂ hc
    obtain ⟨sJ, sa, sb⟩ := hyp ((log_sub_log_le_iff_le_exp_mul pa pb).2 lt.le)
    have o := C.see.ops A I₀
    have sE : A.IsDominatedAt I₀ (mulIdeal J (mulIdeal a b)) w :=
      ((o J _ h₀.1 hJ.1 (st _ _ ha hb).1.1 w hw.1).1).2 ⟨sJ, ((o a b h₀.1 ha.1 hb.1 w hw.1).1).2 ⟨sa, sb⟩⟩
    have se := (o _ _ h₀.1 ha'.1 hb'.1 w hw.1).2.1 (isDominatedAt_powMulBoundaryPow C h₀ ha hw.1 sa N U') (isDominatedAt_powMulBoundaryPow C h₀ hb hw.1 sb N U)
    obtain ⟨R, c, -, g, pE, -, -⟩ := exists_isLogRegular_isPrincipalAt_of_isDominatedAt L C h₀ hE he h₁ hr hst hw.1 sE se
    exact ⟨R, Or.inr ⟨⟨c.1, g⟩, ⟨c.1, pE⟩⟩, c⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IdealControl
