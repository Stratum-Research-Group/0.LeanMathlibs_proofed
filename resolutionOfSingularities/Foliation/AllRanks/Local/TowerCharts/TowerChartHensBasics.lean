import Foliation.AllRanks.Local.TowerCharts.TowerChartRationalPieces
import Foliation.AllRanks.Local.Slicing.HenselizationComparisonInValuationRing

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Curves.LocalToGlobal StrictHenselianSetting Curves.Local.Derivations GradedData RuleLists TowerCharts IsLocalRing

theorem isHenselizationAtOrigin_of_eq {k E : Type u} [Field k] [Field E] [Algebra k E] {κ : IntermediateField k E}
    {R R' : Subalgebra k E} {W : Type*} {y : W → R} {y' : W → R'} (h : R = R') (hy : ∀ v, (y v : E) = y' v)
    (H : Statement.RationalCharts.IsHenselizationAtOrigin κ R' y') : Statement.RationalCharts.IsHenselizationAtOrigin κ R y := by
  subst h
  have : y = y' := funext fun v => Subtype.ext (hy v)
  subst this
  exact H

theorem isHenselizationAtOrigin_of_le_henselization {k E : Type u} [Field k] [CharZero k] [Field E] [Algebra k E] (hac : IsAlgClosed E)
    {κ : IntermediateField k E} {R : Subalgebra k E} {W : Type} [Finite W] (y : W → R) (hR : HenselianLocalRing R)
    (hκ : ∀ c ∈ κ, c ∈ R) (hy : ∀ v, y v ∈ maximalIdeal R) (hind : AlgebraicIndependent κ (fun v => (y v : E)))
    (V : ValuationSubring E) (hRV : ∀ z ∈ R, z ∈ V) (hdom : ∀ z ∈ R, V.valuation z = 1 → z⁻¹ ∈ R)
    (htriv : ∀ c : k, c ≠ 0 → V.valuation (algebraMap k E c) = 1)
    (hle : ∀ (hK1 : ∀ c ∈ κ, c ≠ 0 → V.valuation c = 1) (hx : ∀ v, V.valuation (y v : E) < 1),
      Slicing.hensLocalPolyAtOrigin V hac htriv hK1 hx hind ≤ R → R ≤ Slicing.hensLocalPolyAtOrigin V hac htriv hK1 hx hind) :
    Statement.RationalCharts.IsHenselizationAtOrigin κ R y := by
  have := hR
  have hK1 : ∀ c ∈ κ, c ≠ 0 → V.valuation c = 1 := by
    intro c hc h0
    have hu : IsUnit (⟨c, hκ c hc⟩ : R) :=
      isUnit_iff_exists_inv.2 ⟨⟨c⁻¹, hκ _ (inv_mem hc)⟩, Subtype.ext (by simp [h0])⟩
    exact Slicing.valuation_eq_one_of_isUnit_subalgebra V hRV hu
  have hx : ∀ v, V.valuation (y v : E) < 1 := fun v => Slicing.valuation_lt_one_of_mem_maximalIdeal V hRV hdom (hy v)
  have hH2 := Slicing.isHenselizationAtOrigin_hensLocalPolyAtOrigin (V := V) (hac := hac) (htriv := htriv) (hK1 := hK1) (hx := hx)
    (hind := hind)
  have h21 : Slicing.hensLocalPolyAtOrigin V hac htriv hK1 hx hind ≤ R :=
    Slicing.le_henselianSubring_of_isHenselizationAtOrigin hH2 V hac (fun z hz => Slicing.hensLocalPolyAtOrigin_le_valuationSubring z hz) hx R hκ hRV y (fun v => rfl) hy
  exact isHenselizationAtOrigin_of_eq (le_antisymm (hle hK1 hx h21) h21) (fun v => rfl) hH2

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {S : StrictHenselianSetting k Ω E} {L : TowerChartList S} {Cq : Ω → ℝ} {c : TowerChart S.frame S.extendedTower} {M : Fin S.dim → ℝ}

noncomputable def upAlgHom (hS : S.IsStandardRings) (A : Subalgebra k Ω) (hA : ∀ a ∈ A, a ∈ algClosureInCompletion S.residueField) : A →ₐ[k] E where
  toFun a := S.residueEvalInv a
  map_one' := by simpa using CodimOne.CurvesInputs.up_algebraMap_of_isStdRg hS (1 : k)
  map_mul' a b := CodimOne.CurvesInputs.up_mul_of_isStdRg hS (hA _ a.2) (hA _ b.2)
  map_zero' := by simpa using CodimOne.CurvesInputs.up_algebraMap_of_isStdRg hS (0 : k)
  map_add' a b := CodimOne.CurvesInputs.up_add_of_isStdRg hS (hA _ a.2) (hA _ b.2)
  commutes' r := CodimOne.CurvesInputs.up_algebraMap_of_isStdRg hS r

theorem upAlgHom_apply (hS : S.IsStandardRings) (A : Subalgebra k Ω) (hA : ∀ a ∈ A, a ∈ algClosureInCompletion S.residueField) (a : A) :
    upAlgHom hS A hA a = S.residueEvalInv a := rfl

theorem up_xp_eq_chartMonomialCoord (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hc : c.IsTowerChart) (i : Fin S.frame.valueRank) : S.residueEvalInv (c.monomial i) = S.chartMonomialCoord c i := by
  have h := CodimOne.CurvesInputs.chartMonomialCoord_mem_liftFieldAlgClosure_and_ev_chartMonomialCoord_of_isStdRg hS hP.c1L7 hc i
  rw [← h.2]
  exact up_ev_of_mem_liftFieldAlgClosure_of_coefficientFieldLifts_of_isStdRg hP.b2L1 hS h.1

theorem towerRing_le_of_henselianLocal (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (hm : MeetsTowerChartRules S L Cq c M)
    (N : Subalgebra k E) [HenselianLocalRing N] (hNR : N ≤ S.chartScaledHenselization c M)
    (hNmax : ∀ z : N, z ∈ maximalIdeal N ↔ (z : E) ∈ S.positiveValuationSet) (hκN : ∀ a ∈ c.residueField, S.residueEvalInv a ∈ N)
    (hyN : ∀ w, CodimOne.CurvesInputs.chartVariables S c M w ∈ N) : S.chartScaledHenselization c M ≤ N := by
  have hc : c.IsTowerChart := hm.1
  obtain ⟨hhen, hmax⟩ := towerRing_isHenselianLocalAt_Pw hS hP hM hm
  have := hhen
  have hlR : IsLocalRing (S.chartScaledHenselization c M) := hhen.toIsLocalRing
  have hlN : IsLocalRing N := HenselianLocalRing.toIsLocalRing
  obtain ⟨-, -, hH, -⟩ := (hP.c1L7 S.extendedTower (isTower_of_isStdRg hS) c hc).2 S.extendedTower.numBlocks le_rfl
  obtain ⟨hS0R, -, hUP⟩ := hH
  let S0 : Subalgebra k Ω := Algebra.adjoin k ((c.residueField : Set Ω) ∪ Set.range c.monomial ∪
      {v | ∃ p : S.extendedTower.Index, p.1.val < S.extendedTower.numBlocks ∧ c.normalizedCoord p = v})
  have hKa : ∀ a ∈ c.stageRing S.extendedTower.numBlocks, a ∈ algClosureInCompletion S.residueField := fun a ha => CodimOne.CurvesInputs.mem_Ka_of_mem_chart_topRing hS hP.c1L7 hc ha
  have hS0Ka : ∀ a ∈ Algebra.adjoin k ((c.residueField : Set Ω) ∪ Set.range c.monomial ∪
      {v | ∃ p : S.extendedTower.Index, p.1.val < S.extendedTower.numBlocks ∧ c.normalizedCoord p = v}), a ∈ algClosureInCompletion S.residueField := fun a ha => hKa a (hS0R ha)

  have hupR : ∀ a ∈ c.stageRing S.extendedTower.numBlocks, S.residueEvalInv a ∈ S.chartScaledHenselization c M := fun a ha =>
    CodimOne.CurvesInputs.up_mem_R hP.b2L1 hS hP.c1L7 hc M ha
  have hevup : ∀ a ∈ c.stageRing S.extendedTower.numBlocks, S.residueEval (S.residueEvalInv a) = a := fun a ha => CodimOne.CurvesInputs.ev_up_of_isStdRg hS (hKa a ha)

  have hS0N : ∀ s ∈ Algebra.adjoin k ((c.residueField : Set Ω) ∪ Set.range c.monomial ∪
      {v | ∃ p : S.extendedTower.Index, p.1.val < S.extendedTower.numBlocks ∧ c.normalizedCoord p = v}), S.residueEvalInv s ∈ N := by
    intro s hs
    induction hs using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with (hx | ⟨i, rfl⟩) | ⟨p, -, rfl⟩
      · exact hκN x hx
      · rw [up_xp_eq_chartMonomialCoord hS hP hc i]; exact hyN (.inl i)
      · exact hyN (.inr (.inl p))
    | algebraMap r => rw [CodimOne.CurvesInputs.up_algebraMap_of_isStdRg hS r]; exact N.algebraMap_mem r
    | add x y hx hy ihx ihy =>
      rw [CodimOne.CurvesInputs.up_add_of_isStdRg hS (hS0Ka x hx) (hS0Ka y hy)]; exact N.add_mem ihx ihy
    | mul x y hx hy ihx ihy =>
      rw [CodimOne.CurvesInputs.up_mul_of_isStdRg hS (hS0Ka x hx) (hS0Ka y hy)]; exact N.mul_mem ihx ihy

  have mR : ∀ z : S.chartScaledHenselization c M, z ∈ maximalIdeal (S.chartScaledHenselization c M) ↔ ‖S.residueEval (z : E)‖ < 1 := fun z => hmax z
  have mN : ∀ z : N, z ∈ maximalIdeal N ↔ ‖S.residueEval (z : E)‖ < 1 := fun z => hNmax z
  have unitR : ∀ z : S.chartScaledHenselization c M, ¬ ‖S.residueEval (z : E)‖ < 1 → IsUnit z := fun z hz => by
    by_contra hu; exact hz ((mR z).1 ((mem_maximalIdeal _).2 hu))
  have unitN : ∀ z : N, ¬ ‖S.residueEval (z : E)‖ < 1 → IsUnit z := fun z hz => by
    by_contra hu; exact hz ((mN z).1 ((mem_maximalIdeal _).2 hu))

  let φR := (upAlgHom hS _ hS0Ka).codRestrict (S.chartScaledHenselization c M) (fun s => hupR s (hS0R s.2))
  let φN := (upAlgHom hS _ hS0Ka).codRestrict N (fun s => hS0N s s.2)
  have hφR : ∀ s : S0, (‖(s : Ω)‖ < 1 → φR s ∈ maximalIdeal (S.chartScaledHenselization c M)) ∧ (‖(s : Ω)‖ = 1 → IsUnit (φR s)) := by
    intro s
    have e : S.residueEval ((φR s : S.chartScaledHenselization c M) : E) = s := hevup s (hS0R s.2)
    refine ⟨fun h => (mR _).2 (by rw [e]; exact h), fun h => unitR _ (by rw [e, h]; exact lt_irrefl 1)⟩
  have hφN : ∀ s : S0, (‖(s : Ω)‖ < 1 → φN s ∈ maximalIdeal N) ∧ (‖(s : Ω)‖ = 1 → IsUnit (φN s)) := by
    intro s
    have e : S.residueEval ((φN s : N) : E) = s := hevup s (hS0R s.2)
    refine ⟨fun h => (mN _).2 (by rw [e]; exact h), fun h => unitN _ (by rw [e, h]; exact lt_irrefl 1)⟩
  obtain ⟨ψN, ⟨hψNloc, hψNS⟩, -⟩ := hUP N φN hφN
  obtain ⟨ψR, -, huniq⟩ := hUP (S.chartScaledHenselization c M) φR hφR
  let ψup := (upAlgHom hS _ hKa).codRestrict (S.chartScaledHenselization c M) (fun a => hupR a a.2)
  let ψ2 := (Subalgebra.inclusion hNR).comp ψN
  have e1 : ψup = ψR := huniq ψup ⟨fun h hh => (mR _).2 (by
      show ‖S.residueEval (S.residueEvalInv (h : Ω))‖ < 1
      rw [hevup h h.2]; exact hh),
    fun s h hsh => Subtype.ext (by
      show S.residueEvalInv (h : Ω) = S.residueEvalInv (s : Ω)
      rw [hsh])⟩
  have e2 : ψ2 = ψR := huniq ψ2 ⟨fun h hh => (mR _).2 ((mN _).1 (hψNloc h hh)),
    fun s h hsh => Subtype.ext (by
      show ((ψN h : N) : E) = ((φR s : S.chartScaledHenselization c M) : E)
      rw [hψNS s h hsh]; rfl)⟩
  have hRTN : ∀ a (ha : a ∈ c.stageRing S.extendedTower.numBlocks), S.residueEvalInv a ∈ N := by
    intro a ha
    have := congrArg (fun f : c.stageRing S.extendedTower.numBlocks →ₐ[k] S.chartScaledHenselization c M => ((f ⟨a, ha⟩ : S.chartScaledHenselization c M) : E)) (e1.trans e2.symm)
    change S.residueEvalInv a = ((ψN ⟨a, ha⟩ : N) : E) at this
    rw [this]; exact (ψN ⟨a, ha⟩).2

  show Curves.LocalToGlobal.henselizationIn S.strictHenselization S.positiveValuationSet (S.chartRing c ∪ Set.range (S.scaledParam M)) ≤ N
  refine sInf_le ⟨hNR.trans (towerRing_le_Osh hS hP hM hm), ?_, ⟨inferInstance, hNmax⟩⟩
  rintro z (⟨hzF, hzR⟩ | ⟨i, rfl⟩)
  · rw [← up_ev_of_mem_liftFieldAlgClosure_of_coefficientFieldLifts_of_isStdRg hP.b2L1 hS hzF]; exact hRTN _ hzR
  · exact hyN (.inr (.inr i))

end Foliation.AllRanks.Local.TowerCharts
