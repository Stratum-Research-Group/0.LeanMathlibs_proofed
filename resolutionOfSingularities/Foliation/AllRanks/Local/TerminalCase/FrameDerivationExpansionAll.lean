import Foliation.AllRanks.Local.TerminalCase.HashMainPartLattice
import Foliation.AllRanks.Local.TerminalCase.AdaptedTerminalDerivation
import Foliation.AllRanks.Local.TerminalCase.IntegralityBeforeThickData

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.LocalToGlobal StrictHenselianSetting Foliation.AllRanks.Local.DenseDecomposition DenseDecomposition Local.Statement Statement GradedData RuleLists Foliation.Statement TowerCharts

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

def LinearCoeffResiduesAgree {S : StrictHenselianSetting k Ω E} {Ξ : Type} [AddCommGroup Ξ] {TS : TerminalSettingData S Ξ} (CS : TerminalChartData TS) : Prop :=
  ∀ (j : Fin TS.ρ) (l l' : Fin (S.dim - S.numRoots)) (a b : Fin S.dim), (a : ℕ) = S.numRoots + l → (b : ℕ) = S.numRoots + l' →
    S.residueEval (CS.connCoeff j a b) = TS.toCoordData.module₂.connMatrixAt (TS.frame.scaledFrameMatrix S.frame j) l l'

section

theorem chart_cast_mem_lam {K : IntermediateField k Ω} {F : MonomialFrame K} {T1 T2 : BlockTower Ω} (h : T1 = T2) (c : TowerChart F T1)
    (V : Derivation k (T2.stageField F T2.numBlocks) (T2.stageField F T2.numBlocks)) (hV : V ∈ (h ▸ c : TowerChart F T2).logDerivations)
    (hu : ∀ (p : T2.Index) (s : T2.stageField F T2.numBlocks), (s : Ω) = (h ▸ c : TowerChart F T2).normalizedCoord p →
      ((V s : T2.stageField F T2.numBlocks) : Ω) ∈ normLtOneInSubalgebra ((h ▸ c : TowerChart F T2).stageRing T2.numBlocks)) :
    ∃ θ : Derivation k (T1.stageField F T1.numBlocks) (T1.stageField F T1.numBlocks), (∀ a, derivationToFun θ a = derivationToFun V a) ∧ θ ∈ c.logDerivations ∧
      ∀ (p : T1.Index) (s : T1.stageField F T1.numBlocks), (s : Ω) = c.normalizedCoord p → ((θ s : T1.stageField F T1.numBlocks) : Ω) ∈ normLtOneInSubalgebra (c.stageRing T1.numBlocks) := by
  subst h
  exact ⟨V, fun _ => rfl, hV, hu⟩

theorem fr_el_mem_subalgebra {S : StrictHenselianSetting k Ω E} {Ξ : Type} [AddCommGroup Ξ] {TS : TerminalSettingData S Ξ} (hTS : TS.IsTerminalSettingData) (j : Fin TS.ρ)
    (hDj : ∀ a : algClosureInCompletion S.residueField, ((TS.residueFrameDeriv j a : algClosureInCompletion S.residueField) : Ω) = TS.frame.scaledFrameAnchor S.frame j a) {A : Subalgebra k Ω}
    (hA : ∀ i, TS.toCoordData.boundaryLogCoeff S.frame (TS.frame.scaledFrameMatrix S.frame j) i ∈ A) (b : BaseChart S.frame) (hb : b.IsBaseChart) :
    ∀ g ∈ b.lattice, TS.frame.logDerivOfMonomial S.frame j g ∈ A := by
  have hstd : IsStandardFramedSetup S.residueField S.frame := hTS.denseBlock_derivationFree.std
  have hF : S.frame.IsMonomialFrame := hstd.2
  have hxK : ∀ γ ∈ divisibleValueGroup S.residueField, S.frame.valuePow γ ∈ algClosureInCompletion S.residueField := fun γ hγ => hF.valuePow_mem γ hγ
  have hDF : IsStandardDenseData (TS.denseBlockData j) :=
    ⟨hTS.denseBlock_derivationFree.std, hTS.denseBlock_derivationFree.maxThick, hTS.denseBlock_derivationFree.tower_mem, hTS.denseBlock_derivationFree.z_mem, hTS.denseBlock_derivationFree.z_indep,
      hTS.denseBlock_derivationFree.z_span, hTS.denseBlock_derivationFree.Rf_isChart⟩
  haveI : CharZero k := hstd.1.1
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have hel : ∀ {γ : ℝ}, γ ∈ divisibleValueGroup S.residueField → (TS.denseBlockData j).logDerivXPow γ = TS.frame.logDerivOfMonomial S.frame j γ :=
    fun hγ => logDerivXPow_eq_el hF hDj hγ
  have hGQ : ∀ {γ : ℝ}, γ ∈ b.lattice → γ ∈ divisibleValueGroup S.residueField := fun h =>
    (AddSubgroup.closure_le (K := (divisibleValueGroup S.residueField).toAddSubgroup)).2 (by rintro _ ⟨i, rfl⟩; exact hb.exponent_mem i) h
  have hRat : ∀ q : ℚ, (q : Ω) ∈ A := fun q => by
    have := A.algebraMap_mem (q : k)
    rwa [map_ratCast] at this
  have hvx : ∀ l, addValReal (S.frame.valueCoord l) ∈ divisibleValueGroup S.residueField := fun l =>
    Submodule.subset_span ⟨S.frame.valueCoord l, ⟨hF.valueCoord_mem l, hF.valueCoord_ne_zero l⟩, rfl⟩
  have hgen : ∀ l, (TS.denseBlockData j).logDerivXPow (b.exponent l) ∈ A := by
    intro l
    obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (hF.valueCoord_span _ (hb.exponent_mem l))
    have e : b.exponent l = ∑ i, (w i : ℝ) * addValReal (S.frame.valueCoord i) := by
      rw [← hw]; exact Finset.sum_congr rfl fun i _ => by rw [Rat.smul_def]
    rw [e, logDerivXPow_rat_combination (TS.denseBlockData j) hDF hxK w _ hvx]
    refine Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (hRat _) ?_
    rw [hel (hvx i)]
    unfold TerminalFrame.logDerivOfMonomial
    rw [hF.valuePow_valueCoord i]
    exact hA i
  intro g hg
  have key : (TS.denseBlockData j).logDerivXPow g ∈ A := by
    have hg' : g ∈ AddSubgroup.closure (Set.range b.exponent) := hg
    induction hg' using AddSubgroup.closure_induction with
    | mem x hx => obtain ⟨l, rfl⟩ := hx; exact hgen l
    | zero => rw [(TS.denseBlockData j).logDerivXPow_zero hF]; exact zero_mem _
    | add x y hx hy ihx ihy =>
        rw [(TS.denseBlockData j).logDerivXPow_add hF hxK (hGQ hx) (hGQ hy)]; exact add_mem (ihx hx) (ihy hy)
    | neg x hx ih =>
        have e := (TS.denseBlockData j).logDerivXPow_add hF hxK (hGQ hx) (neg_mem (hGQ hx))
        rw [add_neg_cancel, (TS.denseBlockData j).logDerivXPow_zero hF] at e
        have e' : (TS.denseBlockData j).logDerivXPow (-x) = -(TS.denseBlockData j).logDerivXPow x := by linear_combination -e
        rw [e']; exact neg_mem (ih hx)
  rw [← hel (hGQ hg)]; exact key

end

open TerminalCase in

theorem frameDerivationExpansion_of_inputs (hDjT : FrameDerivPreservesResidueField (k := k) (Ω := Ω) (E := E)) (hD8c : FrameDerivExpansion (k := k) (Ω := Ω) (E := E))
    (hP4 : ResidueFrameDerivInLattice (k := k) (Ω := Ω) (E := E)) :
    ∀ (S : StrictHenselianSetting k Ω E) (Ξ : Type) [AddCommGroup Ξ] [Fintype Ξ] (TS : TerminalSettingData S Ξ), TS.IsTerminalSettingData →
      ∀ CS : TerminalChartData TS, CS.IsTerminalChart → LinearCoeffResiduesAgree CS → ∀ j,
        MemMonomialMulLogDerivations CS.finalChart (S.chartBoundary CS.chart (TS.chartExponents CS.completionExponent)) (S.liftedMonomial CS.errorExponent) (TS.frameDeriv j - principalPart S (TS.frameDeriv j) (CS.connCoeff j) (TS.chartExponents CS.completionExponent)) ∧
        TS.frameDeriv j ∈ S.chartLogDerivations CS.chart (TS.chartExponents CS.completionExponent) ∧
        ∀ q : TowerCoordIdx S, TS.frameDeriv j (towerCoordU S CS.chart (TS.chartExponents CS.completionExponent) q) ∈ chartMaxIdeal CS.finalChart S := by
  intro S Ξ _ _ TS hTS CS hCS hEv j
  have hS := hTS.isStdG
  have hSr := hS.toIsStandardRings
  have hP := hasSettingValuationFacts_of_toIsStandardRings hSr
  have hL1 := hP.b2L1
  have hD5 := hP.b2D5
  have h7 := hP.c1L7
  have hDer : DualDerivationsExist S := CodimOne.CurvesInputs.dualDerivationsExist_of_coefficientFieldLifts S hSr hL1
  have hF : S.frame.IsMonomialFrame := hSr.frame_standard.2
  obtain ⟨hc, -, -, -, -, -, -, hMi, -, -, -, -⟩ := hCS.meetsRules.1
  have hMG : ∀ i, TS.chartExponents CS.completionExponent i ∈ divisibleValueGroup S.residueField := fun i => RuleLists.mem_divisibleValueGroup_of_mem_Lat hc (hMi i).2.1.1
  have hML : ∀ i, TS.chartExponents CS.completionExponent i ∈ CS.chart.lattice := fun i => (hMi i).2.1.1
  have hMGL : ∀ i, TS.chartExponents CS.completionExponent i ∈ divisibleValueGroup S.residueField ∧ TS.chartExponents CS.completionExponent i ∈ CS.chart.lattice := fun i => ⟨hMG i, hML i⟩
  have hfp : ∀ p, Statement.derivCoordCoeff S (TS.frameDeriv j) p ∈ S.strictHenselization := fun p => derivCoordCoeff_mem_Osh hS (frameDeriv_inHenselLogDerivations' hTS j) p
  have hash1 := frameDeriv_sub_principalPart_memMonomialMulLogDerivations hTS hCS j
  have hDj : ∀ a : algClosureInCompletion S.residueField, ((TS.residueFrameDeriv j a : algClosureInCompletion S.residueField) : Ω) = TS.frame.scaledFrameAnchor S.frame j a := (hDjT S Ξ TS hTS j).1
  have hLJ' : S.extendedTower.stageField S.frame S.extendedTower.numBlocks = algClosureInCompletion S.residueField := hSr.extendedTower_spec.2.2.2.2.2.2

  obtain ⟨θ, hθv, hθL, hθu⟩ : ∃ θ : Derivation k (S.extendedTower.stageField S.frame S.extendedTower.numBlocks) (S.extendedTower.stageField S.frame S.extendedTower.numBlocks),
      (∀ a ∈ algClosureInCompletion S.residueField, derivationToFun θ a = TS.frame.scaledFrameAnchor S.frame j a) ∧ θ ∈ CS.chart.logDerivations ∧
      ∀ (p : S.extendedTower.Index) (s : S.extendedTower.stageField S.frame S.extendedTower.numBlocks), (s : Ω) = CS.chart.normalizedCoord p →
        ((θ s : S.extendedTower.stageField S.frame S.extendedTower.numBlocks) : Ω) ∈ normLtOneInSubalgebra (CS.chart.stageRing S.extendedTower.numBlocks) := by
    have P4 := hP4 S Ξ TS hTS CS hCS j
    rcases hCS.tower_shape with ⟨-, hT, -⟩ | ⟨-, hT, -⟩
    · obtain ⟨V, hVv, hVL, hVu, -⟩ := P4.2.1 hT
      obtain ⟨θ, hθ, hθL, hθu⟩ := chart_cast_mem_lam hT CS.chart V hVL hVu
      refine ⟨θ, fun a ha => ?_, hθL, hθu⟩
      have haV : a ∈ (TS.denseBlockData j).denseTopField := by
        have h := hLJ'; rw [hT] at h
        show a ∈ ((rescaledTower S.frame TS.tower TS.towerShift).snoc S.denseBlock).stageField S.frame ((rescaledTower S.frame TS.tower TS.towerShift).snoc S.denseBlock).numBlocks
        rw [h]; exact ha
      exact (hθ a).trans ((Curves.Local.BoundedCase.derivationToFun_apply_of_mem V haV).trans (hVv ⟨a, haV⟩))
    · obtain ⟨V, hVv, hVL, hVu⟩ := P4.2.2 hT
      obtain ⟨θ, hθ, hθL, hθu⟩ := chart_cast_mem_lam hT CS.chart V hVL hVu
      refine ⟨θ, fun a ha => ?_, hθL, hθu⟩
      have haV : a ∈ (TS.denseBlockData j).towerTopField := by
        have h := hLJ'; rw [hT] at h
        show a ∈ (rescaledTower S.frame TS.tower TS.towerShift).stageField S.frame (rescaledTower S.frame TS.tower TS.towerShift).numBlocks
        rw [h]; exact ha
      exact (hθ a).trans ((Curves.Local.BoundedCase.derivationToFun_apply_of_mem V haV).trans (hVv ⟨a, haV⟩))

  obtain ⟨-, -, -, -, -, -, -, -, hab, hfev⟩ := hD8c S Ξ TS hTS j
  have hXev : Statement.residueDerivation S (TS.frameDeriv j) = TS.residueFrameDeriv j := by
    refine residueDerivation_eq_of_coord hSr hL1 hDer (TS.residueFrameDeriv j) (fun p => ?_) hfp
    have hcK := ExpansionFormula.residueCoord_mem_algebraicClosure hSr p
    rw [Curves.Local.BoundedCase.derivationToFun_apply_of_mem _ hcK, hDj ⟨_, hcK⟩, hfev p]
    have hx : frameSelfFactor S p ≠ 0 := by
      unfold frameSelfFactor
      split_ifs with hp
      · rcases p with i | q
        · exact hF.valueCoord_ne_zero i
        · simp at hp
      · exact one_ne_zero
    rw [div_mul_cancel₀ _ hx]
  have hθX : ∀ a ∈ algClosureInCompletion S.residueField, derivationToFun θ a = derivationToFun (Statement.residueDerivation S (TS.frameDeriv j)) a := by
    intro a ha
    rw [hXev, hθv a ha, Curves.Local.BoundedCase.derivationToFun_apply_of_mem _ ha, hDj ⟨a, ha⟩]
  have hellX : ∀ M ∈ divisibleValueGroup S.residueField, Statement.monomialLogDerivative S (TS.frameDeriv j) M = TS.frame.logDerivOfMonomial S.frame j M := by
    intro M hM
    unfold Statement.monomialLogDerivative TerminalFrame.logDerivOfMonomial
    rw [hXev, Curves.Local.BoundedCase.derivationToFun_apply_of_mem _ (hF.valuePow_mem M hM), hDj]
  have helR : ∀ g ∈ CS.chart.lattice, TS.frame.logDerivOfMonomial S.frame j g ∈ CS.chart.stageRing S.extendedTower.numBlocks :=
    fr_el_mem_subalgebra hTS j hDj (fun i => (hCS.frameCoeff_integral j).1 i) CS.chart.toBaseChart hc.isBaseChart
  have hupR : ∀ {a : Ω}, a ∈ CS.chart.stageRing S.extendedTower.numBlocks → S.residueEvalInv a ∈ S.chartScaledHenselization CS.chart (TS.chartExponents CS.completionExponent) := fun ha =>
    CodimOne.CurvesInputs.up_mem_R hL1 hSr h7 hc _ ha
  have hI : ∀ i : Fin S.dim, (i : ℕ) < S.numRoots →
      S.residueEvalInv (Statement.derivParamLogResidue S (TS.frameDeriv j) i) - S.residueEvalInv (Statement.monomialLogDerivative S (TS.frameDeriv j) (TS.chartExponents CS.completionExponent i)) ∈ S.chartScaledHenselization CS.chart (TS.chartExponents CS.completionExponent) := by
    intro i hi
    refine sub_mem (hupR ?_) (hupR ?_)
    · rw [hab ⟨i, hi⟩ i rfl]; exact (hCS.frameCoeff_integral j).2.2.1 ⟨i, hi⟩
    · rw [hellX _ (hMG i)]; exact helR _ (hML i)
  have hBcoF : ∀ l l', CS.connCoeff j l l' ∈ S.liftFieldAlgClosure := (hCS.frameDeriv_expansion j).1.2.2.2.2.2.2.2
  have hXB : ∀ l l' : Fin S.dim, S.numRoots ≤ (l : ℕ) → S.numRoots ≤ (l' : ℕ) →
      S.liftedMonomial (TS.chartExponents CS.completionExponent l' - TS.chartExponents CS.completionExponent l) * CS.connCoeff j l l' ∈ S.chartScaledHenselization CS.chart (TS.chartExponents CS.completionExponent) := by
    intro l l' hl hl'
    have h1 : (l : ℕ) - S.numRoots < S.dim - S.numRoots := by have := l.isLt; omega
    have h2 : (l' : ℕ) - S.numRoots < S.dim - S.numRoots := by have := l'.isLt; omega
    have hev := hEv j ⟨(l : ℕ) - S.numRoots, h1⟩ ⟨(l' : ℕ) - S.numRoots, h2⟩ l l' (by simp; omega) (by simp; omega)
    have hMl : TS.chartExponents CS.completionExponent l = CS.completionExponent - TS.adaptedExponent₂ ⟨(l : ℕ) - S.numRoots, h1⟩ := by
      simp only [TerminalSettingData.chartExponents, dif_neg (not_lt.2 hl)]
    have hMl' : TS.chartExponents CS.completionExponent l' = CS.completionExponent - TS.adaptedExponent₂ ⟨(l' : ℕ) - S.numRoots, h2⟩ := by
      simp only [TerminalSettingData.chartExponents, dif_neg (not_lt.2 hl')]
    have hexp : TS.chartExponents CS.completionExponent l' - TS.chartExponents CS.completionExponent l =
        TS.adaptedExponent₂ ⟨(l : ℕ) - S.numRoots, h1⟩ - TS.adaptedExponent₂ ⟨(l' : ℕ) - S.numRoots, h2⟩ := by rw [hMl, hMl']; ring
    have hg : TS.chartExponents CS.completionExponent l' - TS.chartExponents CS.completionExponent l ∈ divisibleValueGroup S.residueField := sub_mem (hMG l') (hMG l)
    obtain ⟨hXF, hXev⟩ := ExpansionFormula.xpow_mem_liftFieldAlgClosure_and_eval_xpow hSr hL1 hg
    have hmemF : S.liftedMonomial (TS.chartExponents CS.completionExponent l' - TS.chartExponents CS.completionExponent l) * CS.connCoeff j l l' ∈ S.liftFieldAlgClosure :=
      ExpansionFormula.mul_mem_liftFieldAlgClosure hSr hL1 hXF (hBcoF l l')
    have hevR : S.residueEval (S.liftedMonomial (TS.chartExponents CS.completionExponent l' - TS.chartExponents CS.completionExponent l) * CS.connCoeff j l l') ∈ CS.chart.stageRing S.extendedTower.numBlocks := by
      rw [hSr.residueEval_mul _ hXF.1 _ (hBcoF l l').1, hXev, hev, hexp]
      have hg2 := gauge_monomialDiagonal_apply hF (TS.frame.scaledFrameAnchor S.frame j) (TS.toCoordData.module₂.connMatrixAt (TS.frame.scaledFrameMatrix S.frame j)) TS.adaptedExponent₂
        hTS.adaptedExponent₂_mem_divisibleValueGroup ⟨(l : ℕ) - S.numRoots, h1⟩ ⟨(l' : ℕ) - S.numRoots, h2⟩
      have hH := (hCS.frameCoeff_integral j).2.2.2 ⟨(l : ℕ) - S.numRoots, h1⟩ ⟨(l' : ℕ) - S.numRoots, h2⟩
      have e : S.frame.valuePow (TS.adaptedExponent₂ ⟨(l : ℕ) - S.numRoots, h1⟩ - TS.adaptedExponent₂ ⟨(l' : ℕ) - S.numRoots, h2⟩) *
          TS.toCoordData.module₂.connMatrixAt (TS.frame.scaledFrameMatrix S.frame j) ⟨(l : ℕ) - S.numRoots, h1⟩ ⟨(l' : ℕ) - S.numRoots, h2⟩ =
          TS.adaptedConnMatrix₂ j ⟨(l : ℕ) - S.numRoots, h1⟩ ⟨(l' : ℕ) - S.numRoots, h2⟩ -
            (if (⟨(l : ℕ) - S.numRoots, h1⟩ : Fin (S.dim - S.numRoots)) = ⟨(l' : ℕ) - S.numRoots, h2⟩ then
              TS.frame.scaledFrameAnchor S.frame j (S.frame.valuePow (TS.adaptedExponent₂ ⟨(l : ℕ) - S.numRoots, h1⟩)) /
                S.frame.valuePow (TS.adaptedExponent₂ ⟨(l : ℕ) - S.numRoots, h1⟩) else 0) := by
        have hH2 : TS.adaptedConnMatrix₂ j ⟨(l : ℕ) - S.numRoots, h1⟩ ⟨(l' : ℕ) - S.numRoots, h2⟩ =
            S.frame.valuePow (TS.adaptedExponent₂ ⟨(l : ℕ) - S.numRoots, h1⟩ - TS.adaptedExponent₂ ⟨(l' : ℕ) - S.numRoots, h2⟩) *
              TS.toCoordData.module₂.connMatrixAt (TS.frame.scaledFrameMatrix S.frame j) ⟨(l : ℕ) - S.numRoots, h1⟩ ⟨(l' : ℕ) - S.numRoots, h2⟩ +
            (if (⟨(l : ℕ) - S.numRoots, h1⟩ : Fin (S.dim - S.numRoots)) = ⟨(l' : ℕ) - S.numRoots, h2⟩ then
              TS.frame.scaledFrameAnchor S.frame j (S.frame.valuePow (TS.adaptedExponent₂ ⟨(l : ℕ) - S.numRoots, h1⟩)) /
                S.frame.valuePow (TS.adaptedExponent₂ ⟨(l : ℕ) - S.numRoots, h1⟩) else 0) := hg2
        rw [hH2]; ring
      have hmem : S.frame.valuePow (TS.adaptedExponent₂ ⟨(l : ℕ) - S.numRoots, h1⟩ - TS.adaptedExponent₂ ⟨(l' : ℕ) - S.numRoots, h2⟩) *
          TS.toCoordData.module₂.connMatrixAt (TS.frame.scaledFrameMatrix S.frame j) ⟨(l : ℕ) - S.numRoots, h1⟩ ⟨(l' : ℕ) - S.numRoots, h2⟩ ∈ CS.chart.stageRing S.extendedTower.numBlocks := by
        rw [e]
        refine sub_mem hH ?_
        split_ifs
        · exact helR _ (hCS.exponents_mem_lattice.2.2.1 _)
        · exact zero_mem _
      exact hmem
    exact DerivationFormula.chartRing_subset_R CS.chart _ ⟨hmemF, hevR⟩
  have hEl0 : ∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → S.residueEvalInv (Statement.derivParamResidue S (TS.frameDeriv j) l) = 0 := fun l hl => by
    rw [(hCS.frameDeriv_expansion j).2.1 l hl]; exact ExpansionFormula.lift_zero hSr hL1
  have hCl : ∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → S.liftedMonomial (-(TS.chartExponents CS.completionExponent l)) * S.residueEvalInv (Statement.derivParamResidue S (TS.frameDeriv j) l) +
      (∑ l' : Fin S.dim, if S.numRoots ≤ (l' : ℕ) then
        S.liftedMonomial (TS.chartExponents CS.completionExponent l' - TS.chartExponents CS.completionExponent l) * CS.connCoeff j l l' * S.scaledParam (TS.chartExponents CS.completionExponent) l' else 0) -
      S.residueEvalInv (Statement.monomialLogDerivative S (TS.frameDeriv j) (TS.chartExponents CS.completionExponent l)) * S.scaledParam (TS.chartExponents CS.completionExponent) l ∈ S.chartScaledHenselization CS.chart (TS.chartExponents CS.completionExponent) := by
    intro l hl
    rw [hEl0 l hl, mul_zero, zero_add]
    refine sub_mem (Subalgebra.sum_mem _ fun l' _ => ?_)
      (mul_mem (hupR ?_) (CodimOne.CurvesInputs.omega_mem_R' CS.chart _ l))
    · split_ifs with hl'
      · exact mul_mem (hXB l l' hl hl') (CodimOne.CurvesInputs.omega_mem_R' CS.chart _ l')
      · exact zero_mem _
    · rw [hellX _ (hMG l)]; exact helR _ (hML l)
  have hH := principalPart_mem_lam hSr hL1 hDer h7 hD5 hc hMG hML hfp (CS.connCoeff j) θ hθL hθX hI hCl
  obtain ⟨V0, hV0, hV0e⟩ := hash1
  obtain ⟨-, -, -, -, -, -, -, -, -, epN⟩ := hCS.powers_mem_maxIdeal
  have hXN : S.liftedMonomial CS.errorExponent ∈ S.chartScaledHenselization CS.chart (TS.chartExponents CS.completionExponent) := CodimOne.CurvesInputs.X_mem_R_of_xpow_mem_chart_baseRing hL1 hSr h7 hc _ epN.2
  have hdE : TS.frameDeriv j = principalPart S (TS.frameDeriv j) (CS.connCoeff j) (TS.chartExponents CS.completionExponent) + S.liftedMonomial CS.errorExponent • V0 := by
    rw [← hV0e]; abel
  refine ⟨frameDeriv_sub_principalPart_memMonomialMulLogDerivations hTS hCS j, ?_, fun q => ?_⟩
  · rw [hdE]; exact DerivationFormula.add_mem_logDerivations hH (DerivationFormula.smul_mem_logDerivations hXN hV0)
  · have hNpos : 0 < CS.errorExponent := by
      have h0 : 0 ≤ TS.adaptedExponent₂AbsMax := Real.iSup_nonneg fun l => abs_nonneg _
      unfold TerminalChartData.errorExponent; linarith [hCS.completionExponent_large]
    have hNg : CS.errorExponent ∈ divisibleValueGroup S.residueField := RuleLists.mem_divisibleValueGroup_of_mem_Lat hc epN.1
    obtain ⟨hXNF, hXNev⟩ := ExpansionFormula.xpow_mem_liftFieldAlgClosure_and_eval_xpow hSr hL1 hNg
    have hXNn : ‖S.residueEval (S.liftedMonomial CS.errorExponent)‖ < 1 := by
      rw [hXNev, Curves.Local.BoundedCase.norm_xpow_eq_exp hF hNg]
      exact (Real.exp_lt_exp.2 (by linarith : -CS.errorExponent < 0)).trans_eq Real.exp_zero
    have hRO : ∀ {x : E}, x ∈ S.chartScaledHenselization CS.chart (TS.chartExponents CS.completionExponent) → x ∈ S.strictHenselization := fun hx =>
      CodimOne.CurvesInputs.R_le_Osh hSr hP.b2L2 hD5 hc hMGL hx
    have hRn : ∀ {x : E}, x ∈ S.chartScaledHenselization CS.chart (TS.chartExponents CS.completionExponent) → ‖S.residueEval x‖ ≤ 1 := fun hx =>
      CodimOne.CurvesInputs.norm_ev_le_one_of_mem_R hSr hP.b2L2 hD5 hc hMGL hx
    have hcomb : ∀ {a b : E}, a ∈ S.chartScaledHenselization CS.chart (TS.chartExponents CS.completionExponent) → ‖S.residueEval a‖ < 1 → b ∈ S.chartScaledHenselization CS.chart (TS.chartExponents CS.completionExponent) →
        a + S.liftedMonomial CS.errorExponent * b ∈ chartMaxIdeal CS.finalChart S := by
      intro a b ha han hb
      refine ⟨add_mem ha (mul_mem hXN hb), ?_⟩
      rw [hSr.residueEval_add _ (hRO ha) _ (hRO (mul_mem hXN hb)), hSr.residueEval_mul _ (hRO hXN) _ (hRO hb)]
      exact Curves.Local.BoundedCase.ultrametric_norm_add_lt_one han (Curves.Local.BoundedCase.norm_mul_lt_one_of_lt_of_le hXNn (hRn hb))
    rw [hdE, Derivation.add_apply, Derivation.smul_apply, smul_eq_mul]
    rcases q with p | l
    · have hu : CS.chart.normalizedCoord p ∈ CS.chart.stageRing S.extendedTower.numBlocks := CodimOne.CurvesInputs.chart_u_mem_topRing CS.chart p
      have huL : CS.chart.normalizedCoord p ∈ S.extendedTower.stageField S.frame S.extendedTower.numBlocks :=
        (((h7 S.extendedTower hSr.extendedTower_spec.2.2.2.2.2.1 CS.chart hc).2 S.extendedTower.numBlocks le_rfl).1 hu).1
      have huK : CS.chart.normalizedCoord p ∈ algClosureInCompletion S.residueField := hLJ' ▸ huL
      show principalPart S (TS.frameDeriv j) (CS.connCoeff j) (TS.chartExponents CS.completionExponent) (S.residueEvalInv (CS.chart.normalizedCoord p)) +
        S.liftedMonomial CS.errorExponent * V0 (S.residueEvalInv (CS.chart.normalizedCoord p)) ∈ chartMaxIdeal CS.finalChart S
      rw [principalPart_up hSr hL1 hDer h7 hD5 hc hMG hML hfp (CS.connCoeff j) θ hθL hθX huK]
      have hm := hθu p ⟨_, huL⟩ rfl
      rw [Curves.Local.BoundedCase.derivationToFun_apply_of_mem θ huL]
      have hmK : ((θ ⟨_, huL⟩ : S.extendedTower.stageField S.frame S.extendedTower.numBlocks) : Ω) ∈ algClosureInCompletion S.residueField := hLJ' ▸ (θ ⟨_, huL⟩).2
      refine hcomb (hupR hm.1) ?_ (hV0.1 _ (hupR hu))
      rw [(ExpansionFormula.lift_mem_liftFieldAlgClosure_and_eval_lift hSr hL1 hmK).2]
      exact hm.2
    · have hlt : S.numRoots + (l : ℕ) < S.dim := by have := l.isLt; omega
      have hLr : S.numRoots ≤ ((⟨S.numRoots + (l : ℕ), hlt⟩ : Fin S.dim) : ℕ) := by simp
      have hω : towerCoordU S CS.chart (TS.chartExponents CS.completionExponent) (.inr l) = S.scaledParam (TS.chartExponents CS.completionExponent) ⟨S.numRoots + (l : ℕ), hlt⟩ := by
        show scaledBoundaryNat S _ (S.numRoots + (l : ℕ)) = _
        unfold scaledBoundaryNat; rw [dif_pos hlt]
      rw [hω, principalPart_omega_of_le hSr hL1 hDer h7 hD5 hc hMG hML (CS.connCoeff j) _ hLr]
      have hωR := CodimOne.CurvesInputs.omega_mem_R' CS.chart (TS.chartExponents CS.completionExponent) ⟨S.numRoots + (l : ℕ), hlt⟩
      refine hcomb (hCl _ hLr) ?_ (hV0.1 _ hωR)
      have hω0 : ∀ i, S.residueEval (S.scaledParam (TS.chartExponents CS.completionExponent) i) = 0 := ev_omega_eq_zero_of_isStdRg hSr hMG
      have hωO : ∀ i, S.scaledParam (TS.chartExponents CS.completionExponent) i ∈ S.strictHenselization := fun i =>
        hRO (CodimOne.CurvesInputs.omega_mem_R' CS.chart _ i)
      rw [hEl0 _ hLr, mul_zero, zero_add]
      have hterm : ∀ l' ∈ (Finset.univ : Finset (Fin S.dim)),
          (if S.numRoots ≤ (l' : ℕ) then S.liftedMonomial (TS.chartExponents CS.completionExponent l' - TS.chartExponents CS.completionExponent ⟨S.numRoots + (l : ℕ), hlt⟩) *
            CS.connCoeff j ⟨S.numRoots + (l : ℕ), hlt⟩ l' * S.scaledParam (TS.chartExponents CS.completionExponent) l' else 0) ∈ S.strictHenselization := by
        intro l' _
        split_ifs with hl'
        · exact hRO (mul_mem (hXB _ l' hLr hl') (CodimOne.CurvesInputs.omega_mem_R' CS.chart _ l'))
        · exact zero_mem _
      have hellR : S.residueEvalInv (Statement.monomialLogDerivative S (TS.frameDeriv j) (TS.chartExponents CS.completionExponent ⟨S.numRoots + (l : ℕ), hlt⟩)) ∈ S.chartScaledHenselization CS.chart (TS.chartExponents CS.completionExponent) := by
        rw [hellX _ (hMG _)]; exact hupR (helR _ (hML _))
      rw [ExpansionFormula.eval_sub hSr (Subalgebra.sum_mem _ hterm) (mul_mem (hRO hellR) (hωO _)),
        ExpansionFormula.eval_sum hSr _ _ hterm, hSr.residueEval_mul _ (hRO hellR) _ (hωO _), hω0, mul_zero, sub_zero]
      have hz : ∀ l' ∈ (Finset.univ : Finset (Fin S.dim)), S.residueEval (if S.numRoots ≤ (l' : ℕ) then
          S.liftedMonomial (TS.chartExponents CS.completionExponent l' - TS.chartExponents CS.completionExponent ⟨S.numRoots + (l : ℕ), hlt⟩) *
            CS.connCoeff j ⟨S.numRoots + (l : ℕ), hlt⟩ l' * S.scaledParam (TS.chartExponents CS.completionExponent) l' else 0) = 0 := by
        intro l' _
        split_ifs with hl'
        · rw [hSr.residueEval_mul _ (hRO (hXB _ l' hLr hl')) _ (hωO _), hω0, mul_zero]
        · exact ExpansionFormula.eval_zero hSr
      rw [Finset.sum_eq_zero hz, norm_zero]
      exact one_pos

end Foliation.AllRanks.Local.TerminalCase
