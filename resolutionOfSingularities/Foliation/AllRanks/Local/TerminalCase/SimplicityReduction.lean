import Foliation.AllRanks.Local.TerminalCase.SimplicityCriterion
import Foliation.AllRanks.Local.TerminalCase.Statement.ChartAndSaturation
import Foliation.AllRanks.Local.RuleLists.ChartRingOfRules
import Foliation.Curves.LocalToGlobal.RegularityDescent
import Foliation.Curves.Local.NormalModule.ResidueCompanionMatrix
import Foliation.Curves.Local.Derivations.ResidueFieldLift

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open IsLocalRing Curves.Local.Derivations Curves.Local.ThickTowers Curves.LocalToGlobal StrictHenselianSetting GoodLocus Statement GradedData RuleLists TowerCharts Foliation.Statement Matrix
open Curves.LocalToGlobal
open Curves.Local.NormalModule

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

def restrictDerivationSubalgebra (R : Subalgebra k E) (D : Derivation k E E) (hD : ∀ a ∈ R, D a ∈ R) : Derivation k R R where
  toFun a := ⟨D a, hD a a.2⟩
  map_add' a b := Subtype.ext (by simp)
  map_smul' c a := Subtype.ext (by simp)
  map_one_eq_zero' := Subtype.ext (by simp)
  leibniz' a b := Subtype.ext (by simp [Derivation.leibniz, smul_eq_mul])

@[simp] theorem restrictDerivationSubalgebra_coe (R : Subalgebra k E) (D : Derivation k E E) (hD : ∀ a ∈ R, D a ∈ R) (a : R) :
    ((restrictDerivationSubalgebra R D hD a : R) : E) = D a := rfl

abbrev ChartParamIndex (S : StrictHenselianSetting k Ω E) := Fin S.frame.valueRank ⊕ S.extendedTower.Index ⊕ Fin S.dim

noncomputable def chartParam (S : StrictHenselianSetting k Ω E) (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) : ChartParamIndex S → E
  | .inl i => S.chartMonomialCoord c i
  | .inr (.inl p) => S.residueEvalInv (c.normalizedCoord p)
  | .inr (.inr i) => S.scaledParam M i

theorem chartParam_mem (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) (M : Fin S.dim → ℝ)
    (q : ChartParamIndex S) : chartParam S c M q ∈ S.chartScaledHenselization c M := by
  rcases q with i | p | i
  · exact CodimOne.CurvesInputs.chartMonomialCoord_mem_R hP.b2L1 hS hP.c1L7 hc M i
  · exact CodimOne.CurvesInputs.up_mem_R hP.b2L1 hS hP.c1L7 hc M (CodimOne.CurvesInputs.chart_u_mem_topRing c p)
  · exact CodimOne.CurvesInputs.omega_mem_R' c M i

theorem isRegularLocalRing_span_chartParam (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {M : Fin S.dim → ℝ}
    (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField ∧ M i ∈ c.lattice) :
    ∃ _ : IsRegularLocalRing (S.chartScaledHenselization c M),
      Ideal.span (Set.range fun q => (⟨chartParam S c M q, chartParam_mem hS hP hc M q⟩ : S.chartScaledHenselization c M)) =
        maximalIdeal (S.chartScaledHenselization c M) ∧
      Fintype.card (ChartParamIndex S) = (maximalIdeal (S.chartScaledHenselization c M)).spanFinrank := by
  obtain ⟨hreg, hspan, hdim⟩ := (hP.b2D5 c hc M hM).2.2.1
  refine ⟨hreg, ?_, ?_⟩
  · rw [← hspan]
    congr 1
    ext a
    constructor
    · rintro ⟨q, rfl⟩
      rcases q with i | p | i
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr (Or.inl ⟨p, rfl⟩)
      · exact Or.inr (Or.inr ⟨i, rfl⟩)
    · rintro (⟨i, h⟩ | ⟨p, h⟩ | ⟨i, h⟩)
      · exact ⟨.inl i, Subtype.ext h.symm⟩
      · exact ⟨.inr (.inl p), Subtype.ext h.symm⟩
      · exact ⟨.inr (.inr i), Subtype.ext h.symm⟩
  · have h1 := hreg.spanFinrank_maximalIdeal
    rw [hdim] at h1
    have h2 : (maximalIdeal (S.chartScaledHenselization c M)).spanFinrank = S.frame.valueRank + Fintype.card S.extendedTower.Index + S.dim := by
      exact_mod_cast h1
    rw [h2]
    simp only [ChartParamIndex, Fintype.card_sum, Fintype.card_fin]
    ring

section Resid

variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem residueInKappa_mem_residueCoordAlgClosure (a : Ω) : residueInKappa F a ∈ residueCoordAlgClosure F := by
  unfold residueInKappa
  split_ifs with h
  · exact h.choose_spec.1
  · exact zero_mem _

variable (hk1 : ∀ c ∈ residueCoordAlgClosure F, c ≠ 0 → ‖c‖ = 1)
variable (hk2 : ∀ a : Ω, ‖a‖ ≤ 1 → ∃ c ∈ residueCoordAlgClosure F, ‖a - c‖ < 1)
include hk1 hk2

theorem residueInKappa_norm_le {a : Ω} (ha : ‖a‖ ≤ 1) : ‖residueInKappa F a‖ ≤ 1 := by
  obtain ⟨-, h⟩ := residueInKappa_spec hk1 hk2 ha
  have e : residueInKappa F a = a - (a - residueInKappa F a) := by ring
  rw [e]
  rw [sub_eq_add_neg]
  refine le_trans (IsUltrametricDist.norm_add_le_max _ _) ?_
  rw [norm_neg]; exact max_le ha h.le

theorem residueInKappa_add {a b : Ω} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    residueInKappa F (a + b) = residueInKappa F a + residueInKappa F b := by
  obtain ⟨hra, ha'⟩ := residueInKappa_spec hk1 hk2 ha
  obtain ⟨hrb, hb'⟩ := residueInKappa_spec hk1 hk2 hb
  refine residueInKappa_eq_of_mem_of_close hk1 (add_mem hra hrb) ?_
  have e : a + b - (residueInKappa F a + residueInKappa F b) = (a - residueInKappa F a) + (b - residueInKappa F b) := by ring
  rw [e]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha' hb')

theorem residueInKappa_mul {a b : Ω} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    residueInKappa F (a * b) = residueInKappa F a * residueInKappa F b := by
  obtain ⟨hra, ha'⟩ := residueInKappa_spec hk1 hk2 ha
  obtain ⟨hrb, hb'⟩ := residueInKappa_spec hk1 hk2 hb
  have hrb1 := residueInKappa_norm_le hk1 hk2 hb
  refine residueInKappa_eq_of_mem_of_close hk1 (mul_mem hra hrb) ?_
  have e : a * b - residueInKappa F a * residueInKappa F b = a * (b - residueInKappa F b) + (a - residueInKappa F a) * residueInKappa F b := by ring
  rw [e]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
  · rw [norm_mul]
    calc ‖a‖ * ‖b - residueInKappa F b‖ ≤ 1 * ‖b - residueInKappa F b‖ := by gcongr
      _ < 1 := by rw [_root_.one_mul]; exact hb'
  · rw [norm_mul]
    calc ‖a - residueInKappa F a‖ * ‖residueInKappa F b‖ ≤ ‖a - residueInKappa F a‖ * 1 := by gcongr
      _ < 1 := by rw [_root_.mul_one]; exact ha'

end Resid

def ResidueMatrixCombinationNotNilpotent : Prop :=
  ∀ (S : StrictHenselianSetting k Ω E) (Ξ : Type) [AddCommGroup Ξ] [Fintype Ξ] (TS : TerminalSettingData S Ξ), TS.IsTerminalSettingData →
    ∀ CS : TerminalChartData TS, CS.IsTerminalChart →
    ∀ A : Fin TS.ρ → Matrix (ChartParamIndex S) (ChartParamIndex S) E, (∀ m q q', A m q q' ∈ CS.finalChart) →
      (∀ m q, TS.frameDeriv m (chartParam S CS.chart (TS.chartExponents CS.completionExponent) q) -
          ∑ q', A m q q' * chartParam S CS.chart (TS.chartExponents CS.completionExponent) q' ∈ S.maxIdealSqSet CS.finalChart) →
    ∀ w : Fin TS.ρ → Ω, (∀ m, w m ∈ residueCoordAlgClosure S.frame) → w ≠ 0 →
      (∀ f ∈ CS.finalChart, ∑ m, w m * residueInKappa S.frame (S.residueEval (TS.frameDeriv m f)) = 0) →
      ¬ IsNilpotent (∑ m, w m • (A m).map (fun a => residueInKappa S.frame (S.residueEval a)))

theorem Mv_mem_divisibleValueGroup {S : StrictHenselianSetting k Ω E} {Ξ : Type} [AddCommGroup Ξ] {TS : TerminalSettingData S Ξ} (hTS : TS.IsTerminalSettingData)
    {M' : ℝ} (hM' : M' ∈ divisibleValueGroup S.residueField) (i : Fin S.dim) : TS.chartExponents M' i ∈ divisibleValueGroup S.residueField := by
  unfold TerminalSettingData.chartExponents
  split_ifs
  · have : (2 : ℝ) * M' = (2 : ℚ) • M' := by rw [Rat.smul_def]; norm_num
    rw [this]; exact Submodule.smul_mem _ _ hM'
  · exact Submodule.sub_mem _ hM' (hTS.adaptedExponent₂_mem_divisibleValueGroup _)

set_option synthInstance.maxHeartbeats 400000 in

theorem isStronglyGood_closedPoint_of_residueMatrix (hP5 : FrameDerivInChartLattice (k := k) (Ω := Ω) (E := E)) (hres : ResidueMatrixCombinationNotNilpotent (k := k) (Ω := Ω) (E := E)) :
    FrameSpanIsSG (k := k) (Ω := Ω) (E := E) := by
  classical
  intro S Ξ _ _ TS hTS CS hCS
  have hS : S.IsStandardRings := hTS.isStdG.toIsStandardRings
  have hP : HasSettingValuationFacts S := hasSettingValuationFacts_of_toIsStandardRings hS
  have hm := hCS.meetsRules.1
  have hc : CS.chart.IsTowerChart := hm.1
  have hMG : ∀ i, TS.chartExponents CS.completionExponent i ∈ divisibleValueGroup S.residueField := Mv_mem_divisibleValueGroup hTS hCS.completionExponent_mem_divisibleValueGroup
  have hM := mem_divisibleValueGroup_and_Lat_of_meetsTowerChartRules hm hMG
  set Mv := TS.chartExponents CS.completionExponent with hMvdef
  obtain ⟨hreg, hspan, hcard⟩ := isRegularLocalRing_span_chartParam hS hP hc hM
  have hR : CS.finalChart = S.chartScaledHenselization CS.chart Mv := rfl
  have hhens : IsHenselianLocalAt (S.chartScaledHenselization CS.chart Mv) S.positiveValuationSet := CodimOne.CurvesInputs.R_isHenselianLocalAt_Pw hP.b2D5 hc hM
  have hmax : ∀ a : S.chartScaledHenselization CS.chart Mv, a ∈ maximalIdeal (S.chartScaledHenselization CS.chart Mv) ↔ (a : E) ∈ S.positiveValuationSet := hhens.2
  have hOsh : ∀ y ∈ S.chartScaledHenselization CS.chart Mv, y ∈ S.strictHenselization := fun y hy => CodimOne.CurvesInputs.R_le_Osh hS hP.b2L2 hP.b2D5 hc hM hy
  have hnorm : ∀ y ∈ S.chartScaledHenselization CS.chart Mv, ‖S.residueEval y‖ ≤ 1 := fun y hy => CodimOne.CurvesInputs.norm_ev_le_one_of_mem_R hS hP.b2L2 hP.b2D5 hc hM hy
  refine ⟨hreg.toIsLocalRing, ?_⟩
  have hP5' := hP5 S Ξ TS hTS CS hCS
  have hLam : ∀ m, TS.frameDeriv m ∈ S.chartLogDerivations CS.chart Mv := fun m => (hP5' m).2.1
  set D : Fin TS.ρ → Derivation k (S.chartScaledHenselization CS.chart Mv) (S.chartScaledHenselization CS.chart Mv) :=
    fun m => restrictDerivationSubalgebra (S.chartScaledHenselization CS.chart Mv) (TS.frameDeriv m) (hLam m).1 with hDdef
  have hTT : CS.frameSpan = Submodule.span (S.chartScaledHenselization CS.chart Mv) (Set.range D) := by
    unfold TerminalChartData.frameSpan
    congr 1
    ext V
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j, Derivation.ext fun s => Subtype.ext (by rw [restrictDerivationSubalgebra_coe]; exact (hj s).symm)⟩
    · rintro ⟨j, rfl⟩
      exact ⟨j, fun s => rfl⟩
  rw [hTT]

  set prm : ChartParamIndex S → S.chartScaledHenselization CS.chart Mv := fun q => ⟨chartParam S CS.chart Mv q, chartParam_mem hS hP hc Mv q⟩ with hprm
  set eqv := Fintype.equivFin (ChartParamIndex S) with heqv
  set p : Fin (Fintype.card (ChartParamIndex S)) → S.chartScaledHenselization CS.chart Mv := fun i => prm (eqv.symm i) with hpdef
  have hprm_max : ∀ q, prm q ∈ maximalIdeal (S.chartScaledHenselization CS.chart Mv) := fun q => hspan ▸ Ideal.subset_span ⟨q, rfl⟩
  have hp : ∀ i, p i ∈ maximalIdeal (S.chartScaledHenselization CS.chart Mv) := fun i => hprm_max _
  have hspan' : ∀ g ∈ maximalIdeal (S.chartScaledHenselization CS.chart Mv), ∃ b : Fin (Fintype.card (ChartParamIndex S)) → S.chartScaledHenselization CS.chart Mv,
      g - ∑ i, b i * p i ∈ maximalIdeal (S.chartScaledHenselization CS.chart Mv) ^ 2 := by
    intro g hg
    rw [← hspan] at hg
    obtain ⟨r, hr⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hg
    refine ⟨fun i => r (eqv.symm i), ?_⟩
    have e : ∑ i, r (eqv.symm i) * p i = ∑ q, r q * prm q :=
      Equiv.sum_comp eqv.symm (fun q => r q * prm q)
    rw [e, hr, sub_self]; exact zero_mem _
  have hind : ∀ b : Fin (Fintype.card (ChartParamIndex S)) → S.chartScaledHenselization CS.chart Mv,
      ∑ i, b i * p i ∈ maximalIdeal (S.chartScaledHenselization CS.chart Mv) ^ 2 → ∀ i, b i ∈ maximalIdeal (S.chartScaledHenselization CS.chart Mv) := by
    intro b hb i
    have e : ∑ i, b i * p i = ∑ q, b (eqv q) * prm q := by
      rw [← Equiv.sum_comp eqv (fun i => b i * p i)]
      simp [hpdef]
    rw [e] at hb
    have := coeff_mem_maximalIdeal_of_sum_mem_sq prm hspan hcard (fun q => b (eqv q)) hb (eqv.symm i)
    simpa using this

  have hPw_mul : ∀ x ∈ S.chartScaledHenselization CS.chart Mv, x ∈ S.positiveValuationSet → ∀ g ∈ S.chartScaledHenselization CS.chart Mv, x * g ∈ S.positiveValuationSet := by
    intro x hx hxP g hg
    show ‖S.residueEval (x * g)‖ < 1
    rw [hS.residueEval_mul _ (hOsh x hx) _ (hOsh g hg), norm_mul]
    calc ‖S.residueEval x‖ * ‖S.residueEval g‖ ≤ ‖S.residueEval x‖ * 1 := by gcongr; exact hnorm g hg
      _ < 1 := by rw [_root_.mul_one]; exact hxP
  have hDprm : ∀ m q, D m (prm q) ∈ maximalIdeal (S.chartScaledHenselization CS.chart Mv) := by
    intro m q
    rw [hmax]
    show TS.frameDeriv m (chartParam S CS.chart Mv q) ∈ S.positiveValuationSet
    rcases q with i | p' | i
    · obtain ⟨g, hg, hgeq⟩ := (hLam m).2 (S.chartMonomialCoord CS.chart i) (Or.inl ⟨i, rfl⟩)
      show TS.frameDeriv m (S.chartMonomialCoord CS.chart i) ∈ S.positiveValuationSet
      rw [hgeq]
      refine hPw_mul _ (chartParam_mem hS hP hc Mv (.inl i)) ?_ g hg
      show ‖S.residueEval (S.liftedMonomial (CS.chart.exponent i))‖ < 1
      have hg' := hc.isBaseChart.exponent_mem i
      rw [CodimOne.CurvesInputs.ev_X_of_coefficientFieldLifts_of_isStdRg hS hP.b2L1 hg']
      exact CodimOne.CurvesInputs.norm_xpow_lt_one_of_pos_of_isStdRg hS hg' (hc.isBaseChart.exponent_pos i)
    · have := (hP5' m).2.2 (.inl p')
      exact this.2
    · by_cases hi : (i : ℕ) < S.numRoots
      · obtain ⟨g, hg, hgeq⟩ := (hLam m).2 (S.scaledParam Mv i) (Or.inr ⟨i, hi, rfl⟩)
        show TS.frameDeriv m (S.scaledParam Mv i) ∈ S.positiveValuationSet
        rw [hgeq]
        refine hPw_mul _ (CodimOne.CurvesInputs.omega_mem_R' CS.chart Mv i) ?_ g hg
        show ‖S.residueEval (S.scaledParam Mv i)‖ < 1
        rw [CodimOne.CurvesInputs.ev_omega_eq_zero hP.b2L2 hMG i, norm_zero]; exact one_pos
      · have hl : (i : ℕ) - S.numRoots < S.dim - S.numRoots := by omega
        have := (hP5' m).2.2 (.inr ⟨(i : ℕ) - S.numRoots, hl⟩)
        have e : towerCoordU S CS.chart Mv (.inr ⟨(i : ℕ) - S.numRoots, hl⟩) = S.scaledParam Mv i := by
          show scaledBoundaryNat S Mv (S.numRoots + ((i : ℕ) - S.numRoots)) = S.scaledParam Mv i
          unfold scaledBoundaryNat
          have h2 : S.numRoots + ((i : ℕ) - S.numRoots) = i := by omega
          rw [dif_pos (by omega)]
          congr 1; ext; simp only; omega
        show TS.frameDeriv m (S.scaledParam Mv i) ∈ S.positiveValuationSet
        rw [← e]; exact this.2
  have hDp : ∀ m i, D m (p i) ∈ maximalIdeal (S.chartScaledHenselization CS.chart Mv) := fun m i => hDprm m _

  have hA : ∀ m i, ∃ b : Fin (Fintype.card (ChartParamIndex S)) → S.chartScaledHenselization CS.chart Mv,
      D m (p i) - ∑ l, b l * p l ∈ maximalIdeal (S.chartScaledHenselization CS.chart Mv) ^ 2 := fun m i => hspan' _ (hDp m i)
  choose A hA using hA
  haveI : IsNoetherianRing (S.chartScaledHenselization CS.chart Mv) := inferInstance
  refine isStronglyGood_of_nonNilpotent_matrices D p hp hspan' hind hDp A hA ?_

  have hk1 : ∀ c ∈ residueCoordAlgClosure S.frame, c ≠ 0 → ‖c‖ = 1 := isTrivialNormOn_residueCoordAlgClosure hS.frame_standard.2
  have hk2 : ∀ a : Ω, ‖a‖ ≤ 1 → ∃ c ∈ residueCoordAlgClosure S.frame, ‖a - c‖ < 1 := fun a ha =>
    exists_residueCoordAlgClosure_near hS.frame_standard.1.2.2 hS.frame_standard.2 ha
  have hev1 : S.residueEval 1 = 1 := CodimOne.CurvesInputs.ev_one_of_isStdRg hS
  let θ : S.chartScaledHenselization CS.chart Mv →+* Ω :=
    { toFun := fun f => residueInKappa S.frame (S.residueEval (f : E))
      map_one' := by
        show residueInKappa S.frame (S.residueEval 1) = 1
        rw [hev1]; exact residueInKappa_of_mem hk1 (one_mem _)
      map_mul' := fun f g => by
        show residueInKappa S.frame (S.residueEval ((f : E) * g)) = _
        rw [hS.residueEval_mul _ (hOsh _ f.2) _ (hOsh _ g.2)]
        exact residueInKappa_mul hk1 hk2 (hnorm _ f.2) (hnorm _ g.2)
      map_zero' := by
        show residueInKappa S.frame (S.residueEval 0) = 0
        rw [CodimOne.CurvesInputs.ev_zero_of_isStdRg hS]; exact residueInKappa_of_mem hk1 (zero_mem _)
      map_add' := fun f g => by
        show residueInKappa S.frame (S.residueEval ((f : E) + g)) = _
        rw [hS.residueEval_add _ (hOsh _ f.2) _ (hOsh _ g.2)]
        exact residueInKappa_add hk1 hk2 (hnorm _ f.2) (hnorm _ g.2) }
  have hθ0 : ∀ f, θ f = 0 ↔ f ∈ maximalIdeal (S.chartScaledHenselization CS.chart Mv) := by
    intro f
    rw [hmax]
    exact residueInKappa_eq_zero_iff hk1 hk2 (hnorm _ f.2)
  haveI : IsLocalHom θ := ⟨fun f hf => by
    by_contra hnu
    have : f ∈ maximalIdeal (S.chartScaledHenselization CS.chart Mv) := hnu
    rw [← hθ0] at this
    rw [this] at hf
    exact not_isUnit_zero hf⟩
  let φ : ResidueField (S.chartScaledHenselization CS.chart Mv) →+* Ω := ResidueField.lift θ
  letI : Algebra (ResidueField (S.chartScaledHenselization CS.chart Mv)) Ω := φ.toAlgebra
  have : IsAlgClosed Ω := hS.frame_standard.1.2.2.isAlgClosed
  let ψ := (IsAlgClosed.lift : AlgebraicClosure (ResidueField (S.chartScaledHenselization CS.chart Mv)) →ₐ[ResidueField (S.chartScaledHenselization CS.chart Mv)] Ω)
  have hψθ : ∀ f, ψ.toRingHom (residueToAlgClosure _ f) = θ f := by
    intro f
    show ψ (algebraMap _ _ (residue _ f)) = θ f
    rw [AlgHom.commutes]
    exact ResidueField.lift_residue_apply θ f
  have hψk : ∀ x, ψ x ∈ residueCoordAlgClosure S.frame := by
    intro x
    have hx : IsIntegral (ResidueField (S.chartScaledHenselization CS.chart Mv)) x := Algebra.IsIntegral.isIntegral x
    set q := (minpoly (ResidueField (S.chartScaledHenselization CS.chart Mv)) x).map φ with hq
    have hq0 : q ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hx)
    refine (relAlgClosure_residueCoordAlgClosure (F := S.frame)) ▸ mem_relAlgClosure_of_root hq0 (fun n => ?_) ?_
    · rw [hq, Polynomial.coeff_map]
      obtain ⟨f, hf⟩ := residue_surjective ((minpoly (ResidueField (S.chartScaledHenselization CS.chart Mv)) x).coeff n)
      rw [← hf]
      show ResidueField.lift θ (residue _ f) ∈ residueCoordAlgClosure S.frame
      rw [ResidueField.lift_residue_apply]
      exact residueInKappa_mem_residueCoordAlgClosure _
    · rw [Polynomial.IsRoot, hq, Polynomial.eval_map]
      have := congrArg ψ (minpoly.aeval (ResidueField (S.chartScaledHenselization CS.chart Mv)) x)
      rw [_root_.map_zero, ← Polynomial.aeval_algHom_apply, Polynomial.aeval_def] at this
      exact this
  refine nonNilpotent_of_algebraicClosure_map D A θ ψ.toRingHom hψθ ?_
  intro w hw hw0 hcond hnil

  set A' : Fin TS.ρ → Matrix (ChartParamIndex S) (ChartParamIndex S) E := fun m q q' => (A m (eqv q) (eqv q') : E) with hA'
  have hA'R : ∀ m q q', A' m q q' ∈ CS.finalChart := fun m q q' => (A m (eqv q) (eqv q')).2
  have hmsq : ∀ z : S.chartScaledHenselization CS.chart Mv, z ∈ maximalIdeal (S.chartScaledHenselization CS.chart Mv) ^ 2 → (z : E) ∈ S.maxIdealSqSet CS.finalChart := by
    intro z hz
    refine ⟨z, rfl, ?_⟩
    show z ∈ S.positiveValuationIdeal (S.chartScaledHenselization CS.chart Mv) ^ 2
    have : S.positiveValuationIdeal (S.chartScaledHenselization CS.chart Mv) = maximalIdeal (S.chartScaledHenselization CS.chart Mv) := by
      apply le_antisymm
      · exact Ideal.span_le.mpr fun b hb => (hmax b).mpr hb
      · intro a ha; exact Ideal.subset_span ((hmax a).mp ha)
    rw [this]; exact hz
  have hA'rep : ∀ m q, TS.frameDeriv m (chartParam S CS.chart Mv q) - ∑ q', A' m q q' * chartParam S CS.chart Mv q' ∈ S.maxIdealSqSet CS.finalChart := by
    intro m q
    have h := hmsq _ (hA m (eqv q))
    have e : ((D m (p (eqv q)) - ∑ l, A m (eqv q) l * p l : S.chartScaledHenselization CS.chart Mv) : E) =
        TS.frameDeriv m (chartParam S CS.chart Mv q) - ∑ q', A' m q q' * chartParam S CS.chart Mv q' := by
      rw [Subalgebra.coe_sub, AddSubmonoidClass.coe_finsetSum]
      simp only [Subalgebra.coe_mul, hDdef, restrictDerivationSubalgebra_coe, hpdef, hprm, Equiv.symm_apply_apply, hA']
      congr 1
      rw [← Equiv.sum_comp eqv (fun l => (A m (eqv q) l : E) * chartParam S CS.chart Mv (eqv.symm l))]
      simp
    rw [← e]; exact h
  have hwk : ∀ m, w m ∈ residueCoordAlgClosure S.frame := fun m => by obtain ⟨x, hx⟩ := hw m; rw [← hx]; exact hψk x
  have hcond' : ∀ f ∈ CS.finalChart, ∑ m, w m * residueInKappa S.frame (S.residueEval (TS.frameDeriv m f)) = 0 := by
    intro f hf
    exact hcond ⟨f, hf⟩
  refine hres S Ξ TS hTS CS hCS A' hA'R hA'rep w hwk hw0 hcond' ?_
  have e : (∑ m, w m • (A' m).map (fun a => residueInKappa S.frame (S.residueEval a))) =
      Matrix.reindex eqv.symm eqv.symm (∑ m, w m • Matrix.map (A m) θ) := by
    ext q q'
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Equiv.symm_symm]
    rfl
  rw [e]
  exact hnil.map (Matrix.reindexAlgEquiv Ω Ω eqv.symm).toRingHom

end Foliation.AllRanks.Local.TerminalCase
