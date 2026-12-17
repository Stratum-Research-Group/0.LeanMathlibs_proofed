import Foliation.AllRanks.Local.TowerCharts.TowerLocIndEtale
import Foliation.Curves.Local.Derivations.DerivationKernelSubfield

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Curves.LocalToGlobal StrictHenselianSetting Curves.Local.Derivations Algebra RuleLists GradedData CodimOne.CurvesInputs TowerCharts IsLocalRing

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

theorem coe_toSubalgebraOrZero {H : Subalgebra k E} {z : E} (h : z ∈ H) : ((toSubalgebraOrZero H z : H) : E) = z := by
  unfold toSubalgebraOrZero; rw [dif_pos h]

noncomputable def evAlgHom {S : StrictHenselianSetting k Ω E} (hS : S.IsStandardRings) {H : Subalgebra k E} (hHO : H ≤ S.strictHenselization) : H →ₐ[k] Ω where
  toFun z := S.residueEval z
  map_one' := StrictHenselianSetting.ev_one_of_isStdRg hS
  map_mul' a b := hS.residueEval_mul _ (hHO a.2) _ (hHO b.2)
  map_zero' := StrictHenselianSetting.ev_zero_of_isStdRg hS
  map_add' a b := hS.residueEval_add _ (hHO a.2) _ (hHO b.2)
  commutes' r := hS.residueEval_algebraMap r

theorem evAlgHom_apply {S : StrictHenselianSetting k Ω E} (hS : S.IsStandardRings) {H : Subalgebra k E} (hHO : H ≤ S.strictHenselization) (z : H) :
    evAlgHom hS hHO z = S.residueEval (z : E) := rfl

variable {S : StrictHenselianSetting k Ω E} {L : TowerChartList S} {Cq : Ω → ℝ} {c : TowerChart S.frame S.extendedTower} {M : Fin S.dim → ℝ}

theorem up_prod_zpow (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) {ι : Type*} (s : Finset ι) (f : ι → Ω) (z : ι → ℤ)
    (hf : ∀ i, f i ∈ algClosureInCompletion S.residueField) : S.residueEvalInv (∏ i ∈ s, f i ^ z i) = ∏ i ∈ s, S.residueEvalInv (f i) ^ z i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [StrictHenselianSetting.up_one_of_coefficientFieldLifts_of_isStdRg h1 hS]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      up_mul_of_toIsStandardRings hS h1 (zpow_mem (hf a) _) (prod_mem fun i _ => zpow_mem (hf i) _), up_zpow_of_coefficientFieldLifts_of_isStdRg h1 hS (hf a), ih]

theorem chartMonomialCoord_mem_towerRing (hS : S.IsStandardRings) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (hc : c.IsTowerChart) (i : Fin S.frame.valueRank) :
    S.chartMonomialCoord c i ∈ S.chartScaledHenselization c M :=
  chartRing_subset_R' c M ⟨(chartMonomialCoord_mem_liftFieldAlgClosure_and_ev_chartMonomialCoord_of_isStdRg hS h7 hc i).1, by
    rw [(chartMonomialCoord_mem_liftFieldAlgClosure_and_ev_chartMonomialCoord_of_isStdRg hS h7 hc i).2]; exact Curves.Local.Uniformization.chartParam_mem_ring c i S.extendedTower.numBlocks⟩

theorem up_u_mem_towerRing (hS : S.IsStandardRings) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (hc : c.IsTowerChart) (p : S.extendedTower.Index) :
    S.residueEvalInv (c.normalizedCoord p) ∈ S.chartScaledHenselization c M :=
  chartRing_subset_R' c M ⟨(up_u_mem_liftFieldAlgClosure_and_ev_up_u_of_isStdRg hS h7 hc p).1, by rw [(up_u_mem_liftFieldAlgClosure_and_ev_up_u_of_isStdRg hS h7 hc p).2]; exact chart_u_mem_topRing c p⟩

theorem towerChart_primitiveRoot_cond (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hc : c.IsTowerChart) {D : Statement.RationalCharts.UniformizationData k Ω E} (hD : SameTowerData S D)
    {mp : ℕ} (hmp : ClearsExponentDenominators S c mp) {ζ : Ω} (hζ : ζ ∈ c.residueField) (hpr : IsPrimitiveRoot ζ mp)
    (eps : S.chartScaledHenselization c M →ₐ[k] Ω) (qx : Fin S.frame.valueRank → Fin S.frame.valueRank → ℤ) (nexp : Fin D.numBoundary → Fin S.frame.valueRank → ℤ)
    (rh : Fin (Fintype.card (TowerCoordIdx S)) → Fin S.frame.valueRank → ℤ) (je : Fin (Fintype.card (TowerCoordIdx S)) → ℕ)
    (e : (p : Fin (Fintype.card (TowerCoordIdx S))) → Fin (je p) → E)
    (P : (p : Fin (Fintype.card (TowerCoordIdx S))) → Polynomial (Algebra.adjoin k (Set.range (e p)))) :
    (towerChartOfRationalType S D c M eps mp qx nexp rh je e P).ContainsRootsOfUnity := by
  have hK : ζ ∈ algClosureInCompletion S.residueField := mem_Ka_of_mem_kap_of_isStdRg hS hP.c1L7 hc hζ
  refine ⟨?_, S.residueEvalInv ζ, IntermediateField.subset_adjoin _ _ ⟨ζ, hζ, rfl⟩, ?_⟩
  · show D.rootOrder ∣ mp
    rw [hD.m_eq]; exact hmp.2.1
  · refine ⟨?_, fun l hl => hpr.dvd_of_pow_eq_one l ?_⟩
    · show S.residueEvalInv ζ ^ mp = 1
      rw [← up_pow_of_coefficientFieldLifts_of_isStdRg hP.b2L1 hS hK, hpr.pow_eq_one, StrictHenselianSetting.up_one_of_coefficientFieldLifts_of_isStdRg hP.b2L1 hS]
    · have h2 := congrArg S.residueEval hl
      rw [← up_pow_of_coefficientFieldLifts_of_isStdRg hP.b2L1 hS hK, (up_mem_liftFieldAlgClosure_and_ev_up_of_coefficientFieldLifts_ringPart hP.b2L1 (pow_mem hK l)).2, StrictHenselianSetting.ev_one_of_isStdRg hS] at h2
      exact h2

noncomputable def scaledGamCoeff (S : StrictHenselianSetting k Ω E) (c : TowerChart S.frame S.extendedTower) (mp : ℕ) (i : Fin S.frame.valueRank) : Fin S.frame.valueRank → ℤ := by
  classical exact
    if h : ∃ a : Fin S.frame.valueRank → ℤ, (mp : ℤ) • c.exponent i = ∑ j, a j • addValReal (S.frame.valueCoord j) then h.choose else 0

theorem scaledGamCoeff_spec {mp : ℕ} (hmp : ClearsExponentDenominators S c mp) (i : Fin S.frame.valueRank) :
    (mp : ℤ) • c.exponent i = ∑ j, scaledGamCoeff S c mp i j • addValReal (S.frame.valueCoord j) := by
  classical
  have h : ∃ a : Fin S.frame.valueRank → ℤ, (mp : ℤ) • c.exponent i = ∑ j, a j • addValReal (S.frame.valueCoord j) :=
    AddSubgroup.mem_closure_range_iff_of_fintype.1 (hmp.2.2 i)
  unfold scaledGamCoeff; rw [dif_pos h]; exact h.choose_spec

noncomputable def expLatticeCoeff (S : StrictHenselianSetting k Ω E) (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) (r' : ℕ) (i : Fin r') :
    Fin S.frame.valueRank → ℤ := by
  classical exact
    if h : ∃ n : Fin S.frame.valueRank → ℤ, expNat S M i = ∑ j, n j • c.exponent j then h.choose else 0

theorem expLatticeCoeff_spec {r' : ℕ} (i : Fin r') (hi : (i : ℕ) < S.dim) (hM : M ⟨i, hi⟩ ∈ c.lattice) :
    expNat S M i = ∑ j, expLatticeCoeff S c M r' i j • c.exponent j := by
  classical
  have e0 : expNat S M i = M ⟨i, hi⟩ := by unfold expNat; rw [dif_pos hi]
  have h : ∃ n : Fin S.frame.valueRank → ℤ, expNat S M i = ∑ j, n j • c.exponent j := by
    obtain ⟨n, hn⟩ := exists_eq_sum_zsmul_gam_of_mem_Lat c.toBaseChart hM
    exact ⟨n, by rw [e0, hn]⟩
  unfold expLatticeCoeff; rw [dif_pos h]; exact h.choose_spec

end Foliation.AllRanks.Local.TowerCharts
