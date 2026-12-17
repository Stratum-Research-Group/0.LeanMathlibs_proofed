import Foliation.AllRanks.Local.TowerCharts.TowerChartCondA

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Curves.LocalToGlobal StrictHenselianSetting Curves.Local.Derivations Algebra RuleLists GradedData CodimOne.CurvesInputs TowerCharts IsLocalRing

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {S : StrictHenselianSetting k Ω E} {L : TowerChartList S} {Cq : Ω → ℝ} {c : TowerChart S.frame S.extendedTower} {M : Fin S.dim → ℝ}
  {D : Statement.RationalCharts.UniformizationData k Ω E} {mp : ℕ} {qx : Fin S.frame.valueRank → Fin S.frame.valueRank → ℤ} {nexp : Fin D.numBoundary → Fin S.frame.valueRank → ℤ}
  {rh : Fin (Fintype.card (TowerCoordIdx S)) → Fin S.frame.valueRank → ℤ} {je : Fin (Fintype.card (TowerCoordIdx S)) → ℕ}
  {e : (p : Fin (Fintype.card (TowerCoordIdx S))) → Fin (je p) → E}
  {P : (p : Fin (Fintype.card (TowerCoordIdx S))) → Polynomial (Algebra.adjoin k (Set.range (e p)))}

theorem towerRing_isHenselianLocalAt_Pw (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (hm : MeetsTowerChartRules S L Cq c M) :
    IsHenselianLocalAt (S.chartScaledHenselization c M) S.positiveValuationSet :=
  (hP.b2D5 c hm.1 M (mem_divisibleValueGroup_and_Lat_of_meetsTowerChartRules hm hM)).2.1.2.1

theorem towerChart_tt_mem_kappa (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hc : c.IsTowerChart) (eps : S.chartScaledHenselization c M →ₐ[k] Ω) (j : Fin S.frame.residueTrdeg) :
    (towerChartOfRationalType S D c M eps mp qx nexp rh je e P).transcendenceBasis j ∈ (towerChartOfRationalType S D c M eps mp qx nexp rh je e P).κ := by
  show S.transcendentalCoordLift j ∈ IntermediateField.adjoin k (S.residueEvalInv '' (c.residueField : Set Ω))
  have e1 : S.transcendentalCoordLift j = S.residueEvalInv (S.frame.residueCoord j) := (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.residueEvalInv_residueCoord_of_isStandardRings hS hP.b2L1 (.inr (.inl j))).symm
  obtain ⟨S0, hS0⟩ := hc.isBaseChart.residueField_fg
  have ht : S.frame.residueCoord j ∈ c.residueField := by rw [hS0]; exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨j, rfl⟩)
  rw [e1]
  exact IntermediateField.subset_adjoin _ _ ⟨_, ht, rfl⟩

theorem towerChart_tt_algebraicIndependent (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (eps : S.chartScaledHenselization c M →ₐ[k] Ω) :
    AlgebraicIndependent k (towerChartOfRationalType S D c M eps mp qx nexp rh je e P).transcendenceBasis :=
  (residueCoordLift_algebraicIndependent hS hP.b2L1).comp (fun j : Fin S.frame.residueTrdeg => (Sum.inr (Sum.inl j) : S.CoordIndex))
    (fun a b h => by simpa using h)

theorem A_mem_towerChart_R (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hD : SameTowerData S D) (hL : L.IsValid) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField)
    (hm : MeetsTowerChartRules S L Cq c M) (eps : S.chartScaledHenselization c M →ₐ[k] Ω) (a : D.A) :
    (a : E) ∈ (towerChartOfRationalType S D c M eps mp qx nexp rh je e P).R :=
  A_le_towerRing hS hP hL hM hm (by rw [← hD.A_eq]; exact a.2)

theorem n_mem_towerChart_R (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hD : SameTowerData S D) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField)
    (hm : MeetsTowerChartRules S L Cq c M) (eps : S.chartScaledHenselization c M →ₐ[k] Ω) (i : Fin D.numBoundary) :
    D.n i ∈ (towerChartOfRationalType S D c M eps mp qx nexp rh je e P).R := by
  have hi : (i : ℕ) < S.dim := lt_of_lt_of_le (by rw [← hD.r'_eq]; exact i.2) hS.numRoots_le
  rw [hD.n_eq i ⟨i, hi⟩ rfl]
  exact n_mem_R_of_meetsTowerChartRules hS hP hM hm _

theorem not_isUnit_iff_norm_ev_lt_one (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (hm : MeetsTowerChartRules S L Cq c M)
    (z : S.chartScaledHenselization c M) : ¬ IsUnit z ↔ ‖evAlgHom hS (towerRing_le_Osh hS hP hM hm) z‖ < 1 := by
  obtain ⟨hhen, hmax⟩ := towerRing_isHenselianLocalAt_Pw hS hP hM hm
  letI : IsLocalRing (S.chartScaledHenselization c M) := hhen.toIsLocalRing
  rw [← mem_nonunits_iff, ← mem_maximalIdeal, hmax z]
  rfl

theorem norm_ev_le_one (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (hm : MeetsTowerChartRules S L Cq c M)
    (z : S.chartScaledHenselization c M) : ‖evAlgHom hS (towerRing_le_Osh hS hP hM hm) z‖ ≤ 1 := by
  by_contra h
  push_neg at h
  have hz : IsUnit z := by
    by_contra hz
    have := (not_isUnit_iff_norm_ev_lt_one hS hP hM hm z).1 hz
    linarith
  obtain ⟨w, hw⟩ := hz.exists_right_inv
  have e1 := congrArg (evAlgHom hS (towerRing_le_Osh hS hP hM hm)) hw
  rw [map_mul, map_one] at e1
  have hw1 : ‖evAlgHom hS (towerRing_le_Osh hS hP hM hm) w‖ < 1 := by
    have h2 : ‖evAlgHom hS (towerRing_le_Osh hS hP hM hm) z‖ * ‖evAlgHom hS (towerRing_le_Osh hS hP hM hm) w‖ = 1 := by
      rw [← norm_mul, e1, norm_one]
    nlinarith [norm_nonneg (evAlgHom hS (towerRing_le_Osh hS hP hM hm) w)]
  have hwu : IsUnit w := ⟨⟨w, z, by rw [mul_comm]; exact hw, hw⟩, rfl⟩
  exact ((not_isUnit_iff_norm_ev_lt_one hS hP hM hm w).2 hw1) hwu

theorem ev_eq_rho_of_mem_A (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hD : SameTowerData S D) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField)
    (hm : MeetsTowerChartRules S L Cq c M) (a : D.A) (h : (a : E) ∈ S.chartScaledHenselization c M) :
    evAlgHom hS (towerRing_le_Osh hS hP hM hm) ⟨a, h⟩ = D.ρ a := by
  rw [evAlgHom_apply, hD.ρ_eq a]

theorem towerChart_r_eq_finrank (hS : S.IsStandardRings) (hD : SameTowerData S D) (eps : S.chartScaledHenselization c M →ₐ[k] Ω) :
    (towerChartOfRationalType S D c M eps mp qx nexp rh je e P).r = Module.finrank ℚ (divisibleValueGroup D.residueField) := by
  show S.frame.valueRank = Module.finrank ℚ (divisibleValueGroup D.residueField)
  rw [KT_eq_of_sameTowerData hS hD]
  have hF := hS.frame_standard.2
  have hsp : divisibleValueGroup S.residueField = Submodule.span ℚ (Set.range fun i => addValReal (S.frame.valueCoord i)) := by
    apply le_antisymm
    · intro γ hγ; exact hF.valueCoord_span γ hγ
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact addValReal_x_mem_divisibleValueGroup hS i
  rw [hsp, finrank_span_eq_card hF.valueCoord_linearIndependent, Fintype.card_fin]

end Foliation.AllRanks.Local.TowerCharts
