import Foliation.Curves.LocalToGlobal.SettingFromModelStatement
import Foliation.Curves.LocalToGlobal.ChoicesExist
import Foliation.Curves.LocalToGlobal.DerivationExtAlgebraicClosure
import Foliation.Curves.LocalToGlobal.ChartLocalization

universe u

namespace Foliation.Curves.LocalToGlobal

open Statement.CompleteModels GlobalStep Local.Derivations

def ExistsChartGeneratorData : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K), D ≠ 0 →
    ∀ (sX : ℕ) (AX : Fin sX → Subalgebra k K), IsCompleteModel k AX → IsSmoothModel k AX →
    ∀ W : Desingularization.LogRegularModels.Model k K, IsPrincipalizingBlowupModel D (spaceOfAffineCharts AX) W →
    ∀ (hW : Desingularization.LogRegularModels.IsNormalVariety W) (β : Desingularization.LogRegularModels.IdealSheaf k K) (hβ : Desingularization.LogRegularModels.IsCoherentIdeal W β),
      Desingularization.LogRegularModels.IsCosupportedIn W β (Desingularization.LogRegularModels.pullback (spaceOfAffineCharts AX) (nonGoodLocusIdeal D (spaceOfAffineCharts AX))) →
    ∀ w ∈ (GradedVarietyWithBoundary.ofVariety W hW β hβ).normalizedTubePoints, w.R ≠ ⊤ → IsVeryGood D (spaceOfAffineCharts AX) W w.R →
      ∃ (A₀ : Subalgebra k K) (nb : ℕ) (b : Fin nb → K) (fπ l : K),
        Desingularization.LogRegularModels.IsAffineChart A₀ ∧ Desingularization.LogRegularModels.spec A₀ ⊆ W ∧ (∃ R ∈ Desingularization.LogRegularModels.spec A₀, w.HasCenter R) ∧
        w.R ∈ Desingularization.LogRegularModels.spec A₀ ∧
        (∀ j, b j ∈ A₀ ∧ ∀ R ∈ Desingularization.LogRegularModels.spec A₀, b j ∈ β R) ∧
        (∀ f ∈ A₀, (∀ R ∈ Desingularization.LogRegularModels.spec A₀, f ∈ β R) → ∃ a : Fin nb → K, (∀ j, a j ∈ A₀) ∧ f = ∑ j, a j * b j) ∧
        (∀ j, w.v (b j) ≤ Real.exp (-1)) ∧ (∃ j, w.v (b j) = Real.exp (-1)) ∧
        fπ ∈ A₀ ∧ fπ ≠ 0 ∧
        (∀ R ∈ Desingularization.LogRegularModels.spec A₀, Desingularization.LogRegularModels.pullback (spaceOfAffineCharts AX) (nonGoodLocusIdeal D (spaceOfAffineCharts AX)) R = Desingularization.LogRegularModels.spanIn R {fπ}) ∧
        (∃ N : ℕ, 0 < N ∧ ∃ a : Fin nb → K, (∀ j, a j ∈ A₀) ∧ fπ ^ N = ∑ j, a j * b j) ∧
        l ≠ 0 ∧ (∀ R ∈ Desingularization.LogRegularModels.spec A₀, ∀ R₀ ∈ spaceOfAffineCharts AX, Desingularization.LogRegularModels.Dominates R R₀ → IsLocalGeneratorAt k D R₀ l)

def ExistsStdSetting : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K), D ≠ 0 →
    ∀ (sX : ℕ) (AX : Fin sX → Subalgebra k K), IsCompleteModel k AX → IsSmoothModel k AX →
    ∀ W : Desingularization.LogRegularModels.Model k K, IsPrincipalizingBlowupModel D (spaceOfAffineCharts AX) W →
    ∀ (hW : Desingularization.LogRegularModels.IsNormalVariety W) (β : Desingularization.LogRegularModels.IdealSheaf k K) (hβ : Desingularization.LogRegularModels.IsCoherentIdeal W β),
      Desingularization.LogRegularModels.IsCosupportedIn W β (Desingularization.LogRegularModels.pullback (spaceOfAffineCharts AX) (nonGoodLocusIdeal D (spaceOfAffineCharts AX))) →
    ∀ w ∈ (GradedVarietyWithBoundary.ofVariety W hW β hβ).normalizedTubePoints, w.R ≠ ⊤ → IsVeryGood D (spaceOfAffineCharts AX) W w.R →
    ∀ (A₀ : Subalgebra k K) (fπ l : K),
      Desingularization.LogRegularModels.IsAffineChart A₀ → Desingularization.LogRegularModels.spec A₀ ⊆ W → (∃ R ∈ Desingularization.LogRegularModels.spec A₀, w.HasCenter R) →
      w.R ∈ Desingularization.LogRegularModels.spec A₀ → fπ ∈ A₀ → fπ ≠ 0 →
      (∀ R ∈ Desingularization.LogRegularModels.spec A₀, Desingularization.LogRegularModels.pullback (spaceOfAffineCharts AX) (nonGoodLocusIdeal D (spaceOfAffineCharts AX)) R = Desingularization.LogRegularModels.spanIn R {fπ}) →
      l ≠ 0 → (∀ R ∈ Desingularization.LogRegularModels.spec A₀, ∀ R₀ ∈ spaceOfAffineCharts AX, Desingularization.LogRegularModels.Dominates R R₀ → IsLocalGeneratorAt k D R₀ l) →
      (∃ a ∈ w.R, w.v a ≠ 0 ∧ w.v a ≠ 1) →
      ∃ (Ω E : Type u) (_ : NormedField Ω) (_ : IsUltrametricDist Ω) (_ : Algebra k Ω) (_ : Field E)
        (_ : Algebra k E) (S : StrictHenselianSetting k Ω E) (ι : K →ₐ[k] E) (api : Fin S.dim → ℕ),
        S.IsStandard ∧ S.KerEvSpannedByN ∧
        (∀ x : E, x ∈ S.functionField ↔ ∃ a : K, ι a = x) ∧ S.affineRing = A₀.map ι ∧ S.localRing = w.R.map ι ∧
        (∀ a ∈ A₀, ‖S.residueEval (ι a)‖ = w.v a) ∧ (∀ a : K, S.foliationDerivation (ι a) = ι (l * D a)) ∧

        (S.NoNonzeroParamResidue → ∃ Dt : Derivation k (algClosureInCompletion S.residueField) (algClosureInCompletion S.residueField),
          (∀ h ∈ S.kummerNormalization, S.residueEval (S.normalizedDerivation h) = derivationToFun Dt (S.residueEval h)) ∧
          (Dt ≠ 0 → ∀ Q : ℝ → Local.ThickTowers.RequirementRules S.extendedTower, (∀ γ, (Q γ).IsAdmissible S.frame) → Local.BoundedCase.GammaOnlyAtLevelZero Q →
            ∃ c : TowerChart S.frame S.extendedTower, c.IsTowerChart ∧ ∃ γ : ℝ, γ ∈ divisibleValueGroup S.residueField ∧ γ ∈ c.lattice ∧ (Q γ).Meets c ∧
              c.IsMonomialTimesUnit S.extendedTower.numBlocks (addValReal (Local.BoundedCase.maxFrameCoeff S.frame Dt)) (Local.BoundedCase.maxFrameCoeff S.frame Dt) ∧
              ∃ θ : Derivation k (S.extendedTower.stageField S.frame S.extendedTower.numBlocks) (S.extendedTower.stageField S.frame S.extendedTower.numBlocks),
                (∀ h : S.extendedTower.stageField S.frame S.extendedTower.numBlocks,
                  (θ h : Ω) = S.frame.valuePow (-γ) * derivationToFun Dt (h : Ω) / Local.BoundedCase.maxFrameCoeff S.frame Dt) ∧
                Local.ThickTowers.IsGoodLogDerivation c θ)) ∧

        (∀ i : Fin S.dim, (i : ℕ) < S.numRoots → 0 < api i) ∧ (∀ i : Fin S.dim, S.numRoots ≤ (i : ℕ) → api i = 0) ∧
        ι fπ / ∏ i, S.regularParams i ^ api i ∈ S.kummerNormalization ∧ ι fπ / ∏ i, S.regularParams i ^ api i ≠ 0 ∧
        (ι fπ / ∏ i, S.regularParams i ^ api i)⁻¹ ∈ S.kummerNormalization

def StdSettingChoiceLemmas : Prop :=
  ∀ (k Ω E : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
    (S : StrictHenselianSetting k Ω E), S.IsStandard → CoefficientFieldLifts S ∧ MemScaledHenselizationForLargeExponents S ∧ ScaledHenselizationPassesDown S ∧ ∀ Ch : ExpansionChoices S, Ch.IsValid → ResidueDerivationExtension S Ch

theorem one_le_nu_of_norm_le_exp_neg_one {Ω : Type u} [NormedField Ω] {a : Ω} (h : ‖a‖ ≤ Real.exp (-1)) : (1 : EReal) ≤ addVal a := by
  classical
  unfold addVal
  by_cases ha : a = 0
  · rw [if_pos ha]; exact le_top
  · rw [if_neg ha]
    have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have : Real.log ‖a‖ ≤ -1 := by
      have := Real.log_le_log hpos h
      rwa [Real.log_exp] at this
    exact EReal.coe_le_coe_iff.mpr (by linarith)

theorem nu_eq_one_of_norm_eq_exp_neg_one {Ω : Type u} [NormedField Ω] {a : Ω} (h : ‖a‖ = Real.exp (-1)) : addVal a = 1 := by
  classical
  unfold addVal
  have ha : a ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h; exact (Real.exp_pos _).ne' h.symm
  rw [if_neg ha, h, Real.log_exp, neg_neg]; rfl

theorem existsSettingForValuation_of_stages (hG : ExistsChartGeneratorData.{u}) (hSet : ExistsStdSetting.{u}) (hB2 : StdSettingChoiceLemmas.{u}) : ExistsSettingForValuation.{u} := by
  intro k K _ _ _ _ D hD sX AX hX hs W hWm hWv β hβ hβZ w hw hwR hvg
  obtain ⟨A₀, nb, b, fπ, l, hA, hAW, hcent, hwA, hb, hbgen, hbv, hbv1, hfA, hf0, hfgen, hfN, hl0, hl⟩ :=
    hG k K D hD sX AX hX hs W hWm hWv β hβ hβZ w hw hwR hvg
  have hnt : ∃ a ∈ w.R, w.v a ≠ 0 ∧ w.v a ≠ 1 := by
    obtain ⟨j, hj⟩ := hbv1
    obtain ⟨p, -, hp⟩ := hwA
    refine ⟨b j, hp ▸ le_localizationAt A₀ p (hb j).1, ?_, ?_⟩
    · rw [hj]; exact (Real.exp_pos _).ne'
    · rw [hj]; exact (by have h := Real.exp_lt_exp.mpr (show (-1 : ℝ) < 0 by norm_num); rwa [Real.exp_zero] at h : Real.exp (-1) < 1).ne
  obtain ⟨Ω, E, i1, i2, i3, i4, i5, S, ι, api, hS, hmax, hK, hSA, hSO, hwv, hDc, hT, hv1, hv2, hv3, hv4, hv5⟩ :=
    hSet k K D hD sX AX hX hs W hWm hWv β hβ hβZ w hw hwR hvg A₀ fπ l hA hAW hcent hwA hfA hf0 hfgen hl0 hl hnt
  obtain ⟨hL1, hL3, hL4, hD6⟩ := hB2 k Ω E S hS
  have hmapA : ∀ a ∈ A₀, ι a ∈ S.affineRing := fun a ha => by
    rw [hSA]; exact Subalgebra.mem_map.mpr ⟨a, ha, rfl⟩
  have hbA : ∀ j, ι (b j) ∈ S.affineRing := fun j => hmapA _ (hb j).1
  have hbn : (∀ j, (1 : EReal) ≤ S.residueValuation (ι (b j))) ∧ ∃ j, S.residueValuation (ι (b j)) = 1 := by
    refine ⟨fun j => ?_, ?_⟩
    · unfold StrictHenselianSetting.residueValuation
      exact one_le_nu_of_norm_le_exp_neg_one (by rw [hwv _ (hb j).1]; exact hbv j)
    · obtain ⟨j, hj⟩ := hbv1
      refine ⟨j, ?_⟩
      unfold StrictHenselianSetting.residueValuation
      exact nu_eq_one_of_norm_eq_exp_neg_one (by rw [hwv _ (hb j).1]; exact hj)
  have hfβ : ∃ N : ℕ, 0 < N ∧ ∃ a : Fin nb → E, (∀ j, a j ∈ S.affineRing) ∧
      (ι fπ) ^ N = ∑ j, a j * ι (b j) := by
    obtain ⟨N, hN, a, ha, he⟩ := hfN
    refine ⟨N, hN, fun j => ι (a j), fun j => hmapA _ (ha j), ?_⟩
    rw [← map_pow, he, map_sum]
    simp only [map_mul]
  obtain ⟨Ch, hnb, hOK, hbeta, hfpi, -⟩ := exists_choices_isValid hS hL1 hL3 hL4 hmax (fun j => ι (b j)) hbA hbn
    (ι fπ) (hmapA _ hfA) hfβ api ⟨hv1, hv2, hv3, hv4, hv5⟩
  subst hnb
  refine ⟨Ω, E, i1, i2, i3, i4, i5, S, Ch, ι, A₀, b, fπ, l, hS, hOK, hK, hA, hAW, hcent, hSA, hSO, hwv,
    fun j => ⟨(hb j).1, (hb j).2, by rw [hbeta j]; rfl⟩, hbgen, hfA, hf0, hfpi, hfgen, hl, hDc, ?_⟩

  intro hB1
  obtain ⟨Dt, hDt, hbody⟩ := hT hB1.1
  haveI := hS.charZero
  have heq : Dt = S.residueDerivation := by
    apply Ka_derivation_ext
    intro a ha
    obtain ⟨h, hO, hres⟩ := hS.residueMap_surj a ha
    have hO' : h ∈ S.kummerNormalization := StrictHenselianSetting.isStandard_O_le_Osharp hS hO
    have hev : S.residueEval h = a := by rw [hS.residueEval_eq_residueMap h hO, hres]
    rw [← hev, ← hDt h hO', (hD6 Ch hOK hB1.1).1 h hO']
  rw [heq] at hbody
  exact hbody hB1.2

end Foliation.Curves.LocalToGlobal
