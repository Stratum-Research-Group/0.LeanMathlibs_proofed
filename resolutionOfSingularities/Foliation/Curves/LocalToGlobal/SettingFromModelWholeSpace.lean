import Foliation.Curves.LocalToGlobal.SettingFromModel
import Foliation.Curves.LocalToGlobal.LocalToGlobalComposition

universe u

namespace Foliation.Curves.LocalToGlobal

section

section Stages

open Statement.CompleteModels GlobalStep Local.Derivations

def ExistsChartGeneratorDataOfAnySupport : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K), D ≠ 0 →
    ∀ (sX : ℕ) (AX : Fin sX → Subalgebra k K), IsCompleteModel k AX → IsSmoothModel k AX →
    ∀ W : Desingularization.LogRegularModels.Model k K, IsPrincipalizingBlowupModel D (spaceOfAffineCharts AX) W →
    ∀ (hW : Desingularization.LogRegularModels.IsNormalVariety W) (β : Desingularization.LogRegularModels.IdealSheaf k K) (hβ : Desingularization.LogRegularModels.IsCoherentIdeal W β),
      Desingularization.LogRegularModels.IsCosupportedIn W β (Desingularization.LogRegularModels.pullback (spaceOfAffineCharts AX) (nonGoodLocusIdeal D (spaceOfAffineCharts AX))) →
    ∀ w ∈ (GradedVarietyWithBoundary.ofVariety W hW β hβ).normalizedTubePoints, IsVeryGood D (spaceOfAffineCharts AX) W w.R →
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

def ExistsStdSettingOfAnySupport : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K), D ≠ 0 →
    ∀ (sX : ℕ) (AX : Fin sX → Subalgebra k K), IsCompleteModel k AX → IsSmoothModel k AX →
    ∀ W : Desingularization.LogRegularModels.Model k K, IsPrincipalizingBlowupModel D (spaceOfAffineCharts AX) W →
    ∀ (hW : Desingularization.LogRegularModels.IsNormalVariety W) (β : Desingularization.LogRegularModels.IdealSheaf k K) (hβ : Desingularization.LogRegularModels.IsCoherentIdeal W β),
      Desingularization.LogRegularModels.IsCosupportedIn W β (Desingularization.LogRegularModels.pullback (spaceOfAffineCharts AX) (nonGoodLocusIdeal D (spaceOfAffineCharts AX))) →
    ∀ w ∈ (GradedVarietyWithBoundary.ofVariety W hW β hβ).normalizedTubePoints, IsVeryGood D (spaceOfAffineCharts AX) W w.R →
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

end Stages

section Geo

open Statement.CompleteModels GlobalStep Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra

theorem existsChartGeneratorDataOfAnySupport : ExistsChartGeneratorDataOfAnySupport.{u} := by
  classical
  intro k K _ _ _ _ D hD sX AX hX hs W hWm hWv β hβ hβZ w hw hvg
  haveI := perfectBaseField_of_charZero k
  have hB := ChartProperties.subalgebraSpectrumProperties k
  have hV := ChartProperties.normalVarietyProperties k
  have hI := ChartProperties.idealSheafAxioms k
  obtain ⟨hXvar, hpiZ, -, hgenX⟩ := singularLocusClosedByIdeal k K D hD sX AX hX hs
  obtain ⟨⟨hwRW, h1β, Rc, hRcW, hc⟩, hnorm⟩ := hw
  obtain ⟨J, hJ, hJZ, hWeq, hprinc⟩ := hWm

  have hOver : LiesOver W (spaceOfAffineCharts AX) := by
    intro R' hR'
    rw [hWeq] at hR'
    obtain ⟨R, hR, -, -, -, -, -, -, hdom⟩ := hR'
    exact ⟨R, hR, hdom⟩
  have hWopen : IsOpenSubspace W W := ⟨subset_rfl, fun R hR => hV.pt hWv hR⟩
  have hpull : IsCoherentIdeal W (pullback (spaceOfAffineCharts AX) (nonGoodLocusIdeal D (spaceOfAffineCharts AX))) := (hI.pull_idl hXvar hWopen hOver hpiZ).1
  obtain ⟨R0c, hR0c, hdom0⟩ := hOver Rc hRcW
  obtain ⟨B, hBc, hR0B, hBX, l, hl⟩ := hgenX R0c hR0c
  obtain ⟨A1, hA1, hRcA1, hA1W⟩ := hV.pt hWv hRcW
  obtain ⟨S, hSf, hSA1, -, hSgen⟩ := hpull A1 hA1 hA1W
  obtain ⟨g, hg0, hgen⟩ := hprinc Rc hRcW
  have hRcloc : IsLocalSubalgebra Rc := SeminormPointProperties.isLocalSubalgebra_of_center hc
  have hSRc : spanIn Rc S = spanIn Rc {g} := (hSgen Rc hRcA1).symm.trans hgen
  obtain ⟨t, htS, ht0, htgen⟩ := hB.gen_of_princ hRcloc hg0 hSRc
  have hr : ∀ s ∈ S, ∃ r ∈ Rc, s = r * t := by
    intro s hs
    have hs' : s ∈ spanIn Rc {t} := htgen ▸ (Submodule.subset_span hs : s ∈ spanIn Rc S)
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hs'
    exact ⟨a, a.2, ha.symm⟩
  choose! r hrRc hrs using hr
  obtain ⟨GB, hGB⟩ := hBc.1
  have hBRc : B ≤ Rc := (IdealSheaves.le_of_mem_spec hB hR0B).trans hdom0.1
  have hTfin : (r '' S ∪ (GB : Set K)).Finite := (hSf.image r).union GB.finite_toSet
  have hTRc : r '' S ∪ (GB : Set K) ⊆ Rc := by
    rintro x (⟨s, hs, rfl⟩ | hx)
    · exact hrRc s hs
    · exact hBRc (hGB ▸ Algebra.subset_adjoin hx)
  obtain ⟨f, hfA1, hfu, hTf⟩ := hB.spread hRcA1 hTfin hTRc
  have hf0 : f ≠ 0 := hfu.2.1
  obtain ⟨hA₀, hspecA₀⟩ := hB.away_chart hA1 hfA1 hf0
  set A₀ := away A1 f with hA₀def
  have hA₀W : spec A₀ ⊆ W := by
    rw [hspecA₀]; exact fun R hR => hA1W hR.1
  have hRcA₀ : Rc ∈ spec A₀ := by rw [hspecA₀]; exact ⟨hRcA1, hfu⟩
  have hA1Rc : A1 ≤ Rc := IdealSheaves.le_of_mem_spec hB hRcA1
  have hA₀wR : A₀ ≤ w.R := by
    apply Algebra.adjoin_le
    rintro x (hx | hx)
    · exact hc.1 (hA1Rc hx)
    · rw [Set.mem_singleton_iff] at hx; rw [hx]; exact hc.1 hfu.2.2
  have hwA₀ : w.R ∈ spec A₀ := hV.chart_mem hWv hA₀W hwRW hA₀wR
  obtain ⟨S₂, hS₂f, hS₂A, hS₂0, hS₂gen⟩ := hβ A₀ hA₀ hA₀W

  set F2 := hS₂f.toFinset with hF2
  let eF := F2.equivFin
  let b : Fin F2.card → K := fun j => ((eF.symm j : F2) : K)
  have hbS : ∀ j, b j ∈ S₂ := fun j => hS₂f.mem_toFinset.mp (eF.symm j).2
  have hrange : Set.range b = S₂ := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩; exact hbS j
    · intro hx
      refine ⟨eF ⟨x, hS₂f.mem_toFinset.mpr hx⟩, ?_⟩
      simp [b]
  have hcomb : ∀ x ∈ spanIn A₀ S₂, ∃ a : Fin F2.card → K, (∀ j, a j ∈ A₀) ∧ x = ∑ j, a j * b j := by
    intro x hx
    have hx' : x ∈ Submodule.span A₀ (Set.range b) := by rw [hrange]; exact hx
    obtain ⟨c, hc'⟩ := (Submodule.mem_span_range_iff_exists_fun A₀).mp hx'
    refine ⟨fun j => (c j : K), fun j => (c j).2, ?_⟩
    rw [← hc']
    rfl
  have hRcS₂ : S₂ ⊆ Rc := fun x hx => IdealSheaves.le_of_mem_spec hB hRcA₀ (hS₂A hx)

  obtain ⟨gm, hgm, -, -, hgmax, hinorm⟩ := SeminormPointProperties.exists_mem_idealNorm_eq_toFun hWv hβ hRcW hc
  have hgm1 : w.v gm = Real.exp (-1) := hinorm.symm.trans hnorm
  obtain ⟨g', hg'S, hg'max⟩ := SeminormPointProperties.exists_mem_forall_v_le_of_spanIn hc hS₂f (let ⟨f, hf, _⟩ := hS₂0; ⟨f, hf⟩) hRcS₂
  have hβRc : β Rc = spanIn Rc S₂ := hS₂gen Rc hRcA₀
  have hg'eq : w.v g' = Real.exp (-1) := by
    apply le_antisymm
    · rw [← hgm1]
      exact (hgmax g' (hβRc ▸ Submodule.subset_span hg'S)).2
    · rw [← hgm1]
      exact (hg'max gm (hβRc ▸ hgm)).2

  have hA1A₀ : A1 ≤ A₀ := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have htA₀ : t ∈ A₀ := hA1A₀ (hSA1 htS)
  have hspecA1 : ∀ R ∈ spec A₀, R ∈ spec A1 := fun R hR => by
    rw [hspecA₀] at hR; exact hR.1
  have hpullt : ∀ R ∈ spec A₀, pullback (spaceOfAffineCharts AX) (nonGoodLocusIdeal D (spaceOfAffineCharts AX)) R = spanIn R {t} := by
    intro R hR
    rw [hSgen R (hspecA1 R hR)]
    have hA₀R : A₀ ≤ R := IdealSheaves.le_of_mem_spec hB hR
    show (Submodule.span R S : Set K) = Submodule.span R {t}
    congr 1
    apply le_antisymm
    · rw [Submodule.span_le]
      intro s hs
      have hrR : r s ∈ R := hA₀R (hTf (Or.inl ⟨s, hs, rfl⟩))
      have e : s = (⟨r s, hrR⟩ : R) • t := hrs s hs
      rw [SetLike.mem_coe, e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.subset_span htS

  have hrad : ∀ R ∈ spec A₀, ∃ n : ℕ, t ^ n ∈ spanIn R S₂ := by
    intro R hR
    have ht : t ∈ pullback (spaceOfAffineCharts AX) (nonGoodLocusIdeal D (spaceOfAffineCharts AX)) R := by
      rw [hpullt R hR]; exact Submodule.subset_span rfl
    obtain ⟨-, n, hn⟩ := hβZ R (hA₀W hR) ht
    refine ⟨n, ?_⟩
    rw [hS₂gen R hR, IdealSheaves.spanIn_spanIn_of_le le_rfl] at hn
    exact hn
  let TT : Set K := {x | x ∈ A₀ ∧ ∃ n : ℕ, x * t ^ n ∈ spanIn A₀ S₂}
  obtain ⟨T', hT'sub, hT'fin, hT'cov⟩ := hB.qc hA₀ (show TT ⊆ A₀ from fun x hx => hx.1)
  have hcov : ∀ R ∈ spec A₀, ∃ x ∈ TT, IsUnitIn R x := by
    intro R hR
    obtain ⟨n, hn⟩ := hrad R hR
    obtain ⟨bR, hbA, hbu, hbmem⟩ := (hB.span_loc (hB.spec_iff.1 hR).2).mp hn
    exact ⟨bR, ⟨hbA, n, hbmem⟩, hbu⟩
  choose! nT hnT using fun x (hx : x ∈ T') => (hT'sub hx).2
  set N : ℕ := ∑ x ∈ hT'fin.toFinset, nT x + 1 with hN
  have hT'N : ∀ x ∈ T', x * t ^ N ∈ spanIn A₀ S₂ := by
    intro x hx
    have hle : nT x ≤ N := by
      rw [hN]
      have := Finset.single_le_sum (f := nT) (fun _ _ => Nat.zero_le _) (hT'fin.mem_toFinset.mpr hx)
      omega
    have e : x * t ^ N = t ^ (N - nT x) * (x * t ^ nT x) := by
      rw [← mul_assoc, mul_comm (t ^ (N - nT x)) x, mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    rw [e]
    exact IdealSheaves.mul_mem_spanIn (A₀.pow_mem htA₀ _) (hnT x hx)
  have h1 : (1 : K) ∈ spanIn A₀ T' := by
    rw [hB.span_local]
    intro R hR
    obtain ⟨x, hxT', hxu⟩ := hT'cov R hR (hcov R hR)
    have e : (1 : K) = x⁻¹ * x := (inv_mul_cancel₀ hxu.2.1).symm
    rw [e]
    exact IdealSheaves.mul_mem_spanIn hxu.2.2 (Submodule.subset_span hxT')
  have htN : t ^ N ∈ spanIn A₀ S₂ := by
    have key : ∀ y ∈ Submodule.span A₀ T', y * t ^ N ∈ Submodule.span A₀ S₂ := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem x hx => exact hT'N x hx
      | zero => rw [zero_mul]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
      | smul a x _ hx =>
        rw [show (a • x) * t ^ N = a • (x * t ^ N) from smul_mul_assoc a x (t ^ N)]
        exact Submodule.smul_mem _ a hx
    have := key 1 h1
    rwa [one_mul] at this
  obtain ⟨aN, haN, heN⟩ := hcomb _ htN

  have hBA₀ : B ≤ A₀ := by
    rw [← hGB]; exact Algebra.adjoin_le (fun x hx => hTf (Or.inr hx))
  have hlgen : ∀ R ∈ spec A₀, ∀ R₀ ∈ spaceOfAffineCharts AX, Dominates R R₀ → IsLocalGeneratorAt k D R₀ l := by
    intro R hR R₀ hR₀ hdom
    have hRloc : IsLocalSubalgebra R := IdealSheaves.isLocalSubalgebra_of_mem_spec hB hR
    obtain ⟨R', ⟨hR'B, hdom'⟩, -⟩ := hB.centre hRloc (hBA₀.trans (IdealSheaves.le_of_mem_spec hB hR))
    have e : R₀ = R' := hV.dom_eq hXvar hR₀ (hBX hR'B) hRloc hdom hdom'
    rw [e]; exact hl R' hR'B
  have hl0 : l ≠ 0 := ne_zero_of_isLocalGeneratorAt hD hBc hR0B (hl R0c hR0B)

  refine ⟨A₀, F2.card, b, t, l, hA₀, hA₀W, ⟨Rc, hRcA₀, hc⟩, hwA₀, fun j => ⟨hS₂A (hbS j), fun R hR => ?_⟩,
    fun f' hf' hf'β => hcomb f' (hB.span_local.mpr fun R hR => (hS₂gen R hR) ▸ hf'β R hR),
    fun j => ?_, ?_, htA₀, ht0, hpullt, ⟨N, by omega, aN, haN, heN⟩, hl0, hlgen⟩
  · rw [hS₂gen R hR]; exact Submodule.subset_span (hbS j)
  · rw [← hgm1]; exact (hgmax (b j) (hβRc ▸ Submodule.subset_span (hbS j))).2
  · rw [← hrange] at hg'S
    obtain ⟨j, hj⟩ := hg'S
    exact ⟨j, hj ▸ hg'eq⟩

end Geo

section Set

open Statement.CompleteModels GlobalStep Local.Derivations Local.ThickTowers Local.BoundedCase

theorem existsStdSettingOfAnySupport_of_inputs (hB1 : ExistsKummerNormalizedSetting.{u}) (hH : ExistsStrictHenselizationInAlgClosure.{u}) (hC4 : Local.Uniformization.ForallScaledGoodChartExists.{u})
    (hND : ExistsNonzeroDerivation.{u}) : ExistsStdSettingOfAnySupport.{u} := by
  classical
  intro k K _ _ _ _ D hD sX AX hX hs W hWm hWv β hβ hβZ w hw hvg A₀ fπ l hA hAW hcent hwA hfA hf0 hfgen hl0
    hl hnt
  obtain ⟨Ω, E, iN, iU, iA, iF, iE, S₀, ι, hB0, hDc⟩ := exists_isSettingOverPoint D l w A₀ hA hwA hnt
  have hB0' := hB0
  obtain ⟨hchar, hStd, hAC, hAlg, hKfg, hAle, hAfg, hAfrac, hpT, hOeq, hOnorm, hOdim, hres_mem, hres_surj,
    hres_add, hres_mul, hres_alg, hres_zero, hK, hSA, hSO, hwv⟩ := hB0'
  obtain ⟨r', m, n, Osharp, c0, ps, bl, al, ρ, api, hbody⟩ :=
    hB1 k K D hD sX AX hX hs W hWm hWv β hβ hβZ w hw hvg A₀ fπ l hA hAW hcent hwA hfA hf0 hfgen hl Ω E S₀ ι hB0 hDc
  simp only at hbody
  obtain ⟨hB1o, hOint, hρadd, hρmul, hρalg, hρsurj, hρzero, hρres, hv1, hv2, hv3, hv4, hv5, hδT⟩ := hbody
  set S1 : StrictHenselianSetting k Ω E := { S₀ with numRoots := r', rootDegree := m, regularParams := n, kummerNormalization := Osharp, divisorExponent := c0, blockPosition := ps, block := bl, connectionCoeff := al, residueEval := ρ } with hS1
  haveI := hchar
  haveI : IsAlgClosed Ω := hStd.1.2.2.isAlgClosed
  obtain ⟨hreg, hspanN, -⟩ := hB1o.2.2.2.2.2.1
  haveI : IsLocalRing Osharp := hreg.toIsLocalRing
  haveI : IsIntegrallyClosed Osharp := hOint

  obtain ⟨Osh, ev, hle, hHens, hIE, hspan, hevadd, hevmul, hevalg, hevmem, hevsurj, hevρ⟩ :=
    hH k Ω E Osharp S₀.residueField ρ (fun h hh => hB1o.2.2.2.2.2.2.1 h hh) hρsurj hρadd hρmul hρalg (by
      intro h
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_subalgebra_iff_inv_mem, hρzero h h.2]
      tauto)

  let δ : Derivation k S₀.residueField S₀.residueField := if h : S1.NoNonzeroParamResidue then (hδT h).choose else 0
  obtain ⟨Dt, T, nz, z, T', hDtext, hC4T, hTbody⟩ := exists_tower_for_derivation hC4 hND S₀.residueField S₀.frame hStd δ

  have hcX : ∀ i, S₀.frame.valueCoord i ∈ S₀.residueField ∧ S₀.frame.valueCoord i ≠ 0 := fun i => ⟨hStd.2.valueCoord_mem i, hStd.2.valueCoord_ne_zero i⟩
  have hcT : ∀ j, S₀.frame.residueCoord j ∈ S₀.residueField ∧ S₀.frame.residueCoord j ≠ 0 := by
    intro j
    refine ⟨hStd.2.residueCoord_mem j, fun h0 => ?_⟩
    have h1 := hStd.2.residueCoord_algIndep (MvPolynomial.X j) (MvPolynomial.X_ne_zero j)
    rw [MvPolynomial.aeval_X, h0, norm_zero] at h1
    exact zero_ne_one h1
  have hcY : ∀ p : T'.Index, T'.elemAt p ∈ S₀.residueField ∧ T'.elemAt p ≠ 0 := yy_mem_ne_zero hC4T
  choose ax bx hax hbx hx using fun i => exists_lift_div_of_ne_zero S₀ hpT hOeq hres_surj hres_zero (hcX i).1 (hcX i).2
  choose at' bt hat hbt ht using fun j => exists_lift_div_of_ne_zero S₀ hpT hOeq hres_surj hres_zero (hcT j).1 (hcT j).2
  choose ay by' hay hby hy using fun p => exists_lift_div_of_ne_zero S₀ hpT hOeq hres_surj hres_zero (hcY p).1 (hcY p).2
  set S3 : StrictHenselianSetting k Ω E := { S₀ with numRoots := r', rootDegree := m, regularParams := n, kummerNormalization := Osharp, divisorExponent := c0, blockPosition := ps, block := bl, connectionCoeff := al, residueEval := ev, strictHenselization := Osh, thickTower := T, denseBlockLength := nz, denseBlock := z, extendedTower := T', monomialCoordLift := fun i => (ax i : E) / (bx i : E), transcendentalCoordLift := fun j => (at' j : E) / (bt j : E), towerCoordLift := fun p => (ay p : E) / (by' p : E) } with hS3
  have hevO : ∀ h ∈ S1.kummerNormalization, ev h = S1.residueEval h := fun h hh => hevρ h hh
  have hB1o3 : IsKummerNormalizedSetting S3 := isKummerNormalizedSetting_update_ev S1 Osh ev T nz z T' (fun i => (ax i : E) / (bx i : E))
    (fun j => (at' j : E) / (bt j : E)) (fun p => (ay p : E) / (by' p : E)) hevO hB1o
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17⟩ := hB1o3
  have hOK : ∀ h ∈ S₀.localRing, h ∈ S₀.functionField := by
    intro h hh
    have hh' : h ∈ (S₀.localRing : Set E) := hh
    rw [hOeq] at hh'
    obtain ⟨a, b, -, rfl⟩ := hh'
    exact S₀.functionField.div_mem (hAle a.2) (hAle b.2)
  have hOle : ∀ h ∈ S₀.localRing, h ∈ Osharp := by
    intro h hh
    have : h ∈ (S3.kummerNormalization : Set E) := by
      rw [b4]
      refine ⟨?_, ?_⟩
      · rw [show h = algebraMap S₀.functionField E ⟨h, hOK h hh⟩ from rfl]
        exact IntermediateField.algebraMap_mem _ _
      · exact isIntegral_algebraMap (x := (⟨h, hh⟩ : S₀.localRing))
    exact this
  have hevres : ∀ h ∈ S₀.localRing, ev h = S₀.residueMap h := fun h hh => (hevρ h (hOle h hh)).trans (hρres h hh)
  have hA₀R : A₀ ≤ w.R := by
    obtain ⟨p, -, hp⟩ := hwA
    exact hp ▸ le_localizationAt A₀ p
  have hιO : ∀ a ∈ A₀, ι a ∈ S₀.localRing := fun a ha => hSO ▸ Subalgebra.mem_map.mpr ⟨a, hA₀R ha, rfl⟩
  have hwle : ∀ a ∈ A₀, w.v a ≤ 1 := by
    intro a ha
    obtain ⟨R, ⟨q, -, hR⟩, hc⟩ := hcent
    exact (hc.2 a (hR ▸ le_localizationAt A₀ q ha)).1
  have hwv3 : ∀ a ∈ A₀, ‖ev (ι a)‖ = w.v a := fun a ha => by rw [hevres _ (hιO a ha), hwv a ha]
  have hS3 : S3.IsStandard := by
    refine
      { charZero := hchar, frame_standard := hStd, extendedTower_spec := hC4T, isAlgClosed := hAC, isAlgebraic := hAlg, functionField_fg := hKfg,
        affineRing_le := hAle, affineRing_fg := hAfg, affineRing_fraction := hAfrac, centrePrime_isPrime := hpT, localRing_eq := hOeq, localRing_normal := hOnorm,
        localRing_dim := hOdim, residueMap_mem := hres_mem, residueMap_surj := hres_surj, residueMap_add := hres_add, residueMap_mul := hres_mul,
        residueMap_algebraMap := hres_alg, residueMap_eq_zero_iff := hres_zero, numRoots_le := b1, rootDegree_pos := b2, regularParams_pow_mem := b3, kummerNormalization_eq := b4,
        regularParams_mem := b5, kummerNormalization_regular := b6, residueEval_mem_residueField := b7, regularParams_homogeneous := b8, divisorExponent_eq_zero := b9, blockPosition_eq_zero := b10,
        foliationDerivation_mem := ?_, foliationDerivation_ne_zero := ?_, normalizedDerivation_mem := b11, normalizedDerivation_logarithmic := b12, kummerNormalization_le := hle, strictHenselization_henselian := hHens,
        strictHenselization_indEtale := ⟨hle, hIE⟩, residueEval_add := hevadd, residueEval_mul := hevmul, residueEval_algebraMap := hevalg, residueEval_mem := hevmem,
        residueEval_surj := hevsurj, residueEval_eq_residueMap := hevres, residueCoordLift_fraction := ?_, residueMap_residueCoordLift := ?_, residueValuation_nonneg_of_mem_affineRing := ?_, blockPosition_lt_and_injective_in_block := b13,
        connectionCoeff_mem := b14, derivParam_expansion_connectionMatrix := b15, blockPosition_eq_zero_of_existsNonzeroParamResidue := b16, minSlope_ne_top := b17 }
    · intro h hh
      obtain ⟨a, rfl⟩ := (hK h).mp hh
      show S₀.foliationDerivation (ι a) ∈ S₀.functionField
      rw [hDc a]
      exact (hK _).mpr ⟨_, rfl⟩
    · obtain ⟨a, ha⟩ : ∃ a, D a ≠ 0 := by
        by_contra h
        exact hD (Derivation.ext fun x => by_contra fun hx => h ⟨x, hx⟩)
      refine ⟨ι a, (hK _).mpr ⟨a, rfl⟩, ?_⟩
      show S₀.foliationDerivation (ι a) ≠ 0
      rw [hDc a]
      exact (map_ne_zero_iff _ ι.toRingHom.injective).mpr (mul_ne_zero hl0 ha)
    · rintro ((i | j | p))
      · exact ⟨ax i, bx i, hax i, hbx i, rfl⟩
      · exact ⟨at' j, bt j, hat j, hbt j, rfl⟩
      · exact ⟨ay p, by' p, hay p, hby p, rfl⟩
    · rintro ((i | j | p))
      · exact hx i
      · exact ht j
      · exact hy p
    · intro h hh
      have hh' : h ∈ A₀.map ι := hSA ▸ hh
      obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.mp hh'
      show 0 ≤ addVal (ev (ι a))
      exact nu_nonneg_of_norm_le_one (by rw [hwv3 a ha]; exact hwle a ha)

  have hker : S3.KerEvSpannedByN := by
    intro h hh h0
    obtain ⟨hHL, hmem⟩ := hHens
    obtain ⟨hLsh, hspan'⟩ := hspan
    have hm : (⟨h, hh⟩ : Osh) ∈ IsLocalRing.maximalIdeal Osh := (hmem ⟨h, hh⟩).mpr h0
    let n' : Fin S3.dim → Osh := fun i => ⟨n i, hle (b5 i)⟩
    have hle2 : IsLocalRing.maximalIdeal Osh ≤ Ideal.span (Set.range n') := by
      rw [← hspan', ← hspanN]
      show Ideal.map (Subalgebra.inclusion hle) _ ≤ _
      rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨a, ⟨i, hi⟩, rfl⟩
      apply Ideal.subset_span
      exact ⟨i, Subtype.ext hi.symm⟩
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hle2 hm)
    refine ⟨fun i => c i, fun i => (c i).2, ?_⟩
    have := congrArg Subtype.val hc
    rw [AddSubmonoidClass.coe_finsetSum] at this
    simp only [MulMemClass.coe_mul] at this
    show h = ∑ i, n i * (c i : E)
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  refine ⟨Ω, E, iN, iU, iA, iF, iE, S3, ι, api, hS3, hker, hK, hSA, hSO, hwv3, hDc, ?_, hv1, hv2, hv3, hv4, hv5⟩

  intro hB
  have hB1' : S1.NoNonzeroParamResidue := fun h => hB ((existsNonzeroParamResidue_update_ev S1 Osh ev T nz z T' (fun i => (ax i : E) / (bx i : E))
    (fun j => (at' j : E) / (bt j : E)) (fun p => (ay p : E) / (by' p : E)) hevO hB1o).mpr h)
  have hδ : δ = (hδT hB1').choose := by simp only [δ, dif_pos hB1']
  have hspec := (hδT hB1').choose_spec
  rw [← hδ] at hspec
  refine ⟨Dt, fun h hh => ?_, hTbody⟩
  have hd : S1.normalizedDerivation h ∈ Osharp := b11 h hh
  show ev (S1.normalizedDerivation h) = derivationToFun Dt (ev h)
  rw [hevρ _ hd, hevρ h hh]
  have hx : ρ h ∈ S₀.residueField := by
    have h7 := b7 h hh
    rwa [show S3.residueEval h = ρ h from hevρ h hh] at h7
  exact (hspec h hh ⟨ρ h, hx⟩ rfl).trans (hDtext ⟨ρ h, hx⟩).symm

end Set

section Bridge

open Statement.CompleteModels GlobalStep Local.Derivations

theorem bridgeAtGenericPoint_of_stages (hG : ExistsChartGeneratorDataOfAnySupport.{u}) (hSet : ExistsStdSettingOfAnySupport.{u}) (hB2 : StdSettingChoiceLemmas.{u}) : BridgeAtGenericPoint.{u} := by
  intro k K _ _ _ _ D hD sX AX hX hs W hWm hWv β hβ hβZ w hw hwR hvg
  obtain ⟨A₀, nb, b, fπ, l, hA, hAW, hcent, hwA, hb, hbgen, hbv, hbv1, hfA, hf0, hfgen, hfN, hl0, hl⟩ :=
    hG k K D hD sX AX hX hs W hWm hWv β hβ hβZ w hw hvg
  have hnt : ∃ a ∈ w.R, w.v a ≠ 0 ∧ w.v a ≠ 1 := by
    obtain ⟨j, hj⟩ := hbv1
    obtain ⟨p, -, hp⟩ := hwA
    refine ⟨b j, hp ▸ le_localizationAt A₀ p (hb j).1, ?_, ?_⟩
    · rw [hj]; exact (Real.exp_pos _).ne'
    · rw [hj]; exact (by have h := Real.exp_lt_exp.mpr (show (-1 : ℝ) < 0 by norm_num); rwa [Real.exp_zero] at h : Real.exp (-1) < 1).ne
  obtain ⟨Ω, E, i1, i2, i3, i4, i5, S, ι, api, hS, hmax, hK, hSA, hSO, hwv, hDc, hT, hv1, hv2, hv3, hv4, hv5⟩ :=
    hSet k K D hD sX AX hX hs W hWm hWv β hβ hβZ w hw hvg A₀ fπ l hA hAW hcent hwA hfA hf0 hfgen hl0 hl hnt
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

end Bridge

theorem existsChartGeneratorData_of_anySupport (h : ExistsChartGeneratorDataOfAnySupport.{u}) : ExistsChartGeneratorData.{u} := by
  intro k K _ _ _ _ D hD sX AX hX hs W hWm hWv β hβ hβZ w hw _ hvg
  exact h k K D hD sX AX hX hs W hWm hWv β hβ hβZ w hw hvg

theorem existsStdSetting_of_anySupport (h : ExistsStdSettingOfAnySupport.{u}) : ExistsStdSetting.{u} := by
  intro k K _ _ _ _ D hD sX AX hX hs W hWm hWv β hβ hβZ w hw _ hvg
  exact h k K D hD sX AX hX hs W hWm hWv β hβ hβZ w hw hvg

end

theorem bridgeAtGenericPoint_of_claims (hB1 : ExistsKummerNormalizedSetting.{u}) (hH : ExistsStrictHenselizationInAlgClosure.{u}) (hC4 : Local.Uniformization.ForallScaledGoodChartExists.{u})
    (hND : ExistsNonzeroDerivation.{u}) (hB2 : StdSettingChoiceLemmas.{u}) : BridgeAtGenericPoint.{u} :=
  bridgeAtGenericPoint_of_stages existsChartGeneratorDataOfAnySupport (existsStdSettingOfAnySupport_of_inputs hB1 hH hC4 hND) hB2

end Foliation.Curves.LocalToGlobal
