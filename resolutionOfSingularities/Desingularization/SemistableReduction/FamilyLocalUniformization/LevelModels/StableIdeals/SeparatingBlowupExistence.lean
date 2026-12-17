import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.DeeperStrata
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.StableNormalizedBlowup
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.FamilyLocalUniformization.SingularLocusIdeals Desingularization.NormalCrossings Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

theorem isMonomialIdeal_of_le_of_eq_spanIn {kk K : Type u} [Field kk] [Field K] [Algebra kk K] {π π' J J' : Desingularization.LogRegularModels.IdealSheaf kk K} {ϖ : K} {R₀ R : Subalgebra kk K}
    (hle : R₀ ≤ R) (hJ : J' R = Desingularization.LogRegularModels.spanIn R (J R₀)) (hπ : π R₀ = Desingularization.LogRegularModels.spanIn R₀ {ϖ}) (hπ' : π' R = Desingularization.LogRegularModels.spanIn R {ϖ})
    (h : Desingularization.LogRegularModels.IsMonomialIdeal π J R₀) : Desingularization.LogRegularModels.IsMonomialIdeal π' J' R := by
  unfold Desingularization.LogRegularModels.IsMonomialIdeal at *
  have hϖ0 : ϖ ∈ π R₀ := by rw [hπ]; exact Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.subset_spanIn _ rfl
  have hT : J R₀ ∩ Desingularization.LogRegularModels.monomials π R₀ ⊆ J' R ∩ Desingularization.LogRegularModels.monomials π' R := by
    rintro m ⟨hmJ, hmR, hm0, hmr⟩
    refine ⟨by rw [hJ]; exact Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.subset_spanIn _ hmJ, hle hmR, hm0, ?_⟩
    obtain ⟨hϖR₀, n, hn⟩ := hmr hϖ0
    have hn' : ϖ ^ n ∈ Desingularization.LogRegularModels.spanIn R {m} := Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.spanIn_subset_spanIn_of_le hle _ hn
    intro y hy
    rw [hπ'] at hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    have hϖR : ϖ ∈ R := hle hϖR₀
    refine ⟨by rw [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem a.2 hϖR, n, ?_⟩
    have e : (a • ϖ) ^ n = (a ^ n) • ϖ ^ n := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, mul_pow]; rfl
    rw [e]
    exact Submodule.smul_mem _ _ hn'
  apply Set.Subset.antisymm
  · intro x hx
    rw [hJ] at hx
    have hsub : J R₀ ⊆ Desingularization.LogRegularModels.spanIn R (J' R ∩ Desingularization.LogRegularModels.monomials π' R) := fun y hy => by
      rw [h] at hy
      exact Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.spanIn_mono hT (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.spanIn_subset_spanIn_of_le hle _ hy)
    exact Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.spanIn_subset_of_subset_of_spanIn_eq hsub (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.spanIn_spanIn _) hx
  · have hs : Desingularization.LogRegularModels.spanIn R (J' R) = J' R := by rw [hJ]; exact Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.spanIn_spanIn _
    exact Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.spanIn_subset_of_subset_of_spanIn_eq Set.inter_subset_left hs

theorem separatingBlowupExists (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] : Desingularization.SemistableReduction.LevelSubrings.SeparatingBlowupExists kk := by
  intro B φ N E I l ξ r hG hI' hIso hstr hl hξl
  have hE := Desingularization.SemistableReduction.strong_embedded_local_uniformization kk p 0
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties kk
  have hV := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk
  have hI := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms kk
  have hN := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription kk
  have hMonomialIdeal := Desingularization.SemistableReduction.FamilyLocalUniformization.BlowupFamilies.SemistableHypotheses.StabilityPropertyDerivation.monomialIdealProperties kk p 0 hE
  have hXv : Desingularization.LogRegularModels.IsNormalVariety B.space := B.F.var
  have hφ : B.IsStableIdeal φ := hG.set.1.phi
  obtain ⟨F₁, c₁, pp₁, hπ₁, fx₁, uv₁, hX₁, hL₁, hG₁, hStr, -⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_sameUniformizerFrame_normalizedBlowup p kk B φ N E I hG hI' hIso
  have hNv := hN.var hXv hI'.1.1
  have hW : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup B.space I) := hNv.1
  have hWinv : B.F.G.IsCoveredByInvariantCharts (Desingularization.LogRegularModels.normalizedBlowup B.space I) := hNv.2.2.2 B.F.G B.F.inv hI'.1.2.1
  have hmem₁ : ∀ R, R ∈ F₁.X ↔ R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space I := fun R => by rw [hX₁]
  have hOverB : Desingularization.SemistableReduction.BirationalAlgebra.LiesOver F₁.X B.space := fun R hR => hNv.2.1.1 R ((hmem₁ R).1 hR)
  have hBπ : ∀ R, (∃ R₀ ∈ B.space, Desingularization.LogRegularModels.Dominates R R₀) → B.piIdeal R = Desingularization.LogRegularModels.spanIn R {B.ϖ} := by
    intro R h
    show Desingularization.LogRegularModels.pullback B.F.X B.F.π R = _
    rw [B.hπ]
    exact Desingularization.SemistableReduction.LevelSubrings.pullback_principalIdeal_of_dominates B.F.X B.ϖ R h
  have hAπ : ∀ R, (∃ R₁ ∈ F₁.X, Desingularization.LogRegularModels.Dominates R R₁) → Desingularization.LogRegularModels.pullback F₁.X F₁.π R = B.piIdeal R := by
    intro R h
    obtain ⟨R₁, hR₁, hd⟩ := h
    obtain ⟨R₀, hR₀, hd₀⟩ := hOverB R₁ hR₁
    rw [hBπ R ⟨R₀, hR₀, Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.dominates_trans hd hd₀⟩, hπ₁]
    exact Desingularization.SemistableReduction.LevelSubrings.pullback_principalIdeal_of_dominates F₁.X B.ϖ R ⟨R₁, hR₁, hd⟩
  have hFπ : ∀ R ∈ F₁.X, F₁.π R = B.piIdeal R := by
    intro R hR
    rw [hBπ R (hOverB R hR), hπ₁]
    rfl
  have hone : ∀ R ∈ B.space, (1 : B.K) ∈ φ R → R ∈ F₁.X ∧ (1 : B.K) ∈ Desingularization.LogRegularModels.pullback B.space φ R := fun R hR h =>
    ⟨(hmem₁ R).2 (hIso R hR h), by rw [hI.pull_self hXv hφ.1.1 hR]; exact h⟩
  have hLH : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DeeperStrataHypotheses (Desingularization.SemistableReduction.LevelSubrings.sameUniformizerFrame B F₁ c₁ pp₁ hπ₁ fx₁ uv₁) (Desingularization.LogRegularModels.pullback B.space φ) l := by
    intro ξ' hξ'
    obtain ⟨⟨r', hr', hst⟩, hsn⟩ := hl ξ' hξ'
    obtain ⟨h1, h2⟩ := hone ξ' hst.1 hst.2.1
    obtain ⟨h3, h4⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isStableIdeal_closureIdeal_of_isStratumGenericPoint p kk (Desingularization.SemistableReduction.LevelSubrings.sameUniformizerFrame B F₁ c₁ pp₁ hπ₁ fx₁ uv₁) (Desingularization.LogRegularModels.pullback B.space φ) (fun m => Desingularization.LogRegularModels.pullback B.space (E m)) hG₁ ξ' r'
      ((hStr ξ' r').2 ⟨(hmem₁ ξ').1 h1, hst⟩) hr'
    exact ⟨h1, h2, h3, h4, fun R hR hle => Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isRegularWithNormalCrossings_congr (hFπ R hR) (hsn R ((hmem₁ R).1 hR) hle)⟩
  obtain ⟨hξA, hξφ⟩ := hone ξ hstr.1 hstr.2.1
  obtain ⟨J₂, h1⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_separatingBlowupProperties p kk (Desingularization.SemistableReduction.LevelSubrings.sameUniformizerFrame B F₁ c₁ pp₁ hπ₁ fx₁ uv₁) (Desingularization.LogRegularModels.pullback B.space φ) (fun m => Desingularization.LogRegularModels.pullback B.space (E m)) l ξ hG₁.set hLH hξA hξφ hξl
  obtain ⟨I₂, hI₂, heq, hset⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_stable_normalizedBlowup_eq_closeUp p kk B I F₁ c₁ hL₁ J₂ h1.st
  have eW : Desingularization.LogRegularModels.normalizedBlowup B.space I₂ = Desingularization.LogRegularModels.normalizedBlowup F₁.X J₂ := by
    apply Set.Subset.antisymm
    · intro R' hR'
      rw [hset]
      refine ⟨hR', ?_⟩
      have h := hR'
      rw [heq] at h
      obtain ⟨R, hR, -, -, -, -, -, -, hd⟩ := h
      exact ⟨R, (hmem₁ R).2 hR, hd⟩
    · intro R' hR'
      rw [hset] at hR'
      exact hR'.1
  have hmem₂ : ∀ R, R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space I₂ ↔ R ∈ Desingularization.LogRegularModels.normalizedBlowup F₁.X J₂ := fun R => by rw [eW]
  have eS : Desingularization.LogRegularModels.pullback (Desingularization.LogRegularModels.normalizedBlowup B.space I) (Desingularization.SemistableReduction.LevelSubrings.closureIdealProd l) = Desingularization.LogRegularModels.pullback F₁.X (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.listProdClosureIdeal l) := by rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.closureIdealProd_eq_listProdClosureIdeal, hX₁]
  have hNv2 := hN.var hXv hI₂.1.1
  have hW2 : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup B.space I₂) := hNv2.1
  have hW2inv : B.F.G.IsCoveredByInvariantCharts (Desingularization.LogRegularModels.normalizedBlowup B.space I₂) := hNv2.2.2.2 B.F.G B.F.inv hI₂.1.2.1
  have hloc2 : ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space I₂, Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R := fun R hR => Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isLocalSubalgebra_of_mem hB hV hW2 hR
  have hov : ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space I₂, ∃ R₁ ∈ F₁.X, Desingularization.LogRegularModels.Dominates R R₁ := fun R hR => h1.ovr R ((hmem₂ R).1 hR)
  have eP : ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space I₂, Desingularization.LogRegularModels.pullback F₁.X (Desingularization.LogRegularModels.pullback B.space φ) R = Desingularization.LogRegularModels.pullback B.space φ R := fun R hR =>
    hI.pull_pull hXv F₁.var hOverB (hloc2 R hR) (hov R hR)
  have iso₂ : Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.ContainsUnitLocus B φ I₂ := fun R hR h => (hmem₂ R).2 (h1.iso R (hone R hR h).1 (hone R hR h).2)
  have hovr : Desingularization.SemistableReduction.BirationalAlgebra.LiesOver (Desingularization.LogRegularModels.normalizedBlowup B.space I₂) (Desingularization.LogRegularModels.normalizedBlowup B.space I) := fun R hR => by
    obtain ⟨R₁, hR₁, hd⟩ := hov R hR
    exact ⟨R₁, (hmem₁ R₁).1 hR₁, hd⟩
  have hfact1 : ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space I₂, (1 : B.K) ∉ Desingularization.LogRegularModels.pullback (Desingularization.LogRegularModels.normalizedBlowup B.space I) (Desingularization.SemistableReduction.LevelSubrings.closureIdealProd l) R → Desingularization.LogRegularModels.IsRegularWithNormalCrossings B.piIdeal R := fun R hR h =>
    Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isRegularWithNormalCrossings_congr (hAπ R (hov R hR)).symm (h1.regularNCOfPullbackProper R ((hmem₂ R).1 hR) (by rw [← eS]; exact h))
  have hPulledIdeal := hI.pull_idl hXv (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isOpenSubspace_self hV hW2) hNv2.2.1.1 hφ.1.1
  have hσI : Desingularization.LogRegularModels.IsCoherentIdeal (Desingularization.LogRegularModels.normalizedBlowup B.space I) (Desingularization.SemistableReduction.LevelSubrings.closureIdealProd l) := by rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.closureIdealProd_eq_listProdClosureIdeal, ← hX₁]; exact h1.sig.1.1
  have hσinv : B.F.G.IsInvariantIdeal (Desingularization.LogRegularModels.normalizedBlowup B.space I) (Desingularization.SemistableReduction.LevelSubrings.closureIdealProd l) := by
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.closureIdealProd_eq_listProdClosureIdeal, ← hX₁, ← hL₁.G_eq]; exact h1.sig.1.2.1
  have hSI := hI.pull_idl hW (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isOpenSubspace_self hV hW2) hovr hσI
  have hPinv := hPulledIdeal.2.2 B.F.G B.F.inv hW2inv hφ.1.2.1
  have hSinv := hSI.2.2 B.F.G hWinv hW2inv hσinv
  have hprinc : ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space I₂, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.addIdeal (Desingularization.SemistableReduction.LevelSubrings.pullbackClosureIdealProd B I l) (Desingularization.LogRegularModels.pullback B.space φ)) R := by
    intro R hR
    obtain ⟨g, hg⟩ := h1.princ R ((hmem₂ R).1 hR)
    refine ⟨g, ?_⟩
    rw [← hg]
    show Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.pullback (Desingularization.LogRegularModels.normalizedBlowup B.space I) (Desingularization.SemistableReduction.LevelSubrings.closureIdealProd l) R ∪ Desingularization.LogRegularModels.pullback B.space φ R) = Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.pullback F₁.X (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.listProdClosureIdeal l) R ∪ Desingularization.LogRegularModels.pullback F₁.X (Desingularization.LogRegularModels.pullback B.space φ) R)
    rw [eS, eP R hR]
  obtain ⟨F₂, c₂, pp₂, hπ₂, fx₂, uv₂, hX₂, -, hG₂, -, -⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_sameUniformizerFrame_normalizedBlowup p kk B φ N E I₂ hG hI₂ iso₂
  refine ⟨I₂, ⟨hI₂, iso₂, hovr, ?_, hprinc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro R' hR' R hR hd hs
    have hRA := (hmem₁ R).2 hR
    exact Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isRegularWithNormalCrossings_congr (hAπ R' ⟨R, hRA, hd⟩).symm (h1.sncN R' ((hmem₂ R').1 hR') R hRA hd (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isRegularWithNormalCrossings_congr (hFπ R hRA) hs))
  · intro R hR
    rcases h1.split R ((hmem₂ R).1 hR) with h | h
    · rw [eP R hR, ← eS] at h
      exact Or.inl ⟨hR, h⟩
    · rw [eP R hR, ← eS] at h
      exact Or.inr ⟨hR, h⟩
  · exact ⟨(hI.le_open (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isOpenSubspace_self hV hW2) hPulledIdeal.1 hSI.1).1, (hI.le_open (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isOpenSubspace_self hV hW2) hPulledIdeal.1 hSI.1).2 B.F.G hW2inv hPinv hSinv⟩
  · exact ⟨(hI.le_open (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isOpenSubspace_self hV hW2) hSI.1 hPulledIdeal.1).1, (hI.le_open (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isOpenSubspace_self hV hW2) hSI.1 hPulledIdeal.1).2 B.F.G hW2inv hSinv hPinv⟩
  · rintro R ⟨hR, hsub⟩
    have hsnc : Desingularization.LogRegularModels.IsRegularWithNormalCrossings B.piIdeal R := by
      by_cases h : (1 : B.K) ∈ Desingularization.LogRegularModels.pullback (Desingularization.LogRegularModels.normalizedBlowup B.space I) (Desingularization.SemistableReduction.LevelSubrings.closureIdealProd l) R
      · obtain ⟨hRX, hRφ⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.one_mem_pullback_iff p kk B φ E I₂ (Desingularization.LogRegularModels.normalizedBlowup B.space I₂) hG hI₂ iso₂ (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isOpenSubspace_self hV hW2) R hR).1 (hsub h)
        obtain ⟨C, -, hC, -⟩ := hG.set.1.loc R hRX hRφ
        exact Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isRegularWithNormalCrossings_congr (hI.pull_self hXv B.F.idl hRX) ⟨C, hC⟩
      · exact hfact1 R hR h
    obtain ⟨R₁, hR₁, hd⟩ := hov R hR
    obtain ⟨R₀, hR₀, hd₀⟩ := hOverB R₁ hR₁
    have hπR : B.piIdeal R = Desingularization.LogRegularModels.spanIn R {B.ϖ} := hBπ R ⟨R₀, hR₀, Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.dominates_trans hd hd₀⟩
    refine ⟨hsnc, ?_, ?_⟩
    · have hJ : Desingularization.SemistableReduction.LevelSubrings.pullbackClosureIdealProd B I l R = Desingularization.LogRegularModels.spanIn R (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.listProdClosureIdeal l R₁) := by
        show Desingularization.LogRegularModels.pullback (Desingularization.LogRegularModels.normalizedBlowup B.space I) (Desingularization.SemistableReduction.LevelSubrings.closureIdealProd l) R = _
        rw [eS]
        exact hI.pull_at F₁.var hR₁ (hloc2 R hR) hd
      by_cases h : (1 : B.K) ∈ Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.listProdClosureIdeal l R₁
      · have hmono1 : Desingularization.LogRegularModels.IsMonomialIdeal F₁.π (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.listProdClosureIdeal l) R₁ := by
          unfold Desingularization.LogRegularModels.IsMonomialIdeal
          apply Set.Subset.antisymm
          · intro x hx
            have hxR : x ∈ R₁ := Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.listProdClosureIdeal_subset l R₁ hx
            have h1m : (1 : B.K) ∈ Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.listProdClosureIdeal l R₁ ∩ Desingularization.LogRegularModels.monomials F₁.π R₁ := ⟨h, R₁.one_mem, one_ne_zero, fun y hy =>
              ⟨Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.subset_of_isCoherentIdeal hI hV F₁.var F₁.idl hR₁ hy, 1, by
                rw [pow_one, Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.spanIn_singleton_one]; exact Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.subset_of_isCoherentIdeal hI hV F₁.var F₁.idl hR₁ hy⟩⟩
            have hs := Submodule.smul_mem (Submodule.span R₁ (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.listProdClosureIdeal l R₁ ∩ Desingularization.LogRegularModels.monomials F₁.π R₁)) (⟨x, hxR⟩ : R₁) (Submodule.subset_span h1m)
            have e : (⟨x, hxR⟩ : R₁) • (1 : B.K) = x := by show x * 1 = x; rw [mul_one]
            rw [e] at hs
            exact hs
          · exact Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.spanIn_subset_of_subset_of_spanIn_eq Set.inter_subset_left (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.spanIn_eq_of_isCoherentIdeal hI hV F₁.var h1.sig.1.1 hR₁)
        exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isMonomialIdeal_of_le_of_eq_spanIn hd.1 hJ (by rw [hπ₁]; rfl) hπR hmono1
      · obtain ⟨ξ', hξ', hle⟩ := Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.exists_le_of_one_not_mem_listProdClosureIdeal l h
        have hs₁ : Desingularization.LogRegularModels.IsRegularWithNormalCrossings F₁.π R₁ := (hLH ξ' hξ').2.2.2.2 R₁ hR₁ hle
        have hm : ∀ l' : List (Subalgebra kk B.K), (∀ x ∈ l', x ∈ l) → Desingularization.LogRegularModels.IsMonomialIdeal F₁.π (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.listProdClosureIdeal l') R₁ := by
          obtain ⟨-, -, -, c4, c5, -⟩ := hMonomialIdeal (Desingularization.SemistableReduction.LevelSubrings.sameUniformizerFrame B F₁ c₁ pp₁ hπ₁ fx₁ uv₁)
          have hSO := Desingularization.SemistableReduction.FamilyLocalUniformization.BlowupFamilies.SemistableHypotheses.StabilityPropertyDerivation.stableUnderAddMulPow kk p 0 hE
          intro l'
          induction l' with
          | nil =>
            intro _
            have hπm := c5 _ (hSO B.K B.j F₁ c₁).1.1 R₁ hR₁ (pp₁ R₁ hR₁)
            show Desingularization.LogRegularModels.IsMonomialIdeal F₁.π Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal R₁
            rw [← Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.powIdeal_zero F₁.π]
            exact (c4 R₁ hR₁ _ _ hπm hπm).2.2 0
          | cons x t ih =>
            exact fun hsub' => (c4 R₁ hR₁ _ _ ((hLH x (hsub' x List.mem_cons_self)).2.2.2.1 R₁ hR₁ hs₁)
              (ih fun y hy => hsub' y (List.mem_cons_of_mem _ hy))).1
        exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isMonomialIdeal_of_le_of_eq_spanIn hd.1 hJ (by rw [hπ₁]; rfl) hπR (hm l fun _ h => h)
    · have hR2 : R ∈ F₂.X := by rw [hX₂]; exact hR
      have hm := (hMonomialIdeal (Desingularization.SemistableReduction.LevelSubrings.sameUniformizerFrame B F₂ c₂ pp₂ hπ₂ fx₂ uv₂)).2.2.2.2.1 (Desingularization.LogRegularModels.pullback B.space φ) hG₂.set.1.phi.1 R hR2 (hG₂.set.2 R hR2).1
      exact Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isMonomialIdeal_congr (by rw [hπR, hπ₂]; rfl) rfl hm
  · intro R hR ξ' hξ' hle hmemP
    have h : Desingularization.LogRegularModels.pullback B.space φ R ⊆ Desingularization.LogRegularModels.pullback (Desingularization.LogRegularModels.normalizedBlowup B.space I) (Desingularization.SemistableReduction.LevelSubrings.closureIdealProd l) R := hmemP.2
    rw [← eP R hR, eS] at h
    exact h1.pullbackNotSubsetProdClosure R ((hmem₂ R).1 hR) ξ' hξ' hle h
  · refine ⟨(hmem₂ ξ).2 h1.xi.1, ?_⟩
    have h := h1.xi.2
    rw [eP ξ ((hmem₂ ξ).2 h1.xi.1), ← eS] at h
    exact h
  · rintro R ⟨hR, hsub⟩
    refine ⟨?_, hfact1 R hR⟩
    obtain ⟨g, hg⟩ := hprinc R hR
    refine ⟨g, ?_⟩
    rw [← hg]
    show Desingularization.LogRegularModels.pullback (Desingularization.LogRegularModels.normalizedBlowup B.space I) (Desingularization.SemistableReduction.LevelSubrings.closureIdealProd l) R = Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.pullback (Desingularization.LogRegularModels.normalizedBlowup B.space I) (Desingularization.SemistableReduction.LevelSubrings.closureIdealProd l) R ∪ Desingularization.LogRegularModels.pullback B.space φ R)
    rw [Set.union_eq_self_of_subset_right hsub]
    exact (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.spanIn_pullback _ _ _).symm

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
