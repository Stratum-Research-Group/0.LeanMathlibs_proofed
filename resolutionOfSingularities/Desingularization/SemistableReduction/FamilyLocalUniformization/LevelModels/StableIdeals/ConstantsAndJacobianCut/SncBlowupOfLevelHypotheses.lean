import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.GaussValuationCharts
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.ConstantsAndJacobianCut.ResidueFunctionField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.LevelLocalizedChain
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.LogBlowupOfToricResolution
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FractionWithNumerator
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

theorem levelHypothesesImplySncBlowup_of_modelProperties (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk)
    (hMod : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ModelProperties g.vE) (hIdl : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties g.vE) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelHypothesesImplySncBlowup g := by
  intro hPts hG2 _ hLoc A ξ c L B J hM hξ hπξ hcut hB hJ hJu hJss
  have hMNil : B.c.M = [] := by
    have := hB.lifts
    rw [hM] at this
    exact List.forall₂_nil_left_iff.1 this
  obtain ⟨F', c', pp, hπ', fx, hX', hloc⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsLevelLocalizedChain_of_isAlgClosed p kk B.toTowerFrame J hJ
  have hc'M : c'.M = [] := by
    have h : List.Forall₂ _ B.c.M c'.M := hloc.lifts
    rw [hMNil] at h
    exact List.forall₂_nil_left_iff.1 h
  have uv : Desingularization.SemistableReduction.LevelSubrings.RelativeLogSubmersiveAtVertical c' L.formUniformizer := fun m hm => by
    rw [hc'M] at hm
    cases hm
  obtain ⟨s', hB'⟩ := hLoc A L B _ hB J F' c' pp hπ' fx uv hloc hX'
  refine ⟨s', hB'.st, ?_, ?_⟩
  · intro R hR h1
    obtain ⟨sp, 𝔰, -, -, -, hdn, -⟩ := hB'.sp
    have hconst := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_of_isUnitIn_uniformizer R (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_uniformizer_of_one_mem_boundaryIdeal A hR h1)
    have hpis : Desingularization.LogRegularModels.IsUnitIn (L.comapSubalgebra R) L.formUniformizer := by
      refine ⟨?_, ?_, ?_⟩
      · show L.incl L.formUniformizer ∈ R
        rw [L.embedding_formUniformizer_eq_uniformizer]
        exact hconst _
      · intro h
        have h2 := L.embedding_formUniformizer_eq_uniformizer
        rw [h, map_zero] at h2
        exact L.ne ((map_eq_zero _).1 h2.symm)
      · show L.incl (L.formUniformizer⁻¹) ∈ R
        rw [map_inv₀, L.embedding_formUniformizer_eq_uniformizer, ← map_inv₀]
        exact hconst _
    have h2 := hdn.2 (L.comapSubalgebra R) (sp.sub R hR) hpis
    rw [(hdn.1 R hR).2] at h2
    have h3 : L.incl 1 ∈ s' R := h2
    rwa [map_one] at h3
  · intro R hR hle
    by_cases hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R
    · obtain ⟨S, hS, hSv, hdom⟩ := (hPts A L _ s' hB').1 R hR hV
      have hSle : S ≤ L.comapSubalgebra ξ := fun x hx => by
        show L.incl x ∈ ξ
        exact hle (hdom.1 (_root_.Desingularization.SemistableReduction.LevelSubrings.mem_localizationAt_of_mem_subalgebra _ (Algebra.subset_adjoin ⟨x, hx, rfl⟩)))
      have hSn : S ∈ Desingularization.LogRegularModels.normalizedBlowup B.F.X J := by
        have h : S ∈ F'.X := hS
        rw [hX'] at h
        exact h
      obtain ⟨-, hsnc, huniq⟩ := (hG2 A L _ s' hB' S hS hSv).2 (hJss S hSn hSle)
      rw [huniq R hR hdom]
      exact hsnc
    · obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := id hR
      have hπR : algebraMap g.Eb A.K g.π ∈ R :=
        R.algebraMap_mem (⟨g.π, g.π_lt.le⟩ : g.vE.integer)
      have hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (algebraMap g.Eb A.K g.π) := by
        by_contra h
        exact hV ⟨hπR, h⟩
      have hconst := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_of_isUnitIn_uniformizer R hU
      have hϖ0 : A.F.ϖ ≠ 0 := fun h => by
        have h2 := A.F.nrm
        rw [h, map_zero] at h2
        exact (Real.exp_pos _).ne h2
      have h1 : (1 : A.K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.F.X A.F.π R := by
        have hmem : algebraMap g.Eb A.K A.F.ϖ ∈
            {f | ∃ R₁ ∈ A.F.X, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R R₁ ∧ f ∈ A.F.π R₁} :=
          ⟨R₀, hR₀, hd, by rw [A.F.const R₀ hR₀]; exact Submodule.subset_span rfl⟩
        have h2 := Submodule.smul_mem (Submodule.span R _)
          (⟨algebraMap g.Eb A.K A.F.ϖ⁻¹, hconst _⟩ : R) (Submodule.subset_span hmem)
        rw [Subalgebra.smul_def, smul_eq_mul, ← map_mul, inv_mul_cancel₀ hϖ0, map_one] at h2
        exact h2
      have hmod : A.F.IsAdmissibleBlowup (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety s') := ⟨s', hB'.st.1, rfl⟩
      obtain ⟨hRX, h1π⟩ := ((hMod.var hmod).2.2.2.2.2 R).1 ⟨hR, h1⟩
      obtain ⟨C, b, hs, -, -⟩ := hcut R hRX hle h1π
      show Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSemistableAt (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.F.X A.F.π) R
      unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSemistableAt
      rw [hIdl.pull_self A.F.var A.F.idl hRX]
      exact ⟨C, hs⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
