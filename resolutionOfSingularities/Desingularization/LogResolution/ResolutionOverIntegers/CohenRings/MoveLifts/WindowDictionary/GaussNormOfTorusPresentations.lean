import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.TorusEigenvectors
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open MvPowerSeries Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

namespace TorusGaussNorm

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem gaussNorm_compExpansion_le_of_isTorusPresentation {j : ℕ} (w : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint k K) (G : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.TorusGrading k K j) (q : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LocalPresentation k K)
    (hq : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsTorusPresentation G q) {σ : Type} (τ₂ : K → MvPowerSeries σ K) (f : K)
    (hh : ∀ d, IsTorusEigenvector q (coeff d (τ₂ f))) :
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.compExpansion q.τ τ₂ f) ≤ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w (τ₂ f) := by
  unfold Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm
  by_cases hb : BddAbove (Set.range fun d => w.v (coeff d (τ₂ f)))
  · apply ciSup_le
    intro d
    change w.v (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1
      (q.τ (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2 (τ₂ f)))) ≤ _
    obtain ⟨c, hc⟩ := hh (Finsupp.sumFinsuppEquivProdFinsupp d).2
    rw [hc, coeff_C_mul, coeff_map]
    exact (toFun_mul_intCast_le w _ _).trans (le_ciSup hb _)
  · have hb' : ¬ BddAbove (Set.range fun d => w.v (coeff d (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.compExpansion q.τ τ₂ f))) := by
      rintro ⟨M, hM⟩
      apply hb
      refine ⟨M, ?_⟩
      rintro _ ⟨d2, rfl⟩
      have := hM ⟨Finsupp.sumFinsuppEquivProdFinsupp.symm (0, d2), rfl⟩
      change w.v (coeff (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.sumFinsuppEquivProdFinsupp.symm (0, d2))).1
        (q.τ (coeff (Finsupp.sumFinsuppEquivProdFinsupp
          (Finsupp.sumFinsuppEquivProdFinsupp.symm (0, d2))).2 (τ₂ f)))) ≤ M at this
      rw [Equiv.apply_symm_apply] at this
      simpa [q.id0] using this
    rw [Real.iSup_of_not_bddAbove hb', Real.iSup_of_not_bddAbove hb]

theorem isTorusEigenvector_coeff_compExpansion (q : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LocalPresentation k K) {σ₁ σ₂ : Type} (τ₁ : K → MvPowerSeries σ₁ K)
    (τ₂ : K → MvPowerSeries σ₂ K) (h1 : ∀ g, IsTorusEigenvector q g → ∀ d, IsTorusEigenvector q (coeff d (τ₁ g))) (f : K)
    (h2 : ∀ d, IsTorusEigenvector q (coeff d (τ₂ f))) : ∀ d, IsTorusEigenvector q (coeff d (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.compExpansion τ₁ τ₂ f)) := by
  intro d
  exact h1 _ (h2 (Finsupp.sumFinsuppEquivProdFinsupp d).2) _

theorem isTorusEigenvector_zero (q : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LocalPresentation k K) : IsTorusEigenvector q 0 := ⟨0, by simp⟩

theorem isTorusEigenvector_coeff_C (q : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LocalPresentation k K) {σ : Type} {f : K} (hf : IsTorusEigenvector q f) :
    ∀ d, IsTorusEigenvector q (coeff d (C f : MvPowerSeries σ K)) := by
  classical
  intro d
  rw [coeff_C]
  split_ifs
  · exact hf
  · exact isTorusEigenvector_zero q

end

theorem gaussNormTorusWordLeOfHomogeneous_of_mixedPresentation (hH : ∀ (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k], CoeffIsTorusEigenvectorOfMixedPresentation k) : GaussNormTorusWordLeOfHomogeneous.{u} := by
  intro p _ O _ _ _ Vp Λ kb _ _ _ _ _ red m tt KV _ _ _ j F eqv V Tv r₀ om hstd yy R ζ mA mB pA pB hRX hζR hMM hpA hpB
    s hsR hs
  obtain ⟨l, hl⟩ := hs
  obtain ⟨mA', mB', hMM', hA, hB⟩ := yy.chain
  rw [hMM] at hMM'
  obtain ⟨rfl, rfl⟩ : mA = mA' ∧ mB = mB' := by simpa using hMM'
  obtain ⟨iA, -, hiA⟩ := hA R pA hpA
  obtain ⟨iB, -, hiB⟩ := hB R pB hpB
  have hT : yy.A.c.tor = yy.D.tor := yy.tor_eq
  have hhA := hH kb yy.A.K yy.A.F yy.D iA pA (Or.inl hiA)
  have hhB := hH kb yy.A.K yy.A.F yy.D iB pB (Or.inr hiB)
  rw [← hT] at hhA hhB
  have hs0 : IsTorusEigenvector yy.A.c.tor s := isTorusEigenvector_of_mem_component yy.A.F.G yy.A.c.tor yy.A.c.isTor hl
  have hw : ∀ d, IsTorusEigenvector yy.A.c.tor (coeff d ((Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.wordExpansion [pA, pB]).τ s)) :=
    isTorusEigenvector_coeff_compExpansion _ _ _ hhA s (isTorusEigenvector_coeff_compExpansion _ _ _ hhB s (isTorusEigenvector_coeff_C _ hs0))
  exact gaussNorm_compExpansion_le_of_isTorusPresentation ζ yy.A.F.G yy.A.c.tor yy.A.c.isTor _ s hw

end TorusGaussNorm

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
