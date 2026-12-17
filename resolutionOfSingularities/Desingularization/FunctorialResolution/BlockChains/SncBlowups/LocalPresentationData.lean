import Desingularization.SemistableReduction.SncBlowups.LocalPresentationData
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.ModelPresentations
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.SingularLocusIdeals.ModelDomination
universe u

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.localPresentationDataAt {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hM : NormalizedBlowupModelProperties k)
    (hI : CoherentIdealProperties k) (hPt : SeminormPointProperties k) (hCh : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hGaussPointUnique : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.GaussPointUnique k) (hWeightedBoundProperties : CubeTranslations.WeightedBoundProperties k) (hAW : CubeTranslations.CarriedDeformationsSeparablyAlgebraic k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CentredPointDataAtGaussPoint k := by
  intro A s η R l p hs hG hπη hCn hw hπ hT
  obtain ⟨hR, hcen⟩ := hCn
  have hXv : Desingularization.LogRegularModels.IsNormalVariety A.space := A.F.var
  have hmodX : A.F.IsNormalizedBlowupModel A.space := (hM.self A.F).1
  have hmodW : A.F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup A.space s) := hM.isModel_blowup hmodX hs.1
  obtain ⟨hWv, hWinv, hWmod, hWπ, -, hWone⟩ := hM.var hmodW
  have hWo : Desingularization.LogRegularModels.IsOpenSubspace (Desingularization.LogRegularModels.normalizedBlowup A.space s) (Desingularization.LogRegularModels.normalizedBlowup A.space s) := isOpenSubspace_self hV hWv
  obtain ⟨R'', hR''X, -, -, -, -, -, -, hdom⟩ := id hR
  have hRloc : BirationalAlgebra.IsLocalSubalgebra R := isLocalSubalgebra_of_mem hB hV hWv hR
  have hcen'' : η.HasCenter R'' := hasCenter_of_dominates hcen hdom
  obtain ⟨hηX, hηone, -⟩ := hG.1
  have hηW : η.R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s := ((hWone η.R).2 ⟨hηX, hηone⟩).1
  have hηR : IsLocalizationOf R η.R := (hB.spec_iff.1 ((hV.gen hWv hR).2 ⟨hηW, hcen.1⟩)).2
  have hηR'' : IsLocalizationOf R'' η.R := (hB.spec_iff.1 ((hV.gen hXv hR''X).2 ⟨hηX, hcen''.1⟩)).2
  obtain ⟨l', hll', hl'⟩ := hw
  obtain ⟨-, rfl⟩ := List.cons.inj hll'
  have hmemR : ∀ q ∈ l, ∃ m ∈ A.c.M, q ∈ m.presentationsAt R := fun q hq => forall₂_exists_of_mem_right hl' q hq
  have hInv : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStable A.c A.space s := ⟨hs.1.1, hs.1.2.1, hs.2⟩
  have hEqv : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsEquivariant A.c (Desingularization.LogRegularModels.normalizedBlowup A.space s) := (hCh.eqv_of_inv_blowup A.c hXv A.F.inv hInv).2
  have hgauss : ∀ q, _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsMember A.c R'' q → ∀ f ∈ R'', Desingularization.SemistableReduction.BallPresentations.gaussNorm η (q.τ f) = η.v f := fun q hq =>
    ((hGaussPointUnique A.K A.j A.F A.space A.space A.c hmodX (isOpenSubspace_self hV hXv) A.F.inv η hG.1).2 η hG.2).2.2 R'' hR''X hcen'' q hq
  have hfix : ∀ q, _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsMember A.c R'' q → CubeTranslations.IsInvariantUnderUnitPolydisc η q.τ := fun q hq =>
    isInvariantUnderUnitPolydisc_of_gaussNorm_eq hWeightedBoundProperties q.τ q.id0 hηR'' hcen'' (hCh.mapsCoeffsInto_of_isMember A.c hXv A.F.inv hR''X hq).1 (hgauss q hq)
  have hmem'' : ∀ m ∈ A.c.M, ∀ q ∈ m.presentationsAt R, _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsMember A.c R'' q := fun m hm q hq =>
    Or.inr ⟨m, hm, (hCh.at_dom m hXv hR''X hRloc hdom) ▸ hq⟩
  have hpπ : p ∈ A.uniformizerIdeal R := by rw [hπ]; exact Submodule.subset_span rfl
  have hpR : p ∈ R := (hI.at_pt hWo hWπ.1 hR).1 hpπ
  obtain ⟨⟨g, hg, hgeq⟩, -⟩ := hPt.norm hWv hR hcen (Set.finite_singleton p) (Set.singleton_nonempty p)
    (Set.singleton_subset_iff.2 hpR) hπ
  rw [Set.mem_singleton_iff.1 hg] at hgeq
  have hpull : Desingularization.LogRegularModels.idealNorm (Desingularization.LogRegularModels.normalizedBlowup A.space s) A.uniformizerIdeal η = Desingularization.LogRegularModels.idealNorm A.space A.F.π η :=
    hPt.norm_pull hXv hWv hWmod.1 A.F.idl ⟨R, hR, hcen⟩
  have hvp1 : η.v p < 1 := by rw [← hgeq, hpull]; exact hπη
  have hvp0 : 0 < η.v p := by
    rw [← hgeq]
    have hηt : η ∈ A.F.tube (Desingularization.LogRegularModels.normalizedBlowup A.space s) := ⟨hηX, hηone, R, hR, hcen⟩
    exact hM.pos hmodW hWo hWπ.1 hWπ.2.2 hηt
  have hpNU : p ∈ Desingularization.LogRegularModels.nonUnits R := ⟨hpR, ((hcen.2 p hpR).2).1 hvp1⟩
  have hpU : Desingularization.LogRegularModels.IsUnitIn η.R p := by
    by_contra hn
    exact hvp0.ne' ((η.supp p (hcen.1 hpR)).2 hn)
  obtain ⟨S₀, hS₀, hS₀inv, hRS₀, -⟩ := hWinv R hR
  refine ⟨⟨S₀, hS₀, hRS₀⟩, hηR, hpNU, hpU,
    ⟨hfix _ (Or.inl rfl), hEqv R hR _ (Or.inl rfl), S₀, (hB.spec_iff.1 hRS₀).2.1, hS₀inv, hS₀.2.1⟩, ?_⟩
  intro q hq
  obtain ⟨m, hm, hqm⟩ := hmemR q hq
  have hkeepR : PreservesCoeffs q.τ R := hEqv R hR q (Or.inr ⟨m, hm, hqm⟩)
  refine ⟨?_, hkeepR, ?_⟩
  · obtain ⟨i, rfl, R₀, hR₀, hdom₀⟩ := id hqm
    obtain ⟨hAc, -, hAlg, hGrp⟩ := m.chart i
    have hAR₀ : m.A i ≤ R₀ := (hB.spec_iff.1 hR₀).2.1
    have hTR : (m.p i).T ∈ R := hdom₀.1 (hAR₀ hAlg.1)
    have hTNU : (m.p i).T ∈ Desingularization.LogRegularModels.nonUnits R₀ :=
      ⟨hAR₀ hAlg.1, fun hu => hT _ hq ⟨hdom₀.1 hu.1, hu.2.1, hdom₀.1 hu.2.2⟩⟩
    obtain ⟨S, hAS, hcar⟩ := hAW.ofAlg (m.p i) (m.A i) R₀ hAc hAlg hR₀ hTNU
    refine ⟨S, ⟨hGrp, (hcen.2 _ hTR).1, hfix _ (hmem'' m hm _ hqm), ?_, hAW.car_mono _ hdom₀ hcar⟩⟩
    intro x
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hAc.2.1 x
    exact ⟨a, hAS ha, b, hAS hb, hb0, rfl⟩
  · exact (hCh.mono_eqv A.c hmodX (isOpenSubspace_self hV hXv) A.F.inv R ⟨S₀, hS₀, hRS₀⟩ ⟨R'', hR''X, hdom⟩ q
      (Or.inr ⟨m, hm, hqm⟩) hkeepR).2

end Desingularization.SemistableReduction.SingularLocusIdeals
