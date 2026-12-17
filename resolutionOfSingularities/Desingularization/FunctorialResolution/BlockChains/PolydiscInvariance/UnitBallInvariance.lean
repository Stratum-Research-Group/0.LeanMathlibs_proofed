import Desingularization.SemistableReduction.PolydiscInvariance.UnitBallInvariance
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.DeformationWords
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.RhoCriteria
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.idealSheaf_apply_fg_and_ne_zero (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W)
    {J : Desingularization.LogRegularModels.IdealSheaf k K} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J) {R : Subalgebra k K} (hR : R ∈ W) :
    J R ⊆ R ∧ ∃ T : Set K, T.Finite ∧ T.Nonempty ∧ T ⊆ R ∧ J R = Desingularization.LogRegularModels.spanIn R T ∧ ∃ f ∈ J R, f ≠ 0 := by
  obtain ⟨h1, -, T, hT, ⟨f, hfT, hf0⟩, hJT⟩ := hL.idls.at_pt (isOpenSubspace_self hL.var hW) hJ hR
  have hTJ : T ⊆ J R := fun x hx => by rw [hJT]; exact Submodule.subset_span hx
  exact ⟨h1, T, hT, ⟨f, hfT⟩, hTJ.trans h1, hJT, f, hTJ hfT, hf0⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.le_idealNorm_of_mem_pull (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {s J : Desingularization.LogRegularModels.IdealSheaf k A.K} (hs : A.F.IsAdmissibleIdeal A.space s) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal A.space J)
    {w : A.Point} {R : Subalgebra k A.K} (hR : R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s) (hw : w.HasCenter R) :
    ∀ f ∈ Desingularization.LogRegularModels.pullback A.space J R, w.v f ≤ A.idealNorm J w := by
  have hMX : A.F.IsNormalizedBlowupModel A.space := (hL.model.self A.F).1
  have hMs : A.F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup A.space s) := hL.model.isModel_blowup hMX hs
  obtain ⟨hVs, -, hMod, -⟩ := hL.model.var hMs
  have hJs := (hL.idls.pull_idl A.F.var (isOpenSubspace_self hL.var hVs) hMod.1 hJ).1
  obtain ⟨-, T, hT, hTn, hTR, hJT, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.idealSheaf_apply_fg_and_ne_zero hL hVs hJs hR
  have h1 := (hL.valuation_point.norm hVs hR hw hT hTn hTR hJT).2
  have h2 := hL.valuation_point.norm_pull A.F.var hVs hMod.1 hJ ⟨R, hR, hw⟩
  intro f hf
  show w.v f ≤ Desingularization.LogRegularModels.idealNorm A.F.X J w
  rw [← h2]; exact h1 f hf

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.isInvariantUnderUnitBallOfUnitRadius_of_familyResults (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hF : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.IsInvariantUnderUnitBallOfUnitRadius k := by
  intro A s η R hs hη hR hu
  obtain ⟨m, hm, q, hq, hqU⟩ := hu
  have hX : Desingularization.LogRegularModels.IsNormalVariety A.space := A.F.var
  have hMX : A.F.IsNormalizedBlowupModel A.space := (hL.model.self A.F).1
  have hoX : Desingularization.LogRegularModels.IsOpenSubspace A.space A.space := isOpenSubspace_self hL.var hX
  have hMs : A.F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup A.space s) := hL.model.isModel_blowup hMX hs.1
  obtain ⟨hVs, hIs, -, hQπ, -, -⟩ := hL.model.var hMs
  have hos := isOpenSubspace_self hL.var hVs
  obtain ⟨hgood, c', htor, hsame⟩ := hF.chainLifts A.c hMX hoX A.F.inv s (Desingularization.LogRegularModels.normalizedBlowup A.space s) hs hos
  have hRs : R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s := hR.1
  have hGood : Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal R := hgood R hRs m hm q hq hqU
  obtain ⟨m', hm', hAt⟩ := exists_mem_of_forall₂_left hsame hm
  have hq' : q ∈ m'.presentationsAt R := by rw [hAt R hRs]; exact hq
  have hLS : IsLogSubmersive A.uniformizerIdeal R (composeList [c'.tor, q]) := c'.unit m' hm' R hRs q hq' hqU
  rw [htor] at hLS
  refine ⟨⟨R, hR, hGood⟩, fun J hJ => ?_⟩
  obtain ⟨C⟩ := hGood
  have hPt : IsPoint R := isPoint_of_mem hL.var hVs hRs
  obtain ⟨τ₀, hτ₀m, hτ₀T, -⟩ := (hL.taylorPt A.K A.uniformizerIdeal R hPt C).1 1
  refine ⟨R, hRs, hR.2, C, τ₀, hτ₀m, hτ₀T, ?_⟩
  obtain ⟨hπR, -, -, -, -, -, hπne⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.idealSheaf_apply_fg_and_ne_zero hL hVs hQπ.1 hRs
  have hMem : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsMember c' R q := Or.inr ⟨m', hm', hq'⟩
  obtain ⟨l, hl, hql⟩ := hF.chainProperties.word_with c' hVs hRs hMem
  have hok := hF.chainProperties.word_ok c' hRs hl
  have hkp : ∀ p ∈ l, PreservesCoeffs p.τ R := fun p hp => (hF.chainProperties.mapsCoeffsInto_of_isMember c' hVs hIs hRs (hok.1 p hp)).1
  have hkl : PreservesCoeffs (composeList l).τ R := hF.seriesExpansion_exists.word_keeps l R.zero_mem hkp
  have hcw : A.c.IsPresentationWordAt R l := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.wordAt_of_sameAt hsame htor hRs hl
  have hInv : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStable A.c A.space s := ⟨hs.1.1, hs.1.2.1, hs.2⟩
  have hfix := (hF.gaussPointProperties.gen A.c hMX hoX A.F.inv η hη.1 η hη.2 s hInv hs.1.2.2 R hRs R hRs hR.2 hR.2 l hcw).1
  have htl : A.c.tor ∈ l := by rw [← htor]; exact hok.2.2.1
  have hmf : ∀ p ∈ l, ∀ f ∈ R, Desingularization.SemistableReduction.BallPresentations.gaussNorm η (p.τ f) = η.v f := fun p hp f hf =>
    gaussNorm_eq_of_mem_of_composeList_eq hF.gauss hR.2 hp f (hkl f hf) (hkp p hp f hf) (hfix f hf)
  have h2 : ∀ p ∈ [A.c.tor, q], p ∈ l := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact htl
    · exact hql
  obtain ⟨τ, hτ, hτm⟩ := hF.seriesExpansion_exists.word_hom [A.c.tor, q]
  have hk2 : PreservesCoeffs (composeList [A.c.tor, q]).τ R := hF.seriesExpansion_exists.word_keeps _ R.zero_mem (fun p hp => hkp p (h2 p hp))
  have hkτ : PreservesCoeffs τ R := fun f hf d => by rw [hτ]; exact hk2 f hf d
  have hπc := (hF.chainProperties.pi c' hMs hos hIs).2 R hRs
  have hkrad : ∀ p ∈ [A.c.tor, q], PreservesCoeffs p.τ (Desingularization.LogRegularModels.radical R (A.uniformizerIdeal R)) := by
    intro p hp
    have hMp : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsMember c' R p := hok.1 p (h2 p hp)
    exact hF.keep.krad p.τ (hkp p (h2 p hp)) hπR (hπc p hMp).1
  have h0rad : (0 : A.K) ∈ Desingularization.LogRegularModels.radical R (A.uniformizerIdeal R) := ⟨R.zero_mem, 1, by rw [pow_one]; exact Submodule.zero_mem _⟩
  have hrad2 := hF.seriesExpansion_exists.word_keeps [A.c.tor, q] (S := Desingularization.LogRegularModels.radical R (A.uniformizerIdeal R)) h0rad hkrad
  have hπτ : ∀ f ∈ A.uniformizerIdeal R, HasCoeffsIn (Desingularization.LogRegularModels.radical R (A.uniformizerIdeal R)) (τ f) := fun f hf d => by
    rw [hτ]; exact hrad2 f (mem_radical_of_mem hπR hf) d
  obtain ⟨⟨g, hg, hτ₀g⟩, -⟩ := ((hF.logSubmersiveTaylorSubstitution A.uniformizerIdeal R C τ₀ hPt hπR hπne hτ₀m hτ₀T (composeList [A.c.tor, q]) τ hτ hτm hkτ
    hπτ).2.2 hLS)
  intro f hf
  have hfR : f ∈ R := by
    have hMod := (hL.model.var hMs).2.2.1
    have hJs := (hL.idls.pull_idl A.F.var hos hMod.1 hJ.1).1
    exact (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.idealSheaf_apply_fg_and_ne_zero hL hVs hJs hRs).1 hf
  have hw2 : Desingularization.SemistableReduction.BallPresentations.gaussNorm η ((composeList [A.c.tor, q]).τ f) = η.v f :=
    gaussNorm_composeList_eq_of_forall_mem hF.seriesExpansion_exists hF.gauss hR.2 _ (fun p hp => hkp p (h2 p hp)) (fun p hp => hmf p (h2 p hp)) f hfR
  have := (composeList [A.c.tor, q]).fin
  have h3 : Desingularization.SemistableReduction.BallPresentations.gaussNorm η (τ₀ f) ≤ Desingularization.SemistableReduction.BallPresentations.gaussNorm η (τ f) := by
    rw [hτ₀g f]; exact gaussNorm_subst_le hF.seriesExpansion_exists hF.gauss hR.2 hg (hkτ f hfR)
  rw [hτ, hw2] at h3
  exact h3.trans (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.le_idealNorm_of_mem_pull hL A hs.1 hJ.1 hRs hR.2 f hf)

end Desingularization.SemistableReduction.CubeTranslations.RhoCriteria
