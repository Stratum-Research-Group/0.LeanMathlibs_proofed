import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.PresentationWords
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.UnitScalingRadical
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.RhoCharacterization
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem idealSheaf_apply_subset_fg_nonzero (hL : CubeTowers.AlgebraicLemmas vk) {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} (hW : IsSeparatedVariety W)
    {J : IdealSheaf vk K} (hJ : IsCoherentIdealSheaf W J) {R : Subalgebra vk.integer K} (hR : R ∈ W) :
    J R ⊆ R ∧ ∃ T : Set K, T.Finite ∧ T.Nonempty ∧ T ⊆ R ∧ J R = span R T ∧ ∃ f ∈ J R, f ≠ 0 := by
  obtain ⟨h1, -, T, hT, ⟨f, hfT, hf0⟩, hJT⟩ := hL.idls.at_pt (isOpenIn_self hL.var hW) hJ hR
  have hTJ : T ⊆ J R := fun x hx => by rw [hJT]; exact Submodule.subset_span hx
  exact ⟨h1, T, hT, ⟨f, hfT⟩, hTJ.trans h1, hJT, f, hTJ hfT, hf0⟩

theorem valuation_le_idealNorm_of_mem_pull (hL : CubeTowers.AlgebraicLemmas vk) (A : LocalizedFrame vk) {s J : IdealSheaf vk A.K} (hs : A.F.IsAdmissibleIdeal A.variety s) (hJ : IsCoherentIdealSheaf A.variety J)
    {w : A.Point} {R : Subalgebra vk.integer A.K} (hR : R ∈ normalizedBlowup A.variety s) (hw : w.HasCenter R) :
    ∀ f ∈ pullback A.variety J R, w.v f ≤ A.idealNorm J w := by
  have hMX : A.F.IsAdmissibleBlowup A.variety := (hL.model.self A.F).1
  have hMs : A.F.IsAdmissibleBlowup (normalizedBlowup A.variety s) := hL.model.isModel_normalizedBlowup hMX hs
  obtain ⟨hVs, -, hMod, -⟩ := hL.model.var hMs
  have hJs := (hL.idls.pull_idl A.F.var (isOpenIn_self hL.var hVs) hMod.1 hJ).1
  obtain ⟨-, T, hT, hTn, hTR, hJT, -⟩ := idealSheaf_apply_subset_fg_nonzero hL hVs hJs hR
  have h1 := (hL.valuation_point.norm hVs hR hw hT hTn hTR hJT).2
  have h2 := hL.valuation_point.norm_pull A.F.var hVs hMod.1 hJ ⟨R, hR, hw⟩
  intro f hf
  show w.v f ≤ idealNorm A.F.X J w
  rw [← h2]; exact h1 f hf

theorem gaussPointInvariantOfUnitRadius_of_familyLemmas (hL : CubeTowers.AlgebraicLemmas vk) (hF : CubeTowers.FamilyLemmas vk) : GaussPointInvariantOfUnitRadius vk := by
  intro A s η R hs hη hR hu
  obtain ⟨m, hm, q, hq, hqU⟩ := hu
  have hX : IsSeparatedVariety A.variety := A.F.var
  have hMX : A.F.IsAdmissibleBlowup A.variety := (hL.model.self A.F).1
  have hoX : IsOpenSubspace A.variety A.variety := isOpenIn_self hL.var hX
  have hMs : A.F.IsAdmissibleBlowup (normalizedBlowup A.variety s) := hL.model.isModel_normalizedBlowup hMX hs.1
  obtain ⟨hVs, hIs, -, hQπ, -, -⟩ := hL.model.var hMs
  have hos := isOpenIn_self hL.var hVs
  obtain ⟨hgood, c', htor, hsame⟩ := hF.chainLifts A.c hMX hoX A.F.inv s (normalizedBlowup A.variety s) hs hos
  have hRs : R ∈ normalizedBlowup A.variety s := hR.1
  have hGood : HasLogCoordinates A.boundaryIdeal R := hgood R hRs m hm q hq hqU
  obtain ⟨m', hm', hAt⟩ := exists_mem_of_forall₂_of_mem hsame hm
  have hq' : q ∈ m'.presentationsAt R := by rw [hAt R hRs]; exact hq
  have hLS : LogSubmersive A.boundaryIdeal R (expansionOfList [c'.tor, q]) := c'.unit m' hm' R hRs q hq' hqU
  rw [htor] at hLS
  refine ⟨⟨R, hR, hGood⟩, fun J hJ => ?_⟩
  obtain ⟨C⟩ := hGood
  have hPt : IsPoint R := isPoint_of_mem_variety hL.var hVs hRs
  obtain ⟨τ₀, hτ₀m, hτ₀T, -⟩ := (hL.taylorPt A.K A.boundaryIdeal R hPt C).1 1
  refine ⟨R, hRs, hR.2, C, τ₀, hτ₀m, hτ₀T, ?_⟩
  obtain ⟨hπR, -, -, -, -, -, hπne⟩ := idealSheaf_apply_subset_fg_nonzero hL hVs hQπ.1 hRs
  have hMem : IsMember c' R q := Or.inr ⟨m', hm', hq'⟩
  obtain ⟨l, hl, hql⟩ := hF.chainProperties.word_with c' hVs hRs hMem
  have hok := hF.chainProperties.word_ok c' hRs hl
  have hkp : ∀ p ∈ l, MapsCoeffsInto p.τ R := fun p hp => (hF.chainProperties.mapsCoeffsInto_of_isMember c' hVs hIs hRs (hok.1 p hp)).1
  have hkl : MapsCoeffsInto (expansionOfList l).τ R := hF.seriesExpansion_exists.word_keeps l R.zero_mem hkp
  have hcw : A.c.IsPresentationWordAt R l := wordAt_of_sameAt hsame htor hRs hl
  have hInv : IsStable A.c A.variety s := ⟨hs.1.1, hs.1.2.1, hs.2⟩
  have hfix := (hF.gaussPointProperties.gen A.c hMX hoX A.F.inv η hη.1 η hη.2 s hInv hs.1.2.2 R hRs R hRs hR.2 hR.2 l hcw).1
  have htl : A.c.tor ∈ l := by rw [← htor]; exact hok.2.2.1
  have hmf : ∀ p ∈ l, ∀ f ∈ R, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm η (p.τ f) = η.v f := fun p hp f hf =>
    gaussNorm_of_mem_word_eq hF.gauss hR.2 hp f (hkl f hf) (hkp p hp f hf) (hfix f hf)
  have h2 : ∀ p ∈ [A.c.tor, q], p ∈ l := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact htl
    · exact hql
  obtain ⟨τ, hτ, hτm⟩ := hF.seriesExpansion_exists.word_hom [A.c.tor, q]
  have hk2 : MapsCoeffsInto (expansionOfList [A.c.tor, q]).τ R := hF.seriesExpansion_exists.word_keeps _ R.zero_mem (fun p hp => hkp p (h2 p hp))
  have hkτ : MapsCoeffsInto τ R := fun f hf d => by rw [hτ]; exact hk2 f hf d
  have hπc := (hF.chainProperties.pi c' hMs hos hIs).2 R hRs
  have hkrad : ∀ p ∈ [A.c.tor, q], MapsCoeffsInto p.τ (radical R (A.boundaryIdeal R)) := by
    intro p hp
    have hMp : IsMember c' R p := hok.1 p (h2 p hp)
    exact hF.keep.krad p.τ (hkp p (h2 p hp)) hπR (hπc p hMp).1
  have h0rad : (0 : A.K) ∈ radical R (A.boundaryIdeal R) := ⟨R.zero_mem, 1, by rw [pow_one]; exact Submodule.zero_mem _⟩
  have hrad2 := hF.seriesExpansion_exists.word_keeps [A.c.tor, q] (S := radical R (A.boundaryIdeal R)) h0rad hkrad
  have hπτ : ∀ f ∈ A.boundaryIdeal R, HasCoeffsIn (radical R (A.boundaryIdeal R)) (τ f) := fun f hf d => by
    rw [hτ]; exact hrad2 f (mem_radical_of_mem hπR hf) d
  obtain ⟨⟨g, hg, hτ₀g⟩, -⟩ := ((hF.logSubmersive_taylor_substitution A.boundaryIdeal R C τ₀ hPt hπR hπne hτ₀m hτ₀T (expansionOfList [A.c.tor, q]) τ hτ hτm
    (ScalesByUnit.mapsFieldOfDefinitionToPowerSeries_torus_cons A.c hm hq τ hτ) hkτ hπτ).2.2 hLS)
  intro f hf
  have hfR : f ∈ R := by
    have hMod := (hL.model.var hMs).2.2.1
    have hJs := (hL.idls.pull_idl A.F.var hos hMod.1 hJ.1).1
    exact (idealSheaf_apply_subset_fg_nonzero hL hVs hJs hRs).1 hf
  have hw2 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm η ((expansionOfList [A.c.tor, q]).τ f) = η.v f :=
    gaussNorm_word_eq_of_forall_mem hF.seriesExpansion_exists hF.gauss hR.2 _ (fun p hp => hkp p (h2 p hp)) (fun p hp => hmf p (h2 p hp)) f hfR
  have := (expansionOfList [A.c.tor, q]).fin
  have h3 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm η (τ₀ f) ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm η (τ f) := by
    rw [hτ₀g f]; exact gaussNorm_subst_le hF.seriesExpansion_exists hF.gauss hR.2 hg (hkτ f hfR)
  rw [hτ, hw2] at h3
  exact h3.trans (valuation_le_idealNorm_of_mem_pull hL A hs.1 hJ.1 hRs hR.2 f hf)

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.RhoCharacterization
