import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.LocalizationAwaySpans
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.AdjoinUnitAndElement
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem exists_isAffineChart_principal_of_mem_quotientOpen (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) {A : LocalizedFrame k} {N M : ℕ}
    {a b : IdealSheaf k A.K} (hsI : IsCoherentIdeal A.space (quotientCenterIdeal A N M a b)) (hUo : IsOpenIn (quotientOpen A N M a b) (normalizedBlowup A.space (quotientCenterIdeal A N M a b)))
    (ha : IsCoherentIdeal A.space a) (hb : IsCoherentIdeal A.space b) {R : Subalgebra k A.K} (hR : R ∈ quotientOpen A N M a b) :
    ∃ (D : Subalgebra k A.K) (f g : A.K), GlobalPresentations.IsAffineChart D ∧ R ∈ spec D ∧ spec D ⊆ quotientOpen A N M a b ∧ f ≠ 0 ∧
      g ≠ 0 ∧ (g / f)⁻¹ ∈ D ∧ ∀ R' ∈ spec D, pullback A.space a R' = spanIn R' {f} ∧ pullback A.space b R' = spanIn R' {g} := by
  set W := normalizedBlowup A.space (quotientCenterIdeal A N M a b)
  have hWv : IsNormalSeparatedVariety W := (hN.var A.F.var hsI).1
  have hWo : IsOpenIn W W := ⟨subset_rfl, fun R hR => hV.pt hWv hR⟩
  have hOver : LiesOver W A.space := fun R' hR' => by
    obtain ⟨Rx, hRx, _, _, _, _, _, _, hdom⟩ := hR'
    exact ⟨Rx, hRx, hdom⟩
  have hIa : IsCoherentIdeal W (pullback A.space a) := (hI.pull_idl A.F.var hWo hOver ha).1
  have hIb : IsCoherentIdeal W (pullback A.space b) := (hI.pull_idl A.F.var hWo hOver hb).1
  obtain ⟨D0, hD0, hRD0, hD0U⟩ := hUo.2 R hR
  obtain ⟨⟨f0, hf0, hfa⟩, ⟨g0, hg0, hgb⟩⟩ := exists_pullback_eq_spanIn_of_mem_quotientOpen hI hB hN hsI hR
  obtain ⟨φ, hφ, hφu, f, hf, hfD1⟩ := exists_localizationAway_eq_spanIn_singleton hB hIa hD0 (hD0U.trans hUo.1) hRD0 hfa hf0
  have hD1 := hB.away_chart hD0 hφ hφu.2.1
  have hD1s : spec (localizationAway D0 φ) ⊆ spec D0 := by
    rw [hD1.2]
    exact fun R' h => h.1
  have hRD1 : R ∈ spec (localizationAway D0 φ) := by
    rw [hD1.2]
    exact ⟨hRD0, hφu⟩
  obtain ⟨ψ, hψ, hψu, g, hg, hgD2⟩ :=
    exists_localizationAway_eq_spanIn_singleton hB hIb hD1.1 ((hD1s.trans hD0U).trans hUo.1) hRD1 hgb hg0
  have hD2 := hB.away_chart hD1.1 hψ hψu.2.1
  have hD2s : spec (localizationAway (localizationAway D0 φ) ψ) ⊆ spec (localizationAway D0 φ) := by
    rw [hD2.2]
    exact fun R' h => h.1
  have hRD2 : R ∈ spec (localizationAway (localizationAway D0 φ) ψ) := by
    rw [hD2.2]
    exact ⟨hRD1, hψu⟩
  have hU2 : spec (localizationAway (localizationAway D0 φ) ψ) ⊆ quotientOpen A N M a b := (hD2s.trans hD1s).trans hD0U
  refine ⟨localizationAway (localizationAway D0 φ) ψ, f, g, hD2.1, hRD2, hU2, hf, hg, ?_,
    fun R' hR' => ⟨hfD1 R' (hD2s hR'), hgD2 R' hR'⟩⟩
  rw [hB.mem_local]
  intro R' hR'
  have hab := (hU2 hR').2.1
  rw [hfD1 R' (hD2s hR'), hgD2 R' hR'] at hab
  obtain ⟨r, hr, hrf⟩ := mem_spanIn_singleton.1 (hab (subset_spanIn _ _ rfl))
  have hgr : (g / f)⁻¹ = r := by
    rw [inv_div, hrf]
    field_simp
  rw [hgr]
  exact hr

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.AdjoinUnitAndElement
