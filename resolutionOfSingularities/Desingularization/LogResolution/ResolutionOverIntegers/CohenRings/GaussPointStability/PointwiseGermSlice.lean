import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BaseGermConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.CubeTowerGerm
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.PointwiseSlice
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SliceStableIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GermSlice
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.RationalIdealNorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Set
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {m : ℕ}
variable {V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {t : Fin m → k} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : CubeTower B.F}

theorem germ_log_mu_eq_log_idealNorm (h : BaseGermAxioms V t B T) (i : ℕ) (u : CubeNormSphere T (i+1)) :
    (cubeTowerGerm h).lg ((cubeTowerGerm h).mu i) u = Real.log (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm (T.X' (i+1)).F.X (cubeVariableIdeal T i) u.1) := by
  show logNorm (ratIdealGenerator h i) u = _
  simp [logNorm, ratIdealGenerator]

theorem germ_pr_eq_iff_restrict_eq (h : BaseGermAxioms V t B T) (i : ℕ) (u : CubeNormSphere T (i+1)) (w : CubeNormSphere T i) :
    (cubeTowerGerm h).pr i u = w ↔ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.restrictToSubfield (K := T.Kf i) u.1 = w.1 := by
  show normSphereRestrict h i u = w ↔ _
  exact Subtype.ext_iff

theorem pointwiseSlice_of_germPointwiseSlice (h : BaseGermAxioms V t B T) (H : SliceExistsStableIdeal V t B T) :
    Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PointwiseSlice.IsPointwiseSlice (cubeTowerGerm h) (fun {i} (s : CubeStableModel V t B T i) (J : StableRationalIdeal V t B T i) => seenMonomiallyLocus s J) := by
  intro i a b J Ξ s₁ s₂
  obtain ⟨r, hr⟩ := H i a b J Ξ s₁ s₂
  refine ⟨r, fun w h1 h2 h3 => ?_⟩
  obtain ⟨q1, q2⟩ := hr w h1 h2 fun u e e' => h3 u ((germ_pr_eq_iff_restrict_eq h i u w).2 e) (by rw [germ_log_mu_eq_log_idealNorm]; exact e')
  refine ⟨q1, fun s hs ha hb he => q2 s hs ha hb fun u e e' =>
    he u ((germ_pr_eq_iff_restrict_eq h i u w).2 e) (by rw [germ_log_mu_eq_log_idealNorm]; exact e')⟩

theorem germ_slice_of_germPointwiseSlice (h : BaseGermAxioms V t B T) (H : SliceExistsStableIdeal V t B T) : (cubeTowerGerm h).SliceExtension :=
  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PointwiseSlice.sliceExtension_of_isPointwiseSlice (cubeTowerGerm h) (fun {i} (s : CubeStableModel V t B T i) (J : StableRationalIdeal V t B T i) => seenMonomiallyLocus s J)
    (fun _ _ => rfl) (pointwiseSlice_of_germPointwiseSlice h H)

theorem germPointwiseSlice_of_extension (h : BaseGermAxioms V t B T) (HU : SliceDescentOpen V t B T) (HE : ExtendsToStableIdeal V t B T) : SliceExistsStableIdeal V t B T := by
  intro i a b J Ξ s₁ s₂
  obtain ⟨I, U, hI, hUo, hUi, hUe, hU⟩ := HU i a b J Ξ s₁ s₂
  by_cases hne : U.Nonempty
  · obtain ⟨r, hro, hr⟩ := HE i I U hI hUo hne hUi hUe
    refine ⟨r, fun w h1 h2 h3 => ?_⟩
    obtain ⟨⟨R, hRU, hc, hm⟩, h4⟩ := hU w h1 h2 h3
    refine ⟨⟨R, ⟨hro.1 hRU, hUe.1 R hRU⟩, hc, hm⟩, fun s hs ha hb he => ?_⟩
    obtain ⟨⟨R', hR'U, hc', hm'⟩, hsI⟩ := h4 s hs ha hb he
    exact ⟨⟨R', ⟨hro.1 hR'U, hUe.1 R' hR'U⟩, hc', hm'⟩, hr s w ⟨R', hR'U, hc'⟩ hsI⟩
  · refine ⟨⟨unitIdeal, h.stab_one i⟩, fun w h1 h2 h3 => ?_⟩
    obtain ⟨⟨R, hRU, -⟩, -⟩ := hU w h1 h2 h3
    exact absurd ⟨R, hRU⟩ hne
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GermSlice
