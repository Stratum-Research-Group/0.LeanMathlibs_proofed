import Desingularization.LogResolution.PolydiscSubstitutions.TowerLevelSubstitution
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.AdmissiblePullback

section
variable {k : Type u} [Field k] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [Algebra k P] [CompleteSpace P] {p : ℕ} [Fact p.Prime]
open Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup

lemma hasBoundedCoeffs_of_mem_pullbackImage {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hQ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p W) {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {g : P ≃+* P}
    {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : FixesByConjugation β g τ) {y : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hy : y ∈ pullbackImage g τ W) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs y := by
  obtain ⟨f, hf, rfl⟩ := (mem_pullbackImage (isAdmissible_of_isPolydiscAutomorphism h.aut) (isAdmissible_of_isQuotientPolydisc hQ)).1 hy
  exact hasBoundedCoeffs_pullback h.iso (isAdmissible_of_isPolydiscAutomorphism h.aut) (Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.hasBoundedCoeffs_comp (isAdmissible_of_isQuotientPolydisc hQ) hf)

lemma mem_substImage_levelCoords_zero (T : ArtinSchreierTower j P) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : f ∈ substImage (T.levelCoords p 0) := by
  have hv := T.aut 0
  obtain ⟨u, hu, h1, -⟩ := ArtinSchreierTower.exists_inverse_of_isAutFixingOrigin hv
  have hW0 : T.levelCoords p 0 = T.v 0 := rfl
  rw [hW0, mem_substImage (isAdmissible_of_isPolydiscAutomorphism hv.1)]
  refine ⟨Desingularization.NonarchimedeanAnalysis.Polydisc.comp u f, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hu le_rfl zero_le_one hf, ?_⟩
  rw [← ArtinSchreierTower.comp_comp (ArtinSchreierTower.isAdmissibleSubst_of_isAutFixingOrigin hv) hu hf,
    show (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (T.v 0) (u m)) = fun m => X m from funext h1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]

theorem substImage_numLevels_le_pullbackImage (hCF : DescendsOfConstantOnFibers k p) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (T : ArtinSchreierTower j P)
    (hQ : ∀ l ≤ T.r, Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p (T.levelCoords p l))
    (hI : ∀ l ≤ T.r, ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → Desingularization.NonarchimedeanAnalysis.supNorm (subst (T.levelCoords p l) f) = Desingularization.NonarchimedeanAnalysis.supNorm f)
    {β β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β' m) ∧ β m = subst (T.levelCoords p T.r) (β' m))
    (hinj : ∀ a a' : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' → (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (β' m) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (β' m)) → a = a')
    {g : P ≃+* P} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : FixesByConjugation β g τ) {l : ℕ} (hl : l ≤ T.r) :
    substImage (T.levelCoords p T.r) ≤ pullbackImage g τ (T.levelCoords p l) := by
  have hQr := hQ T.r le_rfl
  have hAWr := isAdmissible_of_isQuotientPolydisc hQr
  have hβb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m) := fun m => by
    rw [(hβ m).2, subst_eq_comp_of_isQuotientPolydisc hQr]; exact Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.hasBoundedCoeffs_comp hAWr (hβ m).1
  intro y hy
  obtain ⟨f, hf, rfl⟩ := (mem_substImage hAWr).1 hy
  obtain ⟨σ', -, -, -, hg', -, hinv2⟩ := h.exists_symm hβb
  obtain ⟨t, htb, ht⟩ := exists_pullback_eq_subst_of_fixesByConjugation hCF hP hQr hβ hinj hg'
  have hls := pullback_subst hQr (hI T.r le_rfl) hg'.iso hg'.aut htb ht hf
  have hAt := isAdmissible_of_pullback_eq_subst hQr (hI T.r le_rfl) hg'.iso hg'.aut htb ht
  have hb2 : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp t (map ((g.symm).symm : P →+* P) f)) :=
    Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.hasBoundedCoeffs_comp hAt (QuotientPolydiscHomogeneity.hasBoundedCoeffs_map _ (norm_symm_apply_of_isometry hg'.iso) hf)
  obtain ⟨h3, hb3, he3⟩ := exists_comp_numLevels_eq_comp T hQ T.r l (by omega) hl _ hb2
  rw [← subst_eq_comp_of_isQuotientPolydisc hQr]
  rw [← hinv2 (subst (T.levelCoords p T.r) f) (by rw [subst_eq_comp_of_isQuotientPolydisc hQr]; exact Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.hasBoundedCoeffs_comp hAWr hf), hls,
    subst_eq_comp_of_isQuotientPolydisc hQr, he3]
  exact (mem_pullbackImage (isAdmissible_of_isPolydiscAutomorphism h.aut) (isAdmissible_of_isQuotientPolydisc (hQ l hl))).2 ⟨h3, hb3, rfl⟩

theorem pullbackImage_le_of_adjoin_eq (hCF : DescendsOfConstantOnFibers k p) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (T : ArtinSchreierTower j P)
    (hQ : ∀ l ≤ T.r, Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p (T.levelCoords p l))
    (hI : ∀ l ≤ T.r, ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → Desingularization.NonarchimedeanAnalysis.supNorm (subst (T.levelCoords p l) f) = Desingularization.NonarchimedeanAnalysis.supNorm f)
    {β β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β' m) ∧ β m = subst (T.levelCoords p T.r) (β' m))
    (hinj : ∀ a a' : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' → (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (β' m) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (β' m)) → a = a')
    {g g' : P ≃+* P} {τ τ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : FixesByConjugation β g τ) (h' : FixesByConjugation β g' τ') {l : ℕ}
    (hl : l ≤ T.r)
    (hM : IntermediateField.adjoin (Subfield.closure (algebraMap (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (FractionRing (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ''
        (substImage (T.levelCoords p T.r) : Set (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))))
        (algebraMap (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (FractionRing (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) '' (pullbackImage g τ (T.levelCoords p l) : Set (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))) =
      IntermediateField.adjoin (Subfield.closure (algebraMap (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (FractionRing (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ''
        (substImage (T.levelCoords p T.r) : Set (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))))
        (algebraMap (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (FractionRing (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) '' (pullbackImage g' τ' (T.levelCoords p l) : Set (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)))) :
    pullbackImage g τ (T.levelCoords p l) ≤ pullbackImage g' τ' (T.levelCoords p l) := by
  have hQr := hQ T.r le_rfl
  have hβb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m) := fun m => by
    rw [(hβ m).2, subst_eq_comp_of_isQuotientPolydisc hQr]; exact Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.hasBoundedCoeffs_comp (isAdmissible_of_isQuotientPolydisc hQr) (hβ m).1
  intro s hs
  have hsb := hasBoundedCoeffs_of_mem_pullbackImage (hQ l hl) h hs
  refine mem_pullbackImage_of_mem_closure (IsFractionRing.injective (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (FractionRing (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))) (hQ l hl) hβb
    h' hsb ?_
  have h1 : algebraMap (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (FractionRing (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) s ∈
      IntermediateField.adjoin (Subfield.closure (algebraMap (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (FractionRing (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ''
        (substImage (T.levelCoords p T.r) : Set (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))))
        (algebraMap (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (FractionRing (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) '' (pullbackImage g τ (T.levelCoords p l) : Set (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))) :=
    IntermediateField.subset_adjoin _ _ ⟨s, hs, rfl⟩
  rw [hM] at h1
  refine (show (IntermediateField.adjoin _ _).toSubfield ≤ _ from ?_) h1
  rw [IntermediateField.adjoin_toSubfield]
  refine Subfield.closure_le.2 (Set.union_subset ?_ Subfield.subset_closure)
  rintro y ⟨b, rfl⟩
  exact Subfield.closure_mono (Set.image_mono (substImage_numLevels_le_pullbackImage hCF hP T hQ hI hβ hinj h' hl)) b.2

end

end Desingularization.LogResolution.ArtinSchreierFlows.AdmissiblePullback
