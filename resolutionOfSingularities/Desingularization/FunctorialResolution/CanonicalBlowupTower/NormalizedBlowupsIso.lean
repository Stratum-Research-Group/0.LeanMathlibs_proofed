import Desingularization.FunctorialResolution.CanonicalBlowupTower.PushforwardIdeal
import Desingularization.FunctorialResolution.CanonicalBlowupTower.OpenSubvarieties
import Desingularization.FunctorialResolution.CanonicalBlowupTower.IsoLocus
import Desingularization.FunctorialResolution.CanonicalBlowupTower.ChartStalks
import Desingularization.FunctorialResolution.CanonicalBlowupTower.SpecStalk
import Desingularization.FunctorialResolution.SingularLocusIdeal.Canonicity
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.Functorial

universe u

namespace Desingularization.FunctorialResolution.CanonicalBlowupTower

open Desingularization.FunctorialResolution Desingularization.FunctorialResolution.Ingredients Desingularization.FunctorialResolution.LocalBlowupTower

variable {k : Type u} [Field k] {j : ℕ}

theorem isNormal_of_isNormalizedBlowup {S X : Scheme.{u}} {f : X ⟶ S} {I : S.IdealSheafData} (h : IsNormalizedBlowup f I) : IsNormalScheme X := by
  obtain ⟨_, _, _, _, _, _, hX, _⟩ := h
  exact hX

theorem isProper_map_to_spec_stalk (R : FunctorialBlowupTower k j) (Y : Desingularization.Functorial.Variety k) (y : Y.scheme) : IsProper (R.localSchemeToSpecStalk Y y) := by
  have hT : IsProper ((R.T Y).toBase j) := FunctorialBlowupTower.proper_projection R Y j
  exact IsProper.isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback ((R.T Y).toBase j) (Y.scheme.fromSpecStalk y)) hT

theorem normalized_blowups_iso (R : FunctorialBlowupTower k j) (Y : Desingularization.Functorial.Variety k) (y : Y.scheme) {Na Nb Xa Xb : Scheme.{u}}
    (νa : Na ⟶ R.localScheme Y y) (νb : Nb ⟶ R.localScheme Y y) [IsFinite νb] (ρa : Xa ⟶ Na) (ρb : Xb ⟶ Nb)
    {I J : (Spec (Y.scheme.presheaf.stalk y)).IdealSheafData}
    (nNa : IsNormalizedBlowup (νa ≫ R.localSchemeToSpecStalk Y y) I) (nNb : IsNormalizedBlowup (νb ≫ R.localSchemeToSpecStalk Y y) I)
    (nXa : IsNormalizedBlowup (ρa ≫ νa ≫ R.localSchemeToSpecStalk Y y) J) (nXb : IsNormalizedBlowup (ρb ≫ νb ≫ R.localSchemeToSpecStalk Y y) J) :
    ∃ (eN : Na ≅ Nb) (eX : Xa ≅ Xb), eN.hom ≫ νb = νa ∧ eX.hom ≫ ρb = ρa ≫ eN.hom ∧
      eX.hom ≫ ρb ≫ νb ≫ R.localSchemeToSpecStalk Y y = ρa ≫ νa ≫ R.localSchemeToSpecStalk Y y := by
  have : IsLocallyNoetherian Y.scheme := isLocallyNoetherian_variety Y
  have : AlgebraicGeometry.IsReduced Y.scheme := Y.reduced
  have : IsLocallyNoetherian (Spec (Y.scheme.presheaf.stalk y)) := isLocallyNoetherian_spec_stalk y
  have : AlgebraicGeometry.IsReduced (Spec (Y.scheme.presheaf.stalk y)) := isReduced_spec_stalk y
  have : IsProper (R.localSchemeToSpecStalk Y y) := isProper_map_to_spec_stalk R Y y
  obtain ⟨eN, heN⟩ := normalizedBlowup_unique nNa nNb
  obtain ⟨Rg, hRg, hRgmax⟩ := exists_iso_locus_containing_maximal_points R Y
  have : IsIso (R.localSchemeToSpecStalk Y y ∣_ (Y.scheme.fromSpecStalk y ⁻¹ᵁ Rg)) :=
    isIso_restrict_of_isPullback (IsPullback.of_hasPullback ((R.T Y).toBase j) (Y.scheme.fromSpecStalk y)) Rg
  have : AlgebraicGeometry.IsReduced Na := isReduced_of_isNormal (isNormal_of_isNormalizedBlowup nNa)
  have : IsLocallyNoetherian Na := isLocallyNoetherian_of_isNormalizedBlowup nNa
  have hN : eN.hom ≫ νb = νa := by
    refine hom_eq_of_isMaximalPoint (R.localSchemeToSpecStalk Y y) (Y.scheme.fromSpecStalk y ⁻¹ᵁ Rg) ?_ ?_
    · rw [Category.assoc]
      exact heN
    · intro x hx
      have h1 : IsMaximalPoint ((νa ≫ R.localSchemeToSpecStalk Y y) x) :=
        isMaximalPoint_of_isNormalizedBlowup nNa hx
      have h2 := hRgmax _ (isMaximalPoint_of_flat (Y.scheme.fromSpecStalk y) h1)
      rw [Category.assoc, heN]
      exact h2
  obtain ⟨eX, heX⟩ := normalizedBlowup_unique nXa nXb
  have : AlgebraicGeometry.IsReduced Xa := isReduced_of_isNormal (isNormal_of_isNormalizedBlowup nXa)
  have : IsLocallyNoetherian Xa := isLocallyNoetherian_of_isNormalizedBlowup nXa
  obtain ⟨D, hD, hDmax⟩ := exists_iso_locus_of_isNormalizedBlowup nNb
  have hX : eX.hom ≫ ρb = ρa ≫ eN.hom := by
    refine hom_eq_of_isMaximalPoint (νb ≫ R.localSchemeToSpecStalk Y y) D ?_ ?_
    · simp only [Category.assoc]
      rw [heX, heN]
    · intro x hx
      apply hDmax
      · rw [Category.assoc, heX]
        exact isMaximalPoint_of_isNormalizedBlowup nXa hx
      · exact ⟨(eX.hom ≫ ρb) x, rfl⟩
  exact ⟨eN, eX, hN, hX, heX⟩

end Desingularization.FunctorialResolution.CanonicalBlowupTower
