import Desingularization.SemistableReduction.LocalRefinement.ResolutionOverPerfectFields
import Desingularization.FunctorialResolution.SmoothnessOfRegularAlgebras.OverPerfectFields

/-!
# The Formal Conjectures statement of resolution of singularities

This file proves, without hypotheses, the positive-characteristic statement
`AlgebraicGeometry.resolution_of_singularities` of
`FormalConjectures/Wikipedia/ResolutionOfSingularities.lean` in Formal Conjectures
(branch `resolution-comparison` of `riccardobrasca/formal-conjectures`, which matches revision
`e1528c85e79cbeb98f16943eeef9079c068c79e7` of `google-deepmind/formal-conjectures`).

Formal Conjectures is not a dependency of this repository, so `Scheme.HasResolution` is restated
below verbatim. The argument follows `ResolutionComparison.lean` on that branch:

* `Desingularization.resolutionOverPerfectField` (from the imported sources) gives a proper map
  `π : W ⟶ X` from an integral scheme with regular stalks that is an isomorphism over a nonempty
  open `U`;
* regular stalks give smoothness of `W` over the perfect field `k`, using the source lemma
  `Desingularization.FunctorialResolution.SmoothnessOfRegularAlgebras.formallySmooth_localization_of_regular`;
* an isomorphism over a nonempty open of an irreducible scheme is birational.
-/

open CategoryTheory

universe u

namespace FormalConjecturesResolution

open AlgebraicGeometry

/-- Verbatim copy of `AlgebraicGeometry.Scheme.HasResolution` from Formal Conjectures. -/
def HasResolution {S X : Scheme.{u}} (sX : X ⟶ S) : Prop :=
  ∃ (Y : Scheme.{u}) (f : Y ⟶ X),
    IsIntegral Y ∧ IsProper f ∧ Smooth (f ≫ sX) ∧ Scheme.BirationalOver f (𝟙 X)

/-- A locally finite type scheme over a perfect field with regular stalks is smooth. -/
theorem smooth_of_regular_stalks {k : Type u} [Field k] [PerfectField k]
    {W : Scheme.{u}} (g : W ⟶ Spec (.of k)) [LocallyOfFiniteType g]
    (hreg : ∀ w : W, IsRegularLocalRing (W.presheaf.stalk w)) : Smooth g := by
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← top_le_iff]
  intro w _
  let U : (Spec (.of k)).Opens := ⊤
  have hU : IsAffineOpen U := isAffineOpen_top _
  obtain ⟨_, ⟨V, hV, rfl⟩, hw, -⟩ :=
    W.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ w) isOpen_univ
  have hVU : V ≤ g ⁻¹ᵁ U := by simp [U]
  have := g.finitePresentation_appLE hU hV hVU
  algebraize [(g.appLE U V hVU).hom]
  rw [Scheme.Hom.mem_smoothLocus, formallySmooth_stalkMap_iff U hU V hV hVU hw]
  let e : Γ(Spec (.of k), U) ≃+* k := (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv
  let := (MulEquiv.isField (Field.toIsField k) e.toMulEquiv).toField
  have : PerfectField Γ(Spec (.of k), U) := PerfectField.of_ringEquiv e.symm
  let v : V := ⟨w, hw⟩
  let := TopCat.Presheaf.algebra_section_stalk W.presheaf v
  have := hV.isLocalization_stalk v
  let p := (hV.primeIdealOf v).asIdeal
  let e' := IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) (W.presheaf.stalk v.1)
  have := hreg v.1
  have : IsRegularLocalRing (Localization.AtPrime p) :=
    IsRegularLocalRing.of_ringEquiv e'.symm.toRingEquiv
  exact Desingularization.FunctorialResolution.SmoothnessOfRegularAlgebras.formallySmooth_localization_of_regular
    _ _ p

/-- **Resolution of singularities in positive characteristic**, exactly as stated in
Formal Conjectures (`AlgebraicGeometry.resolution_of_singularities`). -/
theorem resolution_of_singularities (k : Type u) [Field k] [PerfectField k] (p : ℕ)
    [Fact p.Prime] [CharP k p] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsIntegral X]
    [LocallyOfFiniteType sX] [QuasiCompact sX] [IsSeparated sX] :
    HasResolution sX := by
  obtain ⟨W, π, U, hW, hreg, hπ, hU, hiso, -⟩ :=
    Desingularization.resolutionOverPerfectField k p X sX
  refine ⟨W, π, hW, hπ, smooth_of_regular_stalks (π ≫ sX) hreg, ?_⟩
  refine ⟨⟨π ⁻¹ᵁ U, ?_, U, U.isOpen.dense hU, asIso (π ∣_ U)⟩, ?_⟩
  · apply (π ⁻¹ᵁ U).isOpen.dense
    obtain ⟨x, hx⟩ := hU
    let w := inv (π ∣_ U) ⟨x, hx⟩
    exact ⟨w.1, w.2⟩
  · simp [Scheme.PartialIso.IsOver]

end FormalConjecturesResolution

#print axioms FormalConjecturesResolution.resolution_of_singularities
