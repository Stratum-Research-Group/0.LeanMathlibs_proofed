import Desingularization.FunctorialResolution.CartierPullback.ChartExistence
import Desingularization.FunctorialResolution.CartierPullback.Surjectivity
import Desingularization.FunctorialResolution.Composition.ComposedIdealPullback
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace Desingularization.FunctorialResolution.CartierPullback

theorem pullback_ideal_le : Desingularization.FunctorialResolution.Composition.ComposedIdealPullback.{u} := by
  intro X W₁ _ _ π₁ _ I J hI hnorm hJ hN
  have : IsLocallyNoetherian W₁ := LocallyOfFiniteType.isLocallyNoetherian π₁
  have : QuasiSeparatedSpace W₁ := IsLocallyNoetherian.quasiSeparatedSpace
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun U : X.affineOpens => ((U : X.Opens) : Set X)) (fun U => U.1.isOpen) (by
      intro x _
      obtain ⟨U, hxU, hU⟩ := Scheme.exists_isAffineOpen_mem x
      exact Set.mem_iUnion.2 ⟨⟨U, hU⟩, hxU⟩)
  choose G O hC using fun U : X.affineOpens => exists_charts_of_isNormalizedBlowup π₁ I hN U
  have hloc : ∀ (U : X.affineOpens) (a : Γ(X, U.1)) (ha : a ∈ G U), ∃ d₀ : ℕ, ∀ d ≥ d₀,
      ((I.comap π₁) ^ d * J).ideal ⟨O U a, (hC U).isAffineOpen a ha⟩ ≤
      ((((I.comap π₁) ^ d * J).map π₁).comap π₁).ideal ⟨O U a, (hC U).isAffineOpen a ha⟩ := by
    intro U a ha
    exact exists_pow_le_comap_map π₁ I J U (hC U) (fun b hb => by
        have := IsLocallyNoetherian.component_noetherian (X := W₁) ⟨O U b, (hC U).isAffineOpen b hb⟩
        exact IsNoetherian.noetherian _)
      (fun s => exists_pow_mul_mem_range π₁ I hN hI hnorm U s) ha
  choose! d₁ hd₁ using hloc
  refine ⟨t.sup fun U => (G U).sup (d₁ U), fun d hd => ?_⟩
  rw [Desingularization.FunctorialResolution.Composition.composedIdeal,
    ← Scheme.IdealSheafData.map_ker, Scheme.IdealSheafData.ker_subschemeι]
  refine le_antisymm (Scheme.IdealSheafData.comap_map_le _ _) ?_
  refine Scheme.IdealSheafData.le_of_iSup_eq_top
    (fun i : (Σ U : t, {a // a ∈ G U.1}) =>
      (⟨O i.1.1 i.2.1, (hC i.1.1).isAffineOpen i.2.1 i.2.2⟩ : W₁.affineOpens)) ?_ ?_
  · rw [eq_top_iff]
    intro w _
    obtain ⟨U, hUt, hwU⟩ : ∃ U ∈ t, π₁ w ∈ ((U : X.Opens) : Set X) := by
      simpa using ht (Set.mem_univ (π₁ w))
    obtain ⟨a, ha, hwa⟩ := (hC U).covers w hwU
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨⟨U, hUt⟩, ⟨a, ha⟩⟩, hwa⟩
  · rintro ⟨⟨U, hUt⟩, ⟨a, ha⟩⟩
    refine hd₁ U a ha d (le_trans ?_ hd)
    exact le_trans (Finset.le_sup (f := d₁ U) ha)
      (Finset.le_sup (f := fun U => (G U).sup (d₁ U)) hUt)

end Desingularization.FunctorialResolution.CartierPullback
