import Mathlib
import Desingularization.Statements
import Together.Embedded.ELeaves
import Together.Embedded.XSide.Parts
import Together.Embedded.GoodPoints
import Together.Embedded.ThirdBlowup.Stalks
import Together.Embedded.PLeaves.IdealAt
import Together.Embedded.PLeaves.Snc

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Together.Embedded.XSide

open Desingularization Together.Embedded

private theorem chartsGood_map_span_singleton {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (a : A) :
    (Ideal.span {a}).map φ = Ideal.span {φ a} := by
  rw [Ideal.map_span, Set.image_singleton]

theorem chartsGood_E_at {M : Scheme.{u}} {E X Z : Closeds M} (hS : EmbeddedSetting M E X Z)
    {T W : Scheme.{u}} (g : T ⟶ reducedSubscheme X) (p : W ⟶ T) (hW : IsRegular W) (ξ : W)
    (hξZ : (p ≫ g ≫ reducedSubschemeι X).base ξ ∉ (Z : Set M))
    (hiso : IsIso ((p ≫ g).stalkMap ξ)) :
    ∃ (m : ℕ) (z : Fin m → W.presheaf.stalk ξ) (S' : Finset (Fin m)),
      IsRegularSystemOfParameters (W.presheaf.stalk ξ) m z ∧
      idealAt ((Scheme.IdealSheafData.vanishingIdeal E).comap (p ≫ g ≫ reducedSubschemeι X)) ξ =
        Ideal.span {∏ i ∈ S', z i} := by
  classical
  obtain ⟨-, hreg, -, -, -, hgood⟩ := hS
  set x : reducedSubscheme X := (p ≫ g).base ξ with hxdef
  have hxX : (reducedSubschemeι X).base x ∈ (X : Set M) := by
    have h : (reducedSubschemeι X).base x ∈ Set.range (reducedSubschemeι X).base := ⟨x, rfl⟩
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal] at h
    exact h
  have hxZ : (reducedSubschemeι X).base x ∉ (Z : Set M) := by
    simpa [hxdef, Scheme.Hom.comp_apply] using hξZ
  obtain ⟨U, hxU, n, f, S, T', hST, hf, hE, hX⟩ := hgood _ hxX hxZ
  have : IsRegularLocalRing (M.presheaf.stalk ((reducedSubschemeι X).base x)) := hreg _
  obtain ⟨-, hrsop, -⟩ := GoodPoints.goodAt_isRegularLocalRing_stalk_subscheme x U hxU f T' hf hX
  let e : (reducedSubscheme X).presheaf.stalk x ≃+* W.presheaf.stalk ξ :=
    (asIso ((p ≫ g).stalkMap ξ)).commRingCatIsoToRingEquiv
  let z : Fin T'ᶜ.card → W.presheaf.stalk ξ := fun j =>
    ((p ≫ g).stalkMap ξ).hom (((reducedSubschemeι X).stalkMap x).hom
      (M.presheaf.germ U.1 _ hxU (f (GoodPoints.complEmb T' j))))
  refine ⟨T'ᶜ.card, z, Finset.univ.filter (fun j => GoodPoints.complEmb T' j ∈ S),
    Together.Embedded.snc_isRegularSystemOfParameters_map_ringEquiv e hrsop, ?_⟩
  rw [← Category.assoc, Scheme.IdealSheafData.comap_comp, ThirdBlowup.idealAt_comap,
    ThirdBlowup.idealAt_comap, idealAt_eq_map_germ _ U _ hxU, hE, chartsGood_map_span_singleton,
    chartsGood_map_span_singleton, chartsGood_map_span_singleton, map_prod, map_prod, map_prod]
  congr 2
  exact (GoodPoints.prod_complEmb hST (fun i => ((p ≫ g).stalkMap ξ).hom (((reducedSubschemeι X).stalkMap x).hom
      (M.presheaf.germ U.1 _ hxU (f i))))).symm

end Together.Embedded.XSide
