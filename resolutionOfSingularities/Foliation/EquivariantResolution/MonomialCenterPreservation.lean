import Mathlib
import Foliation.EquivariantResolution.MaxOrderReductionStatements
import Foliation.EquivariantResolution.LiftIsoFamilies
import Foliation.EquivariantResolution.DerivationLiftLocalIso
import Foliation.EquivariantResolution.PreservedIdealSheaf

universe u

open AlgebraicGeometry CategoryTheory Opposite

namespace Foliation.EquivariantResolution

open Statement Hironaka

theorem preserves_ker_of_isLift {k : Type u} [Field k] {Y Z : Scheme.{u}} {p : Y ⟶ Spec (CommRingCat.of k)}
    {q : Z ⟶ Spec (CommRingCat.of k)} (g : Z ⟶ Y) [QuasiCompact g] (θ : SchemeDerivation k Y p)
    (θZ : SchemeDerivation k Z q) (h : θZ.IsLift g θ) : θ.Preserves g.ker := by
  intro U a ha
  rw [Scheme.Hom.ker_apply, RingHom.mem_ker] at ha ⊢
  apply Z.IsSheaf.section_ext
  intro z hz
  obtain ⟨_, ⟨W, hW', rfl⟩, hzW, hWU⟩ :=
    Z.isBasis_affineOpens.exists_subset_of_mem_open hz (g ⁻¹ᵁ U.1).2
  have hWU' : W ≤ g ⁻¹ᵁ U.1 := hWU
  refine ⟨W, hWU', hzW, ?_⟩
  have e1 : ∀ b, (Z.presheaf.map (homOfLE hWU').op).hom ((g.app U.1).hom b) =
      (g.appLE U.1 W hWU').hom b := fun b => rfl
  have hz0 : θZ.der ⟨W, hW'⟩ 0 = 0 := by
    let _ := Hironaka.sectionsAlgebra k q W
    obtain ⟨D, hD⟩ := θZ.isDerivation ⟨W, hW'⟩
    rw [← hD]
    exact D.map_zero
  rw [e1, map_zero, ← h U ⟨W, hW'⟩ hWU' a, ← e1, ha, map_zero]
  exact hz0

theorem preserves_interIdeal {k : Type u} [Field k] {Y : Scheme.{u}} {p : Y ⟶ Spec (CommRingCat.of k)}
    (θ : SchemeDerivation k Y p) (L : List Y.IdealSheafData) (hL : ∀ D ∈ L, θ.Preserves D)
    (J : Finset (Fin L.length)) : θ.Preserves (interIdeal L J) := by
  have hLat := preservedIdealSheafLattice k Y p θ
  rw [interIdeal_eq, ← Finset.sup_eq_iSup]
  exact Finset.sup_induction hLat.2.1 (fun A hA B hB => (hLat.2.2 A B hA hB).1)
    (fun j _ => hL _ (List.get_mem L j))

theorem centerIdealPreserved : CenterIdealPreserved.{u} := by
  intro k _ Y p _ θ I m L hL
  unfold centerIdeal
  split_ifs with h
  · unfold sublocusIdeal
    have hJ := preserves_interIdeal θ L hL (chosenIndices I m L)
    obtain ⟨θbar, hbar, -⟩ := existsUniqueInducedOnSubscheme k Y p θ _ hJ
    obtain ⟨θS, hS, -⟩ := existsUniqueLiftOpenImmersion k _ _ _ (Scheme.Opens.ι (X := (interIdeal L (chosenIndices I m L)).subscheme)
      ⟨_, h.2⟩) θbar
    have hcomp := isLift_comp_of_isLift hS hbar
    have hind : Topology.IsInducing
        (Scheme.Opens.ι (X := (interIdeal L (chosenIndices I m L)).subscheme) ⟨_, h.2⟩ ≫
          (interIdeal L (chosenIndices I m L)).subschemeι).base :=
      (interIdeal L (chosenIndices I m L)).subschemeι.isClosedEmbedding.isInducing.comp
        (Scheme.Opens.ι _).isOpenEmbedding.isInducing
    have := hind.noetherianSpace
    exact preserves_ker_of_isLift _ θ θS hcomp
  · exact (preservedIdealSheafLattice k Y p θ).1

end Foliation.EquivariantResolution
