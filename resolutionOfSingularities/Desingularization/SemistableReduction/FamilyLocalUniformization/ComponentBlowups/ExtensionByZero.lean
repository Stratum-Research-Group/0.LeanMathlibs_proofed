import Desingularization.SemistableReduction.FamilyLocalUniformization.ComponentBlowups.ComponentDecomposition
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.HironakaResolution.Schemes.SchemeMorphismProperties
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.ClosedSubschemeIdeals

universe u

open Scheme.IdealSheafData

theorem inf_sup_assoc_of_le {X : Scheme.{u}} (A B C : X.IdealSheafData) (h : C ≤ A) :
    A ⊓ B ⊔ C = A ⊓ (B ⊔ C) := by
  apply Scheme.IdealSheafData.ext
  funext U
  simp only [ideal_sup, ideal_inf, Pi.sup_apply, Pi.inf_apply]
  exact _root_.inf_sup_assoc_of_le _ (h U)

theorem map_comap_subschemeι_of_le {X : Scheme.{u}} (q I : X.IdealSheafData) (h : q ≤ I) :
    (I.comap q.subschemeι).map q.subschemeι = I := by
  have hle : q.subschemeι.ker ≤ I.subschemeι.ker := by
    rw [ker_subschemeι, ker_subschemeι]; exact h
  have hu := IsClosedImmersion.lift_fac q.subschemeι I.subschemeι hle
  have hI : I = (IsClosedImmersion.lift q.subschemeι I.subschemeι hle).ker.map q.subschemeι := by
    rw [← Scheme.Hom.ker_comp, hu, ker_subschemeι]
  rw [hI, Desingularization.Blowup.comap_map_of_isClosedImmersion]

theorem comap_map_inf_eq_of_le_comap {X : Scheme.{u}} (q J : X.IdealSheafData) (b : q.subscheme.IdealSheafData)
    (hb : b ≤ J.comap q.subschemeι) : (b.map q.subschemeι ⊓ J).comap q.subschemeι = b := by
  have hq : q ≤ b.map q.subschemeι := by
    rw [le_map_iff_comap_le, comap_subschemeι_self]; exact bot_le
  have hB : b.map q.subschemeι ≤ J ⊔ q := by
    calc b.map q.subschemeι ≤ (J.comap q.subschemeι).map q.subschemeι := map_mono _ hb
      _ ≤ ((J ⊔ q).comap q.subschemeι).map q.subschemeι := map_mono _ (comap_mono _ le_sup_left)
      _ = J ⊔ q := Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.ClosedSubschemeIdeals.map_comap_subschemeι_of_le q _ le_sup_right
  calc (b.map q.subschemeι ⊓ J).comap q.subschemeι
      = (b.map q.subschemeι ⊓ J).comap q.subschemeι ⊔ q.comap q.subschemeι := by
        rw [comap_subschemeι_self, sup_bot_eq]
    _ = (b.map q.subschemeι ⊓ J ⊔ q).comap q.subschemeι := (comap_sup _ _ _).symm
    _ = (b.map q.subschemeι).comap q.subschemeι := by
        rw [Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.ClosedSubschemeIdeals.inf_sup_assoc_of_le _ _ _ hq, inf_eq_left.mpr hB]
    _ = b := Desingularization.Blowup.comap_map_of_isClosedImmersion _ _

end Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.ClosedSubschemeIdeals

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups

universe u

open Scheme.IdealSheafData in
theorem extensionByZero : Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.ExtensionByZero.{u} := by
  intro X m q b hb
  refine ⟨fun i => ?_, ?_⟩
  · apply le_antisymm
    · rw [comap_iSup]
      refine iSup_le fun j => ?_
      by_cases hji : j = i
      · subst hji
        rw [Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.ClosedSubschemeIdeals.comap_map_inf_eq_of_le_comap _ _ _ (hb j)]
      · have h1 : (b j).map (q j).subschemeι ⊓ ⨅ (k : Fin m) (_ : k ≠ j), q k ≤ q i :=
          inf_le_right.trans (iInf₂_le (f := fun k (_ : k ≠ j) => q k) i (fun h => hji h.symm))
        calc _ ≤ (q i).comap (q i).subschemeι := comap_mono _ h1
          _ = ⊥ := comap_subschemeι_self _
          _ ≤ b i := bot_le
    · calc b i = ((b i).map (q i).subschemeι ⊓ ⨅ (k : Fin m) (_ : k ≠ i), q k).comap (q i).subschemeι :=
            (Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.ClosedSubschemeIdeals.comap_map_inf_eq_of_le_comap _ _ _ (hb i)).symm
        _ ≤ _ := comap_mono _ (le_iSup (fun j => (b j).map (q j).subschemeι ⊓
            ⨅ (k : Fin m) (_ : k ≠ j), q k) i)
  · apply le_antisymm
    · exact iSup_le fun j => le_iSup_of_le j (le_inf (le_iSup (fun j => (b j).map (q j).subschemeι ⊓
            ⨅ (k : Fin m) (_ : k ≠ j), q k) j) inf_le_right)
    · exact iSup_le fun i => inf_le_left

end Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups
