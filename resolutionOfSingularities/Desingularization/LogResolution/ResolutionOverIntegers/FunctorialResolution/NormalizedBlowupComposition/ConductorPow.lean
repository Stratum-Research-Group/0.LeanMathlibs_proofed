import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupAffineCharts
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IntegralOverIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupChartCover
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizationAffineCover
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IdealIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IntegralClosurePowIdealSheaf
import Mathlib
import Desingularization.HironakaResolution.Schemes.IdealSheafData
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IdealSectionsFromBase

def IdealSectionsComeFromBase {S N : Scheme.{u}} (ν : N ⟶ S) [IsAffineHom ν] (P : N.IdealSheafData) (V : S.affineOpens) : Prop :=
  ∀ y ∈ P.ideal ⟨ν ⁻¹ᵁ V.1, V.2.preimage ν⟩, ∃ x, (ν.app V.1).hom x = y

theorem map_app_apply_eq_app_map_apply {S N : Scheme.{u}} (ν : N ⟶ S) {V D : S.Opens} (i : D ≤ V) (a : Γ(S, V)) :
    (N.presheaf.map (homOfLE (show ν ⁻¹ᵁ D ≤ ν ⁻¹ᵁ V from fun _ h => i h)).op).hom ((ν.app V).hom a) =
      (ν.app D).hom ((S.presheaf.map (homOfLE i).op).hom a) := by
  have := congr($(ν.naturality (homOfLE i).op).hom a)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
  exact this.symm

theorem exists_pow_mul_eq_app_of_idealSectionsComeFromBase {S N : Scheme.{u}} (ν : N ⟶ S) [IsAffineHom ν] (P : N.IdealSheafData)
    (U V : S.affineOpens) (hV : IdealSectionsComeFromBase ν P V) (f : Γ(S, U.1)) (g : Γ(S, V.1))
    (hfg : S.basicOpen f = S.basicOpen g) (y : Γ(N, ν ⁻¹ᵁ U.1))
    (hy : y ∈ P.ideal ⟨ν ⁻¹ᵁ U.1, U.2.preimage ν⟩) :
    ∃ (m : ℕ) (x : Γ(S, U.1)), (ν.app U.1).hom x = (ν.app U.1).hom (f ^ m) * y := by
  have iU : S.basicOpen f ≤ U.1 := S.basicOpen_le f
  have iV : S.basicOpen f ≤ V.1 := hfg ▸ S.basicOpen_le g
  have hD : IsAffineOpen (S.basicOpen f) := U.2.basicOpen f
  have jU : ν ⁻¹ᵁ S.basicOpen f ≤ ν ⁻¹ᵁ U.1 := fun _ h => iU h
  have jV : ν ⁻¹ᵁ S.basicOpen f ≤ ν ⁻¹ᵁ V.1 := fun _ h => iV h
  let rNU := (N.presheaf.map (homOfLE jU).op).hom
  let rNV := (N.presheaf.map (homOfLE jV).op).hom
  let rSU := (S.presheaf.map (homOfLE iU).op).hom
  let rSV := (S.presheaf.map (homOfLE iV).op).hom
  let WD : N.affineOpens := ⟨ν ⁻¹ᵁ S.basicOpen f, hD.preimage ν⟩
  let WU : N.affineOpens := ⟨ν ⁻¹ᵁ U.1, U.2.preimage ν⟩
  let WV : N.affineOpens := ⟨ν ⁻¹ᵁ V.1, V.2.preimage ν⟩
  have hyD : rNU y ∈ P.ideal WD := P.ideal_le_comap_ideal (U := WD) (V := WU) jU hy
  have step1 : ∃ w' : Γ(S, S.basicOpen f), rNU y = (ν.app _).hom w' := by
    have hmap := P.map_ideal (U := WD) (V := WV) jV
    let _ := rNV.toAlgebra
    have hlocN : IsLocalization.Away ((ν.app V.1).hom g) Γ(N, ν ⁻¹ᵁ S.basicOpen f) :=
      (V.2.preimage ν).isLocalization_of_eq_basicOpen ((ν.app V.1).hom g) (homOfLE jV)
        (by rw [hfg, Scheme.preimage_basicOpen])
    rw [← hmap] at hyD
    obtain ⟨⟨⟨z, hz⟩, ⟨_, n, rfl⟩⟩, hzy⟩ :=
      (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers ((ν.app V.1).hom g)) _).1 hyD
    obtain ⟨w, rfl⟩ := hV z hz
    simp only [RingHom.algebraMap_toAlgebra] at hzy
    let _ := rSV.toAlgebra
    have hlocS : IsLocalization.Away g Γ(S, S.basicOpen f) :=
      V.2.isLocalization_of_eq_basicOpen g (homOfLE iV) hfg
    have hu : IsUnit (rSV (g ^ n)) := by
      have := IsLocalization.map_units (M := Submonoid.powers g) Γ(S, S.basicOpen f) ⟨g ^ n, n, rfl⟩
      simpa [RingHom.algebraMap_toAlgebra] using this
    rw [← map_pow, map_app_apply_eq_app_map_apply ν iV, map_app_apply_eq_app_map_apply ν iV] at hzy
    refine ⟨rSV w * hu.unit⁻¹, ?_⟩
    rw [map_mul, ← hzy, mul_assoc, ← map_mul]
    simp
  obtain ⟨w', hw'⟩ := step1
  let _ := rSU.toAlgebra
  have hlocSU : IsLocalization.Away f Γ(S, S.basicOpen f) :=
    U.2.isLocalization_of_eq_basicOpen f (homOfLE iU) rfl
  obtain ⟨⟨a, ⟨_, m, rfl⟩⟩, ham⟩ := IsLocalization.surj (Submonoid.powers f) w'
  simp only [RingHom.algebraMap_toAlgebra] at ham
  have h2 : rNU (y * (ν.app U.1).hom (f ^ m)) = rNU ((ν.app U.1).hom a) := by
    rw [map_mul, map_app_apply_eq_app_map_apply ν iU, map_app_apply_eq_app_map_apply ν iU, hw', ← map_mul, ham]
  let _ := rNU.toAlgebra
  have hlocNU : IsLocalization.Away ((ν.app U.1).hom f) Γ(N, ν ⁻¹ᵁ S.basicOpen f) :=
    (U.2.preimage ν).isLocalization_of_eq_basicOpen ((ν.app U.1).hom f) (homOfLE jU) (Scheme.preimage_basicOpen ν f)
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers ((ν.app U.1).hom f))
    Γ(N, ν ⁻¹ᵁ S.basicOpen f)).1 h2
  refine ⟨k + m, f ^ k * a, ?_⟩
  simp only at hk
  simp only [map_mul, map_pow] at hk ⊢
  rw [← hk, pow_add]
  ring

theorem idealSectionsComeFromBase_of_local {S N : Scheme.{u}} (ν : N ⟶ S) [IsAffineHom ν] (P : N.IdealSheafData)
    (U : S.affineOpens) (H : ∀ x ∈ U.1, ∃ V : S.affineOpens, x ∈ V.1 ∧ IdealSectionsComeFromBase ν P V) : IdealSectionsComeFromBase ν P U := by
  intro y hy
  let C : Ideal Γ(S, U.1) :=
    { carrier := {a | ∃ x, (ν.app U.1).hom x = (ν.app U.1).hom a * y}
      add_mem' := by
        rintro a b ⟨x, hx⟩ ⟨z, hz⟩
        exact ⟨x + z, by rw [map_add, map_add, hx, hz, add_mul]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c a ⟨x, hx⟩
        exact ⟨c * x, by rw [smul_eq_mul, map_mul, map_mul, hx, mul_assoc]⟩ }
  have hspan : Ideal.span (C : Set Γ(S, U.1)) = ⊤ := by
    rw [← U.2.iSup_basicOpen_eq_self_iff]
    refine le_antisymm (iSup_le fun f => S.basicOpen_le _) ?_
    intro x hxU
    obtain ⟨V, hxV, hV⟩ := H x hxU
    obtain ⟨f, g, hfg, hxf⟩ := exists_basicOpen_le_affine_inter U.2 V.2 x ⟨hxU, hxV⟩
    obtain ⟨m, z, hz⟩ := exists_pow_mul_eq_app_of_idealSectionsComeFromBase ν P U V hV f g hfg y hy
    have hmem : f ^ (m + 1) ∈ C := by
      refine ⟨f * z, ?_⟩
      rw [map_mul, hz, pow_succ', map_mul, mul_assoc]
    exact TopologicalSpace.Opens.mem_iSup.2
      ⟨⟨f ^ (m + 1), hmem⟩, by rwa [Scheme.basicOpen_pow _ _ (Nat.succ_pos m)]⟩
  rw [Ideal.span_eq] at hspan
  obtain ⟨x, hx⟩ : (1 : Γ(S, U.1)) ∈ C := hspan ▸ Submodule.mem_top
  exact ⟨x, by simpa using hx⟩

theorem ideal_comap_preimage_eq_map {S N : Scheme.{u}} (ν : N ⟶ S) [IsAffineHom ν] (L : S.IdealSheafData)
    (U : S.affineOpens) :
    (L.comap ν).ideal ⟨ν ⁻¹ᵁ U.1, U.2.preimage ν⟩ = (L.ideal U).map (ν.app U.1).hom := by
  rw [Scheme.IdealSheafData.comap_ideal_eq_map_appLE L ν U ⟨ν ⁻¹ᵁ U.1, U.2.preimage ν⟩ le_rfl,
    Scheme.Hom.appLE_eq_app]

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IdealSectionsFromBase
