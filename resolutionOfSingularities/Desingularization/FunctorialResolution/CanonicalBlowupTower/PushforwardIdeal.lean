import Desingularization.FunctorialResolution.CanonicalBlowupTower.IdealSheafExtensionality
import Desingularization.FunctorialResolution.Composition.ComposableNormalizedBlowups
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.FunctorialResolution.CanonicalBlowupTower

open Desingularization.FunctorialResolution.Composition

noncomputable def towerPushforwardIdeal {Wj Nj XX X₂ : Scheme.{u}} (ν : Nj ⟶ Wj) (ρ : XX ⟶ Nj) (π₂ : X₂ ⟶ XX)
    (B0 S0 : Nj.IdealSheafData) (nn : XX.IdealSheafData) (J' : X₂.IdealSheafData) (d d' s : ℕ) :
    Wj.IdealSheafData :=
  (S0 ^ s * composedIdeal (π₂ ≫ ρ) (composedIdeal ρ B0 nn d) J' d').map ν

theorem pushforwardIdeal_eq_map {X W₁ : Scheme.{u}} (ρ : W₁ ⟶ X) (I : X.IdealSheafData) (J : W₁.IdealSheafData) (d : ℕ) :
    composedIdeal ρ I J d = ((I.comap ρ) ^ d * J).map ρ := rfl

theorem pushforwardIdeal_comap_flat {X W₁ X' W₁' : Scheme.{u}} {ρ : W₁ ⟶ X} {g : X' ⟶ X} {ρ' : W₁' ⟶ X'} {g' : W₁' ⟶ W₁}
    (h : IsPullback g' ρ' ρ g) [QuasiCompact ρ] [QuasiSeparated ρ] [Flat g] (I : X.IdealSheafData)
    (J : W₁.IdealSheafData) (d : ℕ) : (composedIdeal ρ I J d).comap g = composedIdeal ρ' (I.comap g) (J.comap g') d := by
  have hK : (I.comap g).comap ρ' ^ d * J.comap g' = ((I.comap ρ) ^ d * J).comap g' := by
    rw [Scheme.IdealSheafData.comap_mul, Scheme.IdealSheafData.comap_pow,
      ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, h.w]
  show (Scheme.Hom.ker (((I.comap ρ) ^ d * J).subschemeι ≫ ρ)).comap g =
    Scheme.Hom.ker (((I.comap g).comap ρ' ^ d * J.comap g').subschemeι ≫ ρ')
  rw [hK]
  generalize (I.comap ρ) ^ d * J = K
  rw [ker_comap_of_flat (K.subschemeι ≫ ρ) g]
  have sq1 : IsPullback (K.comap g').subschemeι ((K.comapIso g').hom ≫ pullback.snd g' K.subschemeι)
      g' K.subschemeι :=
    IsPullback.of_iso_pullback
      ⟨by simp only [Category.assoc, ← pullback.condition,
        Scheme.IdealSheafData.comapIso_hom_fst_assoc]⟩
      (K.comapIso g') (Scheme.IdealSheafData.comapIso_hom_fst K g') rfl
  have sq := sq1.flip.paste_vert h
  rw [← sq.isoPullback_inv_snd, Scheme.Hom.ker_comp_of_isIso]

private theorem map_inv_eq_comap_hom {X Y : Scheme.{u}} (e : X ≅ Y) (L : Y.IdealSheafData) :
    L.map e.inv = L.comap e.hom := by
  apply le_antisymm
  · have h1 := Scheme.IdealSheafData.comap_mono e.hom
      ((Scheme.IdealSheafData.map_gc e.inv).l_u_le L)
    simpa only [← Scheme.IdealSheafData.comap_comp, e.hom_inv_id,
      Scheme.IdealSheafData.comap_id] using h1
  · refine (Scheme.IdealSheafData.map_gc e.inv).le_iff_le.mp ?_
    show (L.comap e.hom).comap e.inv ≤ L
    rw [← Scheme.IdealSheafData.comap_comp, e.inv_hom_id, Scheme.IdealSheafData.comap_id]

private theorem map_hom_comap_hom {X Y : Scheme.{u}} (e : X ≅ Y) (L : Y.IdealSheafData) :
    (L.comap e.hom).map e.hom = L := by
  have h1 := map_inv_eq_comap_hom e.symm (L.comap e.hom)
  simp only [Iso.symm_inv, Iso.symm_hom] at h1
  rw [h1, ← Scheme.IdealSheafData.comap_comp, e.inv_hom_id, Scheme.IdealSheafData.comap_id]

theorem pushforwardIdeal_congr_iso {Xa Xb Wa Wb : Scheme.{u}} {ρa : Wa ⟶ Xa} {ρb : Wb ⟶ Xb} (eX : Xa ≅ Xb) (eW : Wa ≅ Wb)
    (hc : eW.hom ≫ ρb = ρa ≫ eX.hom) {Ia : Xa.IdealSheafData} {Ib : Xb.IdealSheafData}
    {Ja : Wa.IdealSheafData} {Jb : Wb.IdealSheafData} (hI : Ia = Ib.comap eX.hom) (hJ : Ja = Jb.comap eW.hom)
    (d : ℕ) : composedIdeal ρa Ia Ja d = (composedIdeal ρb Ib Jb d).comap eX.hom := by
  subst hI hJ
  have hK : (Ib.comap eX.hom).comap ρa ^ d * Jb.comap eW.hom =
      ((Ib.comap ρb) ^ d * Jb).comap eW.hom := by
    rw [Scheme.IdealSheafData.comap_mul, Scheme.IdealSheafData.comap_pow,
      ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hc]
  show Scheme.Hom.ker (((Ib.comap eX.hom).comap ρa ^ d * Jb.comap eW.hom).subschemeι ≫ ρa) =
    (Scheme.Hom.ker (((Ib.comap ρb) ^ d * Jb).subschemeι ≫ ρb)).comap eX.hom
  rw [hK]
  generalize (Ib.comap ρb) ^ d * Jb = K
  obtain ⟨m, hm, hmι⟩ := Scheme.IdealSheafData.exists_iso_subscheme_comap_of_isIso eW.hom K
  have hρ : (K.comap eW.hom).subschemeι ≫ ρa = m ≫ (K.subschemeι ≫ ρb) ≫ eX.inv := by
    simp only [Category.assoc]
    rw [reassoc_of% hmι, reassoc_of% hc, Iso.hom_inv_id, Category.comp_id]
  have := hm
  rw [hρ, Scheme.Hom.ker_comp_of_isIso, ← Scheme.IdealSheafData.map_ker (K.subschemeι ≫ ρb) eX.inv,
    map_inv_eq_comap_hom]

private theorem map_comap_flat_of_isPullback {X W₁ X' W₁' : Scheme.{u}} {ρ : W₁ ⟶ X} {g : X' ⟶ X}
    {ρ' : W₁' ⟶ X'} {g' : W₁' ⟶ W₁} (h : IsPullback g' ρ' ρ g) [QuasiCompact ρ] [QuasiSeparated ρ]
    [Flat g] (L : W₁.IdealSheafData) : (L.map ρ).comap g = (L.comap g').map ρ' := by
  have key := pushforwardIdeal_comap_flat h ⊤ L 0
  simpa only [pushforwardIdeal_eq_map, pow_zero, one_mul] using key

theorem towerPushforwardIdeal_comap_flat {Wj Nj XX X₂ T Nt Xt X₂t : Scheme.{u}} {ν : Nj ⟶ Wj} {ρ : XX ⟶ Nj} {π₂ : X₂ ⟶ XX}
    [QuasiCompact ν] [QuasiSeparated ν] [QuasiCompact ρ] [QuasiSeparated ρ] [QuasiCompact (π₂ ≫ ρ)]
    [QuasiSeparated (π₂ ≫ ρ)] {h : T ⟶ Wj} [Flat h] {νt : Nt ⟶ T} {fN : Nt ⟶ Nj} {ρt : Xt ⟶ Nt} {fX : Xt ⟶ XX}
    {π₂t : X₂t ⟶ Xt} {f2 : X₂t ⟶ X₂} (hN : IsPullback fN νt ν h) (hX : IsPullback fX ρt ρ fN)
    (h2 : IsPullback f2 π₂t π₂ fX) (B0 S0 : Nj.IdealSheafData) (nn : XX.IdealSheafData) (J' : X₂.IdealSheafData)
    (d d' s : ℕ) :
    (towerPushforwardIdeal ν ρ π₂ B0 S0 nn J' d d' s).comap h =
      towerPushforwardIdeal νt ρt π₂t (B0.comap fN) (S0.comap fN) (nn.comap fX) (J'.comap f2) d d' s := by
  have : Flat fN := MorphismProperty.of_isPullback (P := @Flat) hN.flip ‹Flat h›
  have hX2 : IsPullback f2 (π₂t ≫ ρt) (π₂ ≫ ρ) fN := h2.paste_vert hX
  unfold towerPushforwardIdeal
  rw [map_comap_flat_of_isPullback hN, Scheme.IdealSheafData.comap_mul,
    Scheme.IdealSheafData.comap_pow, pushforwardIdeal_comap_flat hX2, pushforwardIdeal_comap_flat hX]

theorem towerPushforwardIdeal_congr_iso {Wj Na Nb Xa Xb Ya Yb : Scheme.{u}} {νa : Na ⟶ Wj} {νb : Nb ⟶ Wj} {ρa : Xa ⟶ Na} {ρb : Xb ⟶ Nb}
    {πa : Ya ⟶ Xa} {πb : Yb ⟶ Xb} (eN : Na ≅ Nb) (eX : Xa ≅ Xb) (e2 : Ya ≅ Yb) (hN : eN.hom ≫ νb = νa)
    (hX : eX.hom ≫ ρb = ρa ≫ eN.hom) (h2 : e2.hom ≫ πb = πa ≫ eX.hom)
    {B0a S0a : Na.IdealSheafData} {B0b S0b : Nb.IdealSheafData} {nna : Xa.IdealSheafData}
    {nnb : Xb.IdealSheafData} {Ja : Ya.IdealSheafData} {Jb : Yb.IdealSheafData}
    (hB : B0a = B0b.comap eN.hom) (hS : S0a = S0b.comap eN.hom) (hn : nna = nnb.comap eX.hom)
    (hJ : Ja = Jb.comap e2.hom) (d d' s : ℕ) :
    towerPushforwardIdeal νa ρa πa B0a S0a nna Ja d d' s = towerPushforwardIdeal νb ρb πb B0b S0b nnb Jb d d' s := by
  have hC1 : composedIdeal ρa B0a nna d = (composedIdeal ρb B0b nnb d).comap eN.hom :=
    pushforwardIdeal_congr_iso eN eX hX hB hn d
  have hc2 : e2.hom ≫ πb ≫ ρb = (πa ≫ ρa) ≫ eN.hom := by
    rw [reassoc_of% h2, hX, Category.assoc]
  have hC2 : composedIdeal (πa ≫ ρa) (composedIdeal ρa B0a nna d) Ja d' =
      (composedIdeal (πb ≫ ρb) (composedIdeal ρb B0b nnb d) Jb d').comap eN.hom :=
    pushforwardIdeal_congr_iso eN e2 hc2 hC1 hJ d'
  unfold towerPushforwardIdeal
  rw [hC2, hS, ← Scheme.IdealSheafData.comap_pow, ← Scheme.IdealSheafData.comap_mul, ← hN,
    Scheme.IdealSheafData.map_comp, map_hom_comap_hom]

end Desingularization.FunctorialResolution.CanonicalBlowupTower
