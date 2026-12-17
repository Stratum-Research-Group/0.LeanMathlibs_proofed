import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.InvertibleAtComap
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

theorem isInvertibleAt_iff_isEffectiveCartier : IsInvertibleAtIffIsEffectiveCartier.{u} := by
  intro Y _ a
  constructor
  · intro h x
    exact InvertibleIdealPullback.exists_affine_span_nonZeroDivisor_of_isInvertibleAt a x (h x)
  · intro h y
    obtain ⟨U, f, hx, hf, hU⟩ := h y
    exact InvertibleIdealPullback.isInvertibleAt_of_eq_span_nonZeroDivisor a U f hf hU y hx

theorem isInvertibleAt_nhds : IsInvertibleAtNhds.{u} := by
  intro Y _ a y h
  obtain ⟨U, f, hy, hf, hU⟩ := InvertibleIdealPullback.exists_affine_span_nonZeroDivisor_of_isInvertibleAt a y h
  exact ⟨U.1, hy, fun y' hy' => InvertibleIdealPullback.isInvertibleAt_of_eq_span_nonZeroDivisor a U f hf hU y' hy'⟩

namespace InvertibleIdealPullback

theorem isLocallyGeneratedByNonZeroDivisor_comap_of_isInvertibleAt {V Y : Scheme.{u}} [IsLocallyNoetherian V] (j : V ⟶ Y) [IsOpenImmersion j]
    (a : Y.IdealSheafData) (h : ∀ v : V, IsInvertibleAt a (j.base v)) : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (a.comap j) :=
  (isInvertibleAt_iff_isEffectiveCartier V (a.comap j)).1 fun v => (isInvertibleAt_comap_iff j a v).2 (h v)

theorem isInvertibleAt_of_isLocallyGeneratedByNonZeroDivisor_comap {V Y : Scheme.{u}} (j : V ⟶ Y) [IsOpenImmersion j] (a : Y.IdealSheafData)
    (h : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (a.comap j)) (v : V) : IsInvertibleAt a (j.base v) := by
  obtain ⟨U, f, hx, hf, hU⟩ := h v
  exact (isInvertibleAt_comap_iff j a v).1 (isInvertibleAt_of_eq_span_nonZeroDivisor _ U f hf hU v hx)

theorem exists_isOpenImmersion_section_of_isIso {Y W : Scheme.{u}} (ρ : W ⟶ Y) (V : Y.Opens) [IsIso (ρ ∣_ V)] :
    ∃ g : V.toScheme ⟶ W, IsOpenImmersion g ∧ g ≫ ρ = V.ι :=
  ⟨inv (ρ ∣_ V) ≫ (ρ ⁻¹ᵁ V).ι, inferInstance, by
    rw [Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]⟩

end InvertibleIdealPullback

theorem isIso_restrict_of_isInvertibleAt : IsIsoRestrictOfIsInvertibleAt.{u} := by
  intro Y W _ ρ a hb V hV
  exact (hb.restrict V).isIso_of_isLocallyGeneratedByNonZeroDivisor (InvertibleIdealPullback.isLocallyGeneratedByNonZeroDivisor_comap_of_isInvertibleAt V.ι a fun v => hV _ v.2)

theorem isInvertibleAt_of_isIso_restrict : IsInvertibleAtOfIsIsoRestrict.{u} := by
  intro Y W ρ a hb V hV y hy
  haveI := hV
  obtain ⟨g, hg, hgρ⟩ := InvertibleIdealPullback.exists_isOpenImmersion_section_of_isIso ρ V
  haveI := hg
  have hec : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (a.comap V.ι) := by
    rw [← hgρ, Scheme.IdealSheafData.comap_comp]
    exact hb.1.comap_of_isOpenImmersion g
  simpa using InvertibleIdealPullback.isInvertibleAt_of_isLocallyGeneratedByNonZeroDivisor_comap V.ι a hec ⟨y, hy⟩

theorem isInvertibleAt_blowup_comp : IsInvertibleAtBlowupComp.{u} := by
  intro Y W W' _ ρ ρ' a K a' hb hb' hbK y hy hy'
  obtain ⟨V, hyV, hV⟩ := isInvertibleAt_nhds Y a y hy
  haveI := isIso_restrict_of_isInvertibleAt Y W ρ a hb V hV
  obtain ⟨g, hg, hgρ⟩ := InvertibleIdealPullback.exists_isOpenImmersion_section_of_isIso ρ V
  haveI := hg
  have hρg : ρ.base (g.base ⟨y, hyV⟩) = y := by
    exact congrArg (fun φ : V.toScheme ⟶ Y => φ.base ⟨y, hyV⟩) hgρ
  have h1 : IsInvertibleAt (a'.comap g) ⟨y, hyV⟩ := (InvertibleIdealPullback.isInvertibleAt_comap_iff g a' _).2 (hy' _ hρg)
  obtain ⟨O, hyO, hO⟩ := isInvertibleAt_nhds V (a'.comap g) ⟨y, hyV⟩ h1
  have hec : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (a'.comap (O.ι ≫ g)) := by
    rw [Scheme.IdealSheafData.comap_comp]
    exact InvertibleIdealPullback.isLocallyGeneratedByNonZeroDivisor_comap_of_isInvertibleAt O.ι (a'.comap g) fun o => hO _ o.2
  haveI := (hb'.pullback_snd_of_isOpenImmersion (O.ι ≫ g)).isIso_of_isLocallyGeneratedByNonZeroDivisor hec
  have hg2 : (inv (pullback.snd ρ' (O.ι ≫ g)) ≫ pullback.fst ρ' (O.ι ≫ g)) ≫ ρ' ≫ ρ = O.ι ≫ V.ι := by
    simp only [Category.assoc, pullback.condition_assoc, IsIso.inv_hom_id_assoc, hgρ]
  have hecK : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (K.comap (O.ι ≫ V.ι)) := by
    rw [← hg2, Scheme.IdealSheafData.comap_comp]
    exact hbK.1.comap_of_isOpenImmersion _
  exact InvertibleIdealPullback.isInvertibleAt_of_isLocallyGeneratedByNonZeroDivisor_comap (O.ι ≫ V.ι) K hecK ⟨⟨y, hyV⟩, hyO⟩

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction
