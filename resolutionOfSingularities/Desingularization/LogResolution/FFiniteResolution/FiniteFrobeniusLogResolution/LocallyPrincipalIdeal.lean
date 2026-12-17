import Mathlib

open AlgebraicGeometry CategoryTheory

namespace Desingularization.LogResolution.FFiniteRings.PDegree.EmbeddedResolution

universe u

theorem exists_affineOpen_ideal_eq_span_singleton_of_stalk {W : Scheme.{u}} [IsLocallyNoetherian W] (J : W.IdealSheafData) (w : W)
    (V : W.affineOpens) (hw : w ∈ V.1) (g : W.presheaf.stalk w)
    (h : Ideal.span ((W.presheaf.germ V.1 w hw).hom '' (J.ideal V : Set Γ(W, V.1))) = Ideal.span {g}) :
    ∃ (U : W.affineOpens) (hU : w ∈ U.1) (f : Γ(W, U.1)),
      J.ideal U = Ideal.span {f} ∧ Ideal.span {(W.presheaf.germ U.1 w hU).hom f} = Ideal.span {g} := by
  classical
  let _ : Algebra Γ(W, V.1) (W.presheaf.stalk w) := (W.presheaf.germ V.1 w hw).hom.toAlgebra
  have := V.2.isLocalization_stalk ⟨w, hw⟩
  have : IsNoetherianRing Γ(W, V.1) := IsLocallyNoetherian.component_noetherian V
  set M := (V.2.primeIdealOf ⟨w, hw⟩).asIdeal.primeCompl with hM
  have halg : algebraMap Γ(W, V.1) (W.presheaf.stalk w) = (W.presheaf.germ V.1 w hw).hom := rfl
  have hmap : (J.ideal V).map (algebraMap Γ(W, V.1) (W.presheaf.stalk w)) = Ideal.span {g} := by
    rw [halg]; exact h
  have hg : g ∈ (J.ideal V).map (algebraMap Γ(W, V.1) (W.presheaf.stalk w)) := by
    rw [hmap]; exact Ideal.subset_span rfl
  obtain ⟨⟨⟨f, hfI⟩, ⟨m, hm⟩⟩, hfm⟩ := (IsLocalization.mem_map_algebraMap_iff M _).mp hg
  simp only at hfm
  have hfg : Ideal.span {algebraMap _ (W.presheaf.stalk w) f} = Ideal.span {g} := by
    rw [← hfm]; exact Ideal.span_singleton_mul_right_unit (IsLocalization.map_units _ ⟨m, hm⟩) g
  obtain ⟨S, hSfin, hS⟩ := Submodule.fg_def.mp (IsNoetherian.noetherian (J.ideal V))
  have key : ∀ a ∈ S, ∃ t ∈ M, t * a ∈ Ideal.span {f} := by
    intro a ha
    have ha' : algebraMap _ (W.presheaf.stalk w) a ∈
        (Ideal.span {f}).map (algebraMap Γ(W, V.1) (W.presheaf.stalk w)) := by
      rw [Ideal.map_span, Set.image_singleton, hfg, ← hmap]
      exact Ideal.mem_map_of_mem _ (hS ▸ Submodule.subset_span ha)
    obtain ⟨⟨⟨b, hb⟩, ⟨m', hm'⟩⟩, hbm⟩ := (IsLocalization.mem_map_algebraMap_iff M _).mp ha'
    simp only at hbm
    rw [← map_mul] at hbm
    obtain ⟨⟨c, hc⟩, hc'⟩ := (IsLocalization.eq_iff_exists M _).mp hbm
    simp only at hc'
    refine ⟨c * m', M.mul_mem hc hm', ?_⟩
    have : c * m' * a = c * b := by rw [← hc']; ring
    rw [this]; exact Ideal.mul_mem_left _ _ hb
  choose! t ht htS using key
  set s := ∏ a ∈ hSfin.toFinset, t a with hs
  have hsM : s ∈ M := Submonoid.prod_mem _ (fun a ha => ht a (hSfin.mem_toFinset.mp ha))
  have hsS : ∀ a ∈ S, s * a ∈ Ideal.span {f} := by
    intro a ha
    rw [hs, ← Finset.prod_erase_mul _ _ (hSfin.mem_toFinset.mpr ha), mul_assoc]
    exact Ideal.mul_mem_left _ _ (htS a ha)
  have hws : w ∈ W.basicOpen s := by
    rw [W.mem_basicOpen s w hw]
    exact IsLocalization.map_units _ ⟨s, hsM⟩
  refine ⟨W.affineBasicOpen s, hws, W.presheaf.map (homOfLE (W.basicOpen_le s)).op f, ?_, ?_⟩
  · have := V.2.isLocalization_basicOpen s
    have key2 : (J.ideal V).map (algebraMap Γ(W, V.1) Γ(W, W.basicOpen s)) =
        Ideal.span {algebraMap Γ(W, V.1) Γ(W, W.basicOpen s) f} := by
      apply le_antisymm
      · rw [← hS, Ideal.map_span]
        refine Ideal.span_le.2 ?_
        rintro _ ⟨a, ha, rfl⟩
        have hu : IsUnit (algebraMap _ Γ(W, W.basicOpen s) s) :=
          IsLocalization.Away.algebraMap_isUnit s
        rw [SetLike.mem_coe, ← Ideal.unit_mul_mem_iff_mem _ hu, ← map_mul,
          ← Set.image_singleton, ← Ideal.map_span]
        exact Ideal.mem_map_of_mem _ (hsS a ha)
      · rw [Ideal.span_singleton_le_iff_mem]
        exact Ideal.mem_map_of_mem _ hfI
    rw [← J.map_ideal_basicOpen V s]
    exact key2
  · have hres := TopCat.Presheaf.germ_res_apply W.presheaf (homOfLE (W.basicOpen_le s)) w hws f
    convert hfg using 3
    exact hres

end Desingularization.LogResolution.FFiniteRings.PDegree.EmbeddedResolution
