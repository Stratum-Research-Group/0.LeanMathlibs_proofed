import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.CotangentIndependence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.PurityAndTransverseElements
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.IndependentElementsGenerate
open AlgebraicGeometry CategoryTheory Opposite IsLocalRing TopologicalSpace

universe u

section

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.exists_mul_mem_of_map_le {A R : Type*} [CommRing A] [CommRing R] [Algebra A R] (M : Submonoid A)
    [IsLocalization M R] (J E : Ideal A) (hJ : J.FG)
    (h : J.map (algebraMap A R) ≤ E.map (algebraMap A R)) : ∃ f ∈ M, ∀ j ∈ J, f * j ∈ E := by
  classical
  obtain ⟨G, rfl⟩ := hJ
  have hG : ∀ g ∈ G, ∃ u ∈ M, u * g ∈ E := by
    intro g hg
    have hm := h (Ideal.mem_map_of_mem _ (Ideal.subset_span (Finset.mem_coe.2 hg)))
    obtain ⟨⟨a, s⟩, has⟩ := (IsLocalization.mem_map_algebraMap_iff M R).1 hm
    rw [← map_mul] at has
    obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists M R).1 has
    refine ⟨t * s, M.mul_mem t.2 s.2, ?_⟩
    have : (t : A) * s * g = t * a := by rw [← ht]; ring
    rw [this]
    exact E.mul_mem_left _ a.2
  choose! u hu hug using hG
  refine ⟨∏ g ∈ G, u g, M.prod_mem (fun g hg => hu g hg), fun j hj => ?_⟩
  induction hj using Submodule.span_induction with
  | mem g hg =>
    have hg' : g ∈ G := Finset.mem_coe.1 hg
    rw [← Finset.mul_prod_erase G u hg', mul_comm (u g), mul_assoc]
    exact E.mul_mem_left _ (hug g hg')
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact E.add_mem hx hy
  | smul r x _ hx => rw [smul_eq_mul, mul_left_comm]; exact E.mul_mem_left _ hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.independent_elements_generate_locally : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.IndependentElementsGenerateLocally.{u} := by
  intro V _ I c x W hx e hxI hpure hreg hmem hli
  have hA : IsNoetherianRing Γ(V, W.1) := IsLocallyNoetherian.component_noetherian W
  let _ : Algebra Γ(V, W.1) (V.presheaf.stalk x) := (V.presheaf.germ W.1 x hx).hom.toAlgebra
  set P := (W.2.primeIdealOf ⟨x, hx⟩).asIdeal with hP
  have hloc : IsLocalization.AtPrime (V.presheaf.stalk x) P := W.2.isLocalization_stalk ⟨x, hx⟩
  set J := I.ideal W with hJdef
  have hJ : J.map (algebraMap _ (V.presheaf.stalk x)) ≤ maximalIdeal _ := by
    rw [Ideal.map_le_iff_le_comap]
    intro g hg
    have hz := (Scheme.IdealSheafData.mem_support_iff_of_mem hx).1 hxI
    have h1 := (V.mem_zeroLocus_iff _ x).1 hz g hg
    rw [Scheme.mem_basicOpen _ _ _ hx] at h1
    exact (IsLocalRing.mem_maximalIdeal _).2 h1
  have key := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.map_eq_span_of_cotangent_independent P J hpure hJ e hmem hli
  have hle : J.map (algebraMap _ (V.presheaf.stalk x)) ≤
      (Ideal.span (Set.range e)).map (algebraMap _ (V.presheaf.stalk x)) := by
    rw [key, Ideal.map_span, ← Set.range_comp]
    rfl
  obtain ⟨f, hfP, hf⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.exists_mul_mem_of_map_le P.primeCompl J _ (IsNoetherian.noetherian J) hle
  have hxf : x ∈ V.basicOpen f := by
    rw [Scheme.mem_basicOpen _ _ _ hx]
    exact IsLocalization.map_units (V.presheaf.stalk x) (⟨f, hfP⟩ : P.primeCompl)
  refine ⟨V.affineBasicOpen f, hxf, fun i => V.presheaf.map (homOfLE (V.basicOpen_le f)).op (e i), ?_, fun i => ?_⟩
  · have hres : (I.ideal W).map (V.presheaf.map (homOfLE (V.basicOpen_le f)).op).hom =
        Ideal.span (Set.range fun i => (V.presheaf.map (homOfLE (V.basicOpen_le f)).op).hom (e i)) := by
      apply le_antisymm
      · apply Ideal.map_le_of_le_comap
        intro j hj
        have h1 := Ideal.mem_map_of_mem (V.presheaf.map (homOfLE (V.basicOpen_le f)).op).hom (hf j hj)
        rw [Ideal.map_span, ← Set.range_comp, map_mul] at h1
        have hu : IsUnit ((V.presheaf.map (homOfLE (V.basicOpen_le f)).op).hom f) :=
          V.toRingedSpace.isUnit_res_basicOpen f
        refine Ideal.mem_comap.2 ?_
        exact (Ideal.unit_mul_mem_iff_mem _ hu).1 h1
      · rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        exact Ideal.mem_map_of_mem _ (hmem i)
    exact (I.map_ideal_basicOpen W f).symm.trans hres
  · exact V.presheaf.germ_res_apply (homOfLE (V.basicOpen_le f)) x hxf (e i)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.IndependentElementsGenerate
