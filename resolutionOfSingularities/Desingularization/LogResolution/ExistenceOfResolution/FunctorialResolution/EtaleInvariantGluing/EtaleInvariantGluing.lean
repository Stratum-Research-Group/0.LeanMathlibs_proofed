import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.StalkIdealConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.NodeChartCover.NodeChartCovers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.HorizontalAndVerticalParts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.FlatVerticalLocus
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.StalkIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.StalkIdealSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleInvariantGluing.EtaleInvariantGluing
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleInvariantGluing.stalkIdeal_eq_top_of_not_mem_support {X : Scheme.{u}} (I : X.IdealSheafData) (x : X)
    (hx : x ∉ (I.support : Set X)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal I x = ⊤ := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal_eq_map_germ I ⟨U, hU⟩ x hxU]
  have hx' : x ∉ X.zeroLocus (U := U) (I.ideal ⟨U, hU⟩ : Set Γ(X, U)) := by
    rwa [← Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨U, hU⟩) hxU]
  rw [Scheme.mem_zeroLocus_iff] at hx'
  push Not at hx'
  obtain ⟨f, hf, hxf⟩ := hx'
  have hu : IsUnit ((X.presheaf.germ U x hxU).hom f) := (X.mem_basicOpen f x hxU).1 hxf
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hf) hu

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleInvariantGluing.map_stalkMap_injective_of_flat {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] (x : X) :
    Function.Injective (Ideal.map (f.stalkMap x).hom :
      Ideal (Y.presheaf.stalk (f x)) → Ideal (X.presheaf.stalk x)) := by
  algebraize [(f.stalkMap x).hom]
  have : Module.Flat _ _ := Flat.stalkMap f x
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  have : Module.FaithfullyFlat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact Ideal.map_injective_of_faithfullyFlat

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleInvariantGluing.stalkIdeal_comap_eq_of_mem_support {p : ℕ} [Fact p.Prime] {XX : Scheme.{u}} {π : XX.IdealSheafData} (ch : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.NodeChartCover.{u} p XX π)
    (Jd : ∀ k, (ch.E k).EE.IdealSheafData) (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.IsPairwiseInvariant ch Jd) (Jf : XX.IdealSheafData)
    (hJf : ∀ k, Jf.comap (ch.ι k) = (Jd k).comap (ch.E k).I.subschemeι)
    (hsupp : (Jf.support : Set XX) ⊆ (π.support : Set XX) \ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime XX p)
    (F : Scheme.{u}) (A B : F ⟶ XX) (hA : Etale A) (hB : Etale B) (hπ : π.comap A = π.comap B)
    (x : F) (hx : A x ∈ (Jf.support : Set XX)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal (Jf.comap A) x = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal (Jf.comap B) x := by
  have := hA
  have := hB
  obtain ⟨hAZ, hAv⟩ := hsupp hx
  have hBZ : B x ∈ (π.support : Set XX) := by
    have e1 : x ∈ ((π.comap A).support : Set F) ↔ x ∈ ((π.comap B).support : Set F) := by rw [hπ]
    simpa [Scheme.IdealSheafData.support_comap] using
      e1.1 (by simpa [Scheme.IdealSheafData.support_comap] using hAZ)
  have hBv : B x ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime XX p := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.mem_vertical_locus_iff_of_flat B p x, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.mem_vertical_locus_iff_of_flat A p x]
    exact hAv
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (ch.cover ⟨hAZ, hAv⟩)
  obtain ⟨l, hl⟩ := Set.mem_iUnion.1 (ch.cover ⟨hBZ, hBv⟩)
  obtain ⟨F0, g, a0, b0, hg, hgq, ha0, hb0, hga, hgb, hcov⟩ := ch.etale_refinement k l F A B hA hB
  obtain ⟨y, rfl⟩ := hcov ⟨hk, hl⟩
  have := hg
  have hπ0 : π.comap (a0 ≫ ch.ι k) = π.comap (b0 ≫ ch.ι l) := by
    rw [hga, hgb, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, hπ]
  have hJ0 := hP k l F0 a0 b0 ha0 hb0 hπ0
  have eA : (Jf.comap A).comap g = (Jd k).comap (a0 ≫ (ch.E k).I.subschemeι) := by
    rw [← Scheme.IdealSheafData.comap_comp, ← hga, Scheme.IdealSheafData.comap_comp, hJf k,
      ← Scheme.IdealSheafData.comap_comp]
  have eB : (Jf.comap B).comap g = (Jd l).comap (b0 ≫ (ch.E l).I.subschemeι) := by
    rw [← Scheme.IdealSheafData.comap_comp, ← hgb, Scheme.IdealSheafData.comap_comp, hJf l,
      ← Scheme.IdealSheafData.comap_comp]
  have e0 : (Jf.comap A).comap g = (Jf.comap B).comap g := by rw [eA, eB, hJ0]
  have e1 := congrArg (fun K : F0.IdealSheafData => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal K y) e0
  have e2 : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal (Jf.comap A) (g y)).map (g.stalkMap y).hom) =
      ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal (Jf.comap B) (g y)).map (g.stalkMap y).hom) := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal_comap, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal_comap]
    exact e1
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleInvariantGluing.map_stalkMap_injective_of_flat g y e2

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.etale_invariant_of_pairwise_invariant (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.EtaleInvariantOfPairwiseInvariant.{u} p := by
  intro XX π ch Jd hP Jf hJf hsupp F A B hA hB hπ
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.ext_of_stalkIdeal_eq
  intro x
  by_cases hAx : A x ∈ (Jf.support : Set XX)
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleInvariantGluing.stalkIdeal_comap_eq_of_mem_support ch Jd hP Jf hJf hsupp F A B hA hB hπ x hAx
  by_cases hBx : B x ∈ (Jf.support : Set XX)
  · exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleInvariantGluing.stalkIdeal_comap_eq_of_mem_support ch Jd hP Jf hJf hsupp F B A hB hA hπ.symm x hBx).symm
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleInvariantGluing.stalkIdeal_eq_top_of_not_mem_support _ x
      (by simpa [Scheme.IdealSheafData.support_comap] using hAx),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleInvariantGluing.stalkIdeal_eq_top_of_not_mem_support _ x
      (by simpa [Scheme.IdealSheafData.support_comap] using hBx)]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleInvariantGluing.EtaleInvariantGluing
