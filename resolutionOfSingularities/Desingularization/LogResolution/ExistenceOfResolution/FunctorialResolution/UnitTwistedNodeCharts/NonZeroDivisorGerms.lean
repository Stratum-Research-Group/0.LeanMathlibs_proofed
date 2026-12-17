import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.FlatNonZeroDivisors
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.RegularStalksAndZeroLoci
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.NodeChartCover.NodeChartCovers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.IdealComap
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.ClosedSubschemeStalkMap
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.DerivativeIdeal.IdealSheafOrder
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.NonZeroDivisorGerms
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

open scoped nonZeroDivisors

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.germ_subscheme_mem_nonZeroDivisors {X : Scheme.{u}} (I : X.IdealSheafData) (T : Γ(X, ⊤))
    (H : ∀ (U : X.affineOpens) (g : Γ(X, U.1)), X.presheaf.map (homOfLE le_top).op T * g ∈ I.ideal U →
      g ∈ I.ideal U)
    (z : I.subscheme) :
    (I.subscheme.presheaf.germ ⊤ z trivial).hom (I.subschemeι.appTop T) ∈ (I.subscheme.presheaf.stalk z)⁰ := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.germ_pullback_global_section]
  obtain ⟨V, hzV⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.exists_affineOpen_mem (I.subschemeι z)
  have hker : RingHom.ker (I.subschemeι.stalkMap z).hom = _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal I (I.subschemeι z) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StalkMapKernel.ker_subschemeι_stalkMap_eq_map_germ I z V hzV, _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal_eq_map_germ I _ V hzV]
  rw [mem_nonZeroDivisors_iff_left]
  intro s hs
  obtain ⟨s', rfl⟩ := I.subschemeι.stalkMap_surjective z s
  rw [← map_mul] at hs
  have h1 : (X.presheaf.germ ⊤ (I.subschemeι z) trivial).hom T * s' ∈
      _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal I (I.subschemeι z) := by
    rw [← hker]
    exact hs
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.mem_stalkIdeal_of_mul_nonZeroDivisor I T H _ s' h1
  rw [← hker] at h2
  exact h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.germ_app_top_mem_nonZeroDivisors_of_flat {F Y : Scheme.{u}} (b : F ⟶ Y) [Flat b] (t : Γ(Y, ⊤))
    (ht : ∀ z : Y, (Y.presheaf.germ ⊤ z trivial).hom t ∈ (Y.presheaf.stalk z)⁰) (x : F) :
    (F.presheaf.germ ⊤ x trivial).hom (b.appTop t) ∈ (F.presheaf.stalk x)⁰ := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.germ_pullback_global_section]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.map_mem_nonZeroDivisors_of_flat _ (Flat.stalkMap b x) (ht (b x))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.eq_zero_of_restrict_mul_nonZeroDivisor_germs {F : Scheme.{u}} (y : Γ(F, ⊤))
    (hy : ∀ x : F, (F.presheaf.germ ⊤ x trivial).hom y ∈ (F.presheaf.stalk x)⁰) (W : F.Opens) (g : Γ(F, W))
    (hg : (F.presheaf.map (homOfLE le_top : W ⟶ ⊤).op).hom y * g = 0) : g = 0 := by
  apply TopCat.Presheaf.section_ext F.sheaf W g 0
  intro x hx
  have h1 := congrArg (F.presheaf.germ W x hx).hom hg
  rw [map_mul, map_zero] at h1
  have h2 : (F.presheaf.germ W x hx).hom ((F.presheaf.map (homOfLE le_top : W ⟶ ⊤).op).hom y) =
      (F.presheaf.germ ⊤ x trivial).hom y := TopCat.Presheaf.germ_res_apply _ _ _ _ _
  rw [h2] at h1
  rw [map_zero]
  exact (mem_nonZeroDivisors_iff_left.mp (hy x)) _ h1

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.NonZeroDivisorGerms
