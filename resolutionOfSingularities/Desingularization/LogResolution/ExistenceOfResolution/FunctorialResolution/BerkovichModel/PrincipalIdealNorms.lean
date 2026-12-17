import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.ClosedGraphModel
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.IdealNormSums
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.FunctionNormBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.ClosureOfImages
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.PrincipalIdealNorms
open AlgebraicGeometry CategoryTheory

universe u

section

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.lift_mem_globalIdealOfSpec {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (f : Γ(V, ⊤)) {Tl : χ.S} (hT : χ.IsLiftOfSection f Tl) :
    Ideal.Quotient.mk _ Tl ∈
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {f})).comap χ.c) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.comap_global_ideal_eq_map]
  have e : (Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).presheaf.map
      (homOfLE (le_top : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen (χ.S ⧸ Ideal.span {χ.C.equation p})).1 ≤ ⊤)).op = 𝟙 _ := by
    rw [show homOfLE (le_top : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen (χ.S ⧸ Ideal.span {χ.C.equation p})).1 ≤ ⊤) = 𝟙 _ from
      Subsingleton.elim _ _]
    exact (Spec _).presheaf.map_id _
  refine ⟨((Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).presheaf.map
      (homOfLE (le_top : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen (χ.S ⧸ Ideal.span {χ.C.equation p})).1 ≤ ⊤)).op).hom (χ.c.appTop f), ?_, ?_⟩
  · rw [SetLike.mem_coe, Scheme.IdealSheafData.ofIdealTop_ideal]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ (Ideal.subset_span rfl))
  · erw [e, CommRingCat.hom_id, RingHom.id_apply]
    exact hT

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.untilt_ideal_norm_principal (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltIdealNormPrincipal.{u} p := by
  intro V O _ _ _ Vp χ j _ f
  obtain ⟨Tl, hT⟩ := Ideal.Quotient.mk_surjective
    ((Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).hom (χ.c.appTop f))
  have hT' : χ.IsLiftOfSection f Tl := hT.symm
  apply le_antisymm
  · exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.untiltIdealNorm_span_le Vp χ j f hT').trans
      (by exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.untiltNorm_lift_le_functionNorm Vp χ j f hT')
  · have h0 : 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j (Scheme.IdealSheafData.ofIdealTop (Ideal.span {f})) :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.untiltIdealNorm_nonneg _ _ _ _
    have : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j f ≤ (⟨_, h0⟩ : NNReal) := by
      unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm
      refine csSup_le ?_ ?_
      · exact ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j Tl), Tl, hT', rfl⟩
      rintro r ⟨T, hT2, rfl⟩
      show (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j T) : ℝ) ≤ _
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.untiltNorm_le_untiltIdealNorm Vp χ j _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.lift_mem_globalIdealOfSpec χ f hT2)
    exact_mod_cast this

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.PrincipalIdealNorms
