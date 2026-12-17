import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.NoetherianNormalCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.IrreducibleAffineOpens
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartNormality.LocalGenerators
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartNormality.isDomain_sections_of_isIrreducible {X : Scheme.{u}} (hd : ∀ x : X, IsDomain (X.presheaf.stalk x)) (W : X.Opens)
    (hW : IsIrreducible (W : Set X)) : IsDomain Γ(X, W) := by
  have : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := fun x => by
    have := hd x
    infer_instance
  have : IsReduced X := isReduced_of_isReduced_stalk X
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober hW.closure isClosed_closure
  have hξW : ξ ∈ W := by
    refine (hξ.mem_open_set_iff W.isOpen).2 ?_
    obtain ⟨y, hy⟩ := hW.nonempty
    exact ⟨y, subset_closure hy, hy⟩
  have hgen : ∀ z ∈ W, ξ ⤳ z := fun z hz => hξ.specializes (subset_closure hz)
  have := hd ξ
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.germ_injective_of_generic hξW hgen).isDomain (X.presheaf.germ W ξ hξW).hom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartNormality.exists_affine_local_generator {X : Scheme.{u}} [IsLocallyNoetherian X] (hd : ∀ x : X, IsDomain (X.presheaf.stalk x))
    (π : X.IdealSheafData) (hπ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor π) (O : X.Opens) (x : X) (hx : x ∈ O) :
    ∃ (U : X.affineOpens) (t : Γ(X, U.1)), x ∈ U.1 ∧ U.1 ≤ O ∧ IsDomain Γ(X, U.1) ∧
      π.ideal U = Ideal.span {t} ∧ t ∈ nonZeroDivisors Γ(X, U.1) := by
  obtain ⟨U', f, hxU', hf, hI⟩ := hπ x
  obtain ⟨Ui, hxUi, hirr⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.exists_irreducible_affineOpen_of_domain_stalk x (hd x)
  obtain ⟨g, hgle, hxg⟩ := U'.2.exists_basicOpen_le (V := Ui.1 ⊓ O) ⟨x, hxUi, hx⟩ hxU'
  refine ⟨X.affineBasicOpen g, algebraMap Γ(X, U'.1) Γ(X, X.basicOpen g) f, hxg,
    hgle.trans inf_le_right, ?_, ?_, ?_⟩
  · apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartNormality.isDomain_sections_of_isIrreducible hd
    refine ⟨⟨x, hxg⟩, hirr.2.open_subset (X.basicOpen g).isOpen ?_⟩
    exact fun y hy => (hgle hy).1
  · rw [← π.map_ideal' (homOfLE (X.basicOpen_le g) : X.basicOpen g ⟶ U'.1).op, hI,
      Ideal.map_span, Set.image_singleton]
    rfl
  · have := U'.2.isLocalization_basicOpen g
    exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers g) Γ(X, X.basicOpen g) hf

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartNormality.LocalGenerators
