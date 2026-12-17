import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeterminationConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.AffineLocalization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.IsTropicalFunction.TropicalFunctions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.ResidueFields
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.TropicalValues
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.ResidueEvaluation
open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

section

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalPullback {W Y : Scheme.{u}} (φ : W.IdealSheafData → ENNReal) (ρ : W ⟶ Y) (V : Y.affineOpens)
    (a : Γ(Y, V.1)) : ENNReal :=
  φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.extendIdeal V (Ideal.span {a})).comap ρ)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.residueEval {W Y : Scheme.{u}} (ρ : W ⟶ Y) (w : W) (V : Y.affineOpens) (hxV : ρ w ∈ V.1) :
    Γ(Y, V.1) →+* W.residueField w :=
  (ρ.residueFieldMap w).hom.comp (Y.evaluation V.1 (ρ w) hxV).hom

section
variable {W Y : Scheme.{u}} [IsNoetherian W] [QuasiSeparatedSpace Y] (ρ : W ⟶ Y) {φ : W.IdealSheafData → ENNReal}
  (hφ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.IsTropicalHom φ) {c w : W} (hc : ∀ K : W.IdealSheafData, φ K ≠ 0 ↔ c ∈ K.support)
  (hw : ∀ K : W.IdealSheafData, φ K = ⊤ ↔ w ∈ K.support)
  (V : Y.affineOpens) (U : W.affineOpens) (hUV : U.1 ≤ ρ ⁻¹ᵁ V.1) (hcU : c ∈ U.1) (hwU : w ∈ U.1)

include hφ hc hcU in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalPullback_eq (a : Γ(Y, V.1)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalPullback φ ρ V a = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue φ U (ρ.appLE V.1 U.1 hUV a) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalPullback _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropical_eq_of_ideal_eq hφ hc U hcU
  rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE _ ρ V U hUV, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.extendIdeal_ideal, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.extendIdeal_ideal, Ideal.map_span,
    Set.image_singleton]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.residueEval_eq (hxV : ρ w ∈ V.1) (a : Γ(Y, V.1)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.residueEval ρ w V hxV a = W.evaluation U.1 w hwU (ρ.appLE V.1 U.1 hUV a) :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.evaluation_appLE ρ w V.1 hxV U.1 hUV hwU a).symm

include hφ hc hw hUV hcU hwU in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.isTropicalFunction_tropicalPullback (hxV : ρ w ∈ V.1) (hsurj : Function.Surjective (ρ.residueFieldMap w).hom) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.IsTropicalFunction (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.residueEval ρ w V hxV) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalPullback φ ρ V) where
  map_mul a b := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalPullback_eq ρ hφ hc V U hUV hcU, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalPullback_eq ρ hφ hc V U hUV hcU, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalPullback_eq ρ hφ hc V U hUV hcU, map_mul,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue_mul hφ hc U hcU]
  min_le_map_add a b := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalPullback_eq ρ hφ hc V U hUV hcU, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalPullback_eq ρ hφ hc V U hUV hcU, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalPullback_eq ρ hφ hc V U hUV hcU, map_add]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.min_le_tropicalValue_add hφ hc U hcU _ _
  map_one := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalPullback_eq ρ hφ hc V U hUV hcU, map_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue_one hφ hc U hcU]
  eq_top_iff a := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalPullback_eq ρ hφ hc V U hUV hcU, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue_eq_top_iff hw U hwU, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.residueEval_eq ρ V U hUV hwU hxV,
      Scheme.evaluation_eq_zero_iff_notMem_basicOpen]
  exists_mul_eq z := by
    obtain ⟨a, b, hb, h⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.exists_fraction_residueField ρ w hsurj V hxV z
    refine ⟨a, b, ?_, h⟩
    show (ρ.residueFieldMap w).hom ((Y.evaluation V.1 (ρ w) hxV).hom b) ≠ 0
    rw [map_ne_zero]
    exact (Scheme.evaluation_ne_zero_iff_mem_basicOpen _ _ _ _).mpr hb

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.ennreal_eq_zero_of_add_eq_self {x y : ENNReal} (hy : y ≠ ⊤) (h : x + y = y) : x = 0 := by
  have : x + y ≤ 0 + y := by rw [h, zero_add]
  exact le_antisymm ((ENNReal.add_le_add_iff_right hy).mp this) bot_le

include hφ hc hw hcU in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue_add_tropicalPullback (s : Γ(W, U.1)) (a b : Γ(Y, V.1))
    (h : W.evaluation U.1 w hwU s * W.evaluation U.1 w hwU (ρ.appLE V.1 U.1 hUV b) =
        W.evaluation U.1 w hwU (ρ.appLE V.1 U.1 hUV a)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue φ U s + _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalPullback φ ρ V b = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalPullback φ ρ V a := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalPullback_eq ρ hφ hc V U hUV hcU, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalPullback_eq ρ hφ hc V U hUV hcU, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue_mul hφ hc U hcU]
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue_eq_of_sub hφ hc hw U hcU hwU
  rw [← Scheme.evaluation_eq_zero_iff_notMem_basicOpen _ _ hwU, map_sub, map_mul, h, sub_self]

include hφ hc hw hUV hcU hwU in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.evaluation_mem_valuationSubring (hxV : ρ w ∈ V.1) (hsurj : Function.Surjective (ρ.residueFieldMap w).hom) {T : Γ(Y, V.1) → ENNReal}
    (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.IsTropicalFunction (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.residueEval ρ w V hxV) T) (hTeq : ∀ a, T a = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalPullback φ ρ V a) (s : Γ(W, U.1)) :
    ∃ h : W.evaluation U.1 w hwU s ∈ hT.valuationSubring, (IsUnit (⟨_, h⟩ : hT.valuationSubring) ↔ c ∈ W.basicOpen s) := by
  obtain ⟨a, b, hb, h⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.exists_fraction_evaluation ρ w hsurj V hxV U.1 hUV hwU s
  have h' : W.evaluation U.1 w hwU s * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.residueEval ρ w V hxV b = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.residueEval ρ w V hxV a := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.residueEval_eq ρ V U hUV hwU hxV, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.residueEval_eq ρ V U hUV hwU hxV]; exact h
  have hb' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.residueEval ρ w V hxV b ≠ 0 := by
    show (ρ.residueFieldMap w).hom ((Y.evaluation V.1 (ρ w) hxV).hom b) ≠ 0
    rw [map_ne_zero]
    exact (Scheme.evaluation_ne_zero_iff_mem_basicOpen _ _ _ _).mpr hb
  have hrel : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue φ U s + T b = T a := by
    rw [hTeq, hTeq]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue_add_tropicalPullback ρ hφ hc hw V U hUV hcU hwU s a b h
  have hbt : T b ≠ ⊤ := hT.ne_top_of_map_ne_zero hb'
  have hmem : W.evaluation U.1 w hwU s ∈ hT.valuationSubring :=
    (hT.mem_valuationSubring_iff hb' h').mpr (by rw [← hrel]; exact le_add_self)
  refine ⟨hmem, ?_⟩
  rw [hT.isUnit_iff hb' h' hmem, ← hrel]
  constructor
  · intro he
    have h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue φ U s = 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.ennreal_eq_zero_of_add_eq_self hbt he
    by_contra hcs
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue_ne_zero_iff hc U hcU s).mpr hcs h0
  · intro hcs
    have h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue φ U s = 0 := by
      by_contra hne
      exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue_ne_zero_iff hc U hcU s).mp hne hcs
    rw [h0, zero_add]

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.ResidueEvaluation
