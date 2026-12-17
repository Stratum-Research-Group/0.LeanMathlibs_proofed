import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeterminationConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.HomDetermination
open AlgebraicGeometry CategoryTheory

universe u

section

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.mem_basicOpen_of_ne_top {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} {W : Scheme.{u}} (ρ : W ⟶ E.EE) (φ : W.IdealSheafData → ENNReal) (w : W)
    (hw : ∀ K : W.IdealSheafData, φ K = ⊤ ↔ w ∈ K.support) (hT : φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.radiusIdeal E).comap ρ) ≠ ⊤) :
    ρ w ∈ E.EE.basicOpen E.boundaryFunction := by
  have h1 : w ∉ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.radiusIdeal E).comap ρ).support := fun h => hT ((hw _).mpr h)
  rw [Scheme.IdealSheafData.support_comap] at h1
  have h2 : ρ w ∉ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.radiusIdeal E).support := h1
  have e : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.radiusIdeal E).support : Set E.EE) = (E.EE.basicOpen E.boundaryFunction : Set E.EE)ᶜ := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.radiusIdeal, Scheme.IdealSheafData.coe_support_ofIdealTop, Scheme.zeroLocus_span,
      Scheme.zeroLocus_singleton]
  by_contra h3
  apply h2
  show ρ w ∈ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.radiusIdeal E).support : Set E.EE)
  rw [e]
  exact h3

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.eq_of_mem_support_iff {X : Scheme.{u}} {x y : X}
    (h : ∀ J : X.IdealSheafData, x ∈ J.support ↔ y ∈ J.support) : x = y := by
  have key : ∀ a b : X, (∀ J : X.IdealSheafData, a ∈ J.support ↔ b ∈ J.support) → a ⤳ b := by
    intro a b hab
    let Z : TopologicalSpace.Closeds X := ⟨closure {a}, isClosed_closure⟩
    have hZ : ((Scheme.IdealSheafData.vanishingIdeal Z).support : Set X) = closure {a} := by
      rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]; rfl
    have ha : a ∈ (Scheme.IdealSheafData.vanishingIdeal Z).support := by
      show a ∈ ((Scheme.IdealSheafData.vanishingIdeal Z).support : Set X)
      rw [hZ]; exact subset_closure rfl
    have hb := (hab _).mp ha
    rw [specializes_iff_mem_closure]
    have : b ∈ ((Scheme.IdealSheafData.vanishingIdeal Z).support : Set X) := hb
    rwa [hZ] at this
  exact ((key x y h).antisymm (key y x fun J => (h J).symm)).eq

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.le_apply_bot {W : Scheme.{u}} {φ : W.IdealSheafData → ENNReal} (hφ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.IsTropicalHom φ) (J : W.IdealSheafData) :
    φ J ≤ φ ⊥ := by
  have := hφ.1 ⊥ J
  rw [bot_sup_eq] at this
  rw [this]; exact min_le_left _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.eq_zero_of_bot_ne_top {W : Scheme.{u}} {φ : W.IdealSheafData → ENNReal} (hφ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.IsTropicalHom φ) (h : φ ⊥ ≠ ⊤)
    (J : W.IdealSheafData) : φ J = 0 := by
  have h2 : φ ⊥ + φ ⊥ ≤ φ ⊥ := by rw [← hφ.2]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.le_apply_bot hφ _
  have h0 : φ ⊥ = 0 := by
    by_contra hne
    have : φ ⊥ < φ ⊥ + φ ⊥ := ENNReal.lt_add_right h hne
    exact absurd h2 (not_le.mpr this)
  exact le_antisymm ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.le_apply_bot hφ J).trans h0.le) zero_le

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.hom_determined_of_point_and_same_point {p : ℕ} [Fact p.Prime] (h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPointExists.{u} p) (h3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPointDetermines.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalHomDeterminedByBase.{u} p := by
  intro E W ρ hρ φ φ' hφ hφ' hT hc
  have hT' : φ' ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.radiusIdeal E).comap ρ) ≠ ⊤ := by rw [← hc]; exact hT
  have hbot : φ ⊥ = φ' ⊥ := by
    have := hc ⊥
    rwa [Scheme.IdealSheafData.comap_bot] at this
  by_cases hb : φ ⊥ = ⊤
  swap
  · have hb' : φ' ⊥ ≠ ⊤ := hbot ▸ hb
    funext J
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.eq_zero_of_bot_ne_top hφ hb J, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.eq_zero_of_bot_ne_top hφ' hb' J]
  have hb' : φ' ⊥ = ⊤ := hbot ▸ hb
  obtain ⟨w, hw⟩ := h1 E W ρ hρ φ hφ hT hb
  obtain ⟨w', hw'⟩ := h1 E W ρ hρ φ' hφ' hT' hb'
  have hD := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.mem_basicOpen_of_ne_top ρ φ w hw hT
  have hD' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.mem_basicOpen_of_ne_top ρ φ' w' hw' hT'
  have himg : ρ w = ρ w' := by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.eq_of_mem_support_iff
    intro J
    have a1 := hw (J.comap ρ)
    have a2 := hw' (J.comap ρ)
    rw [Scheme.IdealSheafData.support_comap] at a1 a2
    change _ ↔ w ∈ ρ ⁻¹' (J.support : Set E.EE) at a1
    change _ ↔ w' ∈ ρ ⁻¹' (J.support : Set E.EE) at a2
    rw [Set.mem_preimage] at a1 a2
    rw [hc] at a1
    exact a1.symm.trans a2
  have hww : w = w' := by
    have := hρ.2
    have hinj := (ρ ∣_ E.EE.basicOpen E.boundaryFunction).injective
    have := @hinj (⟨w, hD⟩ : ρ ⁻¹ᵁ E.EE.basicOpen E.boundaryFunction) (⟨w', hD'⟩ : ρ ⁻¹ᵁ E.EE.basicOpen E.boundaryFunction) (Subtype.ext
      ((morphismRestrict_base_coe ρ (E.EE.basicOpen E.boundaryFunction) ⟨w, hD⟩).trans
        (himg.trans (morphismRestrict_base_coe ρ (E.EE.basicOpen E.boundaryFunction) ⟨w', hD'⟩).symm)))
    exact congrArg Subtype.val this
  subst hww
  exact h3 E W ρ hρ φ φ' hφ hφ' hc w hD hw hw'

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.HomDetermination
