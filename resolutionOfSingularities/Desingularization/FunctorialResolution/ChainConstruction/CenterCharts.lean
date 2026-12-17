import Desingularization.FunctorialResolution.ChainConstruction.AdjoiningInverses
set_option maxHeartbeats 800000

universe u

namespace Desingularization.FunctorialResolution.ChainConstruction

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

theorem adjoin_le_normalizedBlowupSubalgebra (X G : Set K) (g : K) :
    Algebra.adjoin A (X ∪ (fun n => n * Ring.inverse g) '' G) ≤ _root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra (A := A) X G g := by
  intro x hx
  exact (Subalgebra.mem_restrictScalars _).2
    (isIntegral_algebraMap (R := Algebra.adjoin A (X ∪ (fun n => n * Ring.inverse g) '' G)) (A := K)
      (x := ⟨x, hx⟩))

theorem div_mem_centerChart {mc : ℕ} (cc : Fin mc → A) (g : A) {b : A} (hb : b ∈ Ideal.span (Set.range cc)) :
    algebraMap A K b * Ring.inverse (algebraMap A K g) ∈ centerChart (K := K) cc g := by
  apply adjoin_le_normalizedBlowupSubalgebra
  induction hb using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact Algebra.subset_adjoin (Or.inr ⟨_, ⟨j, rfl⟩, rfl⟩)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, add_mul]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [smul_eq_mul, map_mul, mul_assoc]
    exact mul_mem (Algebra.subset_adjoin (Or.inl ⟨a, rfl⟩)) hx

theorem adjoinInverse_centerChart_le {mc : ℕ} (cc : Fin mc → A) {b₁ b₂ : A} (h₁ : b₁ ∈ Ideal.span (Set.range cc))
    (h₂ : b₂ ∈ Ideal.span (Set.range cc)) (u₁ : IsUnit (algebraMap A K b₁)) (u₂ : IsUnit (algebraMap A K b₂)) :
    adjoinInverse (centerChart (K := K) cc b₁) (algebraMap A K b₂ * Ring.inverse (algebraMap A K b₁)) ≤
      adjoinInverse (centerChart (K := K) cc b₂) (algebraMap A K b₁ * Ring.inverse (algebraMap A K b₂)) := by
  obtain ⟨U₁, hU₁⟩ := u₁
  obtain ⟨U₂, hU₂⟩ := u₂
  set RHS := adjoinInverse (centerChart (K := K) cc b₂) (algebraMap A K b₁ * Ring.inverse (algebraMap A K b₂)) with hRHS
  have hu' : algebraMap A K b₁ * Ring.inverse (algebraMap A K b₂) ∈ centerChart (K := K) cc b₂ :=
    div_mem_centerChart cc b₂ h₁
  have hunit' : IsUnit (algebraMap A K b₁ * Ring.inverse (algebraMap A K b₂)) := by
    rw [← hU₁, ← hU₂, Ring.inverse_unit, ← Units.val_mul]; exact Units.isUnit _
  have key : ∀ U V : Kˣ, Ring.inverse ((U : K) * Ring.inverse (V : K)) = (V : K) * Ring.inverse (U : K) := by
    intro U V
    rw [Ring.inverse_unit V, Ring.inverse_unit U, ← Units.val_mul, Ring.inverse_unit, ← Units.val_mul, mul_inv_rev,
      inv_inv]
  have hinv : Ring.inverse (algebraMap A K b₁ * Ring.inverse (algebraMap A K b₂)) =
      algebraMap A K b₂ * Ring.inverse (algebraMap A K b₁) := by
    rw [← hU₁, ← hU₂]; exact key U₁ U₂
  have hinv' : Ring.inverse (algebraMap A K b₂ * Ring.inverse (algebraMap A K b₁)) =
      algebraMap A K b₁ * Ring.inverse (algebraMap A K b₂) := by
    rw [← hU₁, ← hU₂]; exact key U₂ U₁
  have huR : algebraMap A K b₂ * Ring.inverse (algebraMap A K b₁) ∈ RHS := by
    rw [← hinv]; exact inverse_mem_adjoinInverse _ _
  have hXR : centerChart (K := K) cc b₂ ≤ RHS := le_adjoinInverse _ _
  have hS : Algebra.adjoin A (Set.range (algebraMap A K) ∪
      (fun n => n * Ring.inverse (algebraMap A K b₁)) '' Set.range (algebraMap A K ∘ cc)) ≤ RHS := by
    rw [Algebra.adjoin_le_iff]
    rintro x (⟨a, rfl⟩ | ⟨_, ⟨j, rfl⟩, rfl⟩)
    · exact RHS.algebraMap_mem a
    · have : (algebraMap A K ∘ cc) j * Ring.inverse (algebraMap A K b₁) =
          (algebraMap A K (cc j) * Ring.inverse (algebraMap A K b₂)) *
            (algebraMap A K b₂ * Ring.inverse (algebraMap A K b₁)) := by
        simp only [Function.comp_apply]
        rw [← hU₁, ← hU₂, Ring.inverse_unit, Ring.inverse_unit]
        rw [mul_assoc, ← mul_assoc (↑U₂⁻¹ : K), Units.inv_mul, one_mul]
      show _ * _ ∈ RHS
      rw [this]
      exact mul_mem (hXR (div_mem_centerChart cc b₂ (Ideal.subset_span ⟨j, rfl⟩))) huR
  have hXK1 : centerChart (K := K) cc b₁ ≤ RHS := by
    intro x hx
    have hint : IsIntegral _ x := (Subalgebra.mem_restrictScalars _).1 hx
    exact isIntegrallyClosedSubalgebra_adjoinInverse (isIntegrallyClosedSubalgebra_normalizedBlowupSubalgebra _ _ _) hu' hunit' x (isIntegral_of_le hS hint)
  show Algebra.adjoin A _ ≤ RHS
  rw [Algebra.adjoin_le_iff]
  rintro x (hx | hx)
  · exact hXK1 hx
  · rw [Set.mem_singleton_iff] at hx
    rw [hx, hinv']
    exact hXR hu'

theorem adjoinInverse_centerChart_eq {mc : ℕ} (cc : Fin mc → A) {b₁ b₂ : A} (h₁ : b₁ ∈ Ideal.span (Set.range cc))
    (h₂ : b₂ ∈ Ideal.span (Set.range cc)) (u₁ : IsUnit (algebraMap A K b₁)) (u₂ : IsUnit (algebraMap A K b₂)) :
    adjoinInverse (centerChart (K := K) cc b₁) (algebraMap A K b₂ * Ring.inverse (algebraMap A K b₁)) =
      adjoinInverse (centerChart (K := K) cc b₂) (algebraMap A K b₁ * Ring.inverse (algebraMap A K b₂)) :=
  le_antisymm (adjoinInverse_centerChart_le cc h₁ h₂ u₁ u₂) (adjoinInverse_centerChart_le cc h₂ h₁ u₂ u₁)

end Desingularization.FunctorialResolution.ChainConstruction
