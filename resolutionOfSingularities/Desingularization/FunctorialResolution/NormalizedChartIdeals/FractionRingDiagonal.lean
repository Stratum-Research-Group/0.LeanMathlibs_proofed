import Desingularization.FunctorialResolution.NormalizedChartIdeals.Idempotents
import Desingularization.FunctorialResolution.NormalizedChartConditions
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.NormalizedBlowupChartMembership
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open Polynomial

universe u

namespace Desingularization.FunctorialResolution.NormalizedChartIdeals

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.ChainConstruction

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [IsLocalization (nonZeroDivisors A) K]

theorem isUnit_algebraMap_of_mem_nonZeroDivisors {b : A} (hb : b ∈ nonZeroDivisors A) : IsUnit (algebraMap A K b) :=
  IsLocalization.map_units K (⟨b, hb⟩ : nonZeroDivisors A)

theorem toFractionRing_algebraMap {b : A} (hb : b ∈ nonZeroDivisors A) (a : K) :
    awayToFraction (K := K) b hb (algebraMap K (Localization.Away (algebraMap A K b)) a) = a :=
  IsLocalization.Away.lift_eq _ _ a

theorem toFractionRing_invSelf {b : A} (hb : b ∈ nonZeroDivisors A) :
    awayToFraction (K := K) b hb (IsLocalization.Away.invSelf (algebraMap A K b)) = Ring.inverse (algebraMap A K b) := by
  have h1 := congrArg (awayToFraction (K := K) b hb)
    (IsLocalization.Away.mul_invSelf (S := Localization.Away (algebraMap A K b)) (algebraMap A K b))
  rw [map_mul, map_one, _root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.toFractionRing_algebraMap] at h1
  have h2 := Ring.mul_inverse_cancel _ (isUnit_algebraMap_of_mem_nonZeroDivisors (K := K) hb)
  set x := awayToFraction (K := K) b hb (IsLocalization.Away.invSelf (algebraMap A K b))
  set y := Ring.inverse (algebraMap A K b)
  linear_combination y * h1 - x * h2

theorem algebraMap_inverse_eq_invSelf {b : A} (hb : b ∈ nonZeroDivisors A) :
    algebraMap K (Localization.Away (algebraMap A K b)) (Ring.inverse (algebraMap A K b)) =
      IsLocalization.Away.invSelf (algebraMap A K b) := by
  have h1 := congrArg (algebraMap K (Localization.Away (algebraMap A K b)))
    (Ring.mul_inverse_cancel _ (isUnit_algebraMap_of_mem_nonZeroDivisors (K := K) hb))
  rw [map_mul, map_one] at h1
  have h2 := IsLocalization.Away.mul_invSelf (S := Localization.Away (algebraMap A K b)) (algebraMap A K b)
  set x := algebraMap K (Localization.Away (algebraMap A K b)) (Ring.inverse (algebraMap A K b))
  set y : Localization.Away (algebraMap A K b) := IsLocalization.Away.invSelf (algebraMap A K b)
  linear_combination y * h1 - x * h2

theorem toFractionRing_algebraMap_mul_invSelf_pow {b : A} (hb : b ∈ nonZeroDivisors A) (a : K) (j : ℕ) :
    awayToFraction (K := K) b hb (algebraMap K (Localization.Away (algebraMap A K b)) a *
      IsLocalization.Away.invSelf (algebraMap A K b) ^ j) = a * Ring.inverse (algebraMap A K b) ^ j := by
  rw [map_mul, map_pow, _root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.toFractionRing_algebraMap, _root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.toFractionRing_invSelf]

theorem algebraMap_toFractionRing {b : A} (hb : b ∈ nonZeroDivisors A) (y : Localization.Away (algebraMap A K b)) :
    algebraMap K (Localization.Away (algebraMap A K b)) (awayToFraction (K := K) b hb y) = y := by
  have : (algebraMap K (Localization.Away (algebraMap A K b))).comp (awayToFraction (K := K) b hb) = RingHom.id _ :=
    IsLocalization.ringHom_ext (Submonoid.powers (algebraMap A K b)) (RingHom.ext fun a => by
      simp only [RingHom.comp_apply, _root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.toFractionRing_algebraMap, RingHom.id_apply])
  exact congrArg (fun φ : Localization.Away (algebraMap A K b) →+* _ => φ y) this

noncomputable def toFractionRingAlgHom {b : A} (hb : b ∈ nonZeroDivisors A) : Localization.Away (algebraMap A K b) →ₐ[A] K :=
  { awayToFraction (K := K) b hb with
    commutes' := fun a => by
      show awayToFraction (K := K) b hb (algebraMap A _ a) = algebraMap A K a
      rw [IsScalarTower.algebraMap_apply A K (Localization.Away (algebraMap A K b)), _root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.toFractionRing_algebraMap] }

end

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [IsLocalization (nonZeroDivisors A) K]

theorem toFractionRingAlgHom_apply {b : A} (hb : b ∈ nonZeroDivisors A) (y : Localization.Away (algebraMap A K b)) :
    _root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.toFractionRingAlgHom (K := K) hb y = awayToFraction (K := K) b hb y := rfl

theorem mem_blowupChartAlgebra_iff {mc : ℕ} (cc : Fin mc → A) (𝔟 : Ideal A) (h𝔟 : Ideal.span (Set.range cc) = 𝔟) {b : A}
    (hb : b ∈ nonZeroDivisors A) (z : K) :
    z ∈ centerChart (K := K) cc b ↔ algebraMap K (Localization.Away (algebraMap A K b)) z ∈ _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔟 b := by
  set L := Localization.Away (algebraMap A K b)
  let ιA : K →ₐ[A] L := IsScalarTower.toAlgHom A K L
  set S : Subalgebra A K := Algebra.adjoin A (Set.range (algebraMap A K) ∪
    (fun n => n * Ring.inverse (algebraMap A K b)) '' Set.range (algebraMap A K ∘ cc)) with hS
  set S' : Subalgebra A L := Algebra.adjoin A
    {x | ∃ g ∈ 𝔟, x = algebraMap A L g * IsLocalization.Away.invSelf (algebraMap A K b)} with hS'
  have h1 : ∀ s ∈ S, ιA s ∈ S' := by
    intro s hs
    have : S ≤ S'.comap ιA := by
      rw [hS, Algebra.adjoin_le_iff]
      rintro x (⟨a, rfl⟩ | ⟨_, ⟨i, rfl⟩, rfl⟩)
      · exact (S'.comap ιA).algebraMap_mem a
      · show ιA _ ∈ S'
        refine Algebra.subset_adjoin ⟨cc i, h𝔟 ▸ Ideal.subset_span ⟨i, rfl⟩, ?_⟩
        simp only [ιA, IsScalarTower.coe_toAlgHom', Function.comp_apply, map_mul]
        rw [← IsScalarTower.algebraMap_apply]
        exact congrArg (algebraMap A L (cc i) * ·) (algebraMap_inverse_eq_invSelf hb)
    exact this hs
  have h2 : ∀ s ∈ S', _root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.toFractionRingAlgHom (K := K) hb s ∈ S := by
    intro s hs
    have : S' ≤ S.comap (_root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.toFractionRingAlgHom (K := K) hb) := by
      rw [hS', Algebra.adjoin_le_iff]
      rintro x ⟨g, hg, rfl⟩
      show awayToFraction (K := K) b hb _ ∈ S
      rw [IsScalarTower.algebraMap_apply A K L, map_mul, _root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.toFractionRing_algebraMap, _root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.toFractionRing_invSelf]
      rw [← h𝔟] at hg
      induction hg using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        exact Algebra.subset_adjoin (Or.inr ⟨_, ⟨i, rfl⟩, rfl⟩)
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, add_mul]; exact add_mem hx hy
      | smul a x _ hx => rw [smul_eq_mul, map_mul, mul_assoc]; exact mul_mem (S.algebraMap_mem a) hx
    exact this hs
  unfold centerChart _root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart
  rw [Subalgebra.mem_restrictScalars, Subalgebra.mem_restrictScalars, mem_integralClosure_iff,
    mem_integralClosure_iff]
  constructor
  · intro hz
    let φ₀ : S →+* S' := ((ιA.comp S.val).codRestrict S' fun s => h1 s s.2).toRingHom
    exact IsIntegral.map_of_comp_eq φ₀ ιA.toRingHom (RingHom.ext fun s => rfl) hz
  · intro hz
    let φ₀ : S' →+* S := (((_root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.toFractionRingAlgHom (K := K) hb).comp S'.val).codRestrict S fun s => h2 s s.2).toRingHom
    have := IsIntegral.map_of_comp_eq φ₀ (_root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.toFractionRingAlgHom (K := K) hb).toRingHom (RingHom.ext fun s => rfl) hz
    change IsIntegral S (awayToFraction (K := K) b hb (algebraMap K L z)) at this
    rwa [_root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.toFractionRing_algebraMap] at this

theorem mem_diagonal_iff_integralOver_pow {𝔠 IS : Ideal A} {Q : BigradedData A K} (hR : IsReesData Q 𝔠 IS) (j : ℕ) (x : K) :
    x ∈ Q.piece (j, j) ↔ IsIntegralOverIdeal ((𝔠 * (𝔠 * IS)) ^ j) x := by
  rw [Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.mem_reesGradedPiece_iff hR]
  show IsIntegralOverIdeal (𝔠 ^ (j + j) * IS ^ j) x ↔ _
  rw [show (𝔠 * (𝔠 * IS)) ^ j = 𝔠 ^ (j + j) * IS ^ j by ring]

theorem diagonalFractionSet_eq_blowupChartAlgebra {𝔠 IS : Ideal A} {Q : BigradedData A K} (hR : IsReesData Q 𝔠 IS) {mc : ℕ} (cc : Fin mc → A)
    (hspan : Ideal.span (Set.range cc) = 𝔠 * (𝔠 * IS)) {c c' : A} (hc : c ∈ 𝔠) (hc' : c' ∈ 𝔠 * IS)
    (hnz : c * c' ∈ nonZeroDivisors A) : diagonalFractionSet Q c c' = (centerChart (K := K) cc (c * c') : Set K) := by
  ext z
  rw [SetLike.mem_coe, mem_blowupChartAlgebra_iff cc _ hspan hnz, Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.mem_normalizedBlowupChart_iff' _ _ (Ideal.mul_mem_mul hc hc')]
  constructor
  · rintro ⟨j, x, hx, rfl⟩
    exact ⟨j, x, (mem_diagonal_iff_integralOver_pow hR j x).1 hx, by rw [← algebraMap_inverse_eq_invSelf hnz, ← map_pow, ← map_mul]⟩
  · rintro ⟨j, x, hx, hz⟩
    refine ⟨j, x, (mem_diagonal_iff_integralOver_pow hR j x).2 hx, ?_⟩
    rw [← _root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.toFractionRing_algebraMap hnz z, hz, toFractionRing_algebraMap_mul_invSelf_pow]

end

end Desingularization.FunctorialResolution.NormalizedChartIdeals
