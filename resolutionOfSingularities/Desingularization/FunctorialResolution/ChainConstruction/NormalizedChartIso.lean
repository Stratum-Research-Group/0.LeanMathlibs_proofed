import Desingularization.FunctorialResolution.ChainConstruction.RegularChartConditions
import Desingularization.FunctorialResolution.ChainConstruction.SubalgebraLocalization.IntegralTransport
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.ChainConstruction

open Desingularization.Functorial Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution

noncomputable section

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [IsLocalization (nonZeroDivisors A) K]

theorem toFractions_invSelf (x : A) (hx : x ∈ nonZeroDivisors A) :
    awayToFraction (K := K) x hx (IsLocalization.Away.invSelf (algebraMap A K x)) = Ring.inverse (algebraMap A K x) := by
  have hK : ∀ w : K, awayToFraction (K := K) x hx (algebraMap K (Localization.Away (algebraMap A K x)) w) = w :=
    fun w => IsLocalization.lift_eq _ _
  have hu : IsUnit (algebraMap A K x) := IsLocalization.map_units K ⟨x, hx⟩
  have h1 : algebraMap A K x * awayToFraction x hx (IsLocalization.Away.invSelf (algebraMap A K x)) = 1 := by
    have h0 := congrArg (· * awayToFraction x hx (IsLocalization.Away.invSelf (algebraMap A K x))) (hK (algebraMap A K x))
    rw [← h0, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  calc awayToFraction x hx (IsLocalization.Away.invSelf (algebraMap A K x))
      = (Ring.inverse (algebraMap A K x) * algebraMap A K x) * awayToFraction x hx (IsLocalization.Away.invSelf _) := by
        rw [Ring.inverse_mul_cancel _ hu, one_mul]
    _ = _ := by rw [mul_assoc, h1, mul_one]

theorem toFractions_bijective (x : A) (hx : x ∈ nonZeroDivisors A) : Function.Bijective (awayToFraction (K := K) x hx) := by
  have hK : ∀ w : K, awayToFraction (K := K) x hx (algebraMap K (Localization.Away (algebraMap A K x)) w) = w :=
    fun w => IsLocalization.lift_eq _ _
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨⟨y, m⟩, hm⟩ := IsLocalization.surj (Submonoid.powers (algebraMap A K x)) z
    have e := congrArg (awayToFraction x hx) hm
    rw [map_mul, hz, zero_mul, hK] at e
    rw [← e, map_zero] at hm
    exact (IsLocalization.map_units _ m).mul_left_eq_zero.1 hm
  · intro w
    exact ⟨algebraMap K _ w, hK w⟩

theorem exists_normalizedChart_iso {mc : ℕ} (cc : Fin mc → A) (𝔟 : Ideal A) (hspan : Ideal.span (Set.range cc) = 𝔟) (x : A)
    (hx : x ∈ nonZeroDivisors A) :
    ∃ φ₀ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔟 x ≃+* centerChart (K := K) cc x,
      ∀ y, ((φ₀ y : centerChart (K := K) cc x) : K) = awayToFraction x hx (y : Localization.Away (algebraMap A K x)) := by
  classical
  have hA : ∀ a : A, awayToFraction (K := K) x hx (algebraMap A (Localization.Away (algebraMap A K x)) a)
      = algebraMap A K a := by
    intro a
    rw [IsScalarTower.algebraMap_apply A K (Localization.Away (algebraMap A K x))]
    exact IsLocalization.lift_eq _ _
  set E : Localization.Away (algebraMap A K x) ≃+* K := RingEquiv.ofBijective (awayToFraction x hx) (toFractions_bijective x hx) with hE
  have hEa : ∀ z, E z = awayToFraction x hx z := fun _ => rfl
  set C := Algebra.adjoin A {z | ∃ g ∈ 𝔟, z = algebraMap A (Localization.Away (algebraMap A K x)) g *
    IsLocalization.Away.invSelf (algebraMap A K x)} with hC
  set D := Algebra.adjoin A (Set.range (algebraMap A K) ∪
    (fun n => n * Ring.inverse (algebraMap A K x)) '' Set.range (algebraMap A K ∘ cc)) with hD
  have hgen : ∀ g ∈ 𝔟, algebraMap A K g * Ring.inverse (algebraMap A K x) ∈ D := by
    intro g hg
    rw [← hspan] at hg
    induction hg using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact Algebra.subset_adjoin (Or.inr ⟨_, ⟨i, rfl⟩, rfl⟩)
    | zero => simp
    | add y z _ _ hy hz => rw [map_add, add_mul]; exact add_mem hy hz
    | smul a y _ hy =>
      rw [smul_eq_mul, map_mul, mul_assoc]
      exact mul_mem (Subalgebra.algebraMap_mem _ a) hy
  have hCD : ∀ z ∈ C, E z ∈ D := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨g, hg, rfl⟩ := hy
      rw [hEa, map_mul, hA, toFractions_invSelf]
      exact hgen g hg
    | algebraMap r => rw [hEa, hA]; exact Subalgebra.algebraMap_mem _ r
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | mul y z _ _ hy hz => rw [map_mul]; exact mul_mem hy hz
  have hDC : ∀ w ∈ D, ∃ z ∈ C, E z = w := by
    intro w hw
    induction hw using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with ⟨a, rfl⟩ | ⟨_, ⟨i, rfl⟩, rfl⟩
      · exact ⟨_, Subalgebra.algebraMap_mem C a, by rw [hEa, hA]⟩
      · refine ⟨_, Algebra.subset_adjoin ⟨cc i, hspan ▸ Ideal.subset_span ⟨i, rfl⟩, rfl⟩, ?_⟩
        rw [hEa, map_mul, hA, toFractions_invSelf]; rfl
    | algebraMap r => exact ⟨_, Subalgebra.algebraMap_mem C r, by rw [hEa, hA]⟩
    | add y z _ _ hy hz =>
      obtain ⟨z₁, hz₁, rfl⟩ := hy
      obtain ⟨z₂, hz₂, rfl⟩ := hz
      exact ⟨z₁ + z₂, add_mem hz₁ hz₂, map_add _ _ _⟩
    | mul y z _ _ hy hz =>
      obtain ⟨z₁, hz₁, rfl⟩ := hy
      obtain ⟨z₂, hz₂, rfl⟩ := hz
      exact ⟨z₁ * z₂, mul_mem hz₁ hz₂, map_mul _ _ _⟩
  have hiff := SubalgebraLocalization.isIntegral_transport C D E hCD hDC
  refine ⟨RingEquiv.ofBijective ((E.toRingHom.comp (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔟 x).val.toRingHom).codRestrict
      (centerChart (K := K) cc x) (fun y => ((hiff y).1 y.2 : IsIntegral D (E y)))) ⟨fun y z h => Subtype.ext
      (E.injective (congrArg Subtype.val h)), fun w => ?_⟩, fun _ => rfl⟩
  refine ⟨⟨E.symm w, ((hiff _).2 (by rw [RingEquiv.apply_symm_apply]; exact w.2) :)⟩, Subtype.ext ?_⟩
  exact E.apply_symm_apply (w : K)

end

theorem exists_equiv_of_eq {A K N : Type u} [CommRing A] [CommRing K] [Algebra A K] [CommRing N]
    {T₁ T₂ : Subalgebra A K} (h : T₁ = T₂) {F : N → K} (H : ∃ ψ : N ≃+* T₁, ∀ z, (ψ z : K) = F z) :
    ∃ ψ : N ≃+* T₂, ∀ z, (ψ z : K) = F z := by
  subst h; exact H

theorem normalized_chart_iso : NormalizedChartIsoFractions.{u} := by
  intro k _ _ _ p _ _ A K _ _ _ _ _ hft hred 𝔠 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d s e hR hD hFF hP mc cc
    hspan hnzd c c' hc hc' hc𝔠 hc'𝔠 hnz ρ hXX g hg hgnz
  obtain ⟨φ₀, hφ₀⟩ := exists_normalizedChart_iso (K := K) cc (𝔠 * (𝔠 * IS)) hspan (c * c') hnz
  have hgu : IsUnit ((φ₀ g : centerChart (K := K) cc (c * c')) : K) := by
    rw [hφ₀]; exact SubalgebraLocalization.isUnit_of_mem_nonZeroDivisors (A := A) hgnz
  obtain ⟨ψ, hψ⟩ := SubalgebraLocalization.exists_normalizedChart_transport (A := A) (centerChart (K := K) cc (c * c')) (SubalgebraLocalization.normalizedBlowup_integrallyClosed _ _ _) φ₀
    (Ideal.comap ρ (weightedFittingIdeal k Q hc hc' s e)) g hgu
  have hT : _root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra (A := A) (centerChart (K := K) cc (c * c') : Set K)
      ((fun y => ((φ₀ y : centerChart (K := K) cc (c * c')) : K)) '' (Ideal.comap ρ (weightedFittingIdeal k Q hc hc' s e) : Set _))
      ((φ₀ g : centerChart (K := K) cc (c * c')) : K) = normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g := by
    simp only [hφ₀]; rfl
  have hlift : IsLocalization.Away.lift (S := Localization.Away g) g
      (g := (centerChart (K := K) cc (c * c')).val.toRingHom.comp φ₀.toRingHom) hgu =
      awayToFractions 𝔠 IS c c' hnz g (SubalgebraLocalization.isUnit_of_mem_nonZeroDivisors (A := A) hgnz) := by
    unfold awayToFractions
    refine IsLocalization.ringHom_ext (Submonoid.powers g) ?_
    ext z
    simp only [RingHom.comp_apply]
    erw [IsLocalization.lift_eq, IsLocalization.lift_eq]
    exact hφ₀ z
  have hψ' : ∀ z, (ψ z : K) = awayToFractions 𝔠 IS c c' hnz g (SubalgebraLocalization.isUnit_of_mem_nonZeroDivisors (A := A) hgnz) (z : Localization.Away g) :=
    fun z => (hψ z).trans (by rw [hlift])
  exact exists_equiv_of_eq hT ⟨ψ, hψ'⟩

end

end Desingularization.FunctorialResolution.ChainConstruction
