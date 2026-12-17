import Desingularization.FunctorialResolution.BlowupChartTransport.ChartPointEquations
import Desingularization.FunctorialResolution.ValuativeIdealBounds.EmbeddingRelation
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.BlowupChartTransport

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.ChainConstruction Desingularization.FunctorialResolution Desingularization.FunctorialResolution.PointLifting Desingularization.FunctorialResolution.ValuativeIdealBounds

noncomputable section

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [IsLocalization (nonZeroDivisors A) K]
  {𝔠 IS : Ideal A} {Q : BigradedData A K} (hR : IsReesData Q 𝔠 IS) {c c' : A}
  (hc : algebraMap A K c ∈ Q.piece (0 + 1, 0)) (hc' : algebraMap A K c' ∈ Q.piece (0, 0 + 1))
  (hc𝔠 : c ∈ 𝔠) (hc'𝔠 : c' ∈ 𝔠 * IS) (hnz : c * c' ∈ nonZeroDivisors A)
  {ρ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c') →+* Q.Chart hc hc'}

def awayNormalized (I : Ideal (Q.Chart hc hc')) (g : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c')) :
    _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.comap ρ I) g →+* _root_.Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g) :=
  ((Localization.awayMap ρ g).comp (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.comap ρ I) g).val.toRingHom).codRestrict _
    (fun y => Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.awayMap_mem_normalizedBlowupChartSubalgebra ρ I g y y.2)

omit [IsLocalization (nonZeroDivisors A) K] in
theorem coe_awayNormalized (I : Ideal (Q.Chart hc hc')) (g : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c'))
    (y : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.comap ρ I) g) :
    ((awayNormalized hc hc' I g y : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g)) : Localization.Away (ρ g)) = Localization.awayMap ρ g y := rfl

theorem chartToFraction_injective (g : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c'))
    (hgu : IsUnit (awayToFraction (c * c') hnz (g : Localization.Away (algebraMap A K (c * c'))))) :
    Function.Injective (awayToFractions 𝔠 IS c c' hnz g hgu) := by
  have key : ∀ {R S P : Type u} [CommRing R] [CommRing S] [CommRing P] [Algebra R S] {x : R}
      [IsLocalization.Away x S] {f : R →+* P} (hf : Function.Injective f) (hx : IsUnit (f x)),
      Function.Injective (IsLocalization.Away.lift x hx : S →+* P) := by
    intro R S P _ _ _ _ x _ f hf hx
    refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers x) z
    unfold IsLocalization.Away.lift at hz
    rw [IsLocalization.lift_mk'] at hz
    have ha : f a = 0 := (Units.mul_left_eq_zero _).mp hz
    have ha' : a = 0 := hf (by rw [ha, map_zero])
    subst ha'
    exact IsLocalization.mk'_zero _
  have hinj : Function.Injective (awayToFraction (K := K) (c * c') hnz) := by
    unfold awayToFraction
    exact key (fun a b h => h) _
  unfold awayToFractions
  exact key (fun a b h => Subtype.ext (hinj h)) _

include hR hc𝔠 hc'𝔠 in
theorem exists_point_over (hXX : IsInvariantChartEmbedding Q 𝔠 IS c c' hc hc' ρ) (I : Ideal (Q.Chart hc hc'))
    (g : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c'))
    (hgu : IsUnit (awayToFraction (c * c') hnz (g : Localization.Away (algebraMap A K (c * c')))))
    {Xg : Subalgebra A K} (φ : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.comap ρ I) g ≃+* Xg)
    (hφ : ∀ y, (φ y : K) = awayToFractions 𝔠 IS c c' hnz g hgu (y : Localization.Away g))
    {κ : Type u} [Field κ] (η : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g) →+* HahnRing κ) (P : Q.FibrePoint (HahnRing κ))
    (hPη : ∀ x, P.eval x = η (algebraMap (Q.Chart hc hc') _ (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') x)))
    (hg0 : η (algebraMap (Q.Chart hc hc') _ (ρ g)) ≠ 0) :
    PointLiesOver P ((η.comp (awayNormalized hc hc' I g)).comp (φ.symm : Xg →+* _)) := by
  refine ⟨fun f ν xa xb ha hb hf _ => ?_, fun f => ?_⟩
  · have hy : awayToFractions 𝔠 IS c c' hnz g hgu ((φ.symm f : _) : Localization.Away g) * xb = xa := by
      rw [← hφ, RingEquiv.apply_symm_apply]
      exact hf
    have key := chart_point_equation hR hc hc' hc𝔠 hc'𝔠 hnz hXX g hgu _ ha hb hy
    have key' : awayNormalized hc hc' I g (φ.symm f) *
        algebraMap (Q.Chart hc hc') _ (algebraMap Q.bigradedAlgebra _ (Q.generator hb)) =
        algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g))
          (algebraMap Q.bigradedAlgebra _ (Q.generator ha)) := Subtype.ext key
    rw [hPη, hPη, ← key', map_mul]
    rfl
  · obtain ⟨ν, xa, xb, ha, hb, hy, m, w, hw, hgen⟩ :=
      chart_point_equation' hR hc hc' hc𝔠 hc'𝔠 hnz hXX g hgu ((φ.symm f : _) : Localization.Away g)
    refine ⟨ν, xa, xb, ha, hb, ?_, ?_⟩
    · rw [← hy, ← hφ, RingEquiv.apply_symm_apply]
    · rw [hPη, hgen]
      simp only [map_mul, map_pow]
      exact mul_ne_zero (pow_ne_zero _ hg0) ((hw.map _).map _).ne_zero

include hR hc𝔠 hc'𝔠 in
theorem embedding_relation_eq (hXX : IsInvariantChartEmbedding Q 𝔠 IS c c' hc hc' ρ) (I : Ideal (Q.Chart hc hc'))
    (g : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c'))
    (hgu : IsUnit (awayToFraction (c * c') hnz (g : Localization.Away (algebraMap A K (c * c')))))
    (y : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.comap ρ I) g) (r : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g))
    (hr : EmbeddingRelation ((algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g))).comp (algebraMap Q.bigradedAlgebra (Q.Chart hc hc')))
      (awayToFractions 𝔠 IS c c' hnz g hgu (y : Localization.Away g)) r) : r = awayNormalized hc hc' I g y := by
  obtain ⟨ν, xa, xb, ha, hb, hy, m, w, hw, hgen⟩ :=
    chart_point_equation' hR hc hc' hc𝔠 hc'𝔠 hnz hXX g hgu (y : Localization.Away g)
  have h1 := congrArg Subtype.val (hr ν xa xb ha hb hy)
  have h2 := chart_point_equation hR hc hc' hc𝔠 hc'𝔠 hnz hXX g hgu (y : Localization.Away g) ha hb hy
  have hu : IsUnit (algebraMap (Q.Chart hc hc') (Localization.Away (ρ g))
      (algebraMap Q.bigradedAlgebra _ (Q.generator hb))) := by
    rw [hgen]
    simp only [map_mul, map_pow]
    exact ((IsLocalization.Away.algebraMap_isUnit (ρ g)).pow m).mul (hw.map _)
  apply Subtype.ext
  apply hu.mul_left_injective
  exact h1.trans h2.symm

omit [IsLocalization (nonZeroDivisors A) K] in
theorem chartMap_ne_zero (I : Ideal (Q.Chart hc hc')) (g : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c')) {N : ℕ}
    (hN : Q.chartParameter hc hc' ^ N ∈ I) {κ : Type u} [Field κ] (η : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g) →+* HahnRing κ)
    (hT : η (algebraMap (Q.Chart hc hc') _ (Q.chartParameter hc hc')) ≠ 0) :
    η (algebraMap (Q.Chart hc hc') _ (ρ g)) ≠ 0 := by
  have hmem : algebraMap (Q.Chart hc hc') (Localization.Away (ρ g)) (Q.chartParameter hc hc' ^ N) *
      IsLocalization.Away.invSelf (ρ g) ∈
        _root_.Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g) :=
    (integralClosure (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart I (ρ g))
      (Localization.Away (ρ g))).algebraMap_mem
      (⟨_, Algebra.subset_adjoin ⟨_, hN, rfl⟩⟩ : _root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart I (ρ g))
  have hu : (⟨_, hmem⟩ : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g)) *
      algebraMap (Q.Chart hc hc') _ (ρ g) = algebraMap (Q.Chart hc hc') _ (Q.chartParameter hc hc') ^ N := by
    apply Subtype.ext
    change algebraMap (Q.Chart hc hc') (Localization.Away (ρ g)) (Q.chartParameter hc hc' ^ N) *
        IsLocalization.Away.invSelf (ρ g) * algebraMap (Q.Chart hc hc') (Localization.Away (ρ g)) (ρ g) =
      algebraMap (Q.Chart hc hc') (Localization.Away (ρ g)) (Q.chartParameter hc hc') ^ N
    rw [mul_assoc, mul_comm (IsLocalization.Away.invSelf _), IsLocalization.Away.mul_invSelf, mul_one, map_pow]
  intro h0
  apply pow_ne_zero N hT
  rw [← map_pow, ← hu, map_mul, h0, mul_zero]

omit [IsLocalization (nonZeroDivisors A) K] in
theorem chart_shift_eq_parameter_mul {n n' : ℕ} {x : K} (h : x ∈ Q.piece (n, n' + 1)) :
    algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator (Q.piece_step n n' h)) =
      Q.chartParameter hc hc' * algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator h) := by
  have hs := IsLocalization.Away.mul_invSelf (S := Q.Chart hc hc') (Q.generator hc * Q.generator hc')
  have key : Q.generator (Q.piece_step n n' h) * (Q.generator hc * Q.generator hc') =
      (Q.generator (Q.piece_step 0 0 hc') * Q.generator hc) * Q.generator h := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, coe_gradedElement, AddMonoidAlgebra.single_mul_single]
    congr 1
    · ext <;> simp
      omega
    · ring
  have key' := congrArg (algebraMap Q.bigradedAlgebra (Q.Chart hc hc')) key
  simp only [map_mul] at key' hs
  unfold BigradedData.chartParameter
  simp only [map_mul]
  linear_combination (-(algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator (Q.piece_step n n' h)))) * hs +
    IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') * key'

include hR hc𝔠 hc'𝔠 in
theorem exists_chartParameter_eq (hXX : IsInvariantChartEmbedding Q 𝔠 IS c c' hc hc' ρ) :
    ∃ (r₀ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c')) (v : Q.Chart hc hc'),
      awayToFraction (c * c') hnz (r₀ : Localization.Away (algebraMap A K (c * c'))) =
        algebraMap A K c' * Ring.inverse (algebraMap A K c) ∧ Q.chartParameter hc hc' = ρ r₀ * v := by
  have hc'2 : c' * c' ∈ 𝔠 * (𝔠 * IS) := by
    have h := Ideal.mul_mem_mul hc'𝔠 hc'𝔠
    exact (Ideal.mul_mono_left (Ideal.mul_le_inf.trans inf_le_left : 𝔠 * IS ≤ 𝔠) : (𝔠 * IS) * (𝔠 * IS) ≤ 𝔠 * (𝔠 * IS)) h
  have hcu : IsUnit (algebraMap A K c) :=
    IsLocalization.map_units K (⟨c, (mul_mem_nonZeroDivisors.mp hnz).1⟩ : nonZeroDivisors A)
  have hc'u : IsUnit (algebraMap A K c') :=
    IsLocalization.map_units K (⟨c', (mul_mem_nonZeroDivisors.mp hnz).2⟩ : nonZeroDivisors A)
  have hz : algebraMap A (Localization.Away (algebraMap A K (c * c'))) (c' * c') *
      IsLocalization.Away.invSelf (algebraMap A K (c * c')) ∈
        _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c') :=
    (integralClosure (Algebra.adjoin A {x : Localization.Away (algebraMap A K (c * c')) | ∃ g ∈ 𝔠 * (𝔠 * IS),
      x = algebraMap A _ g * IsLocalization.Away.invSelf (algebraMap A K (c * c'))})
      (Localization.Away (algebraMap A K (c * c')))).algebraMap_mem
      ⟨_, Algebra.subset_adjoin ⟨_, hc'2, rfl⟩⟩
  have hx : algebraMap A K c' * algebraMap A K c' ∈ Q.piece (1, 1) :=
    Q.piece_step 0 1 (Q.mul_mem_piece _ _ _ _ hc' hc')
  have hcc : algebraMap A K c * algebraMap A K c ∈ Q.piece ((0 + 1, 0) + (0 + 1, 0)) :=
    Q.mul_mem_piece _ _ _ _ hc hc
  have hρ := hXX.2.1 1 _ hx ⟨_, hz⟩ (by
    simp only [pow_one, IsScalarTower.algebraMap_apply A K (Localization.Away (algebraMap A K (c * c'))), map_mul])
  refine ⟨⟨_, hz⟩, algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hcc) *
    IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc'), ?_, ?_⟩
  · have hlift : ∀ a : K, awayToFraction (c * c') hnz
        (algebraMap K (Localization.Away (algebraMap A K (c * c'))) a) = a := by
      intro a
      unfold awayToFraction IsLocalization.Away.lift
      rw [IsLocalization.lift_eq]
      rfl
    have hinv := IsLocalization.Away.mul_invSelf (S := Localization.Away (algebraMap A K (c * c')))
      (algebraMap A K (c * c'))
    have e : awayToFraction (c * c') hnz (algebraMap A (Localization.Away (algebraMap A K (c * c'))) (c' * c') *
        IsLocalization.Away.invSelf (algebraMap A K (c * c'))) * algebraMap A K (c * c') =
        algebraMap A K (c' * c') := by
      have h3 := congrArg (awayToFraction (c * c') hnz)
        (show algebraMap A (Localization.Away (algebraMap A K (c * c'))) (c' * c') *
            IsLocalization.Away.invSelf (algebraMap A K (c * c')) *
            algebraMap K (Localization.Away (algebraMap A K (c * c'))) (algebraMap A K (c * c')) =
          algebraMap K (Localization.Away (algebraMap A K (c * c'))) (algebraMap A K (c' * c')) by
          rw [mul_assoc, mul_comm (IsLocalization.Away.invSelf _), hinv, mul_one,
            IsScalarTower.algebraMap_apply A K (Localization.Away (algebraMap A K (c * c')))])
      rw [map_mul, hlift, hlift] at h3
      exact h3
    apply (hcu.mul hc'u).mul_left_injective
    change _ * (algebraMap A K c * algebraMap A K c') = _ * (algebraMap A K c * algebraMap A K c')
    rw [← map_mul, e, map_mul]
    calc algebraMap A K c' * algebraMap A K c'
        = algebraMap A K c' * (Ring.inverse (algebraMap A K c) * algebraMap A K c) * algebraMap A K c' := by
          rw [Ring.inverse_mul_cancel _ hcu, mul_one]
      _ = _ := by rw [map_mul]; ring
  · rw [hρ]
    have hs := IsLocalization.Away.mul_invSelf (S := Q.Chart hc hc') (Q.generator hc * Q.generator hc')
    have key : (Q.generator (Q.piece_step 0 0 hc') * Q.generator hc) * (Q.generator hc * Q.generator hc') =
        Q.generator hx * Q.generator hcc := by
      apply Subtype.ext
      simp only [Subalgebra.coe_mul, coe_gradedElement, AddMonoidAlgebra.single_mul_single]
      congr 1
      ring
    have key' := congrArg (algebraMap Q.bigradedAlgebra (Q.Chart hc hc')) key
    simp only [map_mul] at key' hs
    unfold BigradedData.chartParameter
    simp only [map_mul, pow_one]
    linear_combination (-(algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator (Q.piece_step 0 0 hc')) *
        algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hc) *
        IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc'))) * hs +
      IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') ^ 2 * key'

end

end

end Desingularization.FunctorialResolution.BlowupChartTransport
