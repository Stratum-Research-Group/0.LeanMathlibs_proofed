import Desingularization.FunctorialResolution.BlowupChartTransport.RingEquivalences
import Desingularization.FunctorialResolution.PointLifting.GradedPowers
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.NormalizedBlowupChartMembership
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.TorusGradedCharts
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.BlowupChartTransport

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.ChainConstruction Desingularization.FunctorialResolution Desingularization.FunctorialResolution.PointLifting

noncomputable section

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

lemma pow_mem_diagonal_piece (Q : BigradedData A K) {x : K} {i : ℕ} (hx : x ∈ Q.piece (i, i)) : ∀ n : ℕ, x ^ n ∈ Q.piece (i * n, i * n) := by
  intro n
  induction n with
  | zero =>
    rw [pow_zero, Nat.mul_zero]
    exact Q.one_mem_piece
  | succ n ih =>
    rw [pow_succ]
    have h := Q.mul_mem_piece _ _ _ _ ih hx
    convert h using 2

lemma mem_gradedPiece_cast (Q : BigradedData A K) {x : K} {ν ν' : ℕ × ℕ} (hx : x ∈ Q.piece ν) (h : ν = ν') : x ∈ Q.piece ν' := by
  subst h
  exact hx

lemma coe_gradedElement (Q : BigradedData A K) {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) :
    ((Q.generator hx : Q.bigradedAlgebra) : AddMonoidAlgebra K (ℕ × ℕ)) = AddMonoidAlgebra.single ν x := rfl

end

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [IsLocalization (nonZeroDivisors A) K]
  {𝔠 IS : Ideal A} {Q : BigradedData A K} (hR : IsReesData Q 𝔠 IS) {c c' : A}
  (hc : algebraMap A K c ∈ Q.piece (0 + 1, 0)) (hc' : algebraMap A K c' ∈ Q.piece (0, 0 + 1))
  (hc𝔠 : c ∈ 𝔠) (hc'𝔠 : c' ∈ 𝔠 * IS) (hnz : c * c' ∈ nonZeroDivisors A)

include hR hc𝔠 hc'𝔠 in
lemma chart_element_form (r : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c')) :
    ∃ (j : ℕ) (x : K) (_ : x ∈ Q.piece (j, j)), (r : Localization.Away (algebraMap A K (c * c'))) =
      algebraMap K _ x * IsLocalization.Away.invSelf (algebraMap A K (c * c')) ^ j := by
  have hf : c * c' ∈ 𝔠 * (𝔠 * IS) := Ideal.mul_mem_mul hc𝔠 hc'𝔠
  obtain ⟨k, x, hx, hr⟩ := (mem_normalizedBlowupChart_iff' (K := K) (𝔠 * (𝔠 * IS)) (c * c') hf
    (r : Localization.Away (algebraMap A K (c * c')))).1 r.2
  refine ⟨k, x, ?_, hr⟩
  have hset : ((Q.piece (k, k) : Submodule A K) : Set K) =
      {x | IsIntegralOverIdeal (𝔠 ^ (k + k) * IS ^ k) x} := hR.2 (k, k)
  have hI : 𝔠 ^ (k + k) * IS ^ k = (𝔠 * (𝔠 * IS)) ^ k := by ring
  have hx' : x ∈ ((Q.piece (k, k) : Submodule A K) : Set K) := by
    rw [hset]
    show IsIntegralOverIdeal _ x
    rw [hI]
    exact hx
  exact hx'

variable {ρ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c') →+* Q.Chart hc hc'}

private lemma awayToFraction_algebraMap_field (x : K) :
    awayToFraction (c * c') hnz (algebraMap K (Localization.Away (algebraMap A K (c * c'))) x) = x := by
  show IsLocalization.Away.lift _ _ (algebraMap K _ x) = x
  rw [IsLocalization.Away.lift_eq]
  rfl

private lemma awayToFraction_invSelf_eq :
    awayToFraction (c * c') hnz (IsLocalization.Away.invSelf (algebraMap A K (c * c'))) =
      Ring.inverse (algebraMap A K (c * c')) := by
  have hu : IsUnit (algebraMap A K (c * c')) :=
    IsLocalization.map_units K (⟨c * c', hnz⟩ : nonZeroDivisors A)
  have h1 : awayToFraction (c * c') hnz
      (algebraMap K (Localization.Away (algebraMap A K (c * c'))) (algebraMap A K (c * c')) *
        IsLocalization.Away.invSelf (algebraMap A K (c * c'))) = 1 := by
    rw [IsLocalization.Away.mul_invSelf, map_one]
  rw [map_mul, awayToFraction_algebraMap_field] at h1
  calc _ = Ring.inverse (algebraMap A K (c * c')) * (algebraMap A K (c * c') *
        awayToFraction (c * c') hnz (IsLocalization.Away.invSelf (algebraMap A K (c * c')))) := by
        rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
    _ = _ := by rw [h1, mul_one]

include hR hc𝔠 hc'𝔠 in
lemma chartMap_eq_form (hXX : IsInvariantChartEmbedding Q 𝔠 IS c c' hc hc' ρ) (r : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c')) :
    ∃ (j : ℕ) (x : K) (hx : x ∈ Q.piece (j, j)),
      ρ r = algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx) * IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') ^ j ∧
      awayToFraction (c * c') hnz (r : Localization.Away (algebraMap A K (c * c'))) =
        x * Ring.inverse (algebraMap A K (c * c')) ^ j := by
  obtain ⟨j, x, hx, hr⟩ := chart_element_form hR hc𝔠 hc'𝔠 r
  refine ⟨j, x, hx, hXX.2.1 j x hx r hr, ?_⟩
  rw [hr, map_mul, map_pow, awayToFraction_algebraMap_field, awayToFraction_invSelf_eq]

lemma chartToFraction_algebraMap (g : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c'))
    (hgu : IsUnit (awayToFraction (c * c') hnz (g : Localization.Away (algebraMap A K (c * c')))))
    (z : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c')) :
    awayToFractions 𝔠 IS c c' hnz g hgu (algebraMap _ (Localization.Away g) z) =
      awayToFraction (c * c') hnz (z : Localization.Away (algebraMap A K (c * c'))) := by
  exact IsLocalization.Away.lift_eq (g := (awayToFraction (c * c') hnz).comp
    (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K)
      (𝔠 * (𝔠 * IS)) (c * c')).val.toRingHom) g hgu z

lemma chartToFraction_spec (g : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c'))
    (hgu : IsUnit (awayToFraction (c * c') hnz (g : Localization.Away (algebraMap A K (c * c'))))) (y : Localization.Away g) :
    ∃ (r : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c')) (n : ℕ),
      y * algebraMap _ (Localization.Away g) g ^ n = algebraMap _ _ r ∧
      awayToFractions 𝔠 IS c c' hnz g hgu y * awayToFraction (c * c') hnz (g : Localization.Away (algebraMap A K (c * c'))) ^ n =
        awayToFraction (c * c') hnz (r : Localization.Away (algebraMap A K (c * c'))) := by
  obtain ⟨n, r, hr⟩ := IsLocalization.Away.surj g y
  refine ⟨r, n, hr, ?_⟩
  have h := congrArg (awayToFractions 𝔠 IS c c' hnz g hgu) hr
  rw [map_mul, map_pow, chartToFraction_algebraMap, chartToFraction_algebraMap] at h
  exact h

private lemma mul_pow_eq_of_eq_mul_pow {R : Type*} [CommRing R] {e v a x : R} (he : e * v = 1) {j : ℕ}
    (h : a = x * v ^ j) : a * e ^ j = x := by
  rw [h, mul_assoc, ← mul_pow, mul_comm v e, he, one_pow, mul_one]

private lemma awayMap_algebraMap_eq (z : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c'))
    (g : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c')) :
    Localization.awayMap ρ g (algebraMap _ (Localization.Away g) z) =
      algebraMap (Q.Chart hc hc') (Localization.Away (ρ g)) (ρ z) :=
  IsLocalization.map_eq _ _

include hR hc𝔠 hc'𝔠 in
theorem chart_point_equation (hXX : IsInvariantChartEmbedding Q 𝔠 IS c c' hc hc' ρ) (g : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c'))
    (hgu : IsUnit (awayToFraction (c * c') hnz (g : Localization.Away (algebraMap A K (c * c')))))
    (y : Localization.Away g) {ν : ℕ × ℕ} {xa xb : K} (ha : xa ∈ Q.piece ν) (hb : xb ∈ Q.piece ν)
    (hy : awayToFractions 𝔠 IS c c' hnz g hgu y * xb = xa) :
    Localization.awayMap ρ g y *
        algebraMap (Q.Chart hc hc') (Localization.Away (ρ g)) (algebraMap Q.bigradedAlgebra _ (Q.generator hb)) =
      algebraMap (Q.Chart hc hc') (Localization.Away (ρ g)) (algebraMap Q.bigradedAlgebra _ (Q.generator ha)) := by
  have hu : IsUnit (algebraMap A K (c * c')) := IsLocalization.map_units K (⟨c * c', hnz⟩ : nonZeroDivisors A)
  obtain ⟨r, n, hyr, hφ⟩ := chartToFraction_spec hnz g hgu y
  obtain ⟨j, xr, hxr, hρr, hψr⟩ := chartMap_eq_form hR hc hc' hc𝔠 hc'𝔠 hnz hXX r
  obtain ⟨k, xg, hxg, hρg, hψg⟩ := chartMap_eq_form hR hc hc' hc𝔠 hc'𝔠 hnz hXX g
  have Pr := mul_pow_eq_of_eq_mul_pow (Ring.mul_inverse_cancel _ hu) hψr
  have Pg := mul_pow_eq_of_eq_mul_pow (Ring.mul_inverse_cancel _ hu) hψg
  have hK : xr * xb * (algebraMap A K (c * c')) ^ (k * n) = xa * xg ^ n * (algebraMap A K (c * c')) ^ j := by
    rw [← Pr, ← Pg, ← hy, ← hφ]
    ring
  have hB : Q.generator hxr * Q.generator hb * (Q.generator hc * Q.generator hc') ^ (k * n) =
      Q.generator ha * Q.generator hxg ^ n * (Q.generator hc * Q.generator hc') ^ j := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, coe_gradedElement, AddMonoidAlgebra.single_pow,
      AddMonoidAlgebra.single_mul_single]
    congr 1
    · refine Prod.ext ?_ ?_ <;> simp <;> ring
    · rw [map_mul] at hK
      linear_combination hK
  have hinv : algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hc * Q.generator hc') * IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') = 1 :=
    IsLocalization.Away.mul_invSelf _
  have Rr := mul_pow_eq_of_eq_mul_pow hinv hρr
  have Rg := mul_pow_eq_of_eq_mul_pow hinv hρg
  have hC : algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hxr) * algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hb) * (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hc * Q.generator hc')) ^ (k * n) =
      algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator ha) * algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hxg) ^ n * (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hc * Q.generator hc')) ^ j := by
    simpa only [map_mul, map_pow] using congrArg (algebraMap Q.bigradedAlgebra (Q.Chart hc hc')) hB
  have hW : IsUnit ((algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hc * Q.generator hc')) ^ (j + k * n)) := (IsLocalization.Away.algebraMap_isUnit _).pow _
  have hchart : ρ r * algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hb) = algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator ha) * ρ g ^ n := by
    rw [← hW.mul_left_inj]
    calc ρ r * algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hb) * (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hc * Q.generator hc')) ^ (j + k * n)
        = (ρ r * (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hc * Q.generator hc')) ^ j) * algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hb) * (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hc * Q.generator hc')) ^ (k * n) := by ring
      _ = algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator ha) * algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hxg) ^ n * (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hc * Q.generator hc')) ^ j := by rw [Rr, hC]
      _ = algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator ha) * (ρ g * (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hc * Q.generator hc')) ^ k) ^ n * (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hc * Q.generator hc')) ^ j := by rw [Rg]
      _ = algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator ha) * ρ g ^ n * (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hc * Q.generator hc')) ^ (j + k * n) := by ring
  have hY := congrArg (Localization.awayMap ρ g) hyr
  rw [map_mul (Localization.awayMap ρ g), map_pow (Localization.awayMap ρ g), awayMap_algebraMap_eq,
    awayMap_algebraMap_eq] at hY
  have hV : IsUnit (algebraMap (Q.Chart hc hc') (Localization.Away (ρ g)) (ρ g) ^ n) :=
    (IsLocalization.Away.algebraMap_isUnit _).pow _
  rw [← hV.mul_left_inj]
  calc Localization.awayMap ρ g y * algebraMap (Q.Chart hc hc') (Localization.Away (ρ g)) (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hb)) *
        algebraMap (Q.Chart hc hc') (Localization.Away (ρ g)) (ρ g) ^ n
      = (Localization.awayMap ρ g y * algebraMap (Q.Chart hc hc') (Localization.Away (ρ g)) (ρ g) ^ n) *
        algebraMap (Q.Chart hc hc') (Localization.Away (ρ g)) (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hb)) := by ring
    _ = algebraMap (Q.Chart hc hc') (Localization.Away (ρ g)) (ρ r * algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hb)) := by
        rw [hY, map_mul (algebraMap (Q.Chart hc hc') (Localization.Away (ρ g)))]
    _ = algebraMap (Q.Chart hc hc') (Localization.Away (ρ g)) (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator ha) * ρ g ^ n) := by
        rw [hchart]
    _ = _ := by rw [map_mul (algebraMap (Q.Chart hc hc') (Localization.Away (ρ g))), map_pow (algebraMap (Q.Chart hc hc') (Localization.Away (ρ g)))]

include hR hc𝔠 hc'𝔠 in
theorem chart_point_equation' (hXX : IsInvariantChartEmbedding Q 𝔠 IS c c' hc hc' ρ) (g : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c'))
    (hgu : IsUnit (awayToFraction (c * c') hnz (g : Localization.Away (algebraMap A K (c * c')))))
    (y : Localization.Away g) :
    ∃ (ν : ℕ × ℕ) (xa xb : K) (ha : xa ∈ Q.piece ν) (hb : xb ∈ Q.piece ν),
      awayToFractions 𝔠 IS c c' hnz g hgu y * xb = xa ∧ ∃ (m : ℕ) (w : Q.Chart hc hc'), IsUnit w ∧
        algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hb) = ρ g ^ m * w := by
  have hu : IsUnit (algebraMap A K (c * c')) := IsLocalization.map_units K (⟨c * c', hnz⟩ : nonZeroDivisors A)
  obtain ⟨r, n, hyr, hφ⟩ := chartToFraction_spec hnz g hgu y
  obtain ⟨j, xr, hxr, hρr, hψr⟩ := chartMap_eq_form hR hc hc' hc𝔠 hc'𝔠 hnz hXX r
  obtain ⟨k, xg, hxg, hρg, hψg⟩ := chartMap_eq_form hR hc hc' hc𝔠 hc'𝔠 hnz hXX g
  have Pr := mul_pow_eq_of_eq_mul_pow (Ring.mul_inverse_cancel _ hu) hψr
  have Pg := mul_pow_eq_of_eq_mul_pow (Ring.mul_inverse_cancel _ hu) hψg
  have hF : algebraMap A K (c * c') ∈ Q.piece (1, 1) := by
    rw [map_mul]
    exact Q.mul_mem_piece _ _ _ _ hc hc'
  have hb : xg ^ n * (algebraMap A K (c * c')) ^ j ∈ Q.piece (j + k * n, j + k * n) :=
    mem_gradedPiece_cast Q (Q.mul_mem_piece _ _ _ _ (pow_mem_diagonal_piece Q hxg n)
      (pow_mem_graded_diag Q hF j)) (Prod.ext (by simp only [Prod.fst_add]; ring) (by simp only [Prod.snd_add]; ring))
  have ha : xr * (algebraMap A K (c * c')) ^ (k * n) ∈ Q.piece (j + k * n, j + k * n) :=
    mem_gradedPiece_cast Q (Q.mul_mem_piece _ _ _ _ hxr (pow_mem_graded_diag Q hF (k * n))) rfl
  have hinv : algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hc * Q.generator hc') * IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') = 1 :=
    IsLocalization.Away.mul_invSelf _
  refine ⟨(j + k * n, j + k * n), _, _, ha, hb, ?_, n, (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hc * Q.generator hc')) ^ (k * n + j),
    (IsLocalization.Away.algebraMap_isUnit _).pow _, ?_⟩
  · rw [← Pr, ← Pg, ← hφ]
    ring
  · have hB : Q.generator hb = Q.generator hxg ^ n * (Q.generator hc * Q.generator hc') ^ j := by
      apply Subtype.ext
      simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, coe_gradedElement, AddMonoidAlgebra.single_pow,
        AddMonoidAlgebra.single_mul_single, map_mul]
      congr 1
      refine Prod.ext ?_ ?_ <;> simp <;> ring
    have Rg := mul_pow_eq_of_eq_mul_pow hinv hρg
    rw [hB, map_mul (algebraMap Q.bigradedAlgebra (Q.Chart hc hc')) (Q.generator hxg ^ n), map_pow (algebraMap Q.bigradedAlgebra (Q.Chart hc hc')) (Q.generator hxg) n,
      map_pow (algebraMap Q.bigradedAlgebra (Q.Chart hc hc')) (Q.generator hc * Q.generator hc') j, ← Rg]
    ring

end

end

end Desingularization.FunctorialResolution.BlowupChartTransport
