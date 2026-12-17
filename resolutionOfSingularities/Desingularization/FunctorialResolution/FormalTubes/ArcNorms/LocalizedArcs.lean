import Desingularization.FunctorialResolution.FormalTubes.ArcNorms.NewtonEstimates
open Polynomial

universe u

namespace Desingularization.FunctorialResolution.FormalTubes
namespace ArcNorms

open HahnNorm ArcApproximation

section

variable {κ : Type u} [Field κ]

instance valuationRing_hahnRing : ValuationRing (HahnRing κ) where
  cond' a b := by
    by_cases ha : a = 0
    · exact ⟨0, Or.inr (by rw [ha, mul_zero])⟩
    rcases le_total (hahnNorm b) (hahnNorm a) with h | h
    · obtain ⟨c, hc⟩ := (dvd_iff_hahnNorm_le ha).2 h
      exact ⟨c, Or.inl hc.symm⟩
    · have hb : b ≠ 0 := fun hb => by
        rw [hb, hahnNorm_zero] at h
        exact ha (hahnNorm_eq_zero_iff.1 (le_antisymm h (hahnNorm_nonneg a)))
      obtain ⟨c, hc⟩ := (dvd_iff_hahnNorm_le hb).2 h
      exact ⟨c, Or.inr hc.symm⟩

instance isBezout_hahnRing : IsBezout (HahnRing κ) := inferInstance

instance isGCDMonoid_hahnRing : IsGCDMonoid (HahnRing κ) := inferInstance

instance isIntegrallyClosed_hahnRing : IsIntegrallyClosed (HahnRing κ) := GCDMonoid.toIsIntegrallyClosed

end

variable {κ : Type u} [Field κ] {k : Type u} [Field k] [Algebra k κ] {A : Type u} [CommRing A] [Algebra k A]

lemma isUnit_arc_of_ne_zero (y : A →ₐ[k] HahnRing κ) {s : A} (hs : y s ≠ 0) :
    IsUnit (((algebraMap (HahnRing κ) (FractionRing (HahnRing κ))).comp (y : A →+* HahnRing κ)) s) := by
  show IsUnit (algebraMap (HahnRing κ) (FractionRing (HahnRing κ)) (y s))
  exact isUnit_iff_ne_zero.2 ((map_ne_zero_iff _
    (IsFractionRing.injective (HahnRing κ) (FractionRing (HahnRing κ)))).2 hs)

noncomputable def localizedArc (y : A →ₐ[k] HahnRing κ) (s : A) (hs : y s ≠ 0) :
    Localization.Away s →+* FractionRing (HahnRing κ) :=
  IsLocalization.Away.lift s (isUnit_arc_of_ne_zero y hs)

lemma localizedArc_algebraMap (y : A →ₐ[k] HahnRing κ) {s : A} (hs : y s ≠ 0) (a : A) :
    localizedArc y s hs (algebraMap A _ a) = algebraMap (HahnRing κ) (FractionRing (HahnRing κ)) (y a) := by
  unfold localizedArc
  exact IsLocalization.Away.lift_eq s _ a

lemma arc_mul_localizedArc_invSelf (y : A →ₐ[k] HahnRing κ) {s : A} (hs : y s ≠ 0) :
    algebraMap (HahnRing κ) (FractionRing (HahnRing κ)) (y s) * localizedArc y s hs (IsLocalization.Away.invSelf s) = 1 := by
  rw [← localizedArc_algebraMap y hs s, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]

lemma localizedArc_mul_invSelf_pow (y : A →ₐ[k] HahnRing κ) {s : A} (hs : y s ≠ 0) (a : A) (n : ℕ) (c : HahnRing κ)
    (h : y a = y s ^ n * c) :
    localizedArc y s hs (algebraMap A _ a * IsLocalization.Away.invSelf s ^ n) =
      algebraMap (HahnRing κ) (FractionRing (HahnRing κ)) c := by
  rw [map_mul, map_pow, localizedArc_algebraMap y hs a, h, map_mul, map_pow]
  calc _ = algebraMap (HahnRing κ) (FractionRing (HahnRing κ)) c *
        (algebraMap (HahnRing κ) (FractionRing (HahnRing κ)) (y s) *
          localizedArc y s hs (IsLocalization.Away.invSelf s)) ^ n := by ring
    _ = _ := by rw [arc_mul_localizedArc_invSelf y hs, one_pow, mul_one]

private lemma hahnNorm_pow_of_arcs (x : HahnRing κ) (n : ℕ) : hahnNorm (x ^ n) = hahnNorm x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, hahnNorm_one]
  | succ n ih => rw [pow_succ, hahnNorm_mul, ih, pow_succ]

lemma localizedArc_mem_range_of_hahnNorm_le (y : A →ₐ[k] HahnRing κ) {s : A} (hs : y s ≠ 0) (a : A) (n : ℕ)
    (h : hahnNorm (y a) ≤ hahnNorm (y s) ^ n) :
    ∃ c, localizedArc y s hs (algebraMap A _ a * IsLocalization.Away.invSelf s ^ n) =
      algebraMap (HahnRing κ) (FractionRing (HahnRing κ)) c := by
  have hsn : y s ^ n ≠ 0 := pow_ne_zero n hs
  obtain ⟨c, hc⟩ := (dvd_iff_hahnNorm_le (x := y a) hsn).2 (by rw [hahnNorm_pow_of_arcs]; exact h)
  exact ⟨c, localizedArc_mul_invSelf_pow y hs a n c hc⟩

lemma localizedArc_mem_range_of_mem_adjoin (y : A →ₐ[k] HahnRing κ) {s : A} (hs : y s ≠ 0) (G : Set (Localization.Away s))
    (hG : ∀ x ∈ G, ∃ c, localizedArc y s hs x = algebraMap (HahnRing κ) (FractionRing (HahnRing κ)) c) :
    ∀ x ∈ Algebra.adjoin A G, ∃ c, localizedArc y s hs x = algebraMap (HahnRing κ) (FractionRing (HahnRing κ)) c := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hG x hx
  | algebraMap r => exact ⟨y r, localizedArc_algebraMap y hs r⟩
  | add x z _ _ hx hz =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hz
    exact ⟨c + d, by rw [map_add, hc, hd, map_add]⟩
  | mul x z _ _ hx hz =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hz
    exact ⟨c * d, by rw [map_mul, hc, hd, map_mul]⟩

lemma localizedArc_mem_range_of_isIntegral (y : A →ₐ[k] HahnRing κ) {s : A} (hs : y s ≠ 0) (S : Subalgebra A (Localization.Away s))
    (hS : ∀ x ∈ S, ∃ c, localizedArc y s hs x = algebraMap (HahnRing κ) (FractionRing (HahnRing κ)) c)
    (x : Localization.Away s)
    (hx : IsIntegral S x) : ∃ c, localizedArc y s hs x = algebraMap (HahnRing κ) (FractionRing (HahnRing κ)) c := by
  obtain ⟨p, hpm, hp⟩ := hx
  have hlift : p.map ((localizedArc y s hs).comp (algebraMap S (Localization.Away s))) ∈
      Polynomial.lifts (algebraMap (HahnRing κ) (FractionRing (HahnRing κ))) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    obtain ⟨c, hc⟩ := hS _ (p.coeff n).2
    exact ⟨c, hc.symm⟩
  obtain ⟨q, hqmap, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift (hpm.map _)
  have hint : IsIntegral (HahnRing κ) (localizedArc y s hs x) := by
    refine ⟨q, hqm, ?_⟩
    rw [← Polynomial.eval_map, hqmap, Polynomial.eval_map, ← Polynomial.hom_eval₂, hp, map_zero]
  obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  exact ⟨c, hc.symm⟩

lemma extendsOverSubalgebra_integralClosure (y : A →ₐ[k] HahnRing κ) {s : A} (hs : y s ≠ 0) (S : Subalgebra A (Localization.Away s))
    (hS : ∀ x ∈ S, ∃ c, localizedArc y s hs x = algebraMap (HahnRing κ) (FractionRing (HahnRing κ)) c) :
    ExtendsOverSubalgebra y ((integralClosure S (Localization.Away s)).restrictScalars A) := by
  unfold ExtendsOverSubalgebra
  refine ⟨hs, fun a n hmem => ?_⟩
  obtain ⟨c, hc⟩ := localizedArc_mem_range_of_isIntegral y hs S hS _ hmem
  refine ⟨c, IsFractionRing.injective (HahnRing κ) (FractionRing (HahnRing κ)) ?_⟩
  rw [map_mul, map_pow, ← hc, map_mul, map_pow, localizedArc_algebraMap y hs a]
  calc _ = algebraMap (HahnRing κ) (FractionRing (HahnRing κ)) (y a) *
        (algebraMap (HahnRing κ) (FractionRing (HahnRing κ)) (y s) *
          localizedArc y s hs (IsLocalization.Away.invSelf s)) ^ n := by
        rw [arc_mul_localizedArc_invSelf y hs, one_pow, mul_one]
    _ = _ := by ring

lemma pow_dvd_of_extendsOverSubalgebra (y : A →ₐ[k] HahnRing κ) {s : A} (S : Subalgebra A (Localization.Away s))
    (hE : ExtendsOverSubalgebra y ((integralClosure S (Localization.Away s)).restrictScalars A)) (a : A) (n : ℕ)
    (hmem : algebraMap A _ a * IsLocalization.Away.invSelf s ^ n ∈ S) : y s ^ n ∣ y a := by
  unfold ExtendsOverSubalgebra at hE
  exact hE.2 a n (isIntegral_algebraMap (x := (⟨_, hmem⟩ : S)))

end ArcNorms
end Desingularization.FunctorialResolution.FormalTubes
