import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BasisChange.FittingTransitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetValues
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetBasisChangeTransport
import Desingularization.FunctorialResolution.FormalTubes.HahnNorm.Basic
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

noncomputable section

namespace TruncatedLifts

variable {κ : Type u} [Field κ]

lemma norm_pow (x : HahnRing κ) (n : ℕ) : hahnNorm (x ^ n) = hahnNorm x ^ n := by
  induction n with
  | zero => simpa using HahnNorm.hahnNorm_one
  | succ n ih => rw [pow_succ, HahnNorm.hahnNorm_mul, ih, pow_succ]

lemma mem_nonunits_iff_norm_lt_one {x : HahnRing κ} : x ∈ nonunits (HahnRing κ) ↔ hahnNorm x < 1 := by
  rw [mem_nonunits_iff, HahnNorm.isUnit_iff_hahnNorm_eq_one]
  exact ⟨fun h => lt_of_le_of_ne (HahnNorm.hahnNorm_le_one x) h, fun h => ne_of_lt h⟩

lemma isLocalRing_integers : IsLocalRing (HahnRing κ) := by
  refine IsLocalRing.of_nonunits_add ?_
  intro a b ha hb
  rw [mem_nonunits_iff_norm_lt_one] at ha hb ⊢
  exact lt_of_le_of_lt (HahnNorm.hahnNorm_add_le_max a b) (max_lt ha hb)

lemma isLocalRing_quotient_pow {t : HahnRing κ} (ht1 : hahnNorm t < 1) {n : ℕ} (hn0 : n ≠ 0) :
    IsLocalRing (HahnRing κ ⧸ Ideal.span {t ^ n}) := by
  have : IsLocalRing (HahnRing κ) := isLocalRing_integers
  have hlt : hahnNorm (t ^ n) < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (HahnNorm.hahnNorm_nonneg t) ht1 hn0
  have hne : Ideal.span {t ^ n} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    exact (mem_nonunits_iff_norm_lt_one.mpr hlt)
  have : Nontrivial (HahnRing κ ⧸ Ideal.span {t ^ n}) := Ideal.Quotient.nontrivial_iff.mpr hne
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

def pointMod {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {Q : BigradedData A K} {Λ : Type u} [CommRing Λ]
    (P : Q.FibrePoint Λ) (I : Ideal Λ) : Q.FibrePoint (Λ ⧸ I) where
  eval := (Ideal.Quotient.mk I).comp P.eval
  eval_spec := by
    obtain ⟨n, n', m₁, m₂, h₁, h₂, hu⟩ := P.eval_spec
    refine ⟨n, n', m₁, m₂, h₁, h₂, ?_⟩
    have := hu.map (Ideal.Quotient.mk I)
    simpa only [RingHom.comp_apply, map_mul] using this

end TruncatedLifts

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

include S in
lemma pointMod_onLevel {κ : Type u} [Field κ] (P : Q.FibrePoint (HahnRing κ)) (t : HahnRing κ) (hT : P.HasParameter t) :
    (TruncatedLifts.pointMod P (Ideal.span {t ^ m})).LiesOnLevel m := by
  intro a ha
  let φ : A →+* HahnRing κ := P.eval.comp (algebraMap A Q.bigradedAlgebra)
  have h1 : Q.baseIdeal.map φ ≤ Ideal.span {t} := by
    rw [Ideal.map_le_iff_le_comap]
    intro b hb
    rw [Ideal.mem_comap, Ideal.mem_span_singleton]
    exact S.t_dvd_of_mem_ideal (HahnRing κ) P t hT b hb
  have h2 : φ a ∈ Ideal.span {t ^ m} := by
    rw [← Ideal.span_singleton_pow]
    refine Ideal.pow_right_mono h1 m ?_
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem φ ha
  show (Ideal.Quotient.mk (Ideal.span {t ^ m})) (P.eval ((algebraMap A Q.bigradedAlgebra) a)) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr h2

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
