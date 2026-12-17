import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
universe u

open IsLocalRing

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

namespace AdicCompleteness

theorem isAdicComplete_of_le {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (hc : IsAdicComplete (maximalIdeal R) R) (J : Ideal R) (hJ : J ≤ maximalIdeal R) :
    IsAdicComplete J R := by
  have hJt : J ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hJ
  haveI := IsHausdorff.of_isLocalRing J R hJt
  refine { prec' := fun f hf => ?_ }
  have hmono : ∀ a : ℕ, (J ^ a • ⊤ : Submodule R R) ≤ (maximalIdeal R ^ a • ⊤ : Submodule R R) :=
    fun a => Submodule.smul_mono_left (Ideal.pow_right_mono hJ a)
  obtain ⟨L, hL⟩ := hc.prec (f := f) (fun {a b} hab => SModEq.mono (hmono a) (hf hab))
  refine ⟨L, fun n => ?_⟩
  rw [SModEq.sub_mem]
  have key : Ideal.Quotient.mk (J ^ n • ⊤ : Submodule R R) (f n - L) = 0 := by
    refine IsHausdorff.haus (inferInstance : IsHausdorff (maximalIdeal R) (R ⧸ (J ^ n • ⊤ : Submodule R R)))
      _ (fun k => ?_)
    rw [SModEq.zero]
    have h1 : f n - f (max n k) ∈ (J ^ n • ⊤ : Submodule R R) :=
      SModEq.sub_mem.mp (hf (le_max_left n k))
    have hle : (maximalIdeal R ^ max n k • ⊤ : Submodule R R) ≤ (maximalIdeal R ^ k • ⊤ : Submodule R R) :=
      Submodule.smul_mono_left (Ideal.pow_le_pow_right (le_max_right n k))
    have h2 : f (max n k) - L ∈ (maximalIdeal R ^ k • ⊤ : Submodule R R) :=
      hle (SModEq.sub_mem.mp (hL (max n k)))
    have hsplit : f n - L = (f n - f (max n k)) + (f (max n k) - L) := by ring
    rw [hsplit, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr h1, zero_add]
    have h2' : f (max n k) - L ∈ maximalIdeal R ^ k := by simpa using h2
    have : Ideal.Quotient.mk (J ^ n • ⊤ : Submodule R R) (f (max n k) - L)
        = (f (max n k) - L) • (1 : R ⧸ (J ^ n • ⊤ : Submodule R R)) := by
      rw [Algebra.smul_def (f (max n k) - L) (1 : R ⧸ (J ^ n • ⊤ : Submodule R R)), mul_one]; rfl
    rw [this]
    exact Submodule.smul_mem_smul h2' Submodule.mem_top
  exact Ideal.Quotient.eq_zero_iff_mem.mp key

end AdicCompleteness

namespace FrobeniusLiftBase

variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem isNoetherianRing_of_frobeniusLiftBase (hB : FrobeniusLiftBase Λ p κ red s t φ) : IsNoetherianRing Λ := hB.noeth

theorem p_mem_maximalIdeal (hB : FrobeniusLiftBase Λ p κ red s t φ) : (p : Λ) ∈ maximalIdeal Λ := by
  rw [hB.maxl]; exact Ideal.subset_span (Set.mem_insert _ _)

private theorem ncard_range_le (t : Fin m → Λ) : (Set.range t).ncard ≤ m := by
  rw [← Set.image_univ]
  exact (Set.ncard_image_le Set.finite_univ).trans (by simp [Set.ncard_univ])

theorem spanFinrank_maximalIdeal_le (hB : FrobeniusLiftBase Λ p κ red s t φ) : (maximalIdeal Λ).spanFinrank ≤ m + 1 := by
  rw [hB.maxl]
  exact (Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)).trans
    ((Set.ncard_insert_le _ _).trans (Nat.add_le_add_right (ncard_range_le t) 1))

theorem isRegularLocalRing (hB : FrobeniusLiftBase Λ p κ red s t φ) : IsRegularLocalRing Λ := by
  have := hB.noeth
  refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le Λ ?_
  rw [hB.dim]
  exact_mod_cast hB.spanFinrank_maximalIdeal_le

theorem isDomain (hB : FrobeniusLiftBase Λ p κ red s t φ) : IsDomain Λ := by
  haveI := hB.isRegularLocalRing
  exact Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain Λ

theorem p_ne_zero (hB : FrobeniusLiftBase Λ p κ red s t φ) : (p : Λ) ≠ 0 := by
  intro h0
  have := hB.noeth
  have hle : (maximalIdeal Λ).spanFinrank ≤ m := by
    rw [hB.maxl, h0, Ideal.span_insert_zero]
    exact (Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)).trans (ncard_range_le t)
  have h1 := ringKrullDim_le_spanFinrank_maximalIdeal Λ
  rw [hB.dim] at h1
  have h2 : ((m + 1 : ℕ) : WithBot ℕ∞) ≤ (m : WithBot ℕ∞) := h1.trans (by exact_mod_cast hle)
  have h3 : m + 1 ≤ m := by exact_mod_cast h2
  omega

theorem charZero (hB : FrobeniusLiftBase Λ p κ red s t φ) : CharZero Λ := by
  haveI := hB.isDomain
  refine charZero_of_inj_zero fun n hn => ?_
  by_contra hne
  obtain ⟨k, n', hn', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hne p (Fact.out : p.Prime).ne_one
  have hu : IsUnit ((n' : ℕ) : Λ) := by
    by_contra hnu
    have hmem : ((n' : ℕ) : Λ) ∈ RingHom.ker red := by
      rw [hB.red_ker]; exact (mem_maximalIdeal _).mpr hnu
    rw [RingHom.mem_ker, map_natCast] at hmem
    exact hn' ((CharP.cast_eq_zero_iff κ p n').mp hmem)
  push_cast at hn
  rcases mul_eq_zero.mp hn with h | h
  · exact hB.p_ne_zero (pow_eq_zero_iff'.mp h).1
  · exact hu.ne_zero h

theorem isSMulRegular_p (hB : FrobeniusLiftBase Λ p κ red s t φ) : IsSMulRegular Λ (p : Λ) := by
  haveI := hB.isDomain
  intro a b hab
  exact mul_left_cancel₀ hB.p_ne_zero hab

theorem isAdicComplete_span_p (hB : FrobeniusLiftBase Λ p κ red s t φ) : IsAdicComplete (Ideal.span {(p : Λ)}) Λ := by
  have := hB.noeth
  exact AdicCompleteness.isAdicComplete_of_le hB.complete _ ((Ideal.span_singleton_le_iff_mem _).mpr hB.p_mem_maximalIdeal)

end FrobeniusLiftBase

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
