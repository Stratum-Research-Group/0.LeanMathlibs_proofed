import Foliation.Curves.GaloisCharts.SaturatedCoverClauses
import Foliation.Statement.ProjectiveLineModel
import ResolutionCharZero.Coordinates.SmoothRegular

open AlgebraicGeometry CategoryTheory

set_option linter.style.haveILetI false

universe u

namespace Foliation.Curves.GaloisCharts

open Statement.CompleteModels

theorem smoothLocalizationRegular : SmoothLocalizationRegular.{u} := by
  intro k L _ _ _ E hsm P hP O hO
  let f : Spec (CommRingCat.of E) ⟶ Spec (CommRingCat.of k) := Spec.map (CommRingCat.ofHom (algebraMap k E))
  have hf : AlgebraicGeometry.Smooth f := by
    rw [HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Smooth)]
    exact RingHom.smooth_algebraMap.2 hsm
  let y : PrimeSpectrum E := ⟨P, hP⟩
  have hreg := Hironaka.isRegularLocalRing_stalk_of_smooth' f hf (y : Spec (CommRingCat.of E))
  let e : Localization.AtPrime P ≃+* (Spec (CommRingCat.of E)).presheaf.stalk (y : Spec (CommRingCat.of E)) :=
    (Spec.stalkIso (CommRingCat.of E) y).commRingCatIsoToRingEquiv.symm
  haveI : IsRegularLocalRing (Localization.AtPrime P) := IsRegularLocalRing.of_ringEquiv e.symm
  have hle : E ≤ O := fun a ha => by
    rw [← SetLike.mem_coe, hO]
    exact ⟨⟨a, ha⟩, 1, fun h => hP.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩
  letI : Algebra E O := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  haveI := Statement.isLocalization_of_localizationSet E P O hO hle
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P) O).toRingEquiv

section
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

lemma subalgebra_le_awaySubalgebra (E : Subalgebra k L) (h : L) : E ≤ awaySubalgebra k E h :=
  fun a ha => Algebra.subset_adjoin (Set.mem_insert_of_mem _ ha)

lemma inv_mem_awaySubalgebra' (E : Subalgebra k L) (h : L) : h⁻¹ ∈ awaySubalgebra k E h :=
  Algebra.subset_adjoin (Set.mem_insert _ _)

lemma exists_pow_mul_mem_of_mem_awaySubalgebra (E : Subalgebra k L) {h : L} (hh : h ∈ E) (h0 : h ≠ 0) {z : L}
    (hz : z ∈ awaySubalgebra k E h) : ∃ n : ℕ, h ^ n * z ∈ E := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · exact ⟨1, by rw [pow_one, mul_inv_cancel₀ h0]; exact E.one_mem⟩
    · exact ⟨0, by rw [pow_zero, one_mul]; exact hx⟩
  | algebraMap r => exact ⟨0, by rw [pow_zero, one_mul]; exact E.algebraMap_mem r⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    refine ⟨n + m, ?_⟩
    have : h ^ (n + m) * (x + y) = h ^ m * (h ^ n * x) + h ^ n * (h ^ m * y) := by ring
    rw [this]
    exact E.add_mem (E.mul_mem (E.pow_mem hh m) hn) (E.mul_mem (E.pow_mem hh n) hm)
  | mul x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    refine ⟨n + m, ?_⟩
    have : h ^ (n + m) * (x * y) = (h ^ n * x) * (h ^ m * y) := by ring
    rw [this]
    exact E.mul_mem hn hm

lemma awaySubalgebra_isLocalization_away (E : Subalgebra k L) {h : L} (hh : h ∈ E) (h0 : h ≠ 0) :
    letI : Algebra E (awaySubalgebra k E h) := (Subalgebra.inclusion (subalgebra_le_awaySubalgebra E h)).toRingHom.toAlgebra
    IsLocalization.Away (⟨h, hh⟩ : E) (awaySubalgebra k E h) := by
  letI : Algebra E (awaySubalgebra k E h) := (Subalgebra.inclusion (subalgebra_le_awaySubalgebra E h)).toRingHom.toAlgebra
  have hcoe : ∀ a : E, ((algebraMap E (awaySubalgebra k E h) a : awaySubalgebra k E h) : L) = (a : L) := fun _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨y, n, rfl⟩
    show IsUnit (algebraMap E (awaySubalgebra k E h) ((⟨h, hh⟩ : E) ^ n))
    rw [map_pow]
    refine IsUnit.pow n (isUnit_iff_exists_inv.2 ⟨⟨h⁻¹, inv_mem_awaySubalgebra' E h⟩, Subtype.ext ?_⟩)
    show (h : L) * h⁻¹ = 1
    exact mul_inv_cancel₀ h0
  · intro z
    obtain ⟨n, hn⟩ := exists_pow_mul_mem_of_mem_awaySubalgebra E hh h0 z.2
    refine ⟨(⟨h ^ n * z, hn⟩, ⟨⟨h, hh⟩ ^ n, n, rfl⟩), Subtype.ext ?_⟩
    simp only [Subalgebra.coe_mul, hcoe, SubmonoidClass.coe_pow]
    ring
  · intro x y hxy
    refine ⟨1, ?_⟩
    have : (x : L) = y := by rw [← hcoe x, ← hcoe y, hxy]
    rw [Subtype.ext this]

end

theorem awayMaximalContractsMaximal : AwayMaximalContractsMaximal.{u} := by
  intro k L _ _ _ E hfg h hh h0 hle p hp
  letI : Algebra E (awaySubalgebra k E h) := (Subalgebra.inclusion (subalgebra_le_awaySubalgebra E h)).toRingHom.toAlgebra
  haveI := awaySubalgebra_isLocalization_away E hh h0
  haveI : Algebra.FiniteType k E := (Subalgebra.fg_iff_finiteType E).1 hfg
  haveI : IsJacobsonRing E := isJacobsonRing_of_finiteType (A := k)
  have := ((IsLocalization.isMaximal_iff_isMaximal_disjoint (awaySubalgebra k E h) (⟨h, hh⟩ : E) p).1 hp).1
  exact this

end Foliation.Curves.GaloisCharts
