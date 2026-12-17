import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.CorrespondingIdealHeight
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasis
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusFinitenessComparison.PBasisComparison
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace CompletedCoordinateChart
namespace PBasisLocalization

open IsLocalRing

section

variable (p : ℕ) [hp : Fact p.Prime]

theorem exists_finset_sum_pow_mul_of_frobenius_finite {R : Type*} [CommRing R] [CharP R p] (hF : (frobenius R p).Finite) :
    ∃ G : Finset R, ∀ a : R, ∃ c : R → R, a = ∑ g ∈ G, c g ^ p * g := by
  classical
  let Rp := (frobenius R p).range
  have h4 : (algebraMap Rp R).comp (frobenius R p).rangeRestrict = frobenius R p := by ext; rfl
  have h2 : (algebraMap Rp R).Finite := RingHom.Finite.of_comp_finite (h4 ▸ hF)
  have h1 : Module.Finite Rp R := RingHom.finite_algebraMap.mp h2
  obtain ⟨G, hG⟩ := h1.fg_top
  refine ⟨G, fun a => ?_⟩
  have ha : a ∈ Submodule.span Rp (G : Set R) := hG ▸ Submodule.mem_top
  obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1 ha
  choose d hd using fun g => (c g).2
  refine ⟨d, ?_⟩
  rw [← hc]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Subring.smul_def, smul_eq_mul, ← hd g, frobenius_def]

theorem exists_isPBasis_residueField {R : Type*} [CommRing R] [CharP R p] (hF : (frobenius R p).Finite) (P : Ideal R)
    [P.IsPrime] (L : Type u) [CommRing L] [Algebra R L] [IsLocalization.AtPrime L P] [IsLocalRing L]
    [CharP (ResidueField L) p] : ∃ (d : ℕ) (b : Fin d → ResidueField L), IsPBasis p b := by
  classical
  obtain ⟨G, hG⟩ := exists_finset_sum_pow_mul_of_frobenius_finite p hF
  set k := ResidueField L
  let f : R →+* k := (residue L).comp (algebraMap R L)
  have hfin : QuasiExcellentResolution.IsFiniteOverPthPowers p k := by
    refine ⟨⟨G.image f, ?_⟩⟩
    rw [eq_top_iff]
    intro z _
    obtain ⟨w, rfl⟩ := residue_surjective z
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl w
    obtain ⟨c, hc⟩ := hG (a * (s : R) ^ (p - 1))
    have hs : f s ≠ 0 := by
      intro h0
      have hu : IsUnit (algebraMap R L s) := IsLocalization.map_units L s
      exact (residue_ne_zero_iff_isUnit _).2 hu h0
    have hkey : residue L (IsLocalization.mk' L a s) * f s ^ p = ∑ g ∈ G, f (c g) ^ p * f g := by
      have h1 : IsLocalization.mk' L a s * algebraMap R L s ^ p = algebraMap R L (a * (s : R) ^ (p - 1)) := by
        have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.out.one_lt.le).symm
        conv_lhs => rw [hp1, pow_succ, ← mul_assoc, mul_comm _ (algebraMap R L s ^ (p - 1)), mul_assoc,
          IsLocalization.mk'_spec]
        rw [map_mul, map_pow, mul_comm]
      have h2 := congrArg (residue L) h1
      rw [map_mul, map_pow] at h2
      have h3 : residue L (IsLocalization.mk' L a s) * f s ^ p = f (a * (s : R) ^ (p - 1)) := h2
      rw [h3, hc]
      simp only [f, RingHom.comp_apply, map_sum, map_mul, map_pow]
    have hz : residue L (IsLocalization.mk' L a s) = ∑ g ∈ G, (f (c g) / f s) ^ p * f g := by
      have hsp : f s ^ p ≠ 0 := pow_ne_zero _ hs
      calc residue L (IsLocalization.mk' L a s)
          = residue L (IsLocalization.mk' L a s) * f s ^ p / f s ^ p := (mul_div_cancel_right₀ _ hsp).symm
        _ = (∑ g ∈ G, f (c g) ^ p * f g) / f s ^ p := by rw [hkey]
        _ = ∑ g ∈ G, (f (c g) / f s) ^ p * f g := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [div_pow]; ring
    rw [hz]
    refine Submodule.sum_mem _ fun g hg => ?_
    have : (f (c g) / f s) ^ p * f g =
        (⟨(f (c g) / f s) ^ p, ⟨f (c g) / f s, by simp [frobenius_def, div_pow]⟩⟩ : QuasiExcellentResolution.pthPowers p k) • f g := rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simpa using ⟨g, hg, rfl⟩))
  obtain ⟨d, b, hb⟩ := QuasiExcellentResolution.EmbeddedResolutionComparison.hasFinitePBasis_of_isFiniteOverPthPowers p k hfin
  exact ⟨d, b, hb⟩

end

end PBasisLocalization
end CompletedCoordinateChart
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
