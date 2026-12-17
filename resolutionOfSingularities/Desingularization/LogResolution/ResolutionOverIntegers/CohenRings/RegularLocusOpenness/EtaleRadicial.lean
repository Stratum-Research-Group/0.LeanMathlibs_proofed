import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FlatnessAndRelativePerfection
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Unramified.Finite
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.FaithfullyFlat.Descent
import Mathlib.Algebra.CharP.Lemmas
open TensorProduct

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity

namespace KaehlerDifferentialVanishing

variable {C B : Type u} [CommRing C] [CommRing B] [Algebra C B]

theorem isNilpotent_one_tmul_sub_tmul_one (p : ℕ) [Fact p.Prime] [CharP C p] (hp : ∀ b : B, b ^ p ∈ (algebraMap C B).range)
    (s : B) : IsNilpotent ((1 : B) ⊗ₜ[C] s - s ⊗ₜ[C] (1 : B)) := by
  rcases subsingleton_or_nontrivial (B ⊗[C] B) with h | h
  · exact ⟨1, Subsingleton.elim _ _⟩
  · have hch : CharP (B ⊗[C] B) p := by
      rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)]
      rw [← map_natCast (algebraMap C (B ⊗[C] B)), CharP.cast_eq_zero, map_zero]
    refine ⟨p, ?_⟩
    rw [sub_pow_char, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow]
    obtain ⟨c, hc⟩ := hp s
    rw [← hc, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul', sub_self]

theorem kaehlerDifferential_ideal_eq_bot (p : ℕ) [Fact p.Prime] [CharP C p] [Algebra.Etale C B]
    (hp : ∀ b : B, b ^ p ∈ (algebraMap C B).range) : KaehlerDifferential.ideal C B = ⊥ := by
  obtain ⟨t, ht, ht1⟩ := (Algebra.FormallyUnramified.iff_exists_tensorProduct (R := C) (S := B)).mp inferInstance
  have hle : KaehlerDifferential.ideal C B ≤ nilradical (B ⊗[C] B) := by
    rw [← KaehlerDifferential.span_range_eq_ideal, Ideal.span_le]
    rintro _ ⟨s, rfl⟩
    exact isNilpotent_one_tmul_sub_tmul_one p hp s
  have h1t : 1 - t ∈ KaehlerDifferential.ideal C B := by
    simp [KaehlerDifferential.ideal, RingHom.mem_ker, ht1]
  have hu : IsUnit t := by
    have := (mem_nilradical.mp (hle h1t)).isUnit_one_sub
    simpa using this
  have hgen : ∀ s : B, (1 : B) ⊗ₜ[C] s - s ⊗ₜ[C] (1 : B) = 0 := fun s =>
    (hu.mul_left_eq_zero).mp (ht s)
  rw [← KaehlerDifferential.span_range_eq_ideal, Ideal.span_eq_bot]
  rintro _ ⟨s, rfl⟩
  exact hgen s

end KaehlerDifferentialVanishing

theorem etaleRadicial_algebraMap_bijective (p : ℕ) [Fact p.Prime] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.EtaleRadicialAlgebraMapBijective.{u} p := by
  intro C B _ _ _ _ _ hspec hp
  have hff : Module.FaithfullyFlat C B := Module.FaithfullyFlat.of_comap_surjective hspec.2
  have hbot := KaehlerDifferentialVanishing.kaehlerDifferential_ideal_eq_bot p hp (C := C) (B := B)
  apply Module.FaithfullyFlat.bijective_of_tensorProduct (S := B)
  constructor
  · intro a b hab
    have := congrArg (Algebra.TensorProduct.lmul' C (S := B)) hab
    simpa [Algebra.TensorProduct.algebraMap_apply] using this
  · intro x
    refine ⟨Algebra.TensorProduct.lmul' C x, ?_⟩
    have hx : x - Algebra.TensorProduct.lmul' C x ⊗ₜ[C] (1 : B) ∈ KaehlerDifferential.ideal C B := by
      simp [KaehlerDifferential.ideal, RingHom.mem_ker]
    rw [hbot, Ideal.mem_bot, sub_eq_zero] at hx
    rw [hx]
    simp [Algebra.TensorProduct.algebraMap_apply]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity
