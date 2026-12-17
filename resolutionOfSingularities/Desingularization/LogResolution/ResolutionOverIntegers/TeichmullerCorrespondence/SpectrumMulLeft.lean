import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltNormApproximation
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace CharpolyRootIffAlgHomEval

variable {K R : Type u} [Field K] [CommRing R] [Algebra K R]

theorem isUnit_mulLeft_iff [Module.Finite K R] (d : R) :
    IsUnit (LinearMap.mulLeft K d) ↔ IsUnit d := by
  constructor
  · intro h
    rw [Module.End.isUnit_iff] at h
    obtain ⟨y, hy⟩ := h.2 1
    have hy' : d * y = 1 := by simpa using hy
    exact ⟨⟨d, y, hy', by rw [mul_comm]; exact hy'⟩, rfl⟩
  · intro h
    have e : LinearMap.mulLeft K d = Algebra.lmul K R d := by ext; simp
    rw [e]; exact h.map _

theorem mem_spectrum_mulLeft_iff [Module.Finite K R] (c : R) (x : K) :
    x ∈ spectrum K (LinearMap.mulLeft K c) ↔ ¬ IsUnit (algebraMap K R x - c) := by
  rw [spectrum.mem_iff, ← isUnit_mulLeft_iff (K := K)]
  have : algebraMap K (Module.End K R) x - LinearMap.mulLeft K c =
      LinearMap.mulLeft K (algebraMap K R x - c) := by
    ext y; simp [Algebra.algebraMap_eq_smul_one, sub_mul]
  rw [this]

theorem exists_algHom_eq_zero_of_not_isUnit [IsAlgClosed K] [Module.Finite K R] (d : R) (hd : ¬ IsUnit d) :
    ∃ ψ : R →ₐ[K] K, ψ d = 0 := by
  obtain ⟨M, hM, hdM⟩ := exists_max_ideal_of_mem_nonunits hd
  let _ := Ideal.Quotient.field M
  have hbij : Function.Bijective (algebraMap K (R ⧸ M)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let e : K ≃ₐ[K] R ⧸ M := AlgEquiv.ofBijective (Algebra.ofId K (R ⧸ M)) hbij
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ K M), ?_⟩
  simp [Ideal.Quotient.eq_zero_iff_mem.mpr hdM]

end CharpolyRootIffAlgHomEval

open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CharpolyRootIffAlgHomEval in
theorem charpolyRootIffAlgHomEval : CharpolyRootIffAlgHomEval.{u} := by
  intro K R _ _ _ _ _ c x
  rw [← Module.End.mem_spectrum_iff_isRoot_charpoly (LinearMap.mulLeft K c) x,
    mem_spectrum_mulLeft_iff (K := K)]
  constructor
  · intro h
    obtain ⟨ψ, hψ⟩ := exists_algHom_eq_zero_of_not_isUnit (K := K) _ h
    refine ⟨ψ, ?_⟩
    rw [map_sub, AlgHom.commutes] at hψ
    simpa using (sub_eq_zero.mp hψ).symm
  · rintro ⟨ψ, hψ⟩ hu
    have := hu.map ψ
    rw [map_sub, AlgHom.commutes, hψ] at this
    simp at this

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
