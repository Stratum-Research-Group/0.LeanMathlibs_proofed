import Foliation.Algebra.ZariskiMainTheoremLocalEtaleStatement

universe u

namespace Foliation.Algebra

open IsLocalRing

theorem zariskiMainLocalEtale : ZariskiMainLocalEtale.{u} := by
  intro P B _ _ _ _ hB b
  obtain ⟨E, _, _, hE, q, hq, ⟨e⟩⟩ := hB
  have : Algebra.EssFiniteType E (Localization.AtPrime q) :=
    Algebra.EssFiniteType.of_isLocalization _ q.primeCompl
  have : Algebra.EssFiniteType P (Localization.AtPrime q) := Algebra.EssFiniteType.comp P E _
  have : Algebra.FormallyEtale E (Localization.AtPrime q) :=
    Algebra.FormallyEtale.of_isLocalization q.primeCompl
  have : Algebra.FormallyEtale P (Localization.AtPrime q) := Algebra.FormallyEtale.comp P E _
  have : Algebra.QuasiFiniteAt P q := inferInstance
  have hZ := Algebra.ZariskisMainProperty.of_finiteType (R := P) q
  rw [Algebra.zariskisMainProperty_iff] at hZ
  obtain ⟨r, hrq, hrint, hr⟩ := hZ
  obtain ⟨⟨x, s⟩, hxs⟩ := IsLocalization.mk'_surjective q.primeCompl (e.symm b)
  dsimp only at hxs
  obtain ⟨m, hm⟩ := hr x
  obtain ⟨n, hn⟩ := hr (s : E)
  let f : E →ₐ[P] B := e.toAlgHom.comp (IsScalarTower.toAlgHom P E (Localization.AtPrime q))
  have hX : IsIntegral P (r ^ (m + n) * x) := by
    rw [pow_add, mul_comm (r ^ m), mul_assoc]; exact (hrint.pow n).mul hm
  have hS : IsIntegral P (r ^ (m + n) * s) := by
    rw [pow_add, mul_assoc]; exact (hrint.pow m).mul hn
  have hSq : r ^ (m + n) * (s : E) ∈ q.primeCompl :=
    fun h => (q.primeCompl.mul_mem (q.primeCompl.pow_mem hrq (m + n)) s.2) h
  refine ⟨f (r ^ (m + n) * x), f (r ^ (m + n) * s), hX.map f, hS.map f, ?_, ?_⟩
  · rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
    exact (IsLocalization.map_units (Localization.AtPrime q) ⟨_, hSq⟩).map e
  · have h := IsLocalization.mk'_spec (Localization.AtPrime q) x s
    have key : e.symm b * algebraMap E (Localization.AtPrime q) (r ^ (m + n) * s) =
        algebraMap E (Localization.AtPrime q) (r ^ (m + n) * x) := by
      rw [← hxs, map_mul, map_mul, mul_left_comm, h]
    have h2 := congrArg e key
    rw [map_mul, AlgEquiv.apply_symm_apply] at h2
    exact h2
