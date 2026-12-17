import Mathlib
universe u
namespace Desingularization.SemistableReduction.LevelSubrings.EventuallyUniformizerOfVertexValuation

open IsLocalRing

theorem exists_not_mem_mul_mem_map_comap_of_etale {B E : Type u} [CommRing B] [CommRing E] (φ : B →+* E) (hφ : φ.Etale) (q : Ideal E) [q.IsPrime]
    {a : E} (ha : a ∈ q) : ∃ s : E, s ∉ q ∧ s * a ∈ (q.comap φ).map φ := by
  classical
  letI : Algebra B E := φ.toAlgebra
  have hφa : algebraMap B E = φ := rfl
  have : Algebra.Etale B E := by rw [← RingHom.etale_algebraMap, hφa]; exact hφ
  set Q : Ideal B := q.comap φ with hQ
  haveI : Q.IsPrime := Ideal.comap_isPrime _ _
  let Eq := Localization.AtPrime q
  let Bq := Localization.AtPrime Q
  have : Algebra.FormallyUnramified E Eq := Algebra.FormallyUnramified.of_isLocalization q.primeCompl
  have : Algebra.FormallyUnramified B Eq := Algebra.FormallyUnramified.comp B E Eq
  letI : Algebra Bq Eq := (Localization.localRingHom Q q φ rfl).toAlgebra
  have htow : ∀ x : B, algebraMap Bq Eq (algebraMap B Bq x) = algebraMap B Eq x := by
    intro x
    change Localization.localRingHom Q q φ rfl (algebraMap B Bq x) = _
    rw [Localization.localRingHom_to_map, IsScalarTower.algebraMap_apply B E Eq]; rfl
  have : IsScalarTower B Bq Eq := IsScalarTower.of_algebraMap_eq fun x => (htow x).symm
  have : IsLocalHom (algebraMap Bq Eq) := by
    change IsLocalHom (Localization.localRingHom Q q φ rfl); infer_instance
  have : Algebra.EssFiniteType B E := inferInstance
  have : Algebra.EssFiniteType E Eq := Algebra.EssFiniteType.of_isLocalization _ q.primeCompl
  have : Algebra.EssFiniteType B Eq := Algebra.EssFiniteType.comp B E Eq
  have : Algebra.EssFiniteType Bq Eq := Algebra.EssFiniteType.of_comp B Bq Eq
  have : Algebra.FormallyUnramified Bq Eq := Algebra.FormallyUnramified.of_restrictScalars B Bq Eq
  have hmap := Algebra.FormallyUnramified.map_maximalIdeal (R := Bq) (S := Eq)
  rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, ← IsScalarTower.algebraMap_eq,
    IsScalarTower.algebraMap_eq B E Eq, ← Ideal.map_map] at hmap
  have hmem : algebraMap E Eq a ∈ maximalIdeal Eq := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.mem_map_of_mem _ ha
  rw [← hmap] at hmem
  obtain ⟨⟨i, s⟩, hs⟩ := (IsLocalization.mem_map_algebraMap_iff q.primeCompl Eq).1 hmem
  simp only at hs
  rw [← map_mul] at hs
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists q.primeCompl Eq).1 hs
  refine ⟨c * s, fun h => ?_, ?_⟩
  · rcases (inferInstance : q.IsPrime).mem_or_mem h with h1 | h1
    · exact c.2 h1
    · exact s.2 h1
  · have : (c : E) * s * a = c * i := by rw [← hc]; ring
    rw [this]
    exact Ideal.mul_mem_left _ _ i.2

end Desingularization.SemistableReduction.LevelSubrings.EventuallyUniformizerOfVertexValuation
