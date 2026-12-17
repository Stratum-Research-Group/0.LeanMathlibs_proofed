import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.RingHom.Flat
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatIdealDescent.LocalizationMaps
universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatIdealDescent.map_localization_eq_of_flat {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (hφ : φ.Flat)
    (Q : Ideal S) [Q.IsPrime] (I J : Ideal R) (h : I.map φ = J.map φ) :
    I.map (algebraMap R (Localization.AtPrime (Q.comap φ))) =
      J.map (algebraMap R (Localization.AtPrime (Q.comap φ))) := by
  set P := Q.comap φ
  let ψ := Localization.localRingHom P Q φ rfl
  have hψ : ψ.Flat := RingHom.Flat.localRingHom hφ Q P rfl
  let _ : Algebra (Localization.AtPrime P) (Localization.AtPrime Q) := ψ.toAlgebra
  have : Module.Flat (Localization.AtPrime P) (Localization.AtPrime Q) := hψ
  have : IsLocalHom (algebraMap (Localization.AtPrime P) (Localization.AtPrime Q)) :=
    Localization.isLocalHom_localRingHom P Q φ rfl
  have : Module.FaithfullyFlat (Localization.AtPrime P) (Localization.AtPrime Q) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  have key : ∀ K : Ideal R, (K.map (algebraMap R (Localization.AtPrime P))).map
      (algebraMap (Localization.AtPrime P) (Localization.AtPrime Q)) =
      (K.map φ).map (algebraMap S (Localization.AtPrime Q)) := by
    intro K
    rw [Ideal.map_map, Ideal.map_map]
    congr 1
    ext x
    exact Localization.localRingHom_to_map P Q φ rfl x
  rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := Localization.AtPrime Q)
      (I.map (algebraMap R (Localization.AtPrime P))),
    ← Ideal.comap_map_eq_self_of_faithfullyFlat (B := Localization.AtPrime Q)
      (J.map (algebraMap R (Localization.AtPrime P))), key, key, h]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatIdealDescent.exists_mul_mem_of_map_localization_le {R : Type u} [CommRing R] (P : Ideal R) [P.IsPrime] (I J : Ideal R) (hI : I.FG)
    (h : I.map (algebraMap R (Localization.AtPrime P)) ≤ J.map (algebraMap R (Localization.AtPrime P))) :
    ∃ s ∉ P, ∀ i ∈ I, s * i ∈ J := by
  classical
  obtain ⟨t, rfl⟩ := hI
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨1, fun h1 => (inferInstance : P.IsPrime).ne_top ((Ideal.eq_top_iff_one P).mpr h1), fun i hi => ?_⟩
    simp only [Finset.coe_empty, Ideal.span_empty, Ideal.mem_bot] at hi
    simp [hi]
  | insert a t hat ih =>
    have hsub : Ideal.span (t : Set R) ≤ Ideal.span ((insert a t : Finset R) : Set R) :=
      Ideal.span_mono (by simp [Set.subset_insert])
    obtain ⟨st, hst, Ht⟩ := ih ((Ideal.map_mono hsub).trans h)
    have ha : algebraMap R (Localization.AtPrime P) a ∈ J.map (algebraMap R (Localization.AtPrime P)) :=
      h (Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp)))
    obtain ⟨⟨⟨j, hj⟩, m⟩, hm⟩ := (IsLocalization.mem_map_algebraMap_iff P.primeCompl _).mp ha
    rw [← map_mul] at hm
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists P.primeCompl (Localization.AtPrime P)).mp hm
    have hsa : ((c : R) * m) * a ∈ J := by
      have : (c : R) * (a * m) = (c : R) * j := hc
      rw [show ((c : R) * m) * a = (c : R) * (a * m) by ring, this]
      exact J.mul_mem_left _ hj
    have hcm : (c : R) * (m : R) ∉ P := (P.primeCompl.mul_mem c.2 m.2)
    refine ⟨((c : R) * m) * st, fun hmem => ?_, fun i hi => ?_⟩
    · rcases Ideal.IsPrime.mem_or_mem inferInstance hmem with h1 | h1
      exacts [hcm h1, hst h1]
    · rw [Finset.coe_insert, Ideal.span_insert, Submodule.mem_sup] at hi
      obtain ⟨y, hy, z, hz, rfl⟩ := hi
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hy
      have e : ((c : R) * m) * st * (r * a + z) =
          (r * st) * (((c : R) * m) * a) + ((c : R) * m) * (st * z) := by
        ring
      rw [e]
      exact J.add_mem (J.mul_mem_left _ hsa) (J.mul_mem_left _ (Ht z hz))

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatIdealDescent.LocalizationMaps
