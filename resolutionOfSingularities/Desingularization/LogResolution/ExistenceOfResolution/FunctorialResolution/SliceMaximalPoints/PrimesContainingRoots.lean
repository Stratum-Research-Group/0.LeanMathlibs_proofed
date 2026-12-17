import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Polynomial.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.PrimesContainingRoots
open Polynomial

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.exists_prime_ideal_containing_simple_root {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (g : ℤ[X]) (hm : g.Monic)
    (hirr : Irreducible (g.map (Int.castRingHom (ZMod p)))) (F : K[X]) (hF : F ≠ 0)
    (hdeg : F.natDegree < g.natDegree) :
    ∃ P : Ideal K[X], P.IsPrime ∧ g.map (Int.castRingHom K) ∈ P ∧ F ∉ P ∧
      (derivative g).map (Int.castRingHom K) ∉ P := by
  set gK := g.map (Int.castRingHom K) with hgK
  have hmap : gK = (g.map (Int.castRingHom (ZMod p))).map (ZMod.castHom (dvd_refl p) K) := by
    rw [hgK, Polynomial.map_map]
    congr 1
    exact RingHom.ext_int _ _
  have hsep : gK.Separable := by
    rw [hmap]
    exact (PerfectField.separable_of_irreducible hirr).map
  have hder : (derivative g).map (Int.castRingHom K) = derivative gK := by
    rw [hgK, Polynomial.derivative_map]
  rw [hder]
  have hsq : Squarefree gK := hsep.squarefree
  have hdegK : gK.natDegree = g.natDegree := hm.natDegree_map _
  have hnot : F ∉ (Ideal.span {gK}).radical := by
    intro hr
    obtain ⟨n, hn⟩ := hr
    rw [Ideal.mem_span_singleton] at hn
    have h1 : gK ∣ F := hsq.isRadical n F hn
    have h2 := Polynomial.natDegree_le_of_dvd h1 hF
    omega
  rw [Ideal.radical_eq_sInf, Submodule.mem_sInf] at hnot
  push Not at hnot
  obtain ⟨P, ⟨hle, hP⟩, hFP⟩ := hnot
  refine ⟨P, hP, hle (Ideal.subset_span rfl), hFP, fun hd => hP.ne_top ?_⟩
  obtain ⟨a, b, hab⟩ := hsep
  rw [Ideal.eq_top_iff_one, ← hab]
  exact P.add_mem (Ideal.mul_mem_left P _ (hle (Ideal.subset_span rfl))) (Ideal.mul_mem_left P _ hd)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.PrimesContainingRoots
