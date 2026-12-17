import Foliation.Curves.Local.Uniformization.DerivationCotangentLinearPart
import Foliation.Algebra.DerivationAlgebraicExtension
import Foliation.Algebra.EssentiallyEtaleDefs
import Foliation.Curves.LocalToGlobal.CotangentQuotientConnection
import Foliation.Curves.LocalToGlobal.KummerGrading
import Foliation.Curves.LocalToGlobal.EssentiallyEtaleLocalFacts

universe u

namespace Foliation.Curves.LocalToGlobal

open IsLocalRing

section Flat

variable {k S R : Type*} [Field k] [CharZero k] [CommRing S] [CommRing R] [Algebra S R] [IsLocalRing S]
  [IsLocalRing R] [IsLocalHom (algebraMap S R)] [Algebra k S] [Algebra k R]

theorem derivation_mem_maximal_iff_of_unramified (hm : (maximalIdeal S).map (algebraMap S R) = maximalIdeal R)
    (halg : Algebra.IsAlgebraic (ResidueField S) (ResidueField R))
    (V : Derivation k R R) (VS : Derivation k S S)
    (hcomp : ∀ s, V (algebraMap S R s) = algebraMap S R (VS s)) :
    (∀ r, V r ∈ maximalIdeal R) ↔ ∀ s, VS s ∈ maximalIdeal S := by
  refine ⟨fun hV s => Local.Uniformization.derivation_mem_maximalIdeal_of_comp V VS hcomp hV s, fun hVS => ?_⟩
  have hVm : ∀ x ∈ maximalIdeal R, V x ∈ maximalIdeal R := by
    intro x hx
    rw [← hm] at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨s, hs, rfl⟩ := hy
      rw [hcomp]; exact Local.Uniformization.algebraMap_mem_maximalIdeal_of_mem (hVS s)
    | zero => rw [map_zero]; exact zero_mem _
    | add y z hy' hz' hy hz => rw [map_add]; exact add_mem hy hz
    | smul c y hy' hy =>
      have hyR : y ∈ maximalIdeal R := by rw [← hm]; exact hy'
      rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (Ideal.mul_mem_left _ _ hy) (Ideal.mul_mem_right _ _ hyR)
  have hcz : CharZero (ResidueField S) :=
    charZero_of_injective_ringHom (f := (residue S).comp (algebraMap k S)) (RingHom.injective _)
  have hD : ∀ a : ResidueField R, residueDerivation V hVm a = 0 := by
    intro a
    refine Algebra.derivation_eq_zero_of_isAlgebraic (E := ResidueField S) _ ?_ (halg.isAlgebraic a)
    intro c
    obtain ⟨s, rfl⟩ := residue_surjective c
    show residueDerivation V hVm (residue R (algebraMap S R s)) = 0
    rw [residueDerivation_residue, hcomp, residue_eq_zero_iff]
    exact Local.Uniformization.algebraMap_mem_maximalIdeal_of_mem (hVS s)
  intro x
  have := hD (residue R x)
  rw [residueDerivation_residue, residue_eq_zero_iff] at this
  exact this

theorem isGood_iff_of_flat_unramified [Module.Flat S R]
    (hm : (maximalIdeal S).map (algebraMap S R) = maximalIdeal R)
    (halg : Algebra.IsAlgebraic (ResidueField S) (ResidueField R))
    (V : Derivation k R R) (VS : Derivation k S S)
    (hcomp : ∀ s, V (algebraMap S R s) = algebraMap S R (VS s)) :
    Statement.RankOne.IsLogCanonical k VS ↔ Statement.RankOne.IsLogCanonical k V := by
  have hiff := derivation_mem_maximal_iff_of_unramified hm halg V VS hcomp
  rw [Local.Uniformization.isGood_iff_derivationLinearPart, Local.Uniformization.isGood_iff_derivationLinearPart]
  by_cases hV : ∀ r, V r ∈ maximalIdeal R
  · have hVS := hiff.mp hV
    have n1 : ¬ ∃ s, VS s ∉ maximalIdeal S := fun ⟨s, hs⟩ => hs (hVS s)
    have n2 : ¬ ∃ r, V r ∉ maximalIdeal R := fun ⟨r, hr⟩ => hr (hV r)
    rw [or_iff_right n1, or_iff_right n2]
    exact ⟨fun ⟨_, h⟩ => ⟨hV, by rwa [Local.Uniformization.isNilpotent_derivationLinearPart_iff_of_flat hm V VS hcomp hV hVS]⟩,
      fun ⟨_, h⟩ => ⟨hVS, by rwa [← Local.Uniformization.isNilpotent_derivationLinearPart_iff_of_flat hm V VS hcomp hV hVS]⟩⟩
  · have hVS : ¬ ∀ s, VS s ∈ maximalIdeal S := fun h => hV (hiff.mpr h)
    push Not at hV hVS
    exact ⟨fun _ => Or.inl hV, fun _ => Or.inl hVS⟩

end Flat

theorem isGood_iff_of_essentiallyEtale (hEt : FlatUnramifiedOfEssEtaleLocal.{u}) {k : Type*} [Field k] [CharZero k] {S R : Type u} [CommRing S]
    [CommRing R] [Algebra S R] [IsLocalRing S] [IsLocalRing R] [IsLocalHom (algebraMap S R)] [Algebra k S]
    [Algebra k R] (hess : Algebra.EssentiallyEtale S R) (V : Derivation k R R) (VS : Derivation k S S)
    (hcomp : ∀ s, V (algebraMap S R s) = algebraMap S R (VS s)) :
    Statement.RankOne.IsLogCanonical k VS ↔ Statement.RankOne.IsLogCanonical k V := by
  obtain ⟨hfl, hm, halg⟩ := hEt S R hess
  exact isGood_iff_of_flat_unramified hm halg V VS hcomp

theorem shifted_derivation_isGood (hEt : FlatUnramifiedOfEssEtaleLocal.{u}) {k L : Type u} [Field k] [CharZero k] [Field L]
    [Algebra k L] (A B : Subalgebra k L) (hAB : A ≤ B) [IsLocalRing A] [IsLocalRing B]
    (hloc : IsLocalHom (Subalgebra.inclusion hAB).toRingHom)
    (hess : @Algebra.EssentiallyEtale A B _ _ (Subalgebra.inclusion hAB).toRingHom.toAlgebra)
    (D : Derivation k L L) (hA : ∀ x ∈ A, D x ∈ A) (hB : ∀ x ∈ B, D x ∈ B)
    (hgood : Statement.RankOne.IsLogCanonical k (restrictDerivationToSubalgebra B D hB)) : Statement.RankOne.IsLogCanonical k (restrictDerivationToSubalgebra A D hA) := by
  letI : Algebra A B := (Subalgebra.inclusion hAB).toRingHom.toAlgebra
  haveI : IsLocalHom (algebraMap A B) := hloc
  exact (isGood_iff_of_essentiallyEtale hEt hess (restrictDerivationToSubalgebra B D hB) (restrictDerivationToSubalgebra A D hA) (fun s => rfl)).mpr hgood

end Foliation.Curves.LocalToGlobal
