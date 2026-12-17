import Mathlib
import Foliation.Curves.GaloisCharts.AdjoinRootOfUnitEtale
import Foliation.Compat.Families.IntegralElementsEtale

namespace Foliation.Curves.GaloisCharts
open Polynomial

universe u

theorem isIntegrallyClosed_of_etale_of_normal {P B : Type u} [CommRing P] [IsDomain P] [IsIntegrallyClosed P] [CommRing B]
    [IsDomain B] [Algebra P B] [Algebra.Etale P B] (hinj : Function.Injective (algebraMap P B)) :
    IsIntegrallyClosed B := by
  refine (isIntegrallyClosed_iff (FractionRing B)).2 fun {x} hx => ?_
  have hinj' : Function.Injective (algebraMap P (FractionRing B)) := by
    rw [IsScalarTower.algebraMap_eq P B (FractionRing B)]
    exact (IsFractionRing.injective B (FractionRing B)).comp hinj
  obtain ⟨b, hb⟩ := Desingularization.SemistableReduction.BallFamilies.UnramifiedOverMonoidAlgebraGood.exists_eq_algebraMap_of_isIntegral_of_etale (P := P) (B := B) hinj' (fun z => by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := B) z
    exact ⟨a, b, IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb, rfl⟩) x hx
  exact ⟨b, hb.symm⟩

theorem adjoinRootAndUnityEtaleIntegralClosure : AdjoinRootAndUnityEtaleIntegralClosure.{u} := by
  intro R L _ _ _ _ _ hinj m hm G hG g ζ hg hζ hgen

  let R1 : Subalgebra R L := Algebra.adjoin R {g}
  have hst1 : Algebra.IsStandardEtale R R1 := adjoinRootOfUnitStandardEtale R L hinj m hm G hG g hg
  have hinj1 : Function.Injective (algebraMap R R1) := by
    intro a b h
    apply hinj
    have := congrArg (fun y : R1 => (y : L)) h
    simpa using this
  have hic1 : IsIntegrallyClosed R1 := isIntegrallyClosed_of_etale_of_normal hinj1

  let R2 : Subalgebra R1 L := Algebra.adjoin R1 {ζ}
  have hm1 : IsUnit (m : R1) := by simpa using hm.map (algebraMap R R1)
  have hst2 : Algebra.IsStandardEtale R1 R2 :=
    adjoinRootOfUnitStandardEtale R1 L Subtype.val_injective m hm1 1 isUnit_one ζ (by simp [hζ])
  have het : Algebra.Etale R R2 := Algebra.Etale.comp R R1 R2
  have hm0 : m ≠ 0 := by
    rintro rfl; simp at hm
  have hgi : IsIntegral R g := ⟨X ^ m - C G, monic_X_pow_sub_C G hm0, by simp [hg]⟩
  have hζi : IsIntegral R ζ := ⟨X ^ m - C 1, monic_X_pow_sub_C 1 hm0, by simp [hζ]⟩
  have hgR2 : g ∈ R2 := by
    have h := R2.algebraMap_mem (⟨g, Algebra.subset_adjoin rfl⟩ : R1)
    simpa using h
  have hζR2 : ζ ∈ R2 := Algebra.subset_adjoin rfl
  have hadjR2 : ∀ z ∈ Algebra.adjoin R ({g, ζ} : Set L), z ∈ R2 := by
    intro z hz
    have : Algebra.adjoin R ({g, ζ} : Set L) ≤ R2.restrictScalars R := by
      rw [Algebra.adjoin_le_iff]
      rintro _ (rfl | rfl)
      · exact hgR2
      · exact hζR2
    exact this hz
  have hR2adj : ∀ z ∈ R2, z ∈ Algebra.adjoin R ({g, ζ} : Set L) := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx; subst hx
      exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
    | algebraMap r =>
      have hr : (r : L) ∈ Algebra.adjoin R ({g} : Set L) := r.2
      exact Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _)) hr
    | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy
  letI : CommRing R2 := R2.toCommRing
  letI a2L : Algebra R2 L := R2.toAlgebra
  letI aR2 : Algebra R R2 := inferInstance
  letI : Algebra.Etale R R2 := het
  let aRL : Algebra R L := inferInstance
  letI htow : @IsScalarTower R R2 L aR2.toSMul a2L.toSMul aRL.toSMul :=
    @IsScalarTower.of_algebraMap_eq R R2 L inferInstance R2.toCommSemiring inferInstance
      aR2 a2L aRL (fun _ => rfl)
  have heq : integralClosure R L = R2.restrictScalars R := by
    apply le_antisymm
    · intro x hx
      have hx' : IsIntegral R2 x := (show IsIntegral R x from hx).tower_top
      have hfrac : ∀ z : L, ∃ a b : R2, algebraMap R2 L b ≠ 0 ∧ z = algebraMap R2 L a / algebraMap R2 L b := by
        intro z
        obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hgen z
        exact ⟨⟨a, hadjR2 a ha⟩, ⟨b, hadjR2 b hb⟩, hb0, rfl⟩
      have h := Desingularization.SemistableReduction.BallFamilies.UnramifiedOverMonoidAlgebraGood.exists_eq_algebraMap_of_isIntegral_of_etale
        (P := R) (B := R2) (K := L) hinj hfrac x hx'
      obtain ⟨b, hb⟩ := h
      rw [hb]; exact b.2
    · intro x hx
      have hle : Algebra.adjoin R ({g, ζ} : Set L) ≤ integralClosure R L := by
        rw [Algebra.adjoin_le_iff]
        rintro _ (rfl | rfl)
        · exact hgi
        · exact hζi
      exact hle (hR2adj x hx)
  have het' : Algebra.Etale R (R2.restrictScalars R) := het
  exact Algebra.Etale.of_equiv (Subalgebra.equivOfEq _ _ heq.symm)

end Foliation.Curves.GaloisCharts
