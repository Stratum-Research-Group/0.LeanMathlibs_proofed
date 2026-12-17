import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.FirstHomologyCotangent.Composition
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.FirstHomologyCotangent.FirstHomologyCotangent
open Algebra Polynomial KaehlerDifferential
open scoped TensorProduct
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.CohomologicalFlatness

section
variable {O O' : Type u} [CommRing O] [CommRing O'] [Algebra O O'] (z : O')

def localizationSubmonoid : Subalgebra O O' where
  carrier := {a | ∃ b s : O[X], IsUnit (aeval z s) ∧ a * aeval z s = aeval z b}
  mul_mem' := by
    rintro a a' ⟨b, s, hs, h⟩ ⟨b', s', hs', h'⟩
    exact ⟨b * b', s * s', by rw [map_mul]; exact hs.mul hs', by rw [map_mul, map_mul, ← h, ← h']; ring⟩
  add_mem' := by
    rintro a a' ⟨b, s, hs, h⟩ ⟨b', s', hs', h'⟩
    exact ⟨b * s' + b' * s, s * s', by rw [map_mul]; exact hs.mul hs', by
      simp only [map_mul, map_add]; rw [← h, ← h']; ring⟩
  algebraMap_mem' := fun r => ⟨C r, 1, by simp, by simp⟩

theorem aeval_mem_adjoin (f : O[X]) : aeval z f ∈ Algebra.adjoin O {z} := by
  rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨f, rfl⟩

theorem exists_aeval_eq_of_mem_adjoin {x : O'} (hx : x ∈ Algebra.adjoin O {z}) : ∃ f : O[X], aeval z f = x := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx; exact hx

theorem adjoin_le_localizationSubalgebra : Algebra.adjoin O {z} ≤ localizationSubmonoid (O := O) z :=
  Algebra.adjoin_le (Set.singleton_subset_iff.2 ⟨X, 1, by simp, by simp⟩)

end

theorem isCohomologicallyFlat_localizationSubmonoid (A : Type u) {O O' : Type u} [CommRing A] [CommRing O] [CommRing O'] [IsDomain O'] [Algebra A O] [Algebra A O']
    [Algebra O O'] [IsScalarTower A O O'] (z : O') (g : O[X]) (hg : g.Monic) (hz : aeval z g = 0)
    (hmin : ∀ f : O[X], aeval z f = 0 → g ∣ f) (hd : aeval z (derivative g) ≠ 0) : IsCohomologicallyFlat A O (localizationSubmonoid (O := O) z) := by
  let zz : Algebra.adjoin O {z} := ⟨z, Algebra.self_mem_adjoin_singleton O z⟩
  let _ : Algebra (Algebra.adjoin O {z}) (localizationSubmonoid (O := O) z) := (Subalgebra.inclusion (adjoin_le_localizationSubalgebra z)).toRingHom.toAlgebra
  have t1 : IsScalarTower O (Algebra.adjoin O {z}) (localizationSubmonoid (O := O) z) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have t2 : IsScalarTower A (Algebra.adjoin O {z}) (localizationSubmonoid (O := O) z) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hco : ∀ f : O[X], ((aeval zz f : Algebra.adjoin O {z}) : O') = aeval z f := fun f =>
    (aeval_algHom_apply (Algebra.adjoin O {z}).val zz f).symm
  have hmono : IsMonomorphism O (Algebra.adjoin O {z}) zz g :=
    ⟨hg, Subtype.ext ((hco g).trans hz), fun f hf => hmin f (by rw [← hco, hf]; rfl), fun b => by
      obtain ⟨f, hf⟩ := exists_aeval_eq_of_mem_adjoin z b.2
      exact ⟨f, Subtype.ext ((hco f).trans hf)⟩⟩
  have hd' : aeval zz (derivative g) ≠ 0 := fun h0 => hd (by rw [← hco, h0]; rfl)
  let M : Submonoid (Algebra.adjoin O {z}) := (IsUnit.submonoid O').comap (Algebra.adjoin O {z}).val.toRingHom.toMonoidHom
  have hloc : IsLocalization M (localizationSubmonoid (O := O) z) := by
    rw [isLocalization_iff]
    refine ⟨fun y => ?_, fun a => ?_, fun {x y} hxy => ?_⟩
    · obtain ⟨u, hu⟩ : IsUnit ((y : Algebra.adjoin O {z}) : O') := y.2
      obtain ⟨f, hf⟩ := exists_aeval_eq_of_mem_adjoin z (y : Algebra.adjoin O {z}).2
      have hinv : ((u⁻¹ : O'ˣ) : O') ∈ localizationSubmonoid (O := O) z :=
        ⟨1, f, by rw [hf, ← hu]; exact u.isUnit, by rw [hf, ← hu]; simp⟩
      refine isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext ?_⟩
      change ((y : Algebra.adjoin O {z}) : O') * ((u⁻¹ : O'ˣ) : O') = 1
      rw [← hu]; simp
    · obtain ⟨b, s, hs, h⟩ := a.2
      exact ⟨(⟨aeval z b, aeval_mem_adjoin z b⟩, ⟨⟨aeval z s, aeval_mem_adjoin z s⟩, hs⟩), Subtype.ext h⟩
    · have : x = y := Subtype.ext (congrArg (fun t : localizationSubmonoid (O := O) z => (t : O')) hxy)
      exact ⟨1, by rw [this]⟩
  exact isCohomologicallyFlat_comp A O (Algebra.adjoin O {z}) (localizationSubmonoid (O := O) z) (good_of_mono A O (Algebra.adjoin O {z}) zz g hmono hd')
    (good_localization A (Algebra.adjoin O {z}) (localizationSubmonoid (O := O) z) M)

theorem cohomologicallyFlatOfIsSimple_of_cohomologicallyFlatOfCover (hc : CohomologicallyFlatOfCover.{u}) : CohomologicallyFlatOfIsSimple.{u} := by
  intro A O O' _ _ _ _ _ _ _ _ hS
  refine hc A O O' fun S => ?_
  obtain ⟨z, g, hg, hz, hmin, hd, hSz⟩ := hS S
  exact ⟨localizationSubmonoid z, fun a ha => hSz a ha, isCohomologicallyFlat_localizationSubmonoid A z g hg hz hmin hd⟩

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.CohomologicalFlatness
