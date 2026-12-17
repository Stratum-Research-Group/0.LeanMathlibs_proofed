import Foliation.Curves.LocalToGlobal.GoodDerivationEtale
import Foliation.Curves.GlobalStep.VeryGoodPointStatements
import Foliation.Curves.GlobalStep.CotangentNilpotenceSubalgebra
import Foliation.Algebra.FaithfullyFlatDescent

open IsLocalRing Foliation.Statement.CompleteModels

set_option linter.style.haveILetI false

namespace Foliation.Curves.GlobalStep
universe u

theorem isRegularLocalRing_of_flat_of_map_maximalIdeal {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [IsLocalRing A] [IsNoetherianRing A]
    [hB : IsRegularLocalRing B] [IsLocalHom (algebraMap A B)] [Module.Flat A B]
    (hm : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B) : IsRegularLocalRing A := by
  have e := Local.Uniformization.cotangentBaseChangeEquiv (S := A) (R := B) hm
  have hfr : Module.finrank (ResidueField B) (CotangentSpace B) =
      Module.finrank (ResidueField A) (CotangentSpace A) := by
    rw [← e.finrank_eq, Module.finrank_baseChange]

  have hdim : ringKrullDim B ≤ ringKrullDim A := by
    have h := Ideal.height_le_height_add_of_liesOver (maximalIdeal A) (maximalIdeal B)
    rw [hm, Ideal.map_quotient_self, Ideal.height_bot, add_zero] at h
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
    exact_mod_cast h
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace, ← hfr]
  have := (IsRegularLocalRing.iff_finrank_cotangentSpace B).mp hB
  rw [this]; exact hdim

theorem isLogCanonicalAt_iff_isGood_restrictDerivationToSubalgebra {k L : Type*} [Field k] [Field L] [Algebra k L] (O : Subalgebra k L) [IsLocalRing O]
    (D : Derivation k L L) (hD : ∀ x ∈ O, D x ∈ O) :
    IsLogCanonicalAt k O D ↔ Statement.RankOne.IsLogCanonical k (LocalToGlobal.restrictDerivationToSubalgebra O D hD) := by
  unfold IsLogCanonicalAt Statement.RankOne.IsLogCanonical
  have hmax : maximalIdealOf k O = maximalIdeal O := maximalIdealOf_eq_maximalIdeal O
  rw [hmax]
  apply or_congr
  · constructor
    · rintro ⟨s, hs, h⟩
      refine ⟨⟨s, hs⟩, fun h' => h ?_⟩
      exact (isNonunitIn_iff_mem_maximalIdeal O _).2 h'
    · rintro ⟨s, h⟩
      refine ⟨s, s.2, fun h' => h ?_⟩
      exact (isNonunitIn_iff_mem_maximalIdeal O (LocalToGlobal.restrictDerivationToSubalgebra O D hD s)).1 h'
  · have hit : ∀ (z : O) (n : ℕ), (⇑D)^[n] (z : L) = (((⇑(LocalToGlobal.restrictDerivationToSubalgebra O D hD))^[n] z : O) : L) :=
      fun z n => iterate_coe_of_coe_apply O (⇑D) _ (fun z => rfl) z n
    apply forall_congr'; intro n
    constructor
    · rintro ⟨z, hz, hzu, hzn⟩
      refine ⟨⟨z, hz⟩, (isNonunitIn_iff_mem_maximalIdeal O ⟨z, hz⟩).1 hzu, fun h' => hzn ?_⟩
      rw [hit ⟨z, hz⟩ n]; exact ⟨_, h', rfl⟩
    · rintro ⟨z, hz, hzn⟩
      refine ⟨z, z.2, (isNonunitIn_iff_mem_maximalIdeal O z).2 hz, fun h' => hzn ?_⟩
      rw [hit z n] at h'
      obtain ⟨w, hw, hwe⟩ := h'
      rwa [← Subtype.ext hwe]

section Desc
variable {k F L : Type u} [Field k] [CharZero k] [Field F] [Field L] [Algebra k F] [Algebra k L]
  (ι : F →ₐ[k] L) (A : Subalgebra k F) (B : Subalgebra k L) (φ : A →+* B) (hφ : ∀ a : A, (φ a : L) = ι a)
include hφ

theorem isLogCanonicalAt_of_flat_unramified [IsLocalRing A] [IsLocalRing B] [IsLocalHom φ]
    (hfl : letI := φ.toAlgebra; Module.Flat A B)
    (hm : (maximalIdeal A).map φ = maximalIdeal B)
    (halg : letI := φ.toAlgebra; Algebra.IsAlgebraic (ResidueField A) (ResidueField B))
    (θF : Derivation k F F) (θL : Derivation k L L) (hθ : ∀ x, θL (ι x) = ι (θF x))
    (hA : ∀ x ∈ A, θF x ∈ A) (hB : ∀ x ∈ B, θL x ∈ B) (hg : IsLogCanonicalAt k B θL) : IsLogCanonicalAt k A θF := by
  letI := φ.toAlgebra
  haveI : IsLocalHom (algebraMap A B) := ‹IsLocalHom φ›
  rw [isLogCanonicalAt_iff_isGood_restrictDerivationToSubalgebra A θF hA]
  rw [isLogCanonicalAt_iff_isGood_restrictDerivationToSubalgebra B θL hB] at hg
  refine (LocalToGlobal.isGood_iff_of_flat_unramified hm halg (LocalToGlobal.restrictDerivationToSubalgebra B θL hB)
    (LocalToGlobal.restrictDerivationToSubalgebra A θF hA) (fun s => ?_)).2 hg
  apply Subtype.ext
  show θL ((φ s : B) : L) = ((φ (LocalToGlobal.restrictDerivationToSubalgebra A θF hA s) : B) : L)
  rw [hφ, hφ, LocalToGlobal.restrictDerivationToSubalgebra_apply, hθ]

theorem mem_of_flat_of_map_mem [IsLocalRing A] [IsLocalRing B] [IsLocalHom φ]
    (hfl : letI := φ.toAlgebra; Module.Flat A B) {x : F} {a b : F} (ha : a ∈ A) (hb : b ∈ A) (hb0 : b ≠ 0)
    (hxab : x * b = a) (hx : ι x ∈ B) : x ∈ A := by
  letI := φ.toAlgebra
  haveI : IsLocalHom (algebraMap A B) := ‹IsLocalHom φ›
  haveI : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hdvd : algebraMap A B ⟨b, hb⟩ ∣ algebraMap A B ⟨a, ha⟩ := by
    refine ⟨⟨ι x, hx⟩, Subtype.ext ?_⟩
    show (φ ⟨a, ha⟩ : L) = (φ ⟨b, hb⟩ : L) * ι x
    rw [hφ, hφ]; show ι a = ι b * ι x
    rw [← hxab, map_mul, mul_comm]
  obtain ⟨c, hc⟩ := (Algebra.faithfullyFlatDescentDivisibilityIdeals A B).1 _ _ hdvd
  have : x = (c : F) := by
    have h2 : a = b * (c : F) := congrArg Subtype.val hc
    rw [← hxab] at h2
    have h3 : b * x = b * (c : F) := by rw [mul_comm]; exact h2
    exact mul_left_cancel₀ hb0 h3
  rw [this]; exact c.2

theorem isNoetherianRing_of_flat [IsLocalRing A] [IsLocalRing B] [IsLocalHom φ] [IsNoetherianRing B]
    (hfl : letI := φ.toAlgebra; Module.Flat A B) : IsNoetherianRing A := by
  letI := φ.toAlgebra
  haveI : IsLocalHom (algebraMap A B) := ‹IsLocalHom φ›
  haveI : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hcm := (Algebra.faithfullyFlatDescentDivisibilityIdeals A B).2
  have hsm : StrictMono (fun I : Ideal A => I.map (algebraMap A B)) := by
    refine Monotone.strictMono_of_injective (fun I J h => Ideal.map_mono h) (fun I J h => ?_)
    rw [← hcm I, ← hcm J]; exact congrArg _ h
  have : WellFoundedGT (Ideal B) := inferInstance
  have hw : WellFoundedGT (Ideal A) := hsm.wellFoundedGT
  exact isNoetherian_iff'.2 hw

end Desc
end Foliation.Curves.GlobalStep
