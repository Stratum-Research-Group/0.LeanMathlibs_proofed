import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedUnitWeights.UnitWeights
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.DegreeZeroSubfield
open DirectSum

universe u

section

section
variable {A : Type u} [CommRing A] [IsDomain A] (𝒜 : ℤ → AddSubgroup A)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.mem_of_degree_eq {i j : ℤ} {a : A} (h : a ∈ 𝒜 i) (e : i = j) : a ∈ 𝒜 j := by
  subst e
  exact h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.algebraMap_fractionRing_ne_zero {a : A} (ha : a ≠ 0) : algebraMap A (FractionRing A) a ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).2 ha

variable [SetLike.GradedMonoid 𝒜]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.degreeZeroSubfield : Subfield (FractionRing A) where
  carrier := {x | ∃ (l : ℤ) (a b : A), a ∈ 𝒜 l ∧ b ∈ 𝒜 l ∧
    x = algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) b}
  zero_mem' := ⟨0, 0, 1, zero_mem _, SetLike.GradedOne.one_mem, by simp⟩
  one_mem' := ⟨0, 1, 1, SetLike.GradedOne.one_mem, SetLike.GradedOne.one_mem, by simp⟩
  add_mem' := by
    rintro x y ⟨l, a, b, ha, hb, rfl⟩ ⟨l', a', b', ha', hb', rfl⟩
    by_cases hb0 : b = 0
    · exact ⟨l', a', b', ha', hb', by simp [hb0]⟩
    by_cases hb0' : b' = 0
    · exact ⟨l, a, b, ha, hb, by simp [hb0']⟩
    refine ⟨l + l', a * b' + b * a', b * b', add_mem (SetLike.mul_mem_graded ha hb')
      (SetLike.mul_mem_graded hb ha'), SetLike.mul_mem_graded hb hb', ?_⟩
    rw [div_add_div _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.algebraMap_fractionRing_ne_zero hb0) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.algebraMap_fractionRing_ne_zero hb0')]
    simp only [map_add, map_mul]
  mul_mem' := by
    rintro x y ⟨l, a, b, ha, hb, rfl⟩ ⟨l', a', b', ha', hb', rfl⟩
    exact ⟨l + l', a * a', b * b', SetLike.mul_mem_graded ha ha', SetLike.mul_mem_graded hb hb', by
      rw [div_mul_div_comm, map_mul, map_mul]⟩
  neg_mem' := by
    rintro x ⟨l, a, b, ha, hb, rfl⟩
    exact ⟨l, -a, b, neg_mem ha, hb, by rw [map_neg, neg_div]⟩
  inv_mem' := by
    rintro x ⟨l, a, b, ha, hb, rfl⟩
    exact ⟨l, b, a, hb, ha, by rw [inv_div]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.div_mem_degreeZeroSubfield {l : ℤ} {a b : A} (ha : a ∈ 𝒜 l) (hb : b ∈ 𝒜 l) :
    algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) b ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.degreeZeroSubfield 𝒜 :=
  ⟨l, a, b, ha, hb, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.div_pow_mem_degreeZeroSubfield {T' : A} (hT : T' ∈ 𝒜 1) {l : ℤ} {g : A} (hg : g ∈ 𝒜 l) :
    algebraMap A (FractionRing A) g / algebraMap A (FractionRing A) T' ^ l ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.degreeZeroSubfield 𝒜 := by
  rcases Int.eq_nat_or_neg l with ⟨n, rfl | rfl⟩
  · have h := SetLike.pow_mem_graded n hT
    refine ⟨n, g, T' ^ n, hg, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.mem_of_degree_eq 𝒜 h (by simp), ?_⟩
    rw [zpow_natCast, map_pow]
  · have h := SetLike.mul_mem_graded hg (SetLike.pow_mem_graded n hT)
    refine ⟨0, g * T' ^ n, 1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.mem_of_degree_eq 𝒜 h (by simp), SetLike.GradedOne.one_mem, ?_⟩
    rw [zpow_neg, zpow_natCast, div_inv_eq_mul, map_mul, map_pow, map_one, div_one]

end

section
variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.localization_map_mem_subfield {F : Type u} [Field F] (S : Subfield F) (φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* F) (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) :
    φ x ∈ S := by
  obtain ⟨⟨m, n⟩, rfl⟩ := IsLocalization.mk'_surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) x
  have h := IsLocalization.mk'_spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) m n
  have hn : φ (algebraMap (ULift.{u} ℤ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) n) ≠ 0 :=
    ((IsLocalization.map_units (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) n).map φ).ne_zero
  have key : ∀ m : ULift.{u} ℤ,
      φ (algebraMap (ULift.{u} ℤ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) m) = ((m.down : ℤ) : F) := by
    intro m
    have : m = ((m.down : ℤ) : ULift.{u} ℤ) := by ext; simp
    rw [this, map_intCast, map_intCast]; simp
  have h2 : φ (IsLocalization.mk' (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) m n) =
      φ (algebraMap (ULift.{u} ℤ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) m) /
        φ (algebraMap (ULift.{u} ℤ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) n) :=
    eq_div_of_mul_eq hn (by rw [← map_mul, h])
  rw [h2, key, key]
  exact div_mem (intCast_mem S _) (intCast_mem S _)

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.DegreeZeroSubfield
