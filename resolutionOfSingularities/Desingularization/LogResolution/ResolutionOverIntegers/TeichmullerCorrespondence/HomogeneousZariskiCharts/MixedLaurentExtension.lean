import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.LocallyTrivialOverCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.SpecAdjoinInverse
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LocalTriviality
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Field K'] [Algebra Λ K] [Algebra K K'] [Algebra Λ K']
  [IsScalarTower Λ K K']

def mixedLaurentExtension (Ach : Subalgebra Λ K) {e₁ e₂ : ℕ} (z : Fin (e₁ + e₂) → K') : Subalgebra Λ K' :=
  Algebra.adjoin Λ ((mapToExtensionField (K' := K') Ach : Set K') ∪ Set.range z ∪ {x | ∃ i : Fin e₁, x = (z (Fin.castAdd e₂ i))⁻¹})

theorem algebraMap_mem_mixedLaurentExtension (Ach : Subalgebra Λ K) {e₁ e₂ : ℕ} (z : Fin (e₁ + e₂) → K') {a : K} (ha : a ∈ Ach) :
    algebraMap K K' a ∈ mixedLaurentExtension Ach z :=
  Algebra.subset_adjoin (Or.inl (Or.inl (Subalgebra.mem_map.2 ⟨a, ha, rfl⟩)))

theorem isUnitIn_comapBase {R' : Subalgebra Λ K'} {x : K} (h : IsUnitIn R' (algebraMap K K' x)) : IsUnitIn (comapBase (K := K) R') x :=
  ⟨h.1, fun h0 => h.2.1 (by rw [h0, map_zero]), by show algebraMap K K' x⁻¹ ∈ R'; rw [map_inv₀]; exact h.2.2⟩

theorem isLocalSubalgebra_comapBase {R' : Subalgebra Λ K'} (h : IsLocalSubalgebra R') : IsLocalSubalgebra (comapBase (K := K) R') := by
  intro x hx
  rcases h _ hx with h1 | h1
  · exact Or.inl (isUnitIn_comapBase h1)
  · right
    apply isUnitIn_comapBase
    rw [map_sub, map_one]
    exact h1

theorem mem_spec_of_dominates {X : PointSpace Λ K} (hX : IsNormalVariety X) {Ach R : Subalgebra Λ K} {C R' : Subalgebra Λ K'}
    (hAchX : spec Ach ⊆ X) (hR : R ∈ X) (hdom : Dominates (comapBase R') R) (hRC : R' ∈ spec C)
    (hAC : ∀ a ∈ Ach, algebraMap K K' a ∈ C) : R ∈ spec Ach := by
  obtain ⟨q, hq, rfl⟩ := hRC
  let φ : Ach →ₐ[Λ] C :=
    ((IsScalarTower.toAlgHom Λ K K').comp Ach.val).codRestrict C (fun a => hAC a a.2)
  let p₀ : Ideal Ach := q.comap φ
  have hp₀ : p₀.IsPrime := Ideal.comap_isPrime _ _
  have key : ∀ b : Ach, b ∉ p₀ ↔ IsUnitIn (localizationAt C q) (algebraMap K K' b) := fun b =>
    ⟨fun hb => isUnitIn_localizationAt (b := φ b) hb, fun h hb => not_isUnitIn_of_mem hq (a := φ b) hb h⟩
  have hle : localizationAt Ach p₀ ≤ comapBase (localizationAt C q) := by
    refine Algebra.adjoin_le (Set.union_subset (fun a ha => le_localizationAt C q (hAC a ha)) ?_)
    rintro _ ⟨b, hb, rfl⟩
    show algebraMap K K' (b : K)⁻¹ ∈ localizationAt C q
    rw [map_inv₀]
    exact ((key b).1 hb).2.2
  have hdom0 : Dominates (comapBase (localizationAt C q)) (localizationAt Ach p₀) := by
    refine ⟨hle, ?_⟩
    rintro x ⟨hx, hxn⟩
    refine ⟨hle hx, fun hu => hxn ?_⟩
    obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff hp₀).1 hx
    by_cases ha : a ∈ p₀
    · exfalso
      have hu' : IsUnitIn (localizationAt C q) (algebraMap K K' ((a : K) / b)) :=
        ⟨hu.1, (map_ne_zero _).2 hu.2.1, by rw [← map_inv₀]; exact hu.2.2⟩
      have h2 := isUnitIn_mul hu' ((key b).1 hb)
      rw [← map_mul, div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hb)] at h2
      exact (key a).2 h2 ha
    · exact isUnitIn_div hp₀ ha hb
  obtain ⟨O, hO, hOd⟩ := exists_isValuationSubalgebra_dominates (isLocalSubalgebra_comapBase (K := K) (isLocalSubalgebra_localizationAt hq))
  have e := hX.2 R hR _ (hAchX ⟨p₀, hp₀, rfl⟩) O hO (dominates_trans hOd hdom) (dominates_trans hOd hdom0)
  rw [e]
  exact ⟨p₀, hp₀, rfl⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LocalTriviality
