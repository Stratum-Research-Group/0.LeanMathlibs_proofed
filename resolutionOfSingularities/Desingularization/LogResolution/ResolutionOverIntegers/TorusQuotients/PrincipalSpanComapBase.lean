import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.RadiusTorsorModelDefs
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.UnitLocusInTorsorBlowup
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorModelIdeal
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.CubeDomination
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem exists_mul_of_mem_spanIn_singleton {R : Subalgebra k K} {g x : K} (h : x ∈ spanIn R {g}) : ∃ c ∈ R, x = c * g := by
  obtain ⟨c, hc⟩ := mem_spanIn_singleton.1 h
  exact ⟨c, c.2, hc.symm⟩

theorem exists_mem_isUnitIn_div_of_spanIn_eq_singleton [FaithfulSMul k K] (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) {R : Subalgebra k K} (hl : IsLocalSubalgebra R) {S : Set K} {g : K}
    (hg : g ≠ 0) (h : spanIn R S = spanIn R {g}) : ∃ s ∈ S, IsUnitIn R (s / g) := by
  by_contra hne
  push Not at hne
  have e : spanIn R (nonUnitsIn R) = nonUnitsIn R := hb.nonU_add hl
  have hsub : S ⊆ (LinearMap.mulRight R g) '' (Submodule.span R (nonUnitsIn R) : Set K) := by
    intro s hs
    have hs' : s ∈ spanIn R {g} := by rw [← h]; exact subset_spanIn hs
    obtain ⟨c, hc, rfl⟩ := exists_mul_of_mem_spanIn_singleton hs'
    refine ⟨c, ?_, rfl⟩
    show c ∈ spanIn R (nonUnitsIn R)
    rw [e]
    refine ⟨hc, fun hu => hne _ hs ?_⟩
    rwa [mul_div_assoc, div_self hg, mul_one]
  have hQ : spanIn R S ⊆ ((Submodule.span R (nonUnitsIn R)).map (LinearMap.mulRight R g) : Set K) :=
    Submodule.span_le.2 (by rw [Submodule.map_coe]; exact hsub)
  have hgS : g ∈ spanIn R S := by rw [h]; exact subset_spanIn rfl
  obtain ⟨x, hx, hxg⟩ := hQ hgS
  have hx' : x ∈ nonUnitsIn R := by rw [← e]; exact hx
  simp only [LinearMap.mulRight_apply] at hxg
  have hx1 : x = 1 := by
    have h2 : (x - 1) * g = 0 := by rw [sub_mul, one_mul, hxg, sub_self]
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact sub_eq_zero.1 h3
    · exact absurd h3 hg
  subst hx1
  exact hx'.2 ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem exists_spanIn_singleton_of_spanIn_mul_eq_singleton [FaithfulSMul k K] (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) {R : Subalgebra k K} (hl : IsLocalSubalgebra R) {I J : Set K}
    (hI : spanIn R I = I) {g : K} (hg : g ≠ 0)
    (h : spanIn R {f | ∃ a ∈ I, ∃ b ∈ J, f = a * b} = spanIn R {g}) : ∃ a, I = spanIn R {a} := by
  obtain ⟨_, ⟨a₀, ha₀, b₀, hb₀, rfl⟩, hu⟩ := exists_mem_isUnitIn_div_of_spanIn_eq_singleton hb hl hg h
  refine ⟨a₀, ?_⟩
  have hab0 : a₀ * b₀ ≠ 0 := by
    intro h0; apply hu.2.1; rw [h0, zero_div]
  have hb0 : b₀ ≠ 0 := right_ne_zero_of_mul hab0
  apply Set.Subset.antisymm
  · intro x hx
    have hxb : x * b₀ ∈ spanIn R {g} := by rw [← h]; exact subset_spanIn ⟨x, hx, b₀, hb₀, rfl⟩
    obtain ⟨d, hd, hdx⟩ := exists_mul_of_mem_spanIn_singleton hxb
    have ha0 : a₀ ≠ 0 := left_ne_zero_of_mul hab0
    have e : x = (d * (a₀ * b₀ / g)⁻¹) * a₀ := by
      have e1 : x = x * b₀ / b₀ := by field_simp
      rw [e1, hdx, inv_div]
      field_simp
    rw [e]
    exact mem_spanIn_singleton.2 ⟨⟨_, R.mul_mem hd hu.2.2⟩, rfl⟩
  · rw [← hI]; exact spanIn_subset_of_subset_spanIn (fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact subset_spanIn ha₀)
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

theorem mem_comapBase {R : Subalgebra k K'} {x : K} : x ∈ comapBase (K := K) R ↔ algebraMap K K' x ∈ R := by
  unfold comapBase; simp [Subalgebra.mem_comap]

theorem spanIn_comapBase_eq_singleton_of_spanIn_image [FaithfulSMul k K'] (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) {R : Subalgebra k K'} (hl : IsLocalSubalgebra R) {I : Set K} {m : K}
    (hm : m ≠ 0) (h : spanIn R (algebraMap K K' '' I) = spanIn R {algebraMap K K' m}) :
    spanIn (comapBase (K := K) R) I = spanIn (comapBase (K := K) R) {m} := by
  have hm' : algebraMap K K' m ≠ 0 := (map_ne_zero _).2 hm
  have hdiv : ∀ a ∈ I, a / m ∈ comapBase (K := K) R := by
    intro a ha
    have h1 : algebraMap K K' a ∈ spanIn R {algebraMap K K' m} := by rw [← h]; exact subset_spanIn ⟨a, ha, rfl⟩
    obtain ⟨c, hc, hca⟩ := exists_mul_of_mem_spanIn_singleton h1
    rw [mem_comapBase, map_div₀, hca, mul_div_assoc, div_self hm', mul_one]; exact hc
  apply Set.Subset.antisymm
  · refine spanIn_subset_of_subset_spanIn (fun a ha => ?_)
    have e : a = (a / m) * m := by field_simp
    rw [e]; exact mem_spanIn_singleton.2 ⟨⟨_, hdiv a ha⟩, rfl⟩
  · obtain ⟨_, ⟨a, ha, rfl⟩, hu⟩ := exists_mem_isUnitIn_div_of_spanIn_eq_singleton hb hl hm' h
    refine spanIn_subset_of_subset_spanIn (fun x hx => ?_)
    rw [Set.mem_singleton_iff.1 hx]
    have ha0 : a ≠ 0 := by
      intro h0; apply hu.2.1; rw [h0, map_zero, zero_div]
    have hinv : m / a ∈ comapBase (K := K) R := by
      rw [mem_comapBase, map_div₀]
      have := hu.2.2
      rwa [inv_div] at this
    have e : m = (m / a) * a := by field_simp
    rw [e]
    exact Submodule.smul_mem _ (⟨_, hinv⟩ : comapBase (K := K) R) (Submodule.subset_span ha)
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorModelIdeal
