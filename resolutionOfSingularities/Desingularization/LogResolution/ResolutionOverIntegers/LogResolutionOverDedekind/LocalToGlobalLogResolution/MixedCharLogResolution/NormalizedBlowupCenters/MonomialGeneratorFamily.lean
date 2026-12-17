import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SncOfRegularSystemOfParameters
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.NormalVarietyAxiomInstances
open scoped BigOperators
open IsLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SncGenerators
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogRegularLocus
universe u
variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K]

theorem exists_unit_monomial_eq_mul_monomial {t : ℕ} (x : Fin t → K) (hx0 : ∀ i, x i ≠ 0) (a : Fin t → ℤ) (ha : a ∈ nonnegOrthant t) (ha0 : a ≠ 0) :
    ∃ i, ∃ b : Fin t → ℕ, ((∏ j, unitsOfNeZero x hx0 j ^ a j : Kˣ) : K) = x i * Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogRegularLocus.monomial x b := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra h; push Not at h; exact ha0 (funext h)
  obtain ⟨b, hbdef⟩ : ∃ b : Fin t → ℕ, b = fun j => (a j).toNat := ⟨_, rfl⟩
  have hbi : b i ≠ 0 := by rw [hbdef]; have := ha i; simp only; omega
  have hb : b = (b - Pi.single i 1) + Pi.single i 1 := by
    funext j
    by_cases h : j = i
    · subst h; simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
    · simp [h]
  refine ⟨i, b - Pi.single i 1, ?_⟩
  rw [coe_prod_unitsOfNeZero_zpow_of_mem_nonnegOrthant x hx0 a ha, ← hbdef, hb, monomial_add_single]
  congr 2; rw [← hb]

theorem eq_prod_units_pow_single {t : ℕ} (x : Fin t → K) (hx0 : ∀ i, x i ≠ 0) (i : Fin t) :
    x i = ((∏ j, unitsOfNeZero x hx0 j ^ (Pi.single i (1 : ℤ) : Fin t → ℤ) j : Kˣ) : K) := by
  rw [coe_prod_unitsOfNeZero_zpow_of_mem_nonnegOrthant x hx0 _ (single_mem_nonnegOrthant i)]
  have : (fun j => ((Pi.single i (1 : ℤ) : Fin t → ℤ) j).toNat) = (Pi.single i 1 : Fin t → ℕ) := by
    funext j; by_cases h : j = i
    · subst h; simp
    · simp [h]
  rw [this, monomial_single]

theorem single_one_ne_zero {t : ℕ} (i : Fin t) : (Pi.single i (1 : ℤ) : Fin t → ℤ) ≠ 0 := by
  intro h; simpa using congr_fun h i

section
variable {R : Subalgebra k K} {t c : ℕ} (x : Fin t → K) (y : Fin c → K) (hxR : ∀ i, x i ∈ R) (hyR : ∀ j, y j ∈ R)

def generatorFamily : Fin t ⊕ Fin c → R := Sum.elim (fun i => ⟨x i, hxR i⟩) (fun j => ⟨y j, hyR j⟩)

theorem span_generatorFamily_eq_maximalIdeal [IsLocalRing R] (hmax : nonUnitsIn R = spanIn R (Set.range x ∪ Set.range y)) :
    Ideal.span (Set.range (generatorFamily x y hxR hyR)) = maximalIdeal R := by
  ext z
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.isUnitIn_coe_iff]
  have h1 : (z : K) ∈ nonUnitsIn R ↔ ¬ IsUnitIn R z := ⟨fun h => h.2, fun h => ⟨z.2, h⟩⟩
  have e : Subtype.val '' Set.range (generatorFamily x y hxR hyR) = Set.range x ∪ Set.range y := by
    ext w; constructor
    · rintro ⟨_, ⟨i | j, rfl⟩, rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨j, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨_, ⟨Sum.inl i, rfl⟩, rfl⟩
      · exact ⟨_, ⟨Sum.inr j, rfl⟩, rfl⟩
  rw [← h1, hmax, ← e, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.MonomialPowerIdeal.coe_mem_spanIn_iff]

include hxR in
theorem spanIn_monomials_union_eq_spanIn (hx0 : ∀ i, x i ≠ 0) :
    spanIn R ({f | ∃ a ∈ nonnegOrthant t, a ≠ 0 ∧ f = ((∏ i, unitsOfNeZero x hx0 i ^ a i : Kˣ) : K)} ∪ Set.range y) =
      spanIn R (Set.range x ∪ Set.range y) := by
  unfold spanIn; congr 1; apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ (⟨a, ha, ha0, rfl⟩ | ⟨j, rfl⟩)
    · obtain ⟨i, b, hb⟩ := exists_unit_monomial_eq_mul_monomial x hx0 a ha ha0
      have hm := monomial_mem hxR b
      have e2 : x i * Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogRegularLocus.monomial x b = (⟨_, hm⟩ : R) • x i := by rw [Subalgebra.smul_def]; simp [mul_comm]
      rw [SetLike.mem_coe, hb, e2]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨i, rfl⟩))
    · exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact Submodule.subset_span (Or.inl ⟨_, single_mem_nonnegOrthant i, single_one_ne_zero i, eq_prod_units_pow_single x hx0 i⟩)
    · exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)

theorem nonUnitMonomialIdeal_eq_span (hx0 : ∀ i, x i ≠ 0) :
    nonUnitMonomialIdeal R (unitsOfNeZero x hx0) (nonnegOrthant t) = Ideal.span (Set.range fun i => (⟨x i, hxR i⟩ : R)) := by
  unfold nonUnitMonomialIdeal; apply le_antisymm
  · rw [Ideal.span_le]
    rintro z ⟨a, ha, ha0, hz⟩
    obtain ⟨i, b, hb⟩ := exists_unit_monomial_eq_mul_monomial x hx0 a ha ha0
    have hm := monomial_mem hxR b
    have : z = (⟨_, hm⟩ : R) * ⟨x i, hxR i⟩ := Subtype.ext (by rw [hz, hb]; simp [mul_comm])
    rw [SetLike.mem_coe, this]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact Ideal.subset_span ⟨_, single_mem_nonnegOrthant i, single_one_ne_zero i, eq_prod_units_pow_single x hx0 i⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SncGenerators
