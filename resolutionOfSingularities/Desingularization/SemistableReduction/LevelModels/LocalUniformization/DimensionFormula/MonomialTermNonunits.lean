import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TaylorMapDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TermDivisor
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

namespace MonomialNonunits
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem laurentMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : laurentMonomial e 0 = 1 := by
  simp [laurentMonomial]

theorem laurentMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a + b) = laurentMonomial e a * laurentMonomial e b := by
  unfold laurentMonomial
  rw [← Units.val_mul, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [zpow_add]

theorem isUnitIn_one (R : Subalgebra vk.integer K) : IsUnitIn R (1 : K) :=
  ⟨R.one_mem, one_ne_zero, by simp [R.one_mem]⟩

theorem monomialTerm_mem_nonunitsIn_of_not_mem {R : Subalgebra vk.integer K} {πR : Set K} (C : LogCoordinates R πR) {q : k × (Fin C.r → ℤ)} (hq : q ∈ C.monoid)
    (h0 : q.1 ≠ 0) (hinv : (q.1⁻¹, -q.2) ∉ C.monoid) : monomialTerm C.e q ∈ nonunitsIn R :=
  MonomialRadicals.monomialTerm_mem_nonunitsIn C hq h0 hinv

theorem monomialTerm_mem_of_mem_monoid {R : Subalgebra vk.integer K} {πR : Set K} (C : LogCoordinates R πR) {q : k × (Fin C.r → ℤ)} (hq : q ∈ C.monoid) :
    monomialTerm C.e q ∈ R :=
  MonomialRadicals.monomialTerm_mem C hq

theorem monomialTerm_neg_mul {r : ℕ} (e : Fin r → Kˣ) (x c : k) (a : Fin r → ℤ) :
    monomialTerm e (x, -a) * monomialTerm e (c, a) = algebraMap k K (x * c) := by
  have hP : ((∏ i, e i ^ (-a) i : Kˣ) : K) * ((∏ i, e i ^ a i : Kˣ) : K) = 1 := by
    rw [← Units.val_mul, ← Finset.prod_mul_distrib]; simp [zpow_neg]
  unfold monomialTerm
  rw [map_mul]
  calc algebraMap k K x * ((∏ i, e i ^ (-a) i : Kˣ) : K) * (algebraMap k K c * ((∏ i, e i ^ a i : Kˣ) : K))
      = algebraMap k K x * algebraMap k K c * (((∏ i, e i ^ (-a) i : Kˣ) : K) * ((∏ i, e i ^ a i : Kˣ) : K)) := by ring
    _ = _ := by rw [hP, mul_one]

theorem exists_pow_mul_mem_polytopeMonoid {r m : ℕ} (t : Fin m → Fin r → kˣ) {ϖ : k} (h1 : vk ϖ < 1) (q : k × (Fin r → ℤ)) :
    ∃ M : ℕ, (ϖ ^ M * q.1, q.2) ∈ polytopeMonoid vk t := by
  set B : NNReal := ∑ s, vk (q.1 * ((∏ i, t s i ^ q.2 i : kˣ) : k))
  have hB : 0 < B + 1 := add_pos_of_nonneg_of_pos zero_le zero_lt_one
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hB) h1
  refine ⟨M, fun s => ?_⟩
  have hs : vk (q.1 * ((∏ i, t s i ^ q.2 i : kˣ) : k)) ≤ B :=
    Finset.single_le_sum (f := fun s => vk (q.1 * ((∏ i, t s i ^ q.2 i : kˣ) : k))) (fun _ _ => zero_le) (Finset.mem_univ s)
  dsimp only
  rw [mul_assoc, map_mul, map_pow]
  calc vk ϖ ^ M * vk (q.1 * ((∏ i, t s i ^ q.2 i : kˣ) : k)) ≤ (B + 1)⁻¹ * (B + 1) :=
        mul_le_mul' hM.le (hs.trans (le_add_of_nonneg_right zero_le_one))
    _ = 1 := inv_mul_cancel₀ hB.ne'

theorem monomialTerm_mem_nonunitsIn_iff {R : Subalgebra vk.integer K} {πR : Set K} (C : LogCoordinates R πR) {q : k × (Fin C.r → ℤ)} (hq : q ∈ C.monoid)
    (h0 : q.1 ≠ 0) : monomialTerm C.e q ∈ nonunitsIn R ↔ (q.1⁻¹, -q.2) ∉ C.monoid := by
  refine ⟨fun h hinv => ?_, monomialTerm_mem_nonunitsIn_of_not_mem C hq h0⟩
  have h2 : q.2 = 0 := C.sharp q hq h0 hinv
  have ht : monomialTerm C.e q = algebraMap k K q.1 := by simp [monomialTerm, h2]
  have hti : monomialTerm C.e (q.1⁻¹, -q.2) = algebraMap k K q.1⁻¹ := by simp [monomialTerm, h2]
  have hi := monomialTerm_mem_of_mem_monoid C hinv
  rw [hti] at hi
  rw [ht] at h
  exact h.2 ⟨h.1, (map_ne_zero _).2 h0, by rw [← map_inv₀]; exact hi⟩

theorem subset_radical_monomialTerm {R : Subalgebra vk.integer K} {πR : Set K} (C : LogCoordinates R πR) (hπ : πR ⊆ R) {q : k × (Fin C.r → ℤ)}
    (h0 : q.1 ≠ 0) : πR ⊆ radical R {monomialTerm C.e q} := by
  intro f hf
  obtain ⟨ϖ, -, hϖ1, hrad⟩ := C.bdry
  have hf' : f ∈ radical R πR := ⟨hπ hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  rw [hrad] at hf'
  obtain ⟨hfR, n, hfn⟩ := hf'
  obtain ⟨g, hg⟩ := Submodule.mem_span_singleton.mp hfn
  obtain ⟨M, hM⟩ := exists_pow_mul_mem_polytopeMonoid C.t hϖ1 (q.1⁻¹, -q.2)
  have hb : monomialTerm C.e (ϖ ^ M * q.1⁻¹, -q.2) ∈ R := monomialTerm_mem_of_mem_monoid C hM
  have hsplit : monomialTerm C.e (ϖ ^ M * q.1⁻¹, -q.2) * monomialTerm C.e q = algebraMap k K ϖ ^ M := by
    rw [monomialTerm_neg_mul, mul_assoc, inv_mul_cancel₀ h0, mul_one, map_pow]
  refine ⟨hfR, n * M, ?_⟩
  refine Submodule.mem_span_singleton.mpr ⟨g ^ M * ⟨_, hb⟩, ?_⟩
  have hg' : (g : K) * algebraMap k K ϖ = f ^ n := by
    rw [← hg]; rfl
  rw [pow_mul, ← hg']
  change ((g : K) ^ M * monomialTerm C.e (ϖ ^ M * q.1⁻¹, -q.2)) * monomialTerm C.e q = _
  rw [mul_assoc, hsplit, mul_pow]

end MonomialNonunits

section
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem monomialTerm_mem_monomials_of_subset : ∀ (K : Type u) [Field K] [Algebra k K] (π : IdealSheaf vk K) (R : Subalgebra vk.integer K),
    IsPoint R → π R ⊆ R → ∀ (C : LogCoordinates R (π R)), ∀ q ∈ C.monoid, q.1 ≠ 0 →
      monomialTerm C.e q ∈ monomials π R ∧ (monomialTerm C.e q ∈ nonunitsIn R ↔ (q.1⁻¹, -q.2) ∉ C.monoid) := by
  intro K _ _ π R _ hπ C q hq h0
  exact ⟨⟨MonomialNonunits.monomialTerm_mem_of_mem_monoid C hq, mul_ne_zero ((map_ne_zero _).2 h0) (Units.ne_zero _), MonomialNonunits.subset_radical_monomialTerm C hπ h0⟩,
    MonomialNonunits.monomialTerm_mem_nonunitsIn_iff C hq h0⟩

theorem termMemMonomialsAndNonUnitIff (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) : TermMemMonomialsAndNonUnitIff vk :=
  monomialTerm_mem_monomials_of_subset vk

end
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
