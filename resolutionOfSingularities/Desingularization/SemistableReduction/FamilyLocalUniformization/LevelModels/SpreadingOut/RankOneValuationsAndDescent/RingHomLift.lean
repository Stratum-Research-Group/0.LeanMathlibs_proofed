import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.LocalizationPoint
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.SpreadingData
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ChartIntegerSpan
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleChartLift

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_coeffs_mem_subfieldIntegers_of_sum (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {n : ℕ} (c : Fin n → g.Eb) (hc : ∀ p, g.vE (c p) ≤ 1) :
    ∃ b : Fin n → L.formField, (∀ p, b p ∈ L.subfieldIntegers) ∧ ∀ (u : Fin n → L.formField) (y : L.formField),
      L.incl y = ∑ p, algebraMap g.Eb K (c p) * L.incl (u p) → y = ∑ p, b p * u p := by
  obtain ⟨m', e, a, he0, heb, hind, haE, hca⟩ := Desingularization.SemistableReduction.LevelSubrings.existsFreeBasisStartingWithOne kk g L.toDiscretelyValuedSubfield n c hc
  choose a' ha' using fun i j => L.base (a i j) (haE i j).1
  refine ⟨fun i => a' i 0, fun i => ⟨a i 0, (haE i 0).1, (haE i 0).2, ha' i 0⟩, fun u y h => ?_⟩
  set z : Fin (m' + 1) → L.formField := fun j => ∑ i, a' i j * u i with hz'
  have hz : ∀ j, L.incl (z j) = ∑ i, algebraMap g.Eb K (a i j) * L.incl (u i) := by
    intro j
    simp only [hz', map_sum, map_mul, ha']
  have hy' : L.incl y = ∑ j, algebraMap g.Eb K (e j) * L.incl (z j) := by
    rw [h]
    simp only [hz, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hca i, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
    ring
  have hrel : ∑ j, algebraMap g.Eb K (e j) * L.incl (z j - if j = 0 then y else 0) = 0 := by
    have h2 : ∀ j, algebraMap g.Eb K (e j) * L.incl (if j = 0 then y else 0)
        = if j = 0 then L.incl y else 0 := by
      intro j
      split_ifs with hj
      · subst hj
        rw [he0, map_one, one_mul]
      · rw [map_zero, mul_zero]
    simp only [map_sub, mul_sub, Finset.sum_sub_distrib, ← hy']
    rw [Finset.sum_congr rfl (fun j _ => h2 j), Finset.sum_ite_eq']
    simp
  have h3 := Desingularization.SemistableReduction.LevelSubrings.linearDisjoint_symm kk g K L (m' + 1) e _ hind hrel 0
  simp only [if_true, sub_eq_zero] at h3
  rw [← h3]

theorem exists_unit_mul_mem_of_isLocalizationAtUnits {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {As A' : Subalgebra kk L.formField} (h : Desingularization.SemistableReduction.LevelSubrings.IsLocalizationAtUnits L As A') (F : Finset L.formField)
    (hF : ∀ x ∈ F, x ∈ As) :
    ∃ u ∈ A', u ≠ 0 ∧ u ∈ L.subfieldIntegers ∧ u⁻¹ ∈ L.subfieldIntegers ∧ ∀ x ∈ F, u * x ∈ A' := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨1, one_mem _, one_ne_zero, L.one_mem_subfieldIntegers, by rw [inv_one]; exact L.one_mem_subfieldIntegers,
      fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert x F _ ih =>
    obtain ⟨u, hu, hu0, hu1, hui, hall⟩ := ih fun y hy => hF y (Finset.mem_insert_of_mem hy)
    obtain ⟨a, ha, w, hw, hw1, hwi, hx⟩ := (h x).1 (hF x (Finset.mem_insert_self x F))
    by_cases hw0 : w = 0
    · refine ⟨u, hu, hu0, hu1, hui, fun y hy => ?_⟩
      rcases Finset.mem_insert.1 hy with rfl | hy
      · rw [hx, hw0, div_zero, mul_zero]
        exact zero_mem _
      · exact hall y hy
    · refine ⟨u * w, mul_mem hu hw, mul_ne_zero hu0 hw0, L.mul_mem_subfieldIntegers hu1 hw1,
        by rw [mul_inv]; exact L.mul_mem_subfieldIntegers hui hwi, fun y hy => ?_⟩
      rcases Finset.mem_insert.1 hy with rfl | hy
      · have hE : u * w * y = u * a := by
          rw [hx]
          field_simp
        rw [hE]
        exact mul_mem hu ha
      · have hE : u * w * y = w * (u * y) := by ring
        rw [hE]
        exact mul_mem hw (hall y hy)
end

theorem exists_ringHom_lift_of_mem_range {X R₁ K : Type*} [CommRing X] [CommRing R₁] [CommRing K] (ι : R₁ →+* K)
    (hι : Function.Injective ι)
    (f : X →+* K) (h : ∀ x, f x ∈ Set.range ι) : ∃ f' : X →+* R₁, ∀ x, ι (f' x) = f x := by
  choose c hc using h
  exact ⟨{ toFun := c
           map_one' := hι (by rw [hc]; simp)
           map_mul' := fun x y => hι (by rw [hc, map_mul, map_mul, hc, hc])
           map_zero' := hι (by rw [hc]; simp)
           map_add' := fun x y => hι (by rw [hc, map_add, map_add, hc, hc]) }, hc⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleChartLift
