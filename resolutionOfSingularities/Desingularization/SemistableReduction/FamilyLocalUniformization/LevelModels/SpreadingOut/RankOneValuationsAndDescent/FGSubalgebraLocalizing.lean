import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.PointedAffineCurve
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.NoetherianSubfieldIntegers
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.AdjoinLevelRing
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

def ExistsFGSubalgebraLocalizingToLevelRing : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K),
    ∃ O' : Subalgebra kk L.formField, O'.FG ∧ (O' : Set L.formField) ⊆ L.subfieldIntegers ∧ L.formUniformizer ∈ O' ∧
      ∀ x ∈ L.subfieldIntegers, ∃ a ∈ O', ∃ u ∈ O', u ∈ L.subfieldIntegers ∧ u⁻¹ ∈ L.subfieldIntegers ∧ x = a / u

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem _root_.Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.mem_adjoin_subfieldIntegers_iff (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {y : L.formField} : y ∈ Algebra.adjoin kk L.subfieldIntegers ↔ y ∈ L.subfieldIntegers :=
  ⟨L.mem_subfieldIntegers_of_mem_adjoin, fun h => Algebra.subset_adjoin h⟩

theorem _root_.Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.mul_mem_subfieldIntegers (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {x y : L.formField} (hx : x ∈ L.subfieldIntegers) (hy : y ∈ L.subfieldIntegers) : x * y ∈ L.subfieldIntegers :=
  L.mem_adjoin_subfieldIntegers_iff.1 (mul_mem (L.mem_adjoin_subfieldIntegers_iff.2 hx) (L.mem_adjoin_subfieldIntegers_iff.2 hy))

theorem _root_.Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.one_mem_subfieldIntegers (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) : (1 : L.formField) ∈ L.subfieldIntegers := L.mem_adjoin_subfieldIntegers_iff.1 (one_mem _)

theorem _root_.Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.exists_eq_algebraMap_add_formUniformizer_mul (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {x : L.formField} (hx : x ∈ L.subfieldIntegers) :
    ∃ c : kk, ∃ y ∈ L.subfieldIntegers, x = algebraMap kk L.formField c + L.formUniformizer * y := by
  obtain ⟨e, heE, he1, hxe⟩ := hx
  obtain ⟨c, hc⟩ := g.res e he1
  obtain ⟨y', hy'E, hy'1, hy'⟩ := L.unif (e - algebraMap kk g.Eb c) (sub_mem heE (L.E.algebraMap_mem c)) hc
  obtain ⟨y, hy⟩ := L.base y' hy'E
  refine ⟨c, y, ⟨y', hy'E, hy'1, hy⟩, L.incl.injective ?_⟩
  rw [map_add, map_mul, L.compat, L.embedding_formUniformizer_eq_uniformizer, hy, hxe, ← map_mul, ← hy', ← map_add]
  congr 1; ring

theorem _root_.Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.formUniformizer_mul_ne_one (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {z : L.formField} (hz : z ∈ L.subfieldIntegers) : L.formUniformizer * z ≠ 1 := by
  obtain ⟨e, _, he1, hze⟩ := hz
  intro h
  have h1 : algebraMap g.Eb K (L.ϖ * e) = algebraMap g.Eb K 1 := by
    rw [map_mul, ← L.embedding_formUniformizer_eq_uniformizer, ← hze, ← map_mul, h, map_one, map_one]
  have h2 : L.ϖ * e = 1 := (algebraMap g.Eb K).injective h1
  have h3 : g.vE (L.ϖ * e) < 1 := by
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' he1) L.lt
  rw [h2, map_one] at h3
  exact lt_irrefl _ h3

theorem _root_.Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.residue_ne_zero_of_inv_mem (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {u y : L.formField} {c : kk} (hu0 : u ≠ 0) (hui : u⁻¹ ∈ L.subfieldIntegers) (hy : y ∈ L.subfieldIntegers)
    (h : u = algebraMap kk L.formField c + L.formUniformizer * y) : c ≠ 0 := by
  rintro rfl
  rw [map_zero, zero_add] at h
  apply L.formUniformizer_mul_ne_one (L.mul_mem_subfieldIntegers hy hui)
  rw [← mul_assoc, ← h, mul_inv_cancel₀ hu0]

theorem _root_.Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.exists_eq_algebraMap_add_mul_of_mem_adjoin (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (O2 : Subalgebra kk L.formField) (hp : L.formUniformizer ∈ O2) (G : Set L.formField)
    (hG : ∀ x ∈ G, ∃ c : kk, ∃ y ∈ O2, x = algebraMap kk L.formField c + L.formUniformizer * y) :
    ∀ x ∈ Algebra.adjoin kk G, ∃ c : kk, ∃ y ∈ O2, x = algebraMap kk L.formField c + L.formUniformizer * y := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hG x hx
  | algebraMap c => exact ⟨c, 0, zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, a, ha, rfl⟩ := hx
    obtain ⟨d, b, hb, rfl⟩ := hy
    exact ⟨c + d, a + b, add_mem ha hb, by rw [map_add]; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨c, a, ha, rfl⟩ := hx
    obtain ⟨d, b, hb, rfl⟩ := hy
    refine ⟨c * d, algebraMap kk L.formField c * b + algebraMap kk L.formField d * a + L.formUniformizer * a * b, ?_, by rw [map_mul]; ring⟩
    exact add_mem (add_mem (mul_mem (O2.algebraMap_mem c) hb) (mul_mem (O2.algebraMap_mem d) ha)) (mul_mem (mul_mem hp ha) hb)
end

theorem nonempty_pointedAffineCurve (h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsFGSubalgebraLocalizingToLevelRing.{u}) {kk : Type u} [Field kk] [IsAlgClosed kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]
    (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) : Nonempty L.PointedAffineCurve := by
  classical
  obtain ⟨O', ⟨S, hS⟩, hle, hpis, hfr⟩ := h kk g K L
  have hfr' : ∀ x ∈ L.subfieldIntegers, ∃ a ∈ O', ∃ u ∈ O', u ≠ 0 ∧ u⁻¹ ∈ L.subfieldIntegers ∧ x = a / u := by
    intro x hx
    obtain ⟨a, ha, u, hu, _, hui, hxa⟩ := hfr x hx
    by_cases hu0 : u = 0
    · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by rw [inv_one]; exact L.one_mem_subfieldIntegers, by rw [hxa, hu0]; simp⟩
    · exact ⟨a, ha, u, hu, hu0, hui, hxa⟩
  have hSO : ∀ x ∈ S, x ∈ O' := fun x hx => hS ▸ Algebra.subset_adjoin hx
  have h1 : ∀ x : L.formField, ∃ c : kk, ∃ a u : L.formField, x ∈ S → (a ∈ O' ∧ u ∈ O' ∧ u ≠ 0 ∧ u⁻¹ ∈ L.subfieldIntegers ∧
      x = algebraMap kk L.formField c + L.formUniformizer * (a / u)) := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨c, y, hy, hxy⟩ := L.exists_eq_algebraMap_add_formUniformizer_mul (hle (hSO x hx))
      obtain ⟨a, ha, u, hu, hu0, hui, hya⟩ := hfr' y hy
      exact ⟨c, a, u, fun _ => ⟨ha, hu, hu0, hui, by rw [← hya]; exact hxy⟩⟩
    · exact ⟨0, 0, 0, fun h => absurd h hx⟩
  choose c a u hcau using h1
  set t : L.formField := ∏ x ∈ S, u x with ht
  have ht0 : t ≠ 0 := Finset.prod_ne_zero_iff.2 fun x hx => (hcau x hx).2.2.1
  have htO : t ∈ O' := Subalgebra.prod_mem _ fun x hx => (hcau x hx).2.1
  have hti : t⁻¹ ∈ L.subfieldIntegers := by
    rw [ht, ← Finset.prod_inv_distrib]
    exact L.mem_adjoin_subfieldIntegers_iff.1 (Subalgebra.prod_mem _ fun x hx => L.mem_adjoin_subfieldIntegers_iff.2 (hcau x hx).2.2.2.1)
  set O2 : Subalgebra kk L.formField := Algebra.adjoin kk ((S : Set L.formField) ∪ {t⁻¹}) with hO2
  have hO'2 : O' ≤ O2 := by rw [← hS]; exact Algebra.adjoin_mono Set.subset_union_left
  have hti2 : t⁻¹ ∈ O2 := Algebra.subset_adjoin (Or.inr rfl)
  have hO2le : (O2 : Set L.formField) ⊆ L.subfieldIntegers := by
    intro x hx
    refine L.mem_adjoin_subfieldIntegers_iff.1 ((Algebra.adjoin_le ?_ : O2 ≤ Algebra.adjoin kk L.subfieldIntegers) hx)
    rintro y (hy | hy)
    · exact L.mem_adjoin_subfieldIntegers_iff.2 (hle (hSO y hy))
    · rw [Set.mem_singleton_iff.1 hy]; exact L.mem_adjoin_subfieldIntegers_iff.2 hti
  have hSres : ∀ x ∈ (S : Set L.formField), ∃ c : kk, ∃ y ∈ O2, x = algebraMap kk L.formField c + L.formUniformizer * y := by
    intro x hx
    obtain ⟨ha, hu, hu0, hui, hxe⟩ := hcau x hx
    refine ⟨c x, a x / u x, ?_, hxe⟩
    have : (u x)⁻¹ = (∏ z ∈ S.erase x, u z) * t⁻¹ := by
      rw [ht, ← Finset.mul_prod_erase S u hx]
      have h2 : (∏ z ∈ S.erase x, u z) ≠ 0 := Finset.prod_ne_zero_iff.2 fun z hz => (hcau z (Finset.mem_of_mem_erase hz)).2.2.1
      field_simp
    rw [div_eq_mul_inv, this]
    exact mul_mem (hO'2 ha) (mul_mem (hO'2 (Subalgebra.prod_mem _ fun z hz => (hcau z (Finset.mem_of_mem_erase hz)).2.1)) hti2)
  have hpis2 : L.formUniformizer ∈ O2 := hO'2 hpis
  have hO'res := L.exists_eq_algebraMap_add_mul_of_mem_adjoin O2 hpis2 (S : Set L.formField) hSres
  rw [hS] at hO'res
  have htres : ∃ c : kk, ∃ y ∈ O2, t⁻¹ = algebraMap kk L.formField c + L.formUniformizer * y := by
    obtain ⟨c0, y, hy, hty⟩ := hO'res t htO
    have hc0 : c0 ≠ 0 := L.residue_ne_zero_of_inv_mem ht0 hti (hO2le hy) hty
    have hc0' : algebraMap kk L.formField c0 ≠ 0 := by simpa using hc0
    refine ⟨c0⁻¹, -(y * algebraMap kk L.formField c0⁻¹ * t⁻¹), neg_mem (mul_mem (mul_mem hy (O2.algebraMap_mem _)) hti2), ?_⟩
    have h3 : L.formUniformizer * y = t - algebraMap kk L.formField c0 := by rw [hty]; ring
    rw [map_inv₀]
    have : L.formUniformizer * -(y * (algebraMap kk L.formField c0)⁻¹ * t⁻¹) = -((L.formUniformizer * y) * (algebraMap kk L.formField c0)⁻¹ * t⁻¹) := by ring
    rw [this, h3]
    field_simp
    ring
  refine ⟨{ Oc := O2, fg := ⟨S ∪ {t⁻¹}, by rw [hO2]; congr 1; simp⟩, le := hO2le, pis := hpis2, frac := ?_, res := ?_ }⟩
  · intro y hy
    obtain ⟨a, ha, u, hu, hu0, hui, hya⟩ := hfr' y hy
    exact ⟨a, hO'2 ha, u, hO'2 hu, hu0, hui, hya⟩
  · refine L.exists_eq_algebraMap_add_mul_of_mem_adjoin O2 hpis2 _ ?_
    rintro x (hx | hx)
    · exact hSres x hx
    · rw [Set.mem_singleton_iff.1 hx]; exact htres

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
