import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.HomogeneousPartsOfSubalgebras
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.GradedSubalgebraProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ}

theorem isHomogeneous_one (G : TorusGrading vk K j) : IsHomogeneous G 1 := ⟨0, G.one⟩

theorem isHomogeneous_mul {G : TorusGrading vk K j} {a b : K} (ha : IsHomogeneous G a) (hb : IsHomogeneous G b) : IsHomogeneous G (a * b) := by
  obtain ⟨l, hl⟩ := ha
  obtain ⟨m, hm⟩ := hb
  exact ⟨l + m, G.mul l m a b hl hm⟩

theorem isHomogeneous_inv {G : TorusGrading vk K j} {a : K} (ha : IsHomogeneous G a) : IsHomogeneous G a⁻¹ := by
  obtain ⟨l, hl⟩ := ha
  exact ⟨-l, G.inv l a hl⟩

theorem isHomogeneous_pow {G : TorusGrading vk K j} {a : K} (ha : IsHomogeneous G a) (n : ℕ) : IsHomogeneous G (a ^ n) := by
  induction n with
  | zero => simpa using isHomogeneous_one G
  | succ n ih => rw [pow_succ]; exact isHomogeneous_mul ih ha

theorem isHomogeneous_prod {G : TorusGrading vk K j} {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, IsHomogeneous G (f i)) :
    IsHomogeneous G (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHomogeneous_one G
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isHomogeneous_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isUnitIn_mul {R : Subalgebra vk.integer K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_pow {R : Subalgebra vk.integer K} {a : K} (ha : IsUnitIn R a) (n : ℕ) : IsUnitIn R (a ^ n) :=
  ⟨R.pow_mem ha.1 n, pow_ne_zero n ha.2.1, by rw [← inv_pow]; exact R.pow_mem ha.2.2 n⟩

theorem isUnitIn_prod {R : Subalgebra vk.integer K} {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, IsUnitIn R (f i)) :
    IsUnitIn R (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isUnitIn_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem mem_span_singleton_one_iff {R : Subalgebra vk.integer K} {x : K} : x ∈ span R {1} ↔ x ∈ R := by
  show x ∈ Submodule.span R {(1 : K)} ↔ _
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; simp [Subalgebra.smul_def]
  · intro hx; exact ⟨⟨x, hx⟩, by simp [Subalgebra.smul_def]⟩

theorem sum_mem_nonunitsIn (hB : SpecLocalizationProperties vk) {R : Subalgebra vk.integer K} (hR : IsLocalSubalgebra R) {ι : Type*} (s : Finset ι)
    (c : ι → K) (h : ∀ i ∈ s, c i ∈ nonunitsIn R) : (∑ i ∈ s, c i) ∈ nonunitsIn R := by
  rw [← hB.nonU_add hR]
  exact Submodule.sum_mem _ fun i hi => Submodule.subset_span (h i hi)

theorem isHomogeneousSubalgebra_away (G : TorusGrading vk K j) {A : Subalgebra vk.integer K} {f : K} (hA : G.IsHomogeneousSubalgebra A) (hf : IsHomogeneous G f) :
    G.IsHomogeneousSubalgebra (away A f) :=
  isHomogeneousSubalgebra_adjoin_union G hA (fun g hg => by rw [Set.mem_singleton_iff.mp hg]; exact isHomogeneous_inv hf)

theorem le_away (A : Subalgebra vk.integer K) (f : K) : A ≤ away A f := fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_away (A : Subalgebra vk.integer K) (f : K) : f⁻¹ ∈ away A f :=
  Algebra.subset_adjoin (Or.inr rfl)

theorem away_le {A C : Subalgebra vk.integer K} {f : K} (h1 : A ≤ C) (h2 : f⁻¹ ∈ C) : away A f ≤ C :=
  Algebra.adjoin_le (Set.union_subset h1 (Set.singleton_subset_iff.mpr h2))

end

theorem exists_isHomogeneous_mul_mem_span (hB : SpecLocalizationProperties vk) {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading vk K j}
    {A R : Subalgebra vk.integer K} {S : Set K} {x : K}
    (hA : G.IsHomogeneousSubalgebra A) (hR : R ∈ spec A) (hS : ∀ f ∈ S, IsHomogeneous G f) (hx : IsHomogeneous G x) (hxS : x ∈ span R S) :
    ∃ h ∈ A, IsHomogeneous G h ∧ IsUnitIn R h ∧ h * x ∈ span A S := by
  classical
  obtain ⟨hloc, hlocof⟩ := hB.spec_iff.mp hR
  obtain ⟨b, hbA, hbU, hbx⟩ := (hB.span_loc hlocof).mp hxS
  obtain ⟨s, c, hc, hbs⟩ := exists_sum_component_eq_of_mem_subalgebra hA hbA
  obtain ⟨m, hm⟩ := hx
  have hcomp : ∀ l ∈ s, c l * x ∈ span A S := by
    have key := component_mem_span_of_sum_mem_span (s.image (· + m)) (fun n => c (n - m) * x) hA hS
      (fun n => by
        have := G.mul (n - m) m _ x (hc (n - m)).1 hm
        rwa [sub_add_cancel] at this)
      (by
        rw [Finset.sum_image (fun a _ b _ h => add_right_cancel h)]
        simp only [add_sub_cancel_right]
        rw [← Finset.sum_mul, ← hbs]; exact hbx)
    intro l hl
    have := key (l + m) (Finset.mem_image_of_mem _ hl)
    simpa only [add_sub_cancel_right] using this
  by_contra hno
  simp only [not_exists, not_and] at hno
  have hnon : ∀ l ∈ s, c l ∈ nonunitsIn R := fun l hl =>
    ⟨hlocof.1 (hc l).2, fun hU => hno (c l) (hc l).2 ⟨l, (hc l).1⟩ hU (hcomp l hl)⟩
  have := sum_mem_nonunitsIn hB hloc s c hnon
  rw [← hbs] at this
  exact this.2 hbU

theorem exists_isHomogeneous_isUnitIn_le_away (hB : SpecLocalizationProperties vk) {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading vk K j}
    {A B R : Subalgebra vk.integer K} (hA : G.IsHomogeneousSubalgebra A) (hBi : G.IsHomogeneousSubalgebra B) (hfg : B.FG) (hR : R ∈ spec A)
    (hBR : B ≤ R) : ∃ f ∈ A, IsHomogeneous G f ∧ IsUnitIn R f ∧ B ≤ away A f := by
  classical
  obtain ⟨T, hT, hTh, hBT⟩ := exists_finite_isHomogeneous_adjoin_eq_of_fg G hBi hfg
  have hone : ∀ g ∈ ({1} : Set K), IsHomogeneous G g := fun g hg => by
    rw [Set.mem_singleton_iff.mp hg]; exact isHomogeneous_one G
  have key : ∀ t ∈ T, ∃ h ∈ A, IsHomogeneous G h ∧ IsUnitIn R h ∧ h * t ∈ A := by
    intro t ht
    have htR : t ∈ R := hBR (by rw [hBT]; exact Algebra.subset_adjoin ht)
    obtain ⟨h, hA', hh, hU, hmem⟩ := exists_isHomogeneous_mul_mem_span hB hA hR hone (hTh t ht) (mem_span_singleton_one_iff.mpr htR)
    exact ⟨h, hA', hh, hU, mem_span_singleton_one_iff.mp hmem⟩
  choose! hf hfA hfh hfU hft using key
  have hfA' : (∏ t ∈ hT.toFinset, hf t) ∈ A :=
    Subalgebra.prod_mem _ fun t ht => hfA t (hT.mem_toFinset.mp ht)
  have hfU' : IsUnitIn R (∏ t ∈ hT.toFinset, hf t) := isUnitIn_prod _ _ fun t ht => hfU t (hT.mem_toFinset.mp ht)
  refine ⟨_, hfA', isHomogeneous_prod _ _ fun t ht => hfh t (hT.mem_toFinset.mp ht), hfU', ?_⟩
  rw [hBT, Algebra.adjoin_le_iff]
  intro t ht
  refine (hB.mem_away hfA' hfU'.2.1).mpr ⟨1, ?_⟩
  have hmem : t ∈ hT.toFinset := hT.mem_toFinset.mpr ht
  rw [pow_one, ← Finset.mul_prod_erase _ _ hmem,
    show hf t * (∏ t' ∈ hT.toFinset.erase t, hf t') * t =
      (∏ t' ∈ hT.toFinset.erase t, hf t') * (hf t * t) by ring]
  exact A.mul_mem (Subalgebra.prod_mem _ fun t' ht' =>
    hfA t' (hT.mem_toFinset.mp (Finset.mem_of_mem_erase ht'))) (hft t ht)

theorem exists_isHomogeneous_away_eq_away (hB : SpecLocalizationProperties vk) {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading vk K j}
    {A B R : Subalgebra vk.integer K} (hAc : IsAffineChart A) (hBc : IsAffineChart B) (hA : G.IsHomogeneousSubalgebra A) (hBi : G.IsHomogeneousSubalgebra B)
    (hRA : R ∈ spec A) (hRB : R ∈ spec B) :
    ∃ f ∈ A, ∃ g ∈ B, IsHomogeneous G f ∧ IsHomogeneous G g ∧ IsUnitIn R f ∧ IsUnitIn R g ∧ away A f = away B g ∧
      G.IsHomogeneousSubalgebra (away A f) := by
  have hAR : A ≤ R := (hB.spec_iff.mp hRA).2.1
  have hBR : B ≤ R := (hB.spec_iff.mp hRB).2.1
  obtain ⟨f1, hf1A, hf1h, hf1U, hB1⟩ := exists_isHomogeneous_isUnitIn_le_away hB hA hBi hBc.1 hRA hBR
  obtain ⟨hA1c, -⟩ := hB.away_chart hAc hf1A hf1U.2.1
  have hA1R : away A f1 ≤ R := away_le hAR hf1U.2.2
  obtain ⟨g1, hg1B, hg1h, hg1U, h1B⟩ := exists_isHomogeneous_isUnitIn_le_away hB hBi (isHomogeneousSubalgebra_away G hA hf1h) hA1c.1 hRB hA1R
  obtain ⟨n, hn⟩ := (hB.mem_away hf1A hf1U.2.1).mp (hB1 hg1B)
  have hf1 := hf1U.2.1
  have hg1 := hg1U.2.1
  refine ⟨f1 ^ (n + 1) * g1, ?_, g1, hg1B, isHomogeneous_mul (isHomogeneous_pow hf1h _) hg1h, hg1h,
    isUnitIn_mul (isUnitIn_pow hf1U _) hg1U, hg1U, ?_, isHomogeneousSubalgebra_away G hA (isHomogeneous_mul (isHomogeneous_pow hf1h _) hg1h)⟩
  · rw [pow_succ, mul_comm (f1 ^ n) f1, mul_assoc]; exact A.mul_mem hf1A hn
  · apply le_antisymm
    · refine away_le ((le_away A f1).trans h1B) ?_
      rw [mul_inv, ← inv_pow]
      exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (h1B (inv_mem_away A f1)) _)
        (inv_mem_away B g1)
    · have hle : away A f1 ≤ away A (f1 ^ (n + 1) * g1) := by
        refine away_le (le_away _ _) ?_
        have : f1⁻¹ = (f1 ^ n * g1) * (f1 ^ (n + 1) * g1)⁻¹ := by field_simp; ring
        rw [this]; exact Subalgebra.mul_mem _ (le_away _ _ hn) (inv_mem_away _ _)
      refine away_le (hB1.trans hle) ?_
      have : g1⁻¹ = f1 ^ (n + 1) * (f1 ^ (n + 1) * g1)⁻¹ := by
        rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hf1), one_mul]
      rw [this]; exact Subalgebra.mul_mem _ (le_away _ _ (A.pow_mem hf1A _)) (inv_mem_away _ _)

theorem interIsCoveredByHomogeneousCharts_of_specLocalizationProperties (hB : SpecLocalizationProperties vk) : Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.InterIsCoveredByHomogeneousCharts vk := by
  intro K _ _ j G V V' hV hV' R hR
  obtain ⟨A, hAc, hAi, hRA, hAV⟩ := hV R hR.1
  obtain ⟨B, hBc, hBi, hRB, hBV⟩ := hV' R hR.2
  obtain ⟨f, hfA, g, hgB, -, -, hfU, hgU, heq, hinv⟩ := exists_isHomogeneous_away_eq_away hB hAc hBc hAi hBi hRA hRB
  obtain ⟨hCc, hCs⟩ := hB.away_chart hAc hfA hfU.2.1
  obtain ⟨-, hDs⟩ := hB.away_chart hBc hgB hgU.2.1
  refine ⟨away A f, hCc, hinv, by rw [hCs]; exact ⟨hRA, hfU⟩, fun R' hR' => ⟨?_, ?_⟩⟩
  · rw [hCs] at hR'; exact hAV hR'.1
  · rw [heq, hDs] at hR'; exact hBV hR'.1

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.GradedSubalgebraProperties

namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem gradedSubalgebraProperties_of_specLocalizationProperties (hB : SpecLocalizationProperties vk) : GradedSubalgebraProperties vk where
  decomp := GradedSubalgebraProperties.exists_sum_component_eq_of_mem_subalgebra
  comp := GradedSubalgebraProperties.component_mem_span_of_sum_mem_span
  gens := fun hA hfg => GradedSubalgebraProperties.exists_finite_isHomogeneous_adjoin_eq_of_fg _ hA hfg
  adjoin := fun hA hS => GradedSubalgebraProperties.isHomogeneousSubalgebra_adjoin_union _ hA hS
  denom := GradedSubalgebraProperties.exists_isHomogeneous_mul_mem_span hB
  refine := GradedSubalgebraProperties.exists_isHomogeneous_away_eq_away hB
  spread := GradedSubalgebraProperties.exists_isHomogeneous_isUnitIn_le_away hB
  interInv := GradedSubalgebraProperties.interIsCoveredByHomogeneousCharts_of_specLocalizationProperties hB

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
