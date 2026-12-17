import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.HomogeneousSubmodule
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.GradedSubalgebraProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ}

theorem isHomogeneous_one (G : TorusGrading k K j) : IsHomogeneous G 1 := ⟨0, G.one⟩

theorem isHomogeneous_mul {G : TorusGrading k K j} {a b : K} (ha : IsHomogeneous G a) (hb : IsHomogeneous G b) : IsHomogeneous G (a * b) := by
  obtain ⟨l, hl⟩ := ha
  obtain ⟨m, hm⟩ := hb
  exact ⟨l + m, G.mul l m a b hl hm⟩

theorem isHomogeneous_inv {G : TorusGrading k K j} {a : K} (ha : IsHomogeneous G a) : IsHomogeneous G a⁻¹ := by
  obtain ⟨l, hl⟩ := ha
  exact ⟨-l, G.inv l a hl⟩

theorem isHomogeneous_pow {G : TorusGrading k K j} {a : K} (ha : IsHomogeneous G a) (n : ℕ) : IsHomogeneous G (a ^ n) := by
  induction n with
  | zero => simpa using isHomogeneous_one G
  | succ n ih => rw [pow_succ]; exact isHomogeneous_mul ih ha

theorem isHomogeneous_prod {G : TorusGrading k K j} {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, IsHomogeneous G (f i)) :
    IsHomogeneous G (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHomogeneous_one G
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isHomogeneous_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_pow {R : Subalgebra k K} {a : K} (ha : IsUnitIn R a) (n : ℕ) : IsUnitIn R (a ^ n) :=
  ⟨R.pow_mem ha.1 n, pow_ne_zero n ha.2.1, by rw [← inv_pow]; exact R.pow_mem ha.2.2 n⟩

theorem isUnitIn_prod {R : Subalgebra k K} {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, IsUnitIn R (f i)) :
    IsUnitIn R (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isUnitIn_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem mem_spanIn_singleton_one {R : Subalgebra k K} {x : K} : x ∈ spanIn R {1} ↔ x ∈ R := by
  show x ∈ Submodule.span R {(1 : K)} ↔ _
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; simp [Subalgebra.smul_def]
  · intro hx; exact ⟨⟨x, hx⟩, by simp [Subalgebra.smul_def]⟩

theorem sum_mem_nonUnitsIn (hB : SubalgebraSpecProperties k) {R : Subalgebra k K} (hR : IsLocalSubalgebra R) {ι : Type*} (s : Finset ι)
    (c : ι → K) (h : ∀ i ∈ s, c i ∈ nonUnitsIn R) : (∑ i ∈ s, c i) ∈ nonUnitsIn R := by
  rw [← hB.nonU_add hR]
  exact Submodule.sum_mem _ fun i hi => Submodule.subset_span (h i hi)

theorem isGradedSubalgebra_localizationAway (G : TorusGrading k K j) {A : Subalgebra k K} {f : K} (hA : G.IsGradedSubalgebra A) (hf : IsHomogeneous G f) :
    G.IsGradedSubalgebra (localizationAway A f) :=
  isGradedSubalgebra_adjoin_union G hA (fun g hg => by rw [Set.mem_singleton_iff.mp hg]; exact isHomogeneous_inv hf)

theorem le_localizationAway (A : Subalgebra k K) (f : K) : A ≤ localizationAway A f := fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_localizationAway (A : Subalgebra k K) (f : K) : f⁻¹ ∈ localizationAway A f :=
  Algebra.subset_adjoin (Or.inr rfl)

theorem localizationAway_le {A C : Subalgebra k K} {f : K} (h1 : A ≤ C) (h2 : f⁻¹ ∈ C) : localizationAway A f ≤ C :=
  Algebra.adjoin_le (Set.union_subset h1 (Set.singleton_subset_iff.mpr h2))

end

theorem exists_homogeneous_isUnitIn_mul_mem_spanIn (hB : SubalgebraSpecProperties k) {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading k K j}
    {A R : Subalgebra k K} {S : Set K} {x : K}
    (hA : G.IsGradedSubalgebra A) (hR : R ∈ spec A) (hS : ∀ f ∈ S, IsHomogeneous G f) (hx : IsHomogeneous G x) (hxS : x ∈ spanIn R S) :
    ∃ h ∈ A, IsHomogeneous G h ∧ IsUnitIn R h ∧ h * x ∈ spanIn A S := by
  classical
  obtain ⟨hloc, hlocof⟩ := hB.spec_iff.mp hR
  obtain ⟨b, hbA, hbU, hbx⟩ := (hB.span_loc hlocof).mp hxS
  obtain ⟨s, c, hc, hbs⟩ := exists_sum_component_eq_of_mem hA hbA
  obtain ⟨m, hm⟩ := hx
  have hcomp : ∀ l ∈ s, c l * x ∈ spanIn A S := by
    have key := component_mem_spanIn_of_sum_mem (s.image (· + m)) (fun n => c (n - m) * x) hA hS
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
  have hnon : ∀ l ∈ s, c l ∈ nonUnitsIn R := fun l hl =>
    ⟨hlocof.1 (hc l).2, fun hU => hno (c l) (hc l).2 ⟨l, (hc l).1⟩ hU (hcomp l hl)⟩
  have := sum_mem_nonUnitsIn hB hloc s c hnon
  rw [← hbs] at this
  exact this.2 hbU

theorem exists_homogeneous_le_localizationAway (hB : SubalgebraSpecProperties k) {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading k K j}
    {A B R : Subalgebra k K} (hA : G.IsGradedSubalgebra A) (hBi : G.IsGradedSubalgebra B) (hfg : B.FG) (hR : R ∈ spec A)
    (hBR : B ≤ R) : ∃ f ∈ A, IsHomogeneous G f ∧ IsUnitIn R f ∧ B ≤ localizationAway A f := by
  classical
  obtain ⟨T, hT, hTh, hBT⟩ := exists_finite_homogeneous_adjoin_eq G hBi hfg
  have hone : ∀ g ∈ ({1} : Set K), IsHomogeneous G g := fun g hg => by
    rw [Set.mem_singleton_iff.mp hg]; exact isHomogeneous_one G
  have key : ∀ t ∈ T, ∃ h ∈ A, IsHomogeneous G h ∧ IsUnitIn R h ∧ h * t ∈ A := by
    intro t ht
    have htR : t ∈ R := hBR (by rw [hBT]; exact Algebra.subset_adjoin ht)
    obtain ⟨h, hA', hh, hU, hmem⟩ := exists_homogeneous_isUnitIn_mul_mem_spanIn hB hA hR hone (hTh t ht) (mem_spanIn_singleton_one.mpr htR)
    exact ⟨h, hA', hh, hU, mem_spanIn_singleton_one.mp hmem⟩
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

theorem exists_homogeneous_localizationAway_eq (hB : SubalgebraSpecProperties k) {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading k K j}
    {A B R : Subalgebra k K} (hAc : IsAffineChart A) (hBc : IsAffineChart B) (hA : G.IsGradedSubalgebra A) (hBi : G.IsGradedSubalgebra B)
    (hRA : R ∈ spec A) (hRB : R ∈ spec B) :
    ∃ f ∈ A, ∃ g ∈ B, IsHomogeneous G f ∧ IsHomogeneous G g ∧ IsUnitIn R f ∧ IsUnitIn R g ∧ localizationAway A f = localizationAway B g ∧
      G.IsGradedSubalgebra (localizationAway A f) := by
  have hAR : A ≤ R := (hB.spec_iff.mp hRA).2.1
  have hBR : B ≤ R := (hB.spec_iff.mp hRB).2.1
  obtain ⟨f1, hf1A, hf1h, hf1U, hB1⟩ := exists_homogeneous_le_localizationAway hB hA hBi hBc.1 hRA hBR
  obtain ⟨hA1c, -⟩ := hB.away_chart hAc hf1A hf1U.2.1
  have hA1R : localizationAway A f1 ≤ R := localizationAway_le hAR hf1U.2.2
  obtain ⟨g1, hg1B, hg1h, hg1U, h1B⟩ := exists_homogeneous_le_localizationAway hB hBi (isGradedSubalgebra_localizationAway G hA hf1h) hA1c.1 hRB hA1R
  obtain ⟨n, hn⟩ := (hB.mem_away hf1A hf1U.2.1).mp (hB1 hg1B)
  have hf1 := hf1U.2.1
  have hg1 := hg1U.2.1
  refine ⟨f1 ^ (n + 1) * g1, ?_, g1, hg1B, isHomogeneous_mul (isHomogeneous_pow hf1h _) hg1h, hg1h,
    isUnitIn_mul (isUnitIn_pow hf1U _) hg1U, hg1U, ?_, isGradedSubalgebra_localizationAway G hA (isHomogeneous_mul (isHomogeneous_pow hf1h _) hg1h)⟩
  · rw [pow_succ, mul_comm (f1 ^ n) f1, mul_assoc]; exact A.mul_mem hf1A hn
  · apply le_antisymm
    · refine localizationAway_le ((le_localizationAway A f1).trans h1B) ?_
      rw [mul_inv, ← inv_pow]
      exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (h1B (inv_mem_localizationAway A f1)) _)
        (inv_mem_localizationAway B g1)
    · have hle : localizationAway A f1 ≤ localizationAway A (f1 ^ (n + 1) * g1) := by
        refine localizationAway_le (le_localizationAway _ _) ?_
        have : f1⁻¹ = (f1 ^ n * g1) * (f1 ^ (n + 1) * g1)⁻¹ := by field_simp; ring
        rw [this]; exact Subalgebra.mul_mem _ (le_localizationAway _ _ hn) (inv_mem_localizationAway _ _)
      refine localizationAway_le (hB1.trans hle) ?_
      have : g1⁻¹ = f1 ^ (n + 1) * (f1 ^ (n + 1) * g1)⁻¹ := by
        rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hf1), one_mul]
      rw [this]; exact Subalgebra.mul_mem _ (le_localizationAway _ _ (A.pow_mem hf1A _)) (inv_mem_localizationAway _ _)

theorem gradedChartsInter_of_spec (hB : SubalgebraSpecProperties k) : Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.GradedChartsInter k := by
  intro K _ _ j G V V' hV hV' R hR
  obtain ⟨A, hAc, hAi, hRA, hAV⟩ := hV R hR.1
  obtain ⟨B, hBc, hBi, hRB, hBV⟩ := hV' R hR.2
  obtain ⟨f, hfA, g, hgB, -, -, hfU, hgU, heq, hinv⟩ := exists_homogeneous_localizationAway_eq hB hAc hBc hAi hBi hRA hRB
  obtain ⟨hCc, hCs⟩ := hB.away_chart hAc hfA hfU.2.1
  obtain ⟨-, hDs⟩ := hB.away_chart hBc hgB hgU.2.1
  refine ⟨localizationAway A f, hCc, hinv, by rw [hCs]; exact ⟨hRA, hfU⟩, fun R' hR' => ⟨?_, ?_⟩⟩
  · rw [hCs] at hR'; exact hAV hR'.1
  · rw [heq, hDs] at hR'; exact hBV hR'.1

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.GradedSubalgebraProperties

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable (k : Type u) [Field k]

theorem homogeneousDecomposition_of_spec (hB : SubalgebraSpecProperties k) : GradedSubalgebraProperties k where
  decomp := GradedSubalgebraProperties.exists_sum_component_eq_of_mem
  comp := GradedSubalgebraProperties.component_mem_spanIn_of_sum_mem
  gens := fun hA hfg => GradedSubalgebraProperties.exists_finite_homogeneous_adjoin_eq _ hA hfg
  adjoin := fun hA hS => GradedSubalgebraProperties.isGradedSubalgebra_adjoin_union _ hA hS
  denom := GradedSubalgebraProperties.exists_homogeneous_isUnitIn_mul_mem_spanIn hB
  refine := GradedSubalgebraProperties.exists_homogeneous_localizationAway_eq hB
  spread := GradedSubalgebraProperties.exists_homogeneous_le_localizationAway hB
  interInv := GradedSubalgebraProperties.gradedChartsInter_of_spec hB

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
