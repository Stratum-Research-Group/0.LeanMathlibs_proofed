import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.NormalizedBlowupDefs
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.MonomialDenominatorOfNormalizedBlowup
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RelativeUnits

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]

theorem isUnitIn_one (R : Subalgebra k L) : IsUnitIn R (1 : L) := ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem isUnitIn_of_le {R S : Subalgebra k L} (h : R ≤ S) {x : L} (hx : IsUnitIn R x) : IsUnitIn S x :=
  ⟨h hx.1, hx.2.1, h hx.2.2⟩

theorem isUnitIn_mul {R : Subalgebra k L} {x y : L} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

theorem isUnitIn_of_isUnitIn_mul {R : Subalgebra k L} {x y : L} (hx : x ∈ R) (hy : y ∈ R) (h : IsUnitIn R (x * y)) : IsUnitIn R x := by
  have hx0 : x ≠ 0 := fun h0 => h.2.1 (by rw [h0, zero_mul])
  have hy0 : y ≠ 0 := fun h0 => h.2.1 (by rw [h0, mul_zero])
  refine ⟨hx, hx0, ?_⟩
  have e : x⁻¹ = y * (x * y)⁻¹ := by field_simp
  rw [e]; exact R.mul_mem hy h.2.2

theorem isUnitIn_pow {R : Subalgebra k L} {x : L} (hx : IsUnitIn R x) (n : ℕ) : IsUnitIn R (x ^ n) :=
  ⟨R.pow_mem hx.1 n, pow_ne_zero n hx.2.1, by rw [← inv_pow]; exact R.pow_mem hx.2.2 n⟩

theorem isUnitIn_prod {R : Subalgebra k L} {ι : Type*} (s : Finset ι) (x : ι → L) (h : ∀ i ∈ s, IsUnitIn R (x i)) :
    IsUnitIn R (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isUnitIn_one R
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isUnitIn_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isUnit_of_isUnitIn {R : Subalgebra k L} {x : R} (h : IsUnitIn R (x : L)) : IsUnit x :=
  isUnit_iff_exists_inv.2 ⟨⟨_, h.2.2⟩, Subtype.ext (mul_inv_cancel₀ h.2.1)⟩

theorem isUnitIn_of_isUnit {R : Subalgebra k L} {x : R} (h : IsUnit x) : IsUnitIn R (x : L) := by
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.1 h
  have hy' : (x : L) * (y : L) = 1 := by
    have := congrArg (fun z : R => (z : L)) hy
    simpa using this
  refine ⟨x.2, left_ne_zero_of_mul_eq_one hy', ?_⟩
  rw [inv_eq_of_mul_eq_one_right hy']; exact y.2

theorem exists_isUnitIn_of_sum_mul_eq_one {R : Subalgebra k L} (hR : IsLocalSubalgebra R) {ι : Type*} (s : Finset ι) (a x : ι → L)
    (ha : ∀ i, a i ∈ R) (hx : ∀ i, x i ∈ R) (h1 : ∑ i ∈ s, a i * x i = 1) : ∃ i ∈ s, IsUnitIn R (x i) := by
  have : IsLocalRing R := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun y => by
    rcases hR y y.2 with h | h
    · exact Or.inl (isUnit_of_isUnitIn h)
    · exact Or.inr (isUnit_of_isUnitIn (x := 1 - y) (by push_cast; exact h))
  by_contra hne
  push Not at hne
  have hm : ∀ i ∈ s, (⟨a i, ha i⟩ : R) * ⟨x i, hx i⟩ ∈ IsLocalRing.maximalIdeal R := fun i hi =>
    Ideal.mul_mem_left _ _ ((IsLocalRing.mem_maximalIdeal _).2
      (mem_nonunits_iff.2 fun hu => hne i hi (isUnitIn_of_isUnit hu)))
  have hsum := Ideal.sum_mem _ hm
  have e : (∑ i ∈ s, (⟨a i, ha i⟩ : R) * ⟨x i, hx i⟩) = 1 := Subtype.ext (by push_cast; exact h1)
  rw [e] at hsum
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 hsum)

theorem exists_isUnitIn_div_of_mem_spanIn {R0 R1 : Subalgebra k L} (hR1 : IsLocalSubalgebra R1) (h01 : R0 ≤ R1) {r : ℕ}
    (g : Fin (r + 1) → L) {j : L} (hj : j ∈ spanIn R0 (Set.range g)) (hj0 : j ≠ 0) (hg : ∀ i, g i / j ∈ R1) :
    ∃ i0, IsUnitIn R1 (g i0 / j) := by
  have hj' : j ∈ Submodule.span R0 (Set.range g) := hj
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R0).1 hj'
  have hc' : ∑ i, (c i : L) * g i = j := by
    rw [← hc]; exact Finset.sum_congr rfl fun i _ => (Subalgebra.smul_def (c i) (g i)).symm
  have h1 : ∑ i, (c i : L) * (g i / j) = 1 := by
    have : ∑ i, (c i : L) * (g i / j) = (∑ i, (c i : L) * g i) / j := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => (mul_div_assoc _ _ _).symm
    rw [this, hc', div_self hj0]
  obtain ⟨i, -, hi⟩ := exists_isUnitIn_of_sum_mul_eq_one hR1 Finset.univ (fun i => (c i : L)) (fun i => g i / j)
    (fun i => h01 (c i).2) hg h1
  exact ⟨i, hi⟩

theorem mul_div_mul_mem_of_isUnitIn {R1 : Subalgebra k L} {ga gb ca cb j : L} (hga : ga / j ∈ R1) (hgb : IsUnitIn R1 (gb / j))
    (hca : ca ∈ R1) (hcb : IsUnitIn R1 cb) (hj : j ≠ 0) : (ga * ca) / (gb * cb) ∈ R1 := by
  have hgb0 : gb ≠ 0 := fun h => hgb.2.1 (by rw [h, zero_div])
  have e : (ga * ca) / (gb * cb) = (ga / j) * ca * (gb / j)⁻¹ * cb⁻¹ := by
    have := hcb.2.1
    field_simp
  rw [e]
  exact R1.mul_mem (R1.mul_mem (R1.mul_mem hga hca) hgb.2.2) hcb.2.2

theorem spanIn_range_mul_eq_of_isUnitIn {T : Subalgebra k L} {ι : Type*} (g c : ι → L) (hc : ∀ i, IsUnitIn T (c i)) :
    spanIn T (Set.range fun i => g i * c i) = spanIn T (Set.range g) := by
  have hsp : Submodule.span T (Set.range fun i => g i * c i) = Submodule.span T (Set.range g) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have e : g i * c i = (⟨c i, (hc i).1⟩ : T) • g i := by rw [Subalgebra.smul_def]; ring
      show g i * c i ∈ _
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have e : g i = (⟨(c i)⁻¹, (hc i).2.2⟩ : T) • (g i * c i) := by
        rw [Subalgebra.smul_def]; show g i = (c i)⁻¹ * (g i * c i); have := (hc i).2.1; field_simp
      rw [SetLike.mem_coe, e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  unfold spanIn; rw [hsp]

theorem exists_isUnitIn_le_adjoin_inv_of_fg {A R1 B : Subalgebra k L} (hA : A.FG) (hAR : A ≤ R1)
    (hfr : ∀ h ∈ R1, ∃ b ∈ B, ∃ w ∈ B, IsUnitIn R1 w ∧ h = b / w) :
    ∃ u ∈ B, IsUnitIn R1 u ∧ A ≤ Algebra.adjoin k ((B : Set L) ∪ {u⁻¹}) := by
  classical
  obtain ⟨s, hs⟩ := hA
  have key : ∀ t : Finset L, (∀ x ∈ t, x ∈ R1) →
      ∃ u ∈ B, IsUnitIn R1 u ∧ ∀ x ∈ t, x ∈ Algebra.adjoin k ((B : Set L) ∪ {u⁻¹}) := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; exact ⟨1, B.one_mem, isUnitIn_one R1, by simp⟩
    | insert a t ha ih =>
      intro ht
      obtain ⟨u, huB, hu, hut⟩ := ih fun x hx => ht x (Finset.mem_insert_of_mem hx)
      obtain ⟨b, hb, w, hw, hwu, hab⟩ := hfr a (ht a (Finset.mem_insert_self a t))
      have hu0 := hu.2.1
      have hw0 := hwu.2.1
      refine ⟨u * w, B.mul_mem huB hw, isUnitIn_mul hu hwu, ?_⟩
      have hinv : ((u * w)⁻¹ : L) ∈ Algebra.adjoin k ((B : Set L) ∪ {(u * w)⁻¹}) :=
        Algebra.subset_adjoin (Or.inr rfl)
      have hB' : ∀ y ∈ B, y ∈ Algebra.adjoin k ((B : Set L) ∪ {(u * w)⁻¹}) := fun y hy =>
        Algebra.subset_adjoin (Or.inl hy)
      have hsub : Algebra.adjoin k ((B : Set L) ∪ {u⁻¹}) ≤ Algebra.adjoin k ((B : Set L) ∪ {(u * w)⁻¹}) := by
        apply Algebra.adjoin_le
        rintro y (hy | hy)
        · exact hB' y hy
        · rw [Set.mem_singleton_iff] at hy
          rw [hy]
          have e : u⁻¹ = w * (u * w)⁻¹ := by field_simp
          rw [e]; exact Subalgebra.mul_mem _ (hB' w hw) hinv
      intro x hx
      rcases Finset.mem_insert.1 hx with hxa | hx
      · rw [hxa, hab]
        have e : b / w = b * u * (u * w)⁻¹ := by field_simp
        rw [e]
        exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hB' b hb) (hB' u huB)) hinv
      · exact hsub (hut x hx)
  obtain ⟨u, huB, hu, hus⟩ := key s fun x hx => hAR (by rw [← hs]; exact Algebra.subset_adjoin hx)
  refine ⟨u, huB, hu, ?_⟩
  rw [← hs]
  exact Algebra.adjoin_le fun x hx => hus x hx

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RelativeUnits
