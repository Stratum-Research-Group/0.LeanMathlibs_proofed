import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.GradedDeformations
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent

universe u

namespace TrivialSeminorm

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem coe_ne_zero_of_not_mem {A : Subalgebra k K} {p : Ideal A} {b : A} (hb : b ∉ p) : (b : K) ≠ 0 :=
  fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact zero_mem _)

theorem le_localizationAt (A : Subalgebra k K) (p : Ideal A) : A ≤ localizationAt A p := fun _ hx =>
  Algebra.subset_adjoin (Or.inl hx)

theorem mem_localizationAt_iff {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) {x : K} :
    x ∈ localizationAt A p ↔ ∃ a b : A, b ∉ p ∧ x = a / b := by
  have h1 : (1 : A) ∉ p := (Ideal.ne_top_iff_one p).1 hp.ne_top
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨b, hb, rfl⟩
      · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
      · exact ⟨1, b, hb, by simp⟩
    | algebraMap r => exact ⟨algebraMap k A r, 1, h1, by simp⟩
    | add x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a; obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * t + s * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
        push_cast; rw [div_add_div _ _ (coe_ne_zero_of_not_mem hs) (coe_ne_zero_of_not_mem ht)]⟩
    | mul x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a; obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by push_cast; rw [div_mul_div_comm]⟩
  · rintro ⟨a, b, hb, rfl⟩
    rw [div_eq_mul_inv]
    exact mul_mem (le_localizationAt A p a.2) (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))

theorem inv_mem_localizationAt {A : Subalgebra k K} {p : Ideal A} {b : A} (hb : b ∉ p) : (b : K)⁻¹ ∈ localizationAt A p :=
  Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)

theorem isUnitIn_localizationAt {A : Subalgebra k K} {p : Ideal A} {b : A} (hb : b ∉ p) : IsUnitIn (localizationAt A p) (b : K) :=
  ⟨le_localizationAt _ p b.2, coe_ne_zero_of_not_mem hb, inv_mem_localizationAt hb⟩

theorem isUnitIn_localizationAt_div_iff {A : Subalgebra k K} {q : Ideal A} (hq : q.IsPrime) {a b : A} (hb : b ∉ q) :
    IsUnitIn (localizationAt A q) ((a : K) / b) ↔ a ∉ q := by
  constructor
  · rintro ⟨-, hne, hinv⟩ ha
    have ha0 : (a : K) ≠ 0 := fun h => hne (by rw [h, zero_div])
    rw [inv_div] at hinv
    obtain ⟨c, d, hd, e⟩ := (mem_localizationAt_iff hq).1 hinv
    have e2 : ((b * d : A) : K) = ((a * c : A) : K) := by
      push_cast
      rw [div_eq_div_iff ha0 (coe_ne_zero_of_not_mem hd)] at e
      linear_combination e
    have : b * d ∈ q := by rw [Subtype.ext e2]; exact q.mul_mem_right c (by exact_mod_cast ha)
    exact (hq.mem_or_mem this).elim hb hd
  · intro ha
    refine ⟨(mem_localizationAt_iff hq).2 ⟨a, b, hb, rfl⟩, div_ne_zero (coe_ne_zero_of_not_mem ha) (coe_ne_zero_of_not_mem hb), ?_⟩
    rw [inv_div]; exact (mem_localizationAt_iff hq).2 ⟨b, a, ha, rfl⟩

theorem isUnitIn_or_of_isUnitIn_add {A : Subalgebra k K} {q : Ideal A} (hq : q.IsPrime) {x y : K} (hx : x ∈ localizationAt A q)
    (hy : y ∈ localizationAt A q) (h : IsUnitIn (localizationAt A q) (x + y)) : IsUnitIn (localizationAt A q) x ∨ IsUnitIn (localizationAt A q) y := by
  obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff hq).1 hx
  obtain ⟨c, d, hd, rfl⟩ := (mem_localizationAt_iff hq).1 hy
  have e : (a : K) / b + c / d = ((a * d + b * c : A) : K) / ((b * d : A) : K) := by
    push_cast; rw [div_add_div _ _ (coe_ne_zero_of_not_mem hb) (coe_ne_zero_of_not_mem hd)]
  have hbd : b * d ∉ q := fun h' => (hq.mem_or_mem h').elim hb hd
  rw [e, isUnitIn_localizationAt_div_iff hq hbd] at h
  rw [isUnitIn_localizationAt_div_iff hq hb, isUnitIn_localizationAt_div_iff hq hd]
  by_contra hc; simp only [not_or, not_not] at hc
  exact h (q.add_mem (q.mul_mem_right _ hc.1) (q.mul_mem_left _ hc.2))

theorem isUnitIn_mul_iff {R : Subalgebra k K} {x y : K} (hx : x ∈ R) (hy : y ∈ R) :
    IsUnitIn R (x * y) ↔ IsUnitIn R x ∧ IsUnitIn R y := by
  constructor
  · rintro ⟨-, hne, hinv⟩
    have hx0 : x ≠ 0 := fun h => hne (by rw [h, zero_mul])
    have hy0 : y ≠ 0 := fun h => hne (by rw [h, mul_zero])
    refine ⟨⟨hx, hx0, ?_⟩, ⟨hy, hy0, ?_⟩⟩
    · have : x⁻¹ = y * (x * y)⁻¹ := by field_simp
      rw [this]; exact mul_mem hy hinv
    · have : y⁻¹ = x * (x * y)⁻¹ := by field_simp
      rw [this]; exact mul_mem hx hinv
  · rintro ⟨⟨-, hx0, hxi⟩, ⟨-, hy0, hyi⟩⟩
    exact ⟨mul_mem hx hy, mul_ne_zero hx0 hy0, by rw [mul_inv]; exact mul_mem hxi hyi⟩

theorem isUnitIn_one (R : Subalgebra k K) : IsUnitIn R 1 := ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

open Classical in
noncomputable def trivialSeminorm (R : Subalgebra k K)
    (hloc : ∀ x ∈ R, ∀ y ∈ R, IsUnitIn R (x + y) → IsUnitIn R x ∨ IsUnitIn R y) : LocalSeminorm k K where
  R := R
  v := fun x => if IsUnitIn R x then 1 else 0
  junk := fun x hx => by rw [if_neg (fun h => hx h.1)]
  nonneg := fun x => by split_ifs <;> norm_num
  one := by rw [if_pos (isUnitIn_one R)]
  mul := fun x hx y hy => by
    simp only [isUnitIn_mul_iff hx hy]
    by_cases h1 : IsUnitIn R x <;> by_cases h2 : IsUnitIn R y <;> simp [h1, h2]
  add := fun x hx y hy => by
    by_cases h : IsUnitIn R (x + y)
    · rw [if_pos h]
      rcases hloc x hx y hy h with h' | h'
      · rw [if_pos h']; exact le_max_left _ _
      · rw [if_pos h']; exact le_max_right _ _
    · rw [if_neg h]; exact le_max_of_le_left (by split_ifs <;> norm_num)
  triv := fun c => by split_ifs <;> norm_num
  supp := fun x _ => by split_ifs with h <;> simp [h]

open Classical in
theorem trivialSeminorm_le_one (R : Subalgebra k K) (hloc) (x : K) : (trivialSeminorm R hloc).v x ≤ 1 := by
  show (if IsUnitIn R x then (1 : ℝ) else 0) ≤ 1
  split_ifs <;> norm_num

open Classical in
theorem trivialSeminorm_isCentredAt (R : Subalgebra k K) (hloc) : (trivialSeminorm R hloc).IsCentredAt R := by
  refine ⟨le_rfl, fun f hf => ⟨trivialSeminorm_le_one R hloc f, ?_⟩⟩
  show (if IsUnitIn R f then (1 : ℝ) else 0) < 1 ↔ ¬ IsUnitIn R f
  split_ifs with h <;> simp [h]

open Classical in
theorem trivialSeminorm_eq_zero_of_not_isUnitIn {R : Subalgebra k K} {hloc} {x : K} (h : ¬ IsUnitIn R x) : (trivialSeminorm R hloc).v x = 0 := by
  show (if IsUnitIn R x then (1 : ℝ) else 0) = 0
  rw [if_neg h]

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {j : ℕ}

theorem pow_mem_piece (G : TorusGrading k K j) {l : Fin j → ℤ} {x : K} (hx : x ∈ G.pc l) :
    ∀ n : ℕ, x ^ n ∈ G.pc (n • l)
  | 0 => by simpa using G.one
  | n + 1 => by rw [pow_succ, succ_nsmul]; exact G.mul _ _ _ _ (pow_mem_piece G hx n) hx

theorem prod_mem_piece (G : TorusGrading k K j) {ι : Type*} (s : Finset ι) (f : ι → K) (l : ι → (Fin j → ℤ))
    (h : ∀ i ∈ s, f i ∈ G.pc (l i)) : (∏ i ∈ s, f i) ∈ G.pc (∑ i ∈ s, l i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using G.one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact G.mul _ _ _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem eq_zero_of_sum_eq_zero_of_mem_piece (G : TorusGrading k K j) {α : Type*} (T : Finset α) (w : α → (Fin j → ℤ))
    (hw : Function.Injective w) (x : α → K) (hx : ∀ e ∈ T, x e ∈ G.pc (w e)) (hs : ∑ e ∈ T, x e = 0) :
    ∀ e ∈ T, x e = 0 := by
  classical
  intro e he
  have h1 : x e = -∑ d ∈ T.erase e, x d := by
    rw [← Finset.add_sum_erase T x he] at hs; linear_combination hs
  have h2 : x e ∈ ⨆ (d) (_ : d ≠ w e), G.pc d := by
    rw [h1]; refine Submodule.neg_mem _ (Submodule.sum_mem _ fun d hd => ?_)
    have hne : w d ≠ w e := fun h => (Finset.ne_of_mem_erase hd) (hw h)
    exact (le_iSup₂_of_le (w d) hne le_rfl : G.pc (w d) ≤ _) (hx d (Finset.mem_of_mem_erase hd))
  exact (Submodule.disjoint_def.1 (G.indep (w e))) _ (hx e he) h2

theorem eq_of_mem_piece_of_mem_piece (G : TorusGrading k K j) {l l' : Fin j → ℤ} {x : K} (hx0 : x ≠ 0) (hx : x ∈ G.pc l)
    (hx' : x ∈ G.pc l') : l = l' := by
  by_contra hne
  exact hx0 ((Submodule.disjoint_def.1 (G.indep l)) _ hx
    ((le_iSup₂_of_le l' (fun h => hne h.symm) le_rfl : G.pc l' ≤ _) hx'))

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ}

theorem prod_var_pow_mem_piece (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K') (e : Fin l → ℕ) :
    (∏ i, X'.v i ^ e i) ∈ X'.F.G.pc (fun i => (e i : ℤ)) := by
  have := prod_mem_piece X'.F.G Finset.univ (fun i => X'.v i ^ e i) (fun i => (e i : ℕ) • Pi.single i (1 : ℤ))
    (fun i _ => pow_mem_piece _ (X'.degv i) _)
  convert this using 2
  ext t; simp [Finset.sum_apply, Pi.single_apply]

end

end TrivialSeminorm

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
