import Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.SquareDirections
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.SquareLocalization
universe u

section

variable {k : Type u} [Field k] {A' : Type u} [CommRing A'] [IsDomain A'] [Algebra k (FractionRing A')]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.subalgebra_coe_mul_mem {T : Subalgebra A' (FractionRing A')} {M : Submodule T (FractionRing A')} (s : T)
    {v : FractionRing A'} (hv : v ∈ M) : (s : FractionRing A') * v ∈ M := by
  have h := Submodule.smul_mem M s hv
  rwa [Subalgebra.smul_def] at h

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.algebraMap_pow_mem (T : Subalgebra A' (FractionRing A')) (a : A') (M : ℕ) :
    algebraMap A' (FractionRing A') a ^ M ∈ T :=
  T.pow_mem (T.algebraMap_mem a) M

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.exists_pow_mul_mem_of_mem_adjoin_inv (hkA' : ∀ c : k, algebraMap k (FractionRing A') c ∈ Set.range (algebraMap A' (FractionRing A')))
    (X : Set (FractionRing A')) (a : A') (ha0 : algebraMap A' (FractionRing A') a ≠ 0) :
    ∀ x ∈ Algebra.adjoin k (X ∪ (Set.range (algebraMap A' (FractionRing A')) ∪
        {(algebraMap A' (FractionRing A') a)⁻¹})),
      ∃ M : ℕ, algebraMap A' (FractionRing A') a ^ M * x ∈ Algebra.adjoin A' X := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx | hx
    · exact ⟨0, by rw [pow_zero, one_mul]; exact Algebra.subset_adjoin hx⟩
    · refine hx.elim fun b hb => ⟨0, ?_⟩
      rw [pow_zero, one_mul, ← hb]; exact Subalgebra.algebraMap_mem _ b
    · rw [Set.mem_singleton_iff.1 hx]
      exact ⟨1, by rw [pow_one, mul_inv_cancel₀ ha0]; exact Subalgebra.one_mem _⟩
  | algebraMap c =>
    refine (hkA' c).elim fun b hb => ⟨0, ?_⟩
    rw [pow_zero, one_mul, ← hb]; exact Subalgebra.algebraMap_mem _ b
  | add x y _ _ h1 h2 =>
    refine h1.elim fun M1 hM1 => h2.elim fun M2 hM2 => ⟨M1 + M2, ?_⟩
    have e : algebraMap A' (FractionRing A') a ^ (M1 + M2) * (x + y) =
        algebraMap A' (FractionRing A') a ^ M2 * (algebraMap A' (FractionRing A') a ^ M1 * x) +
        algebraMap A' (FractionRing A') a ^ M1 * (algebraMap A' (FractionRing A') a ^ M2 * y) := by ring
    rw [e]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.algebraMap_pow_mem _ a M2) hM1)
      (Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.algebraMap_pow_mem _ a M1) hM2)
  | mul x y _ _ h1 h2 =>
    refine h1.elim fun M1 hM1 => h2.elim fun M2 hM2 => ⟨M1 + M2, ?_⟩
    have e : algebraMap A' (FractionRing A') a ^ (M1 + M2) * (x * y) =
        (algebraMap A' (FractionRing A') a ^ M1 * x) * (algebraMap A' (FractionRing A') a ^ M2 * y) := by ring
    rw [e]
    exact Subalgebra.mul_mem _ hM1 hM2

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.exists_pow_mul_mem_span {S : Subalgebra k (FractionRing A')} {T : Subalgebra A' (FractionRing A')} (a : A')
    (hST : ∀ x ∈ S, ∃ M : ℕ, algebraMap A' (FractionRing A') a ^ M * x ∈ T) (Y : Set (FractionRing A')) :
    ∀ v ∈ Submodule.span S Y, ∃ M : ℕ, algebraMap A' (FractionRing A') a ^ M * v ∈ Submodule.span T Y := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem y hy => exact ⟨0, by rw [pow_zero, one_mul]; exact Submodule.subset_span hy⟩
  | zero => exact ⟨0, by rw [mul_zero]; exact zero_mem _⟩
  | add x y _ _ h1 h2 =>
    refine h1.elim fun M1 hM1 => h2.elim fun M2 hM2 => ⟨M1 + M2, ?_⟩
    have e : algebraMap A' (FractionRing A') a ^ (M1 + M2) * (x + y) =
        algebraMap A' (FractionRing A') a ^ M2 * (algebraMap A' (FractionRing A') a ^ M1 * x) +
        algebraMap A' (FractionRing A') a ^ M1 * (algebraMap A' (FractionRing A') a ^ M2 * y) := by ring
    rw [e]
    exact add_mem (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.subalgebra_coe_mul_mem (⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.algebraMap_pow_mem T a M2⟩ : T) hM1) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.subalgebra_coe_mul_mem (⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.algebraMap_pow_mem T a M1⟩ : T) hM2)
  | smul s x _ h =>
    refine (hST s s.2).elim fun Ms hMs => h.elim fun Mx hMx => ⟨Ms + Mx, ?_⟩
    have e : algebraMap A' (FractionRing A') a ^ (Ms + Mx) * (s • x) =
        (algebraMap A' (FractionRing A') a ^ Ms * s) * (algebraMap A' (FractionRing A') a ^ Mx * x) := by
      rw [Subalgebra.smul_def, smul_eq_mul]; ring
    rw [e]
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.subalgebra_coe_mul_mem (⟨_, hMs⟩ : T) hMx

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.exists_uniform_pow_mul_mem {T : Subalgebra A' (FractionRing A')} (a : A') (Z : Submodule T (FractionRing A'))
    {β : Type u} (L : List β) (f : β → FractionRing A')
    (h : ∀ g ∈ L, ∃ M : ℕ, algebraMap A' (FractionRing A') a ^ M * f g ∈ Z) :
    ∃ M : ℕ, ∀ g ∈ L, algebraMap A' (FractionRing A') a ^ M * f g ∈ Z := by
  induction L with
  | nil => exact ⟨0, fun g hg => absurd hg List.not_mem_nil⟩
  | cons g L ih =>
    refine (h g List.mem_cons_self).elim fun M1 hM1 =>
      (ih fun g' hg' => h g' (List.mem_cons_of_mem _ hg')).elim fun M2 hM2 => ⟨M1 + M2, fun g' hg' => ?_⟩
    rcases List.mem_cons.1 hg' with rfl | hg'
    · rw [pow_add, mul_comm (algebraMap A' (FractionRing A') a ^ M1), mul_assoc]
      exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.subalgebra_coe_mul_mem (⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.algebraMap_pow_mem T a M2⟩ : T) hM1
    · rw [pow_add, mul_assoc]
      exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.subalgebra_coe_mul_mem (⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.algebraMap_pow_mem T a M1⟩ : T) (hM2 g' hg')

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.pow_mul_mem_span_of_forall {T : Subalgebra A' (FractionRing A')} (a : A') (Y Y' : Set (FractionRing A')) (M : ℕ)
    (h : ∀ y ∈ Y, algebraMap A' (FractionRing A') a ^ M * y ∈ Submodule.span T Y') :
    ∀ v ∈ Submodule.span T Y, algebraMap A' (FractionRing A') a ^ M * v ∈ Submodule.span T Y' := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
  | smul s x _ h1 =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_left_comm]
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.subalgebra_coe_mul_mem s h1

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.SquareLocalization
