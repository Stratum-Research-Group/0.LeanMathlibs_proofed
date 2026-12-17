import Desingularization.SemistableReduction.TaylorPolydiscs.DenseOrbit
universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.UnipotentInvariants

open Submodule

section
variable {κ A : Type*} [Field κ] [CommRing A] [Algebra κ A]

def IsUnipotentFiltration (Γ : Subgroup (A ≃ₐ[κ] A)) (F : ℕ → Submodule κ A) : Prop :=
  F 0 = ⊥ ∧ Monotone F ∧ (∀ w, FiniteDimensional κ (F w)) ∧ (∀ x, ∃ w, x ∈ F w) ∧
    ∀ g ∈ Γ, ∀ w, ∀ x ∈ F (w + 1), g x - x ∈ F w

variable {N : ℕ} (a : Fin N → A)

def weight (m : Fin N →₀ ℕ) : ℕ := m.sum fun s e => e * 2 ^ (s : ℕ)
noncomputable def monomial (m : Fin N →₀ ℕ) : A := m.prod fun s e => a s ^ e
noncomputable def weightFiltration (w : ℕ) : Submodule κ A := span κ (monomial a '' {m | weight m < w})

theorem weight_add (m m' : Fin N →₀ ℕ) : weight (m + m') = weight m + weight m' :=
  Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _

theorem monomial_add (m m' : Fin N →₀ ℕ) : monomial a (m + m') = monomial a m * monomial a m' :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _

theorem monotone_weightFiltration : Monotone (weightFiltration (κ := κ) a) := fun _ _ h =>
  span_mono (Set.image_mono fun _ hm => lt_of_lt_of_le hm h)

theorem weightFiltration_zero : weightFiltration (κ := κ) a 0 = ⊥ := by simp [weightFiltration]

theorem mul_mem_weightFiltration {i j : ℕ} {x y : A} (hx : x ∈ weightFiltration (κ := κ) a i) (hy : y ∈ weightFiltration (κ := κ) a (j + 1)) :
    x * y ∈ weightFiltration (κ := κ) a (i + j) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [weightFiltration_zero, mem_bot] at hx; rw [hx, zero_mul]; exact zero_mem _
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  have : weightFiltration (κ := κ) a (i + 1) * weightFiltration a (j + 1) ≤ weightFiltration a (i + 1 + j) := by
    rw [weightFiltration, weightFiltration, span_mul_span]
    refine span_le.2 ?_
    rintro _ ⟨_, ⟨m, hm, rfl⟩, _, ⟨m', hm', rfl⟩, rfl⟩
    refine subset_span ⟨m + m', ?_, monomial_add a m m'⟩
    simp only [Set.mem_ofPred_eq] at hm hm' ⊢
    rw [weight_add]; omega
  exact this (mul_mem_mul hx hy)

theorem finite_setOf_weight_lt (w : ℕ) : {m : Fin N →₀ ℕ | weight m < w}.Finite := by
  refine ((Set.Finite.pi (t := fun _ : Fin N => Set.Iic w) fun _ => Set.finite_Iic w).preimage
    Finsupp.equivFunOnFinite.injective.injOn).subset ?_
  intro m hm s _
  simp only [Set.mem_ofPred_eq] at hm
  simp only [Set.mem_Iic, Finsupp.equivFunOnFinite_apply]
  by_cases hs : s ∈ m.support
  · have : m s * 2 ^ (s : ℕ) ≤ weight m :=
      Finset.single_le_sum (f := fun s => m s * 2 ^ (s : ℕ)) (fun _ _ => Nat.zero_le _) hs
    have h2 : 1 ≤ 2 ^ (s : ℕ) := Nat.one_le_two_pow
    nlinarith
  · rw [Finsupp.notMem_support_iff.1 hs]; exact Nat.zero_le _

theorem finiteDimensional_weightFiltration (w : ℕ) : FiniteDimensional κ (weightFiltration (κ := κ) a w) :=
  FiniteDimensional.span_of_finite κ ((finite_setOf_weight_lt w).image _)

theorem exists_mem_weightFiltration (hgen : Algebra.adjoin κ (Set.range a) = ⊤) (x : A) : ∃ w, x ∈ weightFiltration (κ := κ) a w := by
  have : x ∈ (MvPolynomial.aeval a : MvPolynomial (Fin N) κ →ₐ[κ] A).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval, hgen]; trivial
  obtain ⟨P, rfl⟩ := this
  refine ⟨P.support.sup weight + 1, ?_⟩
  show MvPolynomial.aeval a P ∈ _
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine sum_mem fun m hm => ?_
  rw [← Algebra.smul_def]
  refine smul_mem _ _ (subset_span ⟨m, ?_, rfl⟩)
  simp only [Set.mem_ofPred_eq]
  have := Finset.le_sup (f := weight) hm
  omega

end

section
variable {κ A : Type*} [Field κ] [CommRing A] [Algebra κ A] {N : ℕ} (a : Fin N → A)
  (Γ : Subgroup (A ≃ₐ[κ] A))

def HasWeightLowered (x : A) (W : ℕ) : Prop :=
  x ∈ weightFiltration (κ := κ) a (W + 1) ∧ ∀ g ∈ Γ, g x - x ∈ weightFiltration (κ := κ) a W

variable {a Γ}

theorem hasWeightLowered_one : HasWeightLowered a Γ 1 0 := by
  refine ⟨subset_span ⟨0, by simp [weight], by simp [monomial]⟩, fun g _ => ?_⟩
  rw [map_one, sub_self]; exact zero_mem _

theorem hasWeightLowered_mul {x y : A} {W1 W2 : ℕ} (hx : HasWeightLowered a Γ x W1) (hy : HasWeightLowered a Γ y W2) : HasWeightLowered a Γ (x * y) (W1 + W2) := by
  refine ⟨?_, fun g hg => ?_⟩
  · have := mul_mem_weightFiltration a hx.1 hy.1
    exact monotone_weightFiltration a (by omega) this
  · have hgy : g y ∈ weightFiltration (κ := κ) a (W2 + 1) := by
      rw [← sub_add_cancel (g y) y]
      exact add_mem (monotone_weightFiltration a (by omega) (hy.2 g hg)) hy.1
    have e : g (x * y) - x * y = (g x - x) * g y + (g y - y) * x := by rw [map_mul]; ring
    rw [e]
    refine add_mem (mul_mem_weightFiltration a (hx.2 g hg) hgy) ?_
    have := mul_mem_weightFiltration a (hy.2 g hg) hx.1
    rwa [add_comm W2] at this

theorem hasWeightLowered_pow {x : A} {W : ℕ} (hx : HasWeightLowered a Γ x W) (e : ℕ) : HasWeightLowered a Γ (x ^ e) (e * W) := by
  induction e with
  | zero => simpa using (hasWeightLowered_one (a := a) (Γ := Γ))
  | succ e ih =>
    rw [pow_succ, add_mul, one_mul]; exact hasWeightLowered_mul ih hx

theorem hasWeightLowered_prod {ι : Type*} (t : Finset ι) (f : ι → A) (W : ι → ℕ) (h : ∀ s ∈ t, HasWeightLowered a Γ (f s) (W s)) :
    HasWeightLowered a Γ (∏ s ∈ t, f s) (∑ s ∈ t, W s) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (hasWeightLowered_one (a := a) (Γ := Γ))
  | insert s t hs ih =>
    rw [Finset.prod_insert hs, Finset.sum_insert hs]
    exact hasWeightLowered_mul (h s (Finset.mem_insert_self _ _)) (ih fun s' hs' => h s' (Finset.mem_insert_of_mem hs'))

theorem monomial_single_one (s : Fin N) : monomial a (Finsupp.single s 1) = a s := by
  simp [monomial, Finsupp.prod_single_index]

theorem weight_single_one (s : Fin N) : weight (Finsupp.single s 1) = 2 ^ (s : ℕ) := by
  simp [weight, Finsupp.sum_single_index]

theorem hasWeightLowered_generator (hflag : ∀ g ∈ Γ, ∀ s, g (a s) - a s ∈ span κ (a '' {s' | s' < s})) (s : Fin N) :
    HasWeightLowered a Γ (a s) (2 ^ (s : ℕ)) := by
  refine ⟨subset_span ⟨Finsupp.single s 1, by simp [weight_single_one], monomial_single_one (a := a) s⟩, fun g hg => ?_⟩
  refine span_le.2 ?_ (hflag g hg s)
  rintro _ ⟨s', hs', rfl⟩
  refine subset_span ⟨Finsupp.single s' 1, ?_, monomial_single_one (a := a) s'⟩
  simp only [Set.mem_ofPred_eq, weight_single_one]
  exact Nat.pow_lt_pow_right (by norm_num) hs'

theorem hasWeightLowered_monomial (hflag : ∀ g ∈ Γ, ∀ s, g (a s) - a s ∈ span κ (a '' {s' | s' < s})) (m : Fin N →₀ ℕ) :
    HasWeightLowered a Γ (monomial a m) (weight m) :=
  hasWeightLowered_prod m.support _ _ fun s _ => hasWeightLowered_pow (hasWeightLowered_generator hflag s) (m s)

theorem isUnipotentFiltration_weightFiltration (hgen : Algebra.adjoin κ (Set.range a) = ⊤)
    (hflag : ∀ g ∈ Γ, ∀ s, g (a s) - a s ∈ span κ (a '' {s' | s' < s})) : IsUnipotentFiltration Γ (weightFiltration (κ := κ) a) := by
  refine ⟨weightFiltration_zero a, monotone_weightFiltration a, finiteDimensional_weightFiltration a, exists_mem_weightFiltration a hgen, fun g hg w x hx => ?_⟩
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, hm, rfl⟩ := hx
    simp only [Set.mem_ofPred_eq] at hm
    exact monotone_weightFiltration a (by omega) ((hasWeightLowered_monomial hflag m).2 g hg)
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, add_sub_add_comm]; exact add_mem hx hy
  | smul c x _ hx =>
    rw [map_smul, ← smul_sub]; exact smul_mem _ _ hx

end

end Desingularization.SemistableReduction.UniversalPolydiscs.UnipotentInvariants
