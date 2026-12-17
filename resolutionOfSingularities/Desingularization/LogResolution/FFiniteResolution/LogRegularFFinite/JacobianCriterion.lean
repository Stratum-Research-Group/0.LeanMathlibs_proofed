import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.NullPresentation
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.SubalgebraSpecProperties
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisPropositions
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogCharts
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ChartLocalizationAway
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.SubalgebraSpecPropertiesHold
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisTheorems
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogChartRingConditions
open MvPolynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.JacobianCriterion
open Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations

section
variable {σ τ k : Type*} [CommRing k] (δ : Derivation ℤ k k)

theorem coeff_coeffDeriv (g : MvPolynomial σ k) (d : σ →₀ ℕ) : (coeffDeriv δ g).coeff d = δ (g.coeff d) := by
  classical
  simp only [coeffDeriv, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.1 h, map_zero]

theorem coeffDeriv_add (g h : MvPolynomial σ k) : coeffDeriv δ (g + h) = coeffDeriv δ g + coeffDeriv δ h := by
  ext d; simp [coeff_coeffDeriv]

theorem coeffDeriv_C (c : k) : coeffDeriv δ (C c : MvPolynomial σ k) = C (δ c) := by
  classical
  ext d; rw [coeff_coeffDeriv, coeff_C, coeff_C]; split_ifs <;> simp

theorem coeffDeriv_mul_X (g : MvPolynomial σ k) (i : σ) :
    coeffDeriv δ (g * X i) = coeffDeriv δ g * X i := by
  classical
  ext d; rw [coeff_coeffDeriv, coeff_mul_X', coeff_mul_X']
  split_ifs <;> simp [coeff_coeffDeriv]

theorem coeffDeriv_mul_C (f : MvPolynomial σ k) (c : k) :
    coeffDeriv δ (f * C c) = coeffDeriv δ f * C c + f * C (δ c) := by
  ext d
  rw [mul_comm f (C c), mul_comm (coeffDeriv δ f) (C c), mul_comm f (C (δ c)), MvPolynomial.coeff_add_apply, coeff_coeffDeriv,
    coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_coeffDeriv, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

theorem coeffDeriv_mul (f g : MvPolynomial σ k) :
    coeffDeriv δ (f * g) = coeffDeriv δ f * g + f * coeffDeriv δ g := by
  induction g using MvPolynomial.induction_on with
  | C c => rw [coeffDeriv_mul_C, coeffDeriv_C]
  | add p q hp hq => rw [mul_add, coeffDeriv_add, coeffDeriv_add, hp, hq]; ring
  | mul_X p i hp => rw [← mul_assoc, coeffDeriv_mul_X, hp, coeffDeriv_mul_X]; ring

theorem coeffDeriv_rename (f : σ → τ) (g : MvPolynomial σ k) :
    coeffDeriv δ (rename f g) = rename f (coeffDeriv δ g) := by
  induction g using MvPolynomial.induction_on with
  | C c => rw [rename_C, coeffDeriv_C, coeffDeriv_C, rename_C]
  | add p q hp hq => rw [map_add, coeffDeriv_add, coeffDeriv_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, rename_X, coeffDeriv_mul_X, hp, coeffDeriv_mul_X, map_mul, rename_X]
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {e : ℕ} (δ : Fin e → Derivation ℤ k k)

noncomputable def jacobianRow {σ : Type} (θ : σ → K) (g : MvPolynomial σ k) : σ ⊕ Fin e → K
  | Sum.inl i => aeval θ (pderiv i g)
  | Sum.inr m => aeval θ (coeffDeriv (δ m) g)

noncomputable def relationRows {σ : Type} (θ : σ → K) : Set (σ ⊕ Fin e → K) :=
  jacobianRow δ θ '' {g | aeval θ g = 0}

def minors {ι : Type} (S : Set (ι → K)) (n : ℕ) : Set K :=
  {x | ∃ (w : Fin n → ι → K) (C : Fin n → ι), (∀ r, w r ∈ S) ∧ x = (Matrix.of fun r c => w r (C c)).det}

theorem jacobianRow_add {σ : Type} (θ : σ → K) (f g : MvPolynomial σ k) :
    jacobianRow δ θ (f + g) = jacobianRow δ θ f + jacobianRow δ θ g := by
  funext c; cases c <;> simp [jacobianRow, map_add, coeffDeriv_add]

theorem jacobianRow_mul_of_aeval_eq_zero {σ : Type} (θ : σ → K) (f g : MvPolynomial σ k) (hg : aeval θ g = 0) :
    jacobianRow δ θ (f * g) = fun c => aeval θ f * jacobianRow δ θ g c := by
  funext c; cases c <;> simp [jacobianRow, Derivation.leibniz, coeffDeriv_mul, hg]

theorem aeval_mem_of_forall_mem {σ : Type} (A : Subalgebra k K) {θ : σ → K} (hθ : ∀ i, θ i ∈ A)
    (h : MvPolynomial σ k) : aeval θ h ∈ A := by
  have h1 : aeval θ h ∈ Algebra.adjoin k (Set.range θ) := by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨h, rfl⟩
  exact Algebra.adjoin_le (Set.range_subset_iff.2 hθ) h1

theorem jacobianRow_mem {σ : Type} (A : Subalgebra k K) {θ : σ → K} (hθ : ∀ i, θ i ∈ A)
    (g : MvPolynomial σ k) (c : σ ⊕ Fin e) : jacobianRow δ θ g c ∈ A := by
  cases c <;> exact aeval_mem_of_forall_mem A hθ _

theorem mul_mem_span_of_mem_subalgebra (A : Subalgebra k K) {S : Set K} {c x : K} (hc : c ∈ A)
    (hx : x ∈ Submodule.span A S) : c * x ∈ Submodule.span A S :=
  Submodule.smul_mem _ (⟨c, hc⟩ : A) hx

theorem fun_mul_mem_span (A : Subalgebra k K) {ι : Type} {T : Set (ι → K)} {c : K} {v : ι → K} (hc : c ∈ A)
    (hv : v ∈ Submodule.span A T) : (fun i => c * v i) ∈ Submodule.span A T :=
  Submodule.smul_mem _ (⟨c, hc⟩ : A) hv

theorem matrix_of_update_eq_updateRow {ι : Type} {n : ℕ} (w : Fin n → ι → K) (C : Fin n → ι) (a : Fin n) (v : ι → K) :
    (Matrix.of fun r c => Function.update w a v r (C c)) =
      (Matrix.of fun r c => w r (C c)).updateRow a (fun c => v (C c)) := by
  ext r c
  by_cases h : r = a
  · subst h; simp
  · simp [h]

theorem minors_subset_span_minors_of_subset_span (A : Subalgebra k K) {ι : Type} {S T : Set (ι → K)} (hST : S ⊆ Submodule.span A T) (n : ℕ) :
    minors S n ⊆ Submodule.span A (minors T n) := by
  classical
  rintro x ⟨w, C, hw, rfl⟩
  have key : ∀ s : Finset (Fin n), ∀ w : Fin n → ι → K, (∀ r, w r ∈ Submodule.span A T) →
      (∀ r, r ∉ s → w r ∈ T) → (Matrix.of fun r c => w r (C c)).det ∈ Submodule.span A (minors T n) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro w _ hout; exact Submodule.subset_span ⟨w, C, fun r => hout r (Finset.notMem_empty r), rfl⟩
    | @insert a s ha ih =>
      intro w hw hout
      have hP : ∀ v ∈ Submodule.span A T,
          (Matrix.of fun r c => Function.update w a v r (C c)).det ∈ Submodule.span A (minors T n) := by
        intro v hv
        induction hv using Submodule.span_induction with
        | mem v hvT =>
          refine ih _ (fun r => ?_) (fun r hr => ?_)
          · by_cases h : r = a
            · subst h; simpa using Submodule.subset_span hvT
            · simpa [h] using hw r
          · by_cases h : r = a
            · subst h; simpa using hvT
            · simpa [h] using hout r (by simp [h, hr])
        | zero =>
          rw [Matrix.det_eq_zero_of_row_eq_zero a (fun c => by simp)]
          exact Submodule.zero_mem _
        | add v₁ v₂ _ _ h₁ h₂ =>
          rw [matrix_of_update_eq_updateRow] at h₁ h₂ ⊢
          have : (fun c => (v₁ + v₂) (C c)) = (fun c => v₁ (C c)) + (fun c => v₂ (C c)) := rfl
          rw [this, Matrix.det_updateRow_add]
          exact Submodule.add_mem _ h₁ h₂
        | smul b v _ h₁ =>
          rw [matrix_of_update_eq_updateRow] at h₁ ⊢
          have : (fun c => (b • v) (C c)) = (b : K) • (fun c => v (C c)) := rfl
          rw [this, Matrix.det_updateRow_smul]
          exact mul_mem_span_of_mem_subalgebra A b.2 h₁
      have := hP (w a) (hw a)
      rwa [Function.update_eq_self] at this
  exact key Finset.univ w (fun r => hST (hw r)) (fun r hr => absurd (Finset.mem_univ r) hr)

theorem det_mem_span_of_minors_mem_span (A : Subalgebra k K) {ι : Type} {X : Set K} {n : ℕ} (w : Fin (n+1) → ι → K) (C : Fin (n+1) → ι)
    (r : Fin (n+1)) (hr : ∀ c, w r c ∈ A)
    (hsub : ∀ j : Fin (n+1), (Matrix.of fun a b => w (r.succAbove a) (C (j.succAbove b))).det ∈ Submodule.span A X) :
    (Matrix.of fun a b => w a (C b)).det ∈ Submodule.span A X := by
  rw [Matrix.det_succ_row _ r]
  refine Submodule.sum_mem _ (fun j _ => ?_)
  exact mul_mem_span_of_mem_subalgebra A (A.mul_mem (A.pow_mem (A.neg_mem A.one_mem) _) (hr _)) (hsub j)

theorem minors_zero {ι : Type} (S : Set (ι → K)) : minors S 0 = {1} := by
  ext x; constructor
  · rintro ⟨w, C, -, rfl⟩; exact Matrix.det_isEmpty
  · intro hx
    rw [Set.mem_singleton_iff.1 hx]
    exact ⟨Fin.elim0, Fin.elim0, fun r => r.elim0, Matrix.det_isEmpty.symm⟩

section
variable {σ : Type}

def extendRowByZero (v : σ ⊕ Fin e → K) : Option σ ⊕ Fin e → K
  | Sum.inl none => 0
  | Sum.inl (some i) => v (Sum.inl i)
  | Sum.inr m => v (Sum.inr m)

def sumMapSome : σ ⊕ Fin e → Option σ ⊕ Fin e := Sum.map some id

theorem extendRowByZero_sumMapSome (v : σ ⊕ Fin e → K) (c : σ ⊕ Fin e) : extendRowByZero v (sumMapSome c) = v c := by
  cases c <;> rfl

theorem none_notMem_vars_rename_some (g : MvPolynomial σ k) : (none : Option σ) ∉ (rename some g).vars := by
  classical
  intro h
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (vars_rename some g h)
  exact Option.some_ne_none i hi
end

section
variable {σ : Type} (θ : σ → K)

theorem det_extendRowByZero_mem_span_minors (A : Subalgebra k K) {n : ℕ} (w : Fin n → Option σ ⊕ Fin e → K) (C : Fin n → Option σ ⊕ Fin e)
    (hw : ∀ r, w r ∈ extendRowByZero '' relationRows δ θ) :
    (Matrix.of fun a b => w a (C b)).det ∈ Submodule.span A (minors (relationRows δ θ) n) := by
  classical
  choose v hv hvw using hw
  by_cases hc : ∃ j, C j = Sum.inl none
  · obtain ⟨j, hj⟩ := hc
    rw [Matrix.det_eq_zero_of_column_eq_zero j (fun r => by rw [Matrix.of_apply, hj, ← hvw r]; rfl)]
    exact Submodule.zero_mem _
  · push_neg at hc
    have hex : ∀ j, ∃ c, sumMapSome c = C j := by
      intro j
      have hcj := hc j
      generalize C j = c at hcj ⊢
      cases c with
      | inl o =>
        cases o with
        | none => exact absurd rfl hcj
        | some i => exact ⟨Sum.inl i, rfl⟩
      | inr m => exact ⟨Sum.inr m, rfl⟩
    choose C' hC' using hex
    refine Submodule.subset_span ⟨v, C', hv, ?_⟩
    congr 1
    ext a b
    rw [Matrix.of_apply, Matrix.of_apply, ← hC' b, ← hvw a, extendRowByZero_sumMapSome]
end

noncomputable def fittingIdeal (A : Subalgebra k K) {σ : Type} [Fintype σ] (θ : σ → K) (D : ℕ) : Submodule A K :=
  Submodule.span A (minors (relationRows δ θ) (Fintype.card σ + e - D))

theorem jacobianRow_rename_equiv {σ τ : Type} (ρ : σ ≃ τ) (θ' : τ → K) (g : MvPolynomial σ k) (c : τ ⊕ Fin e) :
    jacobianRow δ θ' (rename ρ g) c = jacobianRow δ (θ' ∘ ρ) g (Sum.map ρ.symm id c) := by
  cases c with
  | inl t =>
    show aeval θ' (pderiv t (rename ρ g)) = aeval (θ' ∘ ρ) (pderiv (ρ.symm t) g)
    conv_lhs => rw [← ρ.apply_symm_apply t]
    rw [pderiv_rename ρ.injective, aeval_rename]
  | inr m =>
    show aeval θ' (coeffDeriv (δ m) (rename ρ g)) = aeval (θ' ∘ ρ) (coeffDeriv (δ m) g)
    rw [coeffDeriv_rename, aeval_rename]

theorem minors_subset_minors_comp_equiv {σ τ : Type} (ρ : σ ≃ τ) (θ' : τ → K) (n : ℕ) :
    minors (relationRows δ θ') n ⊆ minors (relationRows δ (θ' ∘ ρ)) n := by
  rintro x ⟨w, C, hw, rfl⟩
  choose g hg hgw using hw
  have hcomp : (θ' ∘ ρ) ∘ ρ.symm = θ' := by funext t; simp
  refine ⟨fun r => jacobianRow δ (θ' ∘ ρ) (rename ρ.symm (g r)), fun j => Sum.map ρ.symm id (C j),
    fun r => ⟨_, ?_, rfl⟩, ?_⟩
  · show aeval (θ' ∘ ρ) (rename ρ.symm (g r)) = 0
    rw [aeval_rename, hcomp]; exact hg r
  · congr 1
    ext a b
    rw [Matrix.of_apply, Matrix.of_apply, ← hgw a]
    show jacobianRow δ θ' (g a) (C b) = jacobianRow δ (θ' ∘ ρ) (rename ρ.symm (g a)) (Sum.map ρ.symm id (C b))
    rw [← jacobianRow_rename_equiv, rename_rename, Equiv.self_comp_symm, rename_id_apply]

theorem fittingIdeal_reindex (A : Subalgebra k K) {σ τ : Type} [Fintype σ] [Fintype τ] (ρ : σ ≃ τ) (θ' : τ → K)
    (θ : σ → K) (h : θ' ∘ ρ = θ) (D : ℕ) : fittingIdeal δ A θ' D = fittingIdeal δ A θ D := by
  subst h
  unfold fittingIdeal
  rw [Fintype.card_congr ρ]
  apply le_antisymm
  · exact Submodule.span_mono (minors_subset_minors_comp_equiv δ ρ θ' _)
  · apply Submodule.span_mono
    have h2 := minors_subset_minors_comp_equiv δ ρ.symm (θ' ∘ ρ) (Fintype.card τ + e - D)
    have hcomp : (θ' ∘ ρ) ∘ ρ.symm = θ' := by funext t; simp
    rwa [hcomp] at h2

def optionSumEquiv (σ : Type) (q : ℕ) : Option (σ ⊕ Fin q) ≃ σ ⊕ Fin (q+1) where
  toFun o := match o with
    | none => Sum.inr (Fin.last q)
    | some (Sum.inl i) => Sum.inl i
    | some (Sum.inr j) => Sum.inr j.castSucc
  invFun c := match c with
    | Sum.inl i => some (Sum.inl i)
    | Sum.inr j => Fin.lastCases none (fun j' => some (Sum.inr j')) j
  left_inv o := by rcases o with _ | (i | j) <;> simp
  right_inv c := by
    rcases c with i | j
    · rfl
    · refine Fin.lastCases ?_ (fun j' => ?_) j <;> simp

theorem jacobianAt_apply {q : ℕ} (θ : Fin q → K) {l : ℕ} (g : Fin l → MvPolynomial (Fin q) k) (r : Fin l)
    (c : Fin q ⊕ Fin e) : jacobianAt δ θ g r c = jacobianRow δ θ (g r) c := by
  cases c <;> rfl

theorem span_jacobianMinors {q : ℕ} (θ : Fin q → K) (D : ℕ) (A : Subalgebra k K) :
    Submodule.span A (jacobianMinors δ θ D) = fittingIdeal δ A θ D := by
  unfold fittingIdeal
  rw [Fintype.card_fin]
  apply le_antisymm
  · apply Submodule.span_mono
    rintro x ⟨g, C, hg, -, rfl⟩
    refine ⟨fun r => jacobianRow δ θ (g r), C, fun r => ⟨g r, hg r, rfl⟩, ?_⟩
    congr 1
    ext a b
    exact jacobianAt_apply δ θ g a (C b)
  · rw [Submodule.span_le]
    rintro x ⟨w, C, hw, rfl⟩
    choose g hg hgw using hw
    by_cases hC : Function.Injective C
    · refine Submodule.subset_span ⟨g, C, hg, hC, ?_⟩
      congr 1
      ext a b
      rw [Matrix.of_apply, Matrix.submatrix_apply, jacobianAt_apply, hgw]
      rfl
    · simp only [Function.Injective] at hC
      push_neg at hC
      obtain ⟨i, j, hij, hne⟩ := hC
      rw [Matrix.det_zero_of_column_eq hne (fun r => by rw [Matrix.of_apply, Matrix.of_apply, hij])]
      exact Submodule.zero_mem _
end

section
variable {k : Type u} [Field k] {B : Type u} [CommRing B] [Algebra k B] {e : ℕ} (δ : Fin e → Derivation ℤ k k)

noncomputable def jacobianRowInRing {σ : Type} (θ : σ → B) (g : MvPolynomial σ k) : σ ⊕ Fin e → B
  | Sum.inl i => aeval θ (pderiv i g)
  | Sum.inr m => aeval θ (coeffDeriv (δ m) g)

theorem jacobianRowInRing_add {σ : Type} (θ : σ → B) (f g : MvPolynomial σ k) :
    jacobianRowInRing δ θ (f + g) = jacobianRowInRing δ θ f + jacobianRowInRing δ θ g := by
  funext c; cases c <;> simp [jacobianRowInRing, map_add, coeffDeriv_add]

theorem jacobianRowInRing_sub {σ : Type} (θ : σ → B) (f g : MvPolynomial σ k) :
    jacobianRowInRing δ θ (f - g) = jacobianRowInRing δ θ f - jacobianRowInRing δ θ g := by
  have h := jacobianRowInRing_add δ θ (f - g) g
  rw [sub_add_cancel] at h
  rw [h]; abel

theorem jacobianRowInRing_mul {σ : Type} (θ : σ → B) (f g : MvPolynomial σ k) (c : σ ⊕ Fin e) :
    jacobianRowInRing δ θ (f * g) c = aeval θ f * jacobianRowInRing δ θ g c + aeval θ g * jacobianRowInRing δ θ f c := by
  cases c <;> simp [jacobianRowInRing, Derivation.leibniz, coeffDeriv_mul] <;> ring

theorem coeffDeriv_X {σ : Type} (m : Fin e) (i : σ) : coeffDeriv (δ m) (X i : MvPolynomial σ k) = 0 := by
  classical
  ext d; rw [coeff_coeffDeriv, coeff_X', MvPolynomial.coeff_zero_apply]; split_ifs <;> simp

theorem sum_jacobianRowInRing_X_smul {σ : Type} [Fintype σ] {M : Type u} [AddCommGroup M] [Module B M] (θ : σ → B) (i : σ)
    (v : σ ⊕ Fin e → M) : ∑ c, jacobianRowInRing δ θ (X i) c • v c = v (Sum.inl i) := by
  classical
  have h1 : ∑ m : Fin e, jacobianRowInRing δ θ (X i) (Sum.inr m) • v (Sum.inr m) = 0 := Finset.sum_eq_zero (fun m _ => by
    show aeval θ (coeffDeriv (δ m) (X i)) • v (Sum.inr m) = 0
    rw [coeffDeriv_X, map_zero, zero_smul])
  have h2 : ∑ j : σ, jacobianRowInRing δ θ (X i) (Sum.inl j) • v (Sum.inl j) = v (Sum.inl i) := by
    rw [Finset.sum_eq_single i (fun j _ hj => by
      show aeval θ (pderiv j (X i)) • v (Sum.inl j) = 0
      rw [pderiv_X]; simp [Pi.single_apply, Ne.symm hj]) (fun h => absurd (Finset.mem_univ i) h)]
    show aeval θ (pderiv i (X i)) • v (Sum.inl i) = v (Sum.inl i)
    rw [pderiv_X_self, map_one, one_smul]
  rw [Fintype.sum_sum_type, h1, h2, add_zero]

theorem jacobianRowInRing_C {σ : Type} (θ : σ → B) (a : k) (c : σ ⊕ Fin e) :
    jacobianRowInRing δ θ (C a) c = match c with
      | Sum.inl _ => 0
      | Sum.inr m => algebraMap k B (δ m a) := by
  cases c with
  | inl j => show aeval θ (pderiv j (C a)) = 0; rw [pderiv_C, map_zero]
  | inr m => show aeval θ (coeffDeriv (δ m) (C a)) = _; rw [coeffDeriv_C, aeval_C]

variable {M : Type u} [AddCommGroup M] [Module B M]

theorem derivation_algebraMap_eq_sum_pBasis (p : ℕ) (hpB : (p : B) = 0) (hpk : (p : k) = 0) (s : Fin e → k)
    (hs : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p s) (hδ : ∀ m m', δ m (s m') = if m = m' then 1 else 0) (Dr : Derivation ℤ B M)
    (c : k) : Dr (algebraMap k B c) = ∑ m, algebraMap k B (δ m c) • Dr (algebraMap k B (s m)) := by
  classical
  let E : k →+ M := {
    toFun := fun c => Dr (algebraMap k B c) - ∑ m, algebraMap k B (δ m c) • Dr (algebraMap k B (s m))
    map_zero' := by simp
    map_add' := by
      intro a b
      simp only [map_add, add_smul, Finset.sum_add_distrib]
      abel }
  have hE : ∀ c, E c = Dr (algebraMap k B c) - ∑ m, algebraMap k B (δ m c) • Dr (algebraMap k B (s m)) :=
    fun _ => rfl
  have Emul : ∀ a b, E (a * b) = algebraMap k B a • E b + algebraMap k B b • E a := by
    intro a b
    simp only [hE, map_mul, Derivation.leibniz, smul_eq_mul, map_add, add_smul, mul_smul, Finset.sum_add_distrib,
      smul_sub, Finset.smul_sum]
    abel
  have Epow : ∀ a : k, E (a ^ p) = 0 := by
    intro a
    rw [hE, map_pow, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul B, hpB, zero_smul, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero (fun m _ => ?_)
    rw [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, hpk, zero_mul, map_zero, zero_smul]
  have Es : ∀ m', E (s m') = 0 := by
    intro m'
    rw [hE, sub_eq_zero, Finset.sum_eq_single m' (fun m _ hm => by rw [hδ, if_neg hm, map_zero, zero_smul])
      (fun h => absurd (Finset.mem_univ _) h), hδ, if_pos rfl, map_one, one_smul]
  have Eone : E 1 = 0 := by
    have h := Emul 1 1
    rw [mul_one, RingHom.map_one, one_smul] at h
    have : E 1 + E 1 = E 1 + 0 := by rw [add_zero]; exact h.symm
    exact (add_left_cancel this)
  have Eprod : ∀ x y, E x = 0 → E y = 0 → E (x * y) = 0 := by
    intro x y hx hy; rw [Emul, hx, hy, smul_zero, smul_zero, add_zero]
  have Epw : ∀ x, E x = 0 → ∀ n : ℕ, E (x ^ n) = 0 := by
    intro x hx n
    induction n with
    | zero => rw [pow_zero]; exact Eone
    | succ n ih => rw [pow_succ]; exact Eprod _ _ ih hx
  obtain ⟨a, ha, -⟩ := hs c
  have : E c = 0 := by
    rw [ha, map_sum]
    refine Finset.sum_eq_zero (fun I _ => ?_)
    rw [Emul, Epow, smul_zero, zero_add]
    have : E (∏ i, s i ^ (I i : ℕ)) = 0 :=
      Finset.prod_induction _ (fun x => E x = 0) Eprod Eone (fun i _ => Epw _ (Es i) _)
    rw [this, smul_zero]
  rw [hE, sub_eq_zero] at this
  exact this

def letterDifferentials {σ : Type} (θ : σ → B) (s : Fin e → k) (Dr : Derivation ℤ B M) : σ ⊕ Fin e → M
  | Sum.inl i => Dr (θ i)
  | Sum.inr m => Dr (algebraMap k B (s m))

theorem derivation_aeval_eq_sum (p : ℕ) (hpB : (p : B) = 0) (hpk : (p : k) = 0) (s : Fin e → k)
    (hs : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p s) (hδ : ∀ m m', δ m (s m') = if m = m' then 1 else 0) (Dr : Derivation ℤ B M)
    {σ : Type} [Fintype σ] (θ : σ → B) (g : MvPolynomial σ k) :
    Dr (aeval θ g) = ∑ c, jacobianRowInRing δ θ g c • letterDifferentials θ s Dr c := by
  classical
  induction g using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, Fintype.sum_sum_type, derivation_algebraMap_eq_sum_pBasis δ p hpB hpk s hs hδ Dr a]
    simp only [jacobianRowInRing_C, zero_smul, Finset.sum_const_zero, zero_add]
    rfl
  | add f g hf hg =>
    rw [map_add, map_add, hf, hg, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [jacobianRowInRing_add, Pi.add_apply, add_smul]
  | mul_X f i hf =>
    rw [map_mul, Derivation.leibniz, hf, aeval_X]
    simp only [jacobianRowInRing_mul, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, sum_jacobianRowInRing_X_smul, aeval_X]
    rfl
end

section
variable {k : Type u} [Field k] {B : Type u} [CommRing B] [Algebra k B] {e : ℕ} (δ : Fin e → Derivation ℤ k k)

theorem span_letterDifferentials_eq_top (p : ℕ) (hpB : (p : B) = 0) (hpk : (p : k) = 0) (s : Fin e → k)
    (hs : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p s) (hδ : ∀ m m', δ m (s m') = if m = m' then 1 else 0)
    {σ : Type} [Fintype σ] (θ : σ → B) (hsurj : ∀ b : B, ∃ g : MvPolynomial σ k, aeval θ g = b) :
    Submodule.span B (Set.range (letterDifferentials θ s (KaehlerDifferential.D ℤ B))) = ⊤ := by
  rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation, Submodule.span_le]
  rintro _ ⟨b, rfl⟩
  obtain ⟨g, rfl⟩ := hsurj b
  rw [SetLike.mem_coe, derivation_aeval_eq_sum δ p hpB hpk s hs hδ]
  exact Submodule.sum_mem _ (fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩))

theorem det_smul_mem_span_letterDifferentials (p : ℕ) (hpB : (p : B) = 0) (hpk : (p : k) = 0) (s : Fin e → k)
    (hs : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p s) (hδ : ∀ m m', δ m (s m') = if m = m' then 1 else 0)
    {σ : Type} [Fintype σ] (θ : σ → B) (hsurj : ∀ b : B, ∃ g : MvPolynomial σ k, aeval θ g = b) {l : ℕ}
    (g : Fin l → MvPolynomial σ k) (hg : ∀ r, aeval θ (g r) = 0) (C : Fin l → σ ⊕ Fin e)
    (hC : Function.Injective C) (ω : KaehlerDifferential ℤ B) :
    (Matrix.of fun r j => jacobianRowInRing δ θ (g r) (C j)).det • ω ∈
      Submodule.span B (letterDifferentials θ s (KaehlerDifferential.D ℤ B) '' {c | c ∉ Set.range C}) := by
  classical
  set Mx : Matrix (Fin l) (Fin l) B := Matrix.of fun r j => jacobianRowInRing δ θ (g r) (C j) with hMx
  set T := Submodule.span B (letterDifferentials θ s (KaehlerDifferential.D ℤ B) '' {c | c ∉ Set.range C}) with hT
  set dv := letterDifferentials θ s (KaehlerDifferential.D ℤ B) with hdv
  have hsplit : ∀ f : σ ⊕ Fin e → KaehlerDifferential ℤ B,
      ∑ c, f c = ∑ j, f (C j) + ∑ c ∈ Finset.univ.filter (fun c => c ∉ Set.range C), f c := by
    intro f
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c => c ∈ Set.range C)]
    congr 1
    have : Finset.univ.filter (fun c => c ∈ Set.range C) = Finset.univ.image C := by
      ext c; simp [Set.mem_range]
    rw [this, Finset.sum_image (fun a _ b _ h => hC h)]
  have hu : ∀ r, ∑ j, Mx r j • dv (C j) ∈ T := by
    intro r
    have h0 : ∑ c, jacobianRowInRing δ θ (g r) c • dv c = 0 := by
      rw [hdv, ← derivation_aeval_eq_sum δ p hpB hpk s hs hδ, hg r, map_zero]
    rw [hsplit] at h0
    have : ∑ j, Mx r j • dv (C j) =
        -∑ c ∈ Finset.univ.filter (fun c => c ∉ Set.range C), jacobianRowInRing δ θ (g r) c • dv c :=
      eq_neg_of_add_eq_zero_left h0
    rw [this]
    refine T.neg_mem (Submodule.sum_mem _ (fun c hc => Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, ?_, rfl⟩)))
    simpa using hc
  have hx : ∀ c, Mx.det • dv c ∈ T := by
    intro c
    by_cases hc : c ∈ Set.range C
    · obtain ⟨j, rfl⟩ := hc
      have key : Mx.det • dv (C j) = ∑ r, Mx.adjugate j r • ∑ j', Mx r j' • dv (C j') := by
        simp only [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        simp only [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [key]
      exact Submodule.sum_mem _ (fun r _ => T.smul_mem _ (hu r))
    · exact T.smul_mem _ (Submodule.subset_span ⟨c, hc, rfl⟩)
  have htop := span_letterDifferentials_eq_top δ p hpB hpk s hs hδ θ hsurj
  have hω : ω ∈ Submodule.span B (Set.range dv) := by rw [hdv, htop]; trivial
  induction hω using Submodule.span_induction with
  | mem w hw => obtain ⟨c, rfl⟩ := hw; exact hx c
  | zero => rw [smul_zero]; exact T.zero_mem
  | add w₁ w₂ _ _ h₁ h₂ => rw [smul_add]; exact T.add_mem h₁ h₂
  | smul b w _ h => rw [smul_comm]; exact T.smul_mem _ h

theorem exists_fin_range_of_card_le {α M : Type*} [Zero M] (F : Finset α) (f : α → M) {D : ℕ} (hF : F.card ≤ D) :
    ∃ gg : Fin D → M, ∀ c ∈ F, f c ∈ Set.range gg := by
  classical
  have hc : Fintype.card F ≤ Fintype.card (Fin D) := by simpa using hF
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hc
  refine ⟨fun j => if h : ∃ c : F, emb c = j then f h.choose else 0, fun c hcF => ⟨emb ⟨c, hcF⟩, ?_⟩⟩
  have h : ∃ c' : F, emb c' = emb ⟨c, hcF⟩ := ⟨_, rfl⟩
  simp only [dif_pos h]
  rw [emb.injective h.choose_spec]
end

section
variable {κ : Type u} [Field κ] {ι : Type} [Fintype ι]

theorem exists_det_ne_zero_of_linearIndependent {l : ℕ} (w : Fin l → ι → κ) (hw : LinearIndependent κ w) :
    ∃ C : Fin l → ι, Function.Injective C ∧ (Matrix.of fun r j => w r (C j)).det ≠ 0 := by
  classical
  let N : Matrix (Fin l) ι κ := Matrix.of w
  let colv : ι → (Fin l → κ) := fun c r => w r c
  have hrank : N.rank = l := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact (finrank_span_eq_card hw).trans (Fintype.card_fin l)
  have hcol : Module.finrank κ (Submodule.span κ (Set.range colv)) = l := by
    have h1 := Matrix.rank_transpose N
    rw [hrank, Matrix.rank_eq_finrank_span_row] at h1
    exact h1
  have htop : Submodule.span κ (Set.range colv) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [hcol, Module.finrank_fin_fun]
  obtain ⟨b', hb'S, hb'span, hb'li⟩ := exists_linearIndependent κ (Set.range colv)
  letI : Fintype b' := (hb'li.setFinite).fintype
  have hcard : Fintype.card b' = l := by
    have h2 := finrank_span_eq_card hb'li
    rw [Subtype.range_coe, hb'span, htop, finrank_top, Module.finrank_fin_fun] at h2
    exact h2.symm
  let eb : Fin l ≃ b' := (Fintype.equivFinOfCardEq hcard).symm
  have hpre : ∀ j, ∃ c, colv c = (eb j).1 := fun j => hb'S (eb j).2
  choose C hC using hpre
  refine ⟨C, fun j j' h => eb.injective (Subtype.ext ((hC j).symm.trans ((congrArg colv h).trans (hC j')))), ?_⟩
  have hli : LinearIndependent κ (Matrix.of fun r j => w r (C j)).col := by
    have : (Matrix.of fun r j => w r (C j)).col = (Subtype.val : b' → _) ∘ eb := by
      funext j r
      show w r (C j) = (eb j).1 r
      rw [← hC j]
    rw [this]
    exact hb'li.comp eb eb.injective
  have hu := Matrix.linearIndependent_cols_iff_isUnit.1 hli
  exact (Matrix.isUnit_iff_isUnit_det _).1 hu |>.ne_zero

theorem exists_injective_minor_det_ne_zero (S : Set (ι → κ)) (V : Submodule κ (ι → κ)) (D : ℕ) (hV : Module.finrank κ V ≤ D)
    (hSV : ∀ a : ι → κ, (∀ w ∈ S, ∑ c, w c * a c = 0) → a ∈ V) :
    ∃ (w : Fin (Fintype.card ι - D) → ι → κ) (C : Fin (Fintype.card ι - D) → ι), (∀ r, w r ∈ S) ∧
      Function.Injective C ∧ (Matrix.of fun r j => w r (C j)).det ≠ 0 := by
  classical
  obtain ⟨b, hbS, hbspan, hbli⟩ := exists_linearIndependent κ S
  letI : Fintype b := (hbli.setFinite).fintype
  let Mb : Matrix b ι κ := fun w c => w.1 c
  have hker : LinearMap.ker Mb.mulVecLin ≤ V := by
    intro a ha
    rw [LinearMap.mem_ker] at ha
    apply hSV
    intro w hwS
    have hw : w ∈ Submodule.span κ b := by rw [hbspan]; exact Submodule.subset_span hwS
    clear hwS
    induction hw using Submodule.span_induction with
    | mem x hx => exact congrFun ha ⟨x, hx⟩
    | zero => simp
    | add x y _ _ hx hy => simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hx, hy, add_zero]
    | smul t x _ hx => simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hx, mul_zero]
  have hrn := LinearMap.finrank_range_add_finrank_ker Mb.mulVecLin
  have h1 : Module.finrank κ (LinearMap.range Mb.mulVecLin) ≤ Fintype.card b :=
    (Matrix.finrank_range_mulVecLin Mb).trans_le (Matrix.rank_le_card_height Mb)
  have h2 : Module.finrank κ (LinearMap.ker Mb.mulVecLin) ≤ D := (Submodule.finrank_mono hker).trans hV
  rw [Module.finrank_fintype_fun_eq_card] at hrn
  have hle : Fintype.card (Fin (Fintype.card ι - D)) ≤ Fintype.card b := by rw [Fintype.card_fin]; omega
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hle
  obtain ⟨C, hC, hdet⟩ := exists_det_ne_zero_of_linearIndependent (fun r => (emb r).1) (hbli.comp emb emb.injective)
  exact ⟨fun r => (emb r).1, C, fun r => hbS (emb r).2, hC, hdet⟩
end

section
variable {k : Type u} [Field k] {B : Type u} [CommRing B] [Algebra k B] {e : ℕ} (δ : Fin e → Derivation ℤ k k)
  {σ : Type} [Fintype σ] {L : Type u} [Field L] [Algebra B L]

theorem jacobianRowInRing_C_inl {σ : Type} (θ : σ → B) (a : k) (j : σ) : jacobianRowInRing δ θ (C a) (Sum.inl j) = 0 := by
  show aeval θ (pderiv j (C a)) = 0; rw [pderiv_C, map_zero]

theorem jacobianRowInRing_C_inr {σ : Type} (θ : σ → B) (a : k) (m : Fin e) :
    jacobianRowInRing δ θ (C a) (Sum.inr m) = algebraMap k B (δ m a) := by
  show aeval θ (coeffDeriv (δ m) (C a)) = _; rw [coeffDeriv_C, aeval_C]

noncomputable def derivationValue (θ : σ → B) (hsurj : ∀ b : B, ∃ g : MvPolynomial σ k, aeval θ g = b) (a : σ ⊕ Fin e → L)
    (b : B) : L := ∑ c, jacobianRowInRing δ θ (hsurj b).choose c • a c

variable (θ : σ → B) (hsurj : ∀ b : B, ∃ g : MvPolynomial σ k, aeval θ g = b) (a : σ ⊕ Fin e → L)
  (ha : ∀ g : MvPolynomial σ k, aeval θ g = 0 → ∑ c, jacobianRowInRing δ θ g c • a c = 0)

include ha in
theorem derivationValue_aeval (g : MvPolynomial σ k) : derivationValue δ θ hsurj a (aeval θ g) = ∑ c, jacobianRowInRing δ θ g c • a c := by
  have h0 : aeval θ ((hsurj (aeval θ g)).choose - g) = 0 := by rw [map_sub, (hsurj _).choose_spec, sub_self]
  have h1 := ha _ h0
  simp only [jacobianRowInRing_sub, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, sub_eq_zero] at h1
  exact h1

include ha in
theorem derivationValue_add (b b' : B) : derivationValue δ θ hsurj a (b + b') = derivationValue δ θ hsurj a b + derivationValue δ θ hsurj a b' := by
  obtain ⟨g, rfl⟩ := hsurj b
  obtain ⟨g', rfl⟩ := hsurj b'
  rw [← map_add, derivationValue_aeval δ θ hsurj a ha, derivationValue_aeval δ θ hsurj a ha, derivationValue_aeval δ θ hsurj a ha,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [jacobianRowInRing_add, Pi.add_apply, add_smul]

include ha in
theorem derivationValue_zero : derivationValue δ θ hsurj a 0 = 0 := by
  have h := derivationValue_add δ θ hsurj a ha 0 0
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

include ha in
theorem derivationValue_mul (b b' : B) :
    derivationValue δ θ hsurj a (b * b') = b • derivationValue δ θ hsurj a b' + b' • derivationValue δ θ hsurj a b := by
  obtain ⟨g, rfl⟩ := hsurj b
  obtain ⟨g', rfl⟩ := hsurj b'
  rw [← map_mul, derivationValue_aeval δ θ hsurj a ha, derivationValue_aeval δ θ hsurj a ha, derivationValue_aeval δ θ hsurj a ha, Finset.smul_sum,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [jacobianRowInRing_mul, add_smul, mul_smul, mul_smul]

noncomputable def derivationOfVector : Derivation ℤ B L :=
  Derivation.mk' (AddMonoidHom.toIntLinearMap
    { toFun := derivationValue δ θ hsurj a, map_zero' := derivationValue_zero δ θ hsurj a ha, map_add' := derivationValue_add δ θ hsurj a ha })
    (derivationValue_mul δ θ hsurj a ha)

theorem derivationOfVector_apply (b : B) : derivationOfVector δ θ hsurj a ha b = derivationValue δ θ hsurj a b := rfl

include ha in
theorem derivationValue_generator (i : σ) : derivationValue δ θ hsurj a (θ i) = a (Sum.inl i) := by
  rw [← aeval_X (R := k) θ i, derivationValue_aeval δ θ hsurj a ha, sum_jacobianRowInRing_X_smul]

include ha in
theorem derivationValue_pBasis (s : Fin e → k) (hδ : ∀ m m', δ m (s m') = if m = m' then 1 else 0) (m : Fin e) :
    derivationValue δ θ hsurj a (algebraMap k B (s m)) = a (Sum.inr m) := by
  rw [← aeval_C (σ := σ) θ (s m), derivationValue_aeval δ θ hsurj a ha, Fintype.sum_sum_type]
  have h1 : ∑ j : σ, jacobianRowInRing δ θ (C (s m)) (Sum.inl j) • a (Sum.inl j) = 0 :=
    Finset.sum_eq_zero (fun j _ => by rw [jacobianRowInRing_C_inl]; exact zero_smul _ _)
  rw [h1, zero_add, Finset.sum_eq_single m (fun m' _ hm' => by rw [jacobianRowInRing_C_inr, hδ, if_neg hm', map_zero, zero_smul])
    (fun h => absurd (Finset.mem_univ m) h), jacobianRowInRing_C_inr, hδ, if_pos rfl, map_one, one_smul]
end

section
variable {B : Type u} [CommRing B] {L : Type u} [Field L] [Algebra B L]

theorem liftKaehlerDifferential_of_eq_mul_add (F1 F2 F3 : Derivation ℤ B L) (t : L) (h : ∀ b, F3 b = t * F1 b + F2 b)
    (ω : KaehlerDifferential ℤ B) :
    F3.liftKaehlerDifferential ω = t * F1.liftKaehlerDifferential ω + F2.liftKaehlerDifferential ω := by
  have hω : ω ∈ Submodule.span B (Set.range (KaehlerDifferential.D ℤ B)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hω using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨b, rfl⟩ := hw
    simp only [Derivation.liftKaehlerDifferential_comp_D, h]
  | zero => simp
  | add w w' _ _ h1 h2 => rw [map_add, map_add, map_add, h1, h2]; ring
  | smul b w _ h1 => rw [map_smul, map_smul, map_smul, h1, smul_add, mul_smul_comm]
end

section
variable {B : Type u} [CommRing B] {L : Type u} [Field L] [Algebra B L]

theorem liftKaehlerDifferential_of_eq_mul (F1 F3 : Derivation ℤ B L) (t : L) (h : ∀ b, F3 b = t * F1 b)
    (ω : KaehlerDifferential ℤ B) : F3.liftKaehlerDifferential ω = t * F1.liftKaehlerDifferential ω := by
  have hω : ω ∈ Submodule.span B (Set.range (KaehlerDifferential.D ℤ B)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hω using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨b, rfl⟩ := hw
    simp only [Derivation.liftKaehlerDifferential_comp_D, h]
  | zero => simp
  | add w w' _ _ h1 h2 => rw [map_add, map_add, h1, h2]; ring
  | smul b w _ h1 => rw [map_smul, map_smul, h1, mul_smul_comm]
end

section
variable {k : Type u} [Field k] {B : Type u} [CommRing B] [Algebra k B] {e : ℕ} (δ : Fin e → Derivation ℤ k k)
  {σ : Type} [Fintype σ]

def relationKernel (θ : σ → B) (L : Type u) [Field L] [Algebra B L] : Submodule L (σ ⊕ Fin e → L) where
  carrier := {a | ∀ g : MvPolynomial σ k, aeval θ g = 0 → ∑ c, jacobianRowInRing δ θ g c • a c = 0}
  add_mem' := by
    intro a a' ha ha' g hg
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, ha g hg, ha' g hg, add_zero]
  zero_mem' := by intro g _; simp
  smul_mem' := by
    intro t a ha g hg
    calc ∑ c, jacobianRowInRing δ θ g c • (t • a) c = t * ∑ c, jacobianRowInRing δ θ g c • a c := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun c _ => ?_)
          simp only [Pi.smul_apply, smul_eq_mul, Algebra.smul_def]; ring
      _ = 0 := by rw [ha g hg, mul_zero]

theorem sum_jacobianRowInRing_smul_eq_zero_of_aeval_eq_zero (θ : σ → B) {L : Type u} [Field L] [Algebra B L] (a : relationKernel δ θ L) :
    ∀ g : MvPolynomial σ k, aeval θ g = 0 → ∑ c, jacobianRowInRing δ θ g c • (a : σ ⊕ Fin e → L) c = 0 := a.2

noncomputable def derivationKaehlerEval (θ : σ → B) (hsurj : ∀ b : B, ∃ g : MvPolynomial σ k, aeval θ g = b) (L : Type u) [Field L]
    [Algebra B L] {D : ℕ} (gg : Fin D → KaehlerDifferential ℤ B) : relationKernel δ θ L →ₗ[L] (Fin D → L) where
  toFun a := fun j => (derivationOfVector δ θ hsurj a.1 (sum_jacobianRowInRing_smul_eq_zero_of_aeval_eq_zero δ θ a)).liftKaehlerDifferential (gg j)
  map_add' a a' := by
    funext j
    have h := liftKaehlerDifferential_of_eq_mul_add (derivationOfVector δ θ hsurj a.1 (sum_jacobianRowInRing_smul_eq_zero_of_aeval_eq_zero δ θ a)) (derivationOfVector δ θ hsurj a'.1 (sum_jacobianRowInRing_smul_eq_zero_of_aeval_eq_zero δ θ a'))
      (derivationOfVector δ θ hsurj (a + a').1 (sum_jacobianRowInRing_smul_eq_zero_of_aeval_eq_zero δ θ (a + a'))) 1 (fun b => by
        simp only [derivationOfVector_apply, derivationValue, Submodule.coe_add, Pi.add_apply, smul_add, Finset.sum_add_distrib, one_mul])
      (gg j)
    rw [one_mul] at h
    exact h
  map_smul' t a := by
    funext j
    have h := liftKaehlerDifferential_of_eq_mul (derivationOfVector δ θ hsurj a.1 (sum_jacobianRowInRing_smul_eq_zero_of_aeval_eq_zero δ θ a)) (derivationOfVector δ θ hsurj (t • a).1 (sum_jacobianRowInRing_smul_eq_zero_of_aeval_eq_zero δ θ (t • a))) t (fun b => by
        simp only [derivationOfVector_apply, derivationValue, Submodule.coe_smul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        simp only [Pi.smul_apply, smul_eq_mul, Algebra.smul_def]; ring)
      (gg j)
    exact h

theorem derivationKaehlerEval_injective (θ : σ → B) (hsurj : ∀ b : B, ∃ g : MvPolynomial σ k, aeval θ g = b) (s : Fin e → k)
    (hδ : ∀ m m', δ m (s m') = if m = m' then 1 else 0) (q : Ideal B) [q.IsPrime] (s0 : B) (hs0 : s0 ∉ q) {D : ℕ}
    (gg : Fin D → KaehlerDifferential ℤ B) (hgg : ∀ ω, s0 • ω ∈ Submodule.span B (Set.range gg)) :
    Function.Injective (derivationKaehlerEval δ θ hsurj q.ResidueField gg) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  set F := derivationOfVector δ θ hsurj a.1 (sum_jacobianRowInRing_smul_eq_zero_of_aeval_eq_zero δ θ a) with hF
  have hgen : Submodule.span B (Set.range gg) ≤ LinearMap.ker F.liftKaehlerDifferential := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact congrFun ha j
  have hs0' : algebraMap B q.ResidueField s0 ≠ 0 := by
    intro h
    apply hs0
    rw [← Ideal.ker_algebraMap_residueField q]
    exact h
  have hall : ∀ ω, F.liftKaehlerDifferential ω = 0 := by
    intro ω
    have h1 := hgen (hgg ω)
    rw [LinearMap.mem_ker, map_smul, Algebra.smul_def] at h1
    exact (mul_eq_zero.1 h1).resolve_left hs0'
  apply Subtype.ext
  funext c
  cases c with
  | inl i =>
    have h2 := hall (KaehlerDifferential.D ℤ B (θ i))
    rw [Derivation.liftKaehlerDifferential_comp_D, hF] at h2
    change derivationValue δ θ hsurj a.1 (θ i) = 0 at h2
    rw [derivationValue_generator δ θ hsurj a.1 (sum_jacobianRowInRing_smul_eq_zero_of_aeval_eq_zero δ θ a)] at h2
    exact h2
  | inr m =>
    have h2 := hall (KaehlerDifferential.D ℤ B (algebraMap k B (s m)))
    rw [Derivation.liftKaehlerDifferential_comp_D, hF] at h2
    change derivationValue δ θ hsurj a.1 (algebraMap k B (s m)) = 0 at h2
    rw [derivationValue_pBasis δ θ hsurj a.1 (sum_jacobianRowInRing_smul_eq_zero_of_aeval_eq_zero δ θ a) s hδ] at h2
    exact h2

theorem exists_det_jacobianRowInRing_notMem (θ : σ → B) (hsurj : ∀ b : B, ∃ g : MvPolynomial σ k, aeval θ g = b) (s : Fin e → k)
    (hδ : ∀ m m', δ m (s m') = if m = m' then 1 else 0) (q : Ideal B) [q.IsPrime] (s0 : B) (hs0 : s0 ∉ q) {D : ℕ}
    (gg : Fin D → KaehlerDifferential ℤ B) (hgg : ∀ ω, s0 • ω ∈ Submodule.span B (Set.range gg)) (n : ℕ)
    (hn : n = Fintype.card (σ ⊕ Fin e) - D) :
    ∃ (g : Fin n → MvPolynomial σ k) (C : Fin n → σ ⊕ Fin e), (∀ r, aeval θ (g r) = 0) ∧
      Function.Injective C ∧ (Matrix.of fun r j => jacobianRowInRing δ θ (g r) (C j)).det ∉ q := by
  classical
  subst hn
  have hfin : Module.finrank q.ResidueField (relationKernel δ θ q.ResidueField) ≤ D := by
    have h := LinearMap.finrank_le_finrank_of_injective (derivationKaehlerEval_injective δ θ hsurj s hδ q s0 hs0 gg hgg)
    rwa [Module.finrank_fin_fun] at h
  let S : Set (σ ⊕ Fin e → q.ResidueField) :=
    {w | ∃ g : MvPolynomial σ k, aeval θ g = 0 ∧ w = fun c => algebraMap B q.ResidueField (jacobianRowInRing δ θ g c)}
  obtain ⟨w, C, hwS, hC, hdet⟩ := exists_injective_minor_det_ne_zero S (relationKernel δ θ q.ResidueField) D hfin (fun a ha => by
    intro g hg
    have h := ha _ ⟨g, hg, rfl⟩
    simpa only [Algebra.smul_def] using h)
  choose g hg hgw using hwS
  refine ⟨g, C, hg, hC, fun hmem => hdet ?_⟩
  have hM : (Matrix.of fun r j => w r (C j)) =
      (algebraMap B q.ResidueField).mapMatrix (Matrix.of fun r j => jacobianRowInRing δ θ (g r) (C j)) := by
    ext r j
    rw [Matrix.of_apply, hgw r]
    rfl
  rw [hM, ← RingHom.map_det]
  have h3 : (Matrix.of fun r j => jacobianRowInRing δ θ (g r) (C j)).det ∈ RingHom.ker (algebraMap B q.ResidueField) := by
    rw [Ideal.ker_algebraMap_residueField]; exact hmem
  exact RingHom.mem_ker.1 h3
end

section
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def familyInAdjoin {q : ℕ} (θ : Fin q → K) : Fin q → Algebra.adjoin k (Set.range θ) :=
  fun i => ⟨θ i, Algebra.subset_adjoin ⟨i, rfl⟩⟩

theorem coe_aeval_familyInAdjoin {q : ℕ} (θ : Fin q → K) (g : MvPolynomial (Fin q) k) :
    ((aeval (familyInAdjoin θ) g : Algebra.adjoin k (Set.range θ)) : K) = aeval θ g := by
  have h : (Algebra.adjoin k (Set.range θ)).val.comp (aeval (familyInAdjoin (k := k) θ)) = aeval θ := by
    apply MvPolynomial.algHom_ext; intro i; simp [familyInAdjoin]
  exact AlgHom.congr_fun h g

theorem coe_jacobianRowInRing {q e : ℕ} (δ : Fin e → Derivation ℤ k k) (θ : Fin q → K) (g : MvPolynomial (Fin q) k)
    (c : Fin q ⊕ Fin e) : ((jacobianRowInRing δ (familyInAdjoin θ) g c : Algebra.adjoin k (Set.range θ)) : K) = jacobianRow δ θ g c := by
  cases c <;> exact coe_aeval_familyInAdjoin θ _

theorem exists_aeval_familyInAdjoin_eq {q : ℕ} (θ : Fin q → K) :
    ∀ b : Algebra.adjoin k (Set.range θ), ∃ g : MvPolynomial (Fin q) k, aeval (familyInAdjoin θ) g = b := by
  intro b
  have hb : (b : K) ∈ (aeval θ : MvPolynomial (Fin q) k →ₐ[k] K).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]; exact b.2
  obtain ⟨g, hg⟩ := (AlgHom.mem_range _).1 hb
  exact ⟨g, Subtype.ext ((coe_aeval_familyInAdjoin θ g).trans hg)⟩

theorem coe_det_jacobianRowInRing {q e l : ℕ} (δ : Fin e → Derivation ℤ k k) (θ : Fin q → K) (g : Fin l → MvPolynomial (Fin q) k)
    (C : Fin l → Fin q ⊕ Fin e) :
    (((Matrix.of fun r j => jacobianRowInRing δ (familyInAdjoin θ) (g r) (C j)).det : Algebra.adjoin k (Set.range θ)) : K) =
      ((jacobianAt δ θ g).submatrix id C).det := by
  have h := RingHom.map_det (Algebra.adjoin k (Set.range θ)).val.toRingHom
    (Matrix.of fun r j => jacobianRowInRing δ (familyInAdjoin θ) (g r) (C j))
  refine h.trans ?_
  congr 1
  ext r j
  exact (coe_jacobianRowInRing δ θ (g r) (C j)).trans (jacobianAt_apply δ θ g r (C j)).symm

theorem isPBasis_comp_ringEquiv {p : ℕ} {R S : Type u} [CommRing R] [CommRing S] (φ : R ≃+* S) {D : ℕ} (t : Fin D → R)
    (ht : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p t) : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p (φ ∘ t) := by
  intro f
  obtain ⟨a, ha, huniq⟩ := ht (φ.symm f)
  refine ⟨fun I => φ (a I), ?_, fun a' ha' => ?_⟩
  · have h1 := congrArg φ ha
    rw [RingEquiv.apply_symm_apply] at h1
    rw [h1, map_sum]
    refine Finset.sum_congr rfl (fun I _ => ?_)
    simp [Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial, map_prod, map_pow]
  · have h2 : φ.symm f = ∑ I, pMonomial p t I * (φ.symm (a' I)) ^ p := by
      rw [ha', map_sum]
      refine Finset.sum_congr rfl (fun I _ => ?_)
      simp [Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial, map_prod, map_pow]
    have h3 := huniq _ h2
    funext I
    have h4 : φ.symm (a' I) = a I := congrFun h3 I
    rw [← h4, RingEquiv.apply_symm_apply]

end

def JacobianCriterionRegularOfCharPrime (k : Type u) [Field k] : Prop := (ringExpChar k).Prime → JacobianCriterionRegular k

section
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness
variable {k : Type u} [Field k]

theorem jacobianCriterion_of_regularIffKaehlerLocallyGenerated (hB : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.SubalgebraSpecProperties k) (hRC : ∀ (p : ℕ) [Fact p.Prime], RegularIffKaehlerLocallyGenerated.{u} p)
    (hFF : ∀ (p : ℕ) [Fact p.Prime], FrobeniusFiniteOfHasPDegree.{u} p) : JacobianCriterionRegularOfCharPrime k := by
  intro hprime K _ _ e s δ D hG q θ hChart R hR
  classical
  have hkK : ringExpChar K = ringExpChar k := Desingularization.LogResolution.ringExpChar_eq_of_algebra k K
  have hK1 : 1 < ringExpChar K := hkK ▸ hprime.one_lt
  obtain ⟨p, hpdef⟩ : ∃ p, p = ringExpChar K := ⟨_, rfl⟩
  obtain ⟨hpr, hcharK⟩ := Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt K hK1
  rw [← hpdef] at hpr hcharK
  haveI : Fact p.Prime := ⟨hpr⟩
  have hk1 : 1 < ringExpChar k := hkK ▸ hK1
  obtain ⟨-, hchark0⟩ := Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt k hk1
  have hpk' : p = ringExpChar k := hpdef.trans hkK
  rw [← hpk'] at hchark0
  haveI : CharP k p := hchark0
  haveI : CharP (Algebra.adjoin k (Set.range θ)) p :=
    charP_of_injective_algebraMap (algebraMap k (Algebra.adjoin k (Set.range θ))).injective p
  have hpA : (p : Algebra.adjoin k (Set.range θ)) = 0 := CharP.cast_eq_zero _ p
  have hpk : (p : k) = 0 := CharP.cast_eq_zero k p
  have hs : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p s := by rw [hpk']; exact hG.basis
  obtain ⟨-, hfrac, -, hft⟩ := hB.chart hChart
  haveI := hft
  haveI := hfrac
  have hfrob : IsFrobeniusFinite p k := hFF p k e ⟨s, hs⟩
  have hpd : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree p (FractionRing (Algebra.adjoin k (Set.range θ))) D := by
    obtain ⟨t, ht⟩ := hG.pdeg
    rw [← hpdef] at ht
    exact ⟨_, isPBasis_comp_ringEquiv (FractionRing.algEquiv (Algebra.adjoin k (Set.range θ)) K).symm.toRingEquiv t ht⟩
  have hle : Algebra.adjoin k (Set.range θ) ≤ R := (hB.spec_iff.1 hR).2.1
  obtain ⟨P, hP, hPU, -, hloc⟩ := hB.atPrime hle hR
  haveI := hP
  letI : Algebra (Algebra.adjoin k (Set.range θ)) R := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  haveI := hloc
  let eR : R ≃+* Localization.AtPrime P :=
    (IsLocalization.algEquiv P.primeCompl R (Localization.AtPrime P)).toRingEquiv
  have hregiff : IsRegularLocalRing R ↔ IsRegularLocalRing (Localization.AtPrime P) :=
    ⟨fun h => by haveI := h; exact IsRegularLocalRing.of_ringEquiv eR,
     fun h => by haveI := h; exact IsRegularLocalRing.of_ringEquiv eR.symm⟩
  have hrc := hRC p k (Algebra.adjoin k (Set.range θ)) hfrob D hpd ⟨P, hP⟩
  rw [hregiff, hrc]
  constructor
  · rintro ⟨x, ⟨g, C, hg, hC, rfl⟩, hxU⟩
    have hx := coe_det_jacobianRowInRing δ θ g C
    have hdetP : (Matrix.of fun r j => jacobianRowInRing δ (familyInAdjoin θ) (g r) (C j)).det ∉ P := by
      intro h
      exact (hPU _).1 h (by rw [hx]; exact hxU)
    have hgB : ∀ r, aeval (familyInAdjoin θ) (g r) = 0 := fun r => Subtype.ext ((coe_aeval_familyInAdjoin θ (g r)).trans (hg r))
    have hgen := det_smul_mem_span_letterDifferentials δ p hpA hpk s hs hG.deriv (familyInAdjoin θ) (exists_aeval_familyInAdjoin_eq θ) g hgB C hC
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin q ⊕ Fin e)))
      (fun c => c ∈ Set.range C)
    have h2 : (Finset.univ.filter (fun c => c ∈ Set.range C)) = Finset.univ.image C := by ext c; simp
    rw [h2, Finset.card_image_of_injective _ hC] at h1
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at h1
    obtain ⟨gg, hgg⟩ := exists_fin_range_of_card_le (Finset.univ.filter (fun c : Fin q ⊕ Fin e => c ∉ Set.range C))
      (letterDifferentials (familyInAdjoin θ) s (KaehlerDifferential.D ℤ (Algebra.adjoin k (Set.range θ)))) (D := D) (by omega)
    refine ⟨_, gg, hdetP, fun ω => ?_⟩
    refine Submodule.span_mono ?_ (hgen ω)
    rintro _ ⟨c, hc, rfl⟩
    exact hgg c (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
  · rintro ⟨s0, gg, hs0, hgg⟩
    obtain ⟨g, C, hg, hC, hdet⟩ := exists_det_jacobianRowInRing_notMem δ (familyInAdjoin θ) (exists_aeval_familyInAdjoin_eq θ) s hG.deriv P s0 hs0 gg hgg (q + e - D)
      (by simp [Fintype.card_sum])
    refine ⟨_, ⟨g, C, fun r => ?_, hC, coe_det_jacobianRowInRing δ θ g C⟩, ?_⟩
    · rw [← coe_aeval_familyInAdjoin θ (g r), hg r]; rfl
    · by_contra h
      exact hdet ((hPU _).2 h)
end

section
open scoped Pointwise
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_of_mul_eq_one {R : Subalgebra k K} {x y : K} (hx : x ∈ R) (hy : y ∈ R) (h : x * y = 1) :
    IsUnitIn R x := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at h
  refine ⟨hx, hx0, ?_⟩
  rw [inv_eq_of_mul_eq_one_right h]; exact hy

theorem prod_zpow_mul_prod_zpow_neg {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) :
    ((∏ i, e i ^ a i : Kˣ) : K) * ((∏ i, e i ^ (-a) i : Kˣ) : K) = 1 := by
  rw [← Units.val_mul, ← Finset.prod_mul_distrib]
  simp [zpow_neg]

theorem isSimpleNormalCrossingsAt_of_one_mem_radicalIn {π : IdealSheaf k K} {R : Subalgebra k K} (h1 : (1 : K) ∈ radicalIn R (π R)) (hg : IsLogRegular π R) : IsSimpleNormalCrossingsAt π R := by
  obtain ⟨C⟩ := hg
  have hmono : ∀ a ∈ C.Q, a ≠ 0 → ((∏ i, C.e i ^ a i : Kˣ) : K) ∈ nonUnitsIn R := fun a ha h0 => by
    rw [C.maxl]; exact Submodule.subset_span (Or.inl ⟨a, ha, h0, rfl⟩)
  have hQ : ∀ a ∈ C.Q, a = 0 := by
    obtain ⟨a₀, ha₀, hun, hrad⟩ := C.bdry
    have h0 : a₀ = 0 := by
      by_contra hne
      have hm := hmono a₀ ha₀ hne
      rw [hrad] at h1
      obtain ⟨-, n, hn⟩ := h1
      rw [one_pow] at hn
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hn
      apply hm.2
      refine isUnitIn_of_mul_eq_one hm.1 t.2 ?_
      rw [mul_comm]; exact ht
    intro a ha
    obtain ⟨n, hn⟩ := hun a ha
    rw [h0, smul_zero, zero_sub] at hn
    by_contra hne
    have hm := hmono a ha hne
    have hm' := hmono (-a) hn (neg_ne_zero.2 hne)
    exact hm.2 (isUnitIn_of_mul_eq_one hm.1 hm'.1 (prod_zpow_mul_prod_zpow_neg C.e a))
  have hall : ∀ a : Fin C.r → ℤ, a = 0 := by
    intro a
    have hcl : AddSubgroup.closure (C.Q : Set (Fin C.r → ℤ)) ≤ ⊥ :=
      (AddSubgroup.closure_le ⊥).2 fun x hx => (AddSubgroup.mem_bot).2 (hQ x hx)
    have ha : a ∈ AddSubgroup.closure (C.Q : Set (Fin C.r → ℤ)) := by rw [C.gen]; trivial
    exact (AddSubgroup.mem_bot).1 (hcl ha)
  refine ⟨C, fun a => ?_⟩
  rw [hall a]
  exact ⟨fun _ _ => le_rfl, fun _ => C.Q.zero_mem⟩

theorem isRegularLocalRing_of_one_mem_of_isLogRegular (hB : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.SubalgebraSpecProperties k) (hSR : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.SncIffRegularMonomialBoundary k) {A R : Subalgebra k K} (hA : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart A)
    (hR : R ∈ spec A) {π : IdealSheaf k K} (h1 : (1 : K) ∈ π R) (hg : IsLogRegular π R) :
    1 < ringExpChar K ∧ IsRegularLocalRing R := by
  obtain ⟨C⟩ := hg
  refine ⟨C.dim.1, ?_⟩
  have h1rad : (1 : K) ∈ radicalIn R (π R) := ⟨R.one_mem, 1, by rw [one_pow]; exact Submodule.subset_span h1⟩
  have hsnc := isSimpleNormalCrossingsAt_of_one_mem_radicalIn h1rad ⟨C⟩
  haveI : IsLocalRing R := hB.loc_iff.1 (hB.spec_iff.1 hR).1
  exact ((hSR K π R ⟨A, hA, hR⟩).1 hsnc).1

theorem exists_eq_adjoin_range_of_fg {A : Subalgebra k K} (hA : A.FG) : ∃ (q : ℕ) (θ : Fin q → K), A = Algebra.adjoin k (Set.range θ) := by
  obtain ⟨t, ht⟩ := hA
  refine ⟨t.card, fun i => (t.equivFin.symm i : K), ?_⟩
  rw [← ht]
  congr 1
  ext x
  constructor
  · intro hx; exact ⟨t.equivFin ⟨x, hx⟩, by simp⟩
  · rintro ⟨i, rfl⟩; exact (t.equivFin.symm i).2

theorem exists_coe_eq_of_mem_jacobianMinors {e q : ℕ} {δ : Fin e → Derivation ℤ k k} {θ : Fin q → K} {D : ℕ} {x : K}
    (hx : x ∈ jacobianMinors δ θ D) : ∃ b : Algebra.adjoin k (Set.range θ), (b : K) = x := by
  obtain ⟨g, C, -, -, rfl⟩ := hx
  exact ⟨_, coe_det_jacobianRowInRing δ θ g C⟩

theorem coe_mem_submoduleSpan_of_mem_idealSpan {A R : Subalgebra k K} (hAR : A ≤ R) {T : Set A} {z : A}
    (hz : z ∈ Ideal.span T) : (z : K) ∈ Submodule.span R ((↑) '' T : Set K) := by
  induction hz using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [Subalgebra.coe_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [smul_eq_mul, Subalgebra.coe_mul]
    exact mul_mem_span_of_mem_subalgebra R (hAR a.2) hx

theorem exists_powIdeal_subset_jacobianIdeal_on_chart (hB : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.SubalgebraSpecProperties k) (hSR : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.SncIffRegularMonomialBoundary k) (hRC : ∀ (p : ℕ) [Fact p.Prime], Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.RegularIffKaehlerLocallyGenerated.{u} p)
    (hFF : ∀ (p : ℕ) [Fact p.Prime], Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.FrobeniusFiniteOfHasPDegree.{u} p) {e : ℕ} {s : Fin e → k}
    {δ : Fin e → Derivation ℤ k k} {D : ℕ} (hG : IsPBasisWithDualDerivations K s δ D) {j : ℕ} (F : TorusVarietyWithBoundary k K j) {q : ℕ} (θ : Fin q → K)
    (hA : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart (Algebra.adjoin k (Set.range θ))) (hAX : spec (Algebra.adjoin k (Set.range θ)) ⊆ F.X) :
    ∃ M : ℕ, ∀ M' ≥ M, ∀ R ∈ spec (Algebra.adjoin k (Set.range θ)), powIdeal F.π M' R ⊆ jacobianIdeal δ D R := by
  classical
  obtain ⟨S, hSfin, hSA, -, hπS⟩ := F.idl _ hA hAX
  set A := Algebra.adjoin k (Set.range θ) with hAdef
  let J : Ideal A := Ideal.span {b | (b : K) ∈ jacobianMinors δ θ D}
  let I : Ideal A := Ideal.span {b | (b : K) ∈ S}
  have hIleRadical : I ≤ J.radical := by
    rw [Ideal.radical_eq_sInf, le_sInf_iff]
    rintro P ⟨hJP, hP⟩
    rw [Ideal.span_le]
    intro b hb
    by_contra hbP
    have hR : localizationAt A P ∈ spec A := ⟨P, hP, rfl⟩
    have hbU : IsUnitIn (localizationAt A P) (b : K) := (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization.isUnitIn_localizationAt_iff hP b).2 hbP
    have h1 : (1 : K) ∈ F.π (localizationAt A P) := by
      rw [hπS _ hR]
      have : (1 : K) = (b : K)⁻¹ * b := (inv_mul_cancel₀ hbU.2.1).symm
      rw [this]
      exact mul_mem_span_of_mem_subalgebra (localizationAt A P) hbU.2.2 (Submodule.subset_span hb)
    obtain ⟨hp, hreg⟩ := isRegularLocalRing_of_one_mem_of_isLogRegular hB hSR hA hR h1 (F.reg _ (hAX hR) h1)
    have hprime : (ringExpChar k).Prime := by
      rw [← Desingularization.LogResolution.ringExpChar_eq_of_algebra k K]; exact (Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt K hp).1
    obtain ⟨x, hx, hxU⟩ := (jacobianCriterion_of_regularIffKaehlerLocallyGenerated hB hRC hFF hprime K e s δ D hG q θ hA _ hR).2 hreg
    obtain ⟨xb, rfl⟩ := exists_coe_eq_of_mem_jacobianMinors hx
    have hxP : xb ∈ P := hJP (Ideal.subset_span hx)
    exact ((Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization.isUnitIn_localizationAt_iff hP xb).1 hxU) hxP
  have hIfg : I.FG := by
    refine ⟨(hSfin.preimage Subtype.val_injective.injOn).toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset]; rfl
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hIleRadical hIfg
  refine ⟨n, fun M' hM' R hR => ?_⟩
  have hAR : A ≤ R := by
    obtain ⟨P, hP, rfl⟩ := hR
    intro x hx; exact Algebra.subset_adjoin (Or.inl hx)
  have hSpan : Submodule.span R (F.π R) = Submodule.span R S := by
    rw [hπS R hR]; exact Submodule.span_eq _
  have hle1 : Submodule.span R S ≤ 1 := by
    rw [Submodule.span_le]
    intro x hx
    exact Submodule.mem_one.2 ⟨⟨x, hAR (hSA hx)⟩, rfl⟩
  have hpowS : ∀ m : ℕ, ∀ z ∈ S ^ m, ∃ zb ∈ I ^ m, (zb : K) = z := by
    intro m
    induction m with
    | zero =>
      intro z hz
      rw [pow_zero, Set.mem_one] at hz
      exact ⟨1, by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top, by rw [hz]; rfl⟩
    | succ m ih =>
      intro z hz
      rw [pow_succ] at hz
      obtain ⟨z1, hz1, z2, hz2, rfl⟩ := Set.mem_mul.1 hz
      obtain ⟨zb1, hzb1, rfl⟩ := ih z1 hz1
      refine ⟨zb1 * ⟨z2, hSA hz2⟩, ?_, rfl⟩
      rw [pow_succ]
      exact Ideal.mul_mem_mul hzb1 (Ideal.subset_span hz2)
  intro x hx
  change x ∈ ((Submodule.span R (F.π R)) ^ M' : Submodule R K) at hx
  rw [hSpan] at hx
  have hx2 : x ∈ (Submodule.span R S) ^ n := pow_le_pow_right_of_le_one' hle1 hM' hx
  rw [Submodule.span_pow] at hx2
  have hsub : Submodule.span R (S ^ n) ≤ Submodule.span R (jacobianMinors δ θ D) := by
    rw [Submodule.span_le]
    intro z hz
    obtain ⟨zb, hzb, rfl⟩ := hpowS n z hz
    have h3 := coe_mem_submoduleSpan_of_mem_idealSpan hAR (hn hzb)
    refine Submodule.span_mono ?_ h3
    rintro _ ⟨b, hb, rfl⟩; exact hb
  have h4 := hsub hx2
  refine Submodule.span_mono ?_ h4
  intro y hy
  exact ⟨q, θ, hA, hR, hy⟩

theorem powUniformizerLeJacobianIdeal_of_sncIffRegular (hB : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.SubalgebraSpecProperties k) (hSR : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.SncIffRegularMonomialBoundary k)
    (hRC : ∀ (p : ℕ) [Fact p.Prime], Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.RegularIffKaehlerLocallyGenerated.{u} p)
    (hFF : ∀ (p : ℕ) [Fact p.Prime], Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.FrobeniusFiniteOfHasPDegree.{u} p) : PowUniformizerLeJacobianIdeal k := by
  intro K _ _ e s δ D hG j F
  classical
  obtain ⟨⟨cov, hfin, -, hchart, hXeq⟩, -⟩ := F.var
  have hM : ∀ A ∈ cov, ∃ M : ℕ, ∀ M' ≥ M, ∀ R ∈ spec A, powIdeal F.π M' R ⊆ jacobianIdeal δ D R := by
    intro A hAc
    have hAX : spec A ⊆ F.X := by
      rw [hXeq]; intro R hR; exact Set.mem_biUnion hAc hR
    obtain ⟨q, θ, rfl⟩ := exists_eq_adjoin_range_of_fg (hchart A hAc).1
    exact exists_powIdeal_subset_jacobianIdeal_on_chart hB hSR hRC hFF hG F θ (hchart _ hAc) hAX
  choose! Mf hMf using hM
  refine ⟨hfin.toFinset.sup Mf, fun R hR => ?_⟩
  rw [hXeq] at hR
  obtain ⟨A, hAc, hRA⟩ := Set.mem_iUnion₂.1 hR
  exact hMf A hAc _ (Finset.le_sup (hfin.mem_toFinset.2 hAc)) R hRA
end

section

theorem powUniformizerLeJacobianIdeal (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] : PowUniformizerLeJacobianIdeal k :=
  powUniformizerLeJacobianIdeal_of_sncIffRegular (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.subalgebraSpec_properties k) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.LogChartConditions.strictNormalCrossingsRegular k) (fun p _ => Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.regularIffKaehlerLocallyGenerated p)
    (fun p _ => Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.frobeniusFiniteOfHasPDegree p)
end

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.JacobianCriterion
