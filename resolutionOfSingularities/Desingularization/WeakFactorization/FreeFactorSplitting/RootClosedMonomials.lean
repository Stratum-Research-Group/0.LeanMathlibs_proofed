import Desingularization.WeakFactorization.FreeFactorSplitting.MonomialArithmetic
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.FreeFactorSplitting
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_left_of_mul {R : Subalgebra k K} {a b : K} (ha : a ∈ R) (hb : b ∈ R) (h : _root_.Desingularization.LogRegularModels.IsUnitIn R (a * b)) : _root_.Desingularization.LogRegularModels.IsUnitIn R a := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at h ⊢
  obtain ⟨-, hne, hinv⟩ := h
  have hb0 : b ≠ 0 := right_ne_zero_of_mul hne
  refine ⟨ha, left_ne_zero_of_mul hne, ?_⟩
  have key : a⁻¹ = b * (a * b)⁻¹ := by
    rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hb0, mul_one]
  rw [key]
  exact mul_mem hb hinv

theorem isUnitIn_pow {R : Subalgebra k K} {a : K} (h : _root_.Desingularization.LogRegularModels.IsUnitIn R a) (m : ℕ) : _root_.Desingularization.LogRegularModels.IsUnitIn R (a ^ m) := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨pow_mem h1 m, pow_ne_zero m h2, ?_⟩
  rw [← inv_pow]
  exact pow_mem h3 m

theorem isUnitIn_of_prod_pow {ι : Type*} {R : Subalgebra k K} (H : Finset ι) (x : ι → K) (f : ι → ℕ)
    (hx : ∀ h ∈ H, x h ∈ R) (hu : _root_.Desingularization.LogRegularModels.IsUnitIn R (∏ h ∈ H, x h ^ f h)) : ∀ h ∈ H, 0 < f h → _root_.Desingularization.LogRegularModels.IsUnitIn R (x h) := by
  classical
  intro h hh hpos
  have hprod : (∏ i ∈ H, x i ^ f i) = x h * (x h ^ (f h - 1) * ∏ i ∈ H.erase h, x i ^ f i) := by
    rw [← Finset.mul_prod_erase H (fun i => x i ^ f i) hh]
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hpos]
  rw [hprod] at hu
  refine isUnitIn_left_of_mul (hx h hh) ?_ hu
  exact mul_mem (pow_mem (hx h hh) _) (prod_mem fun i hi => pow_mem (hx i (Finset.mem_of_mem_erase hi)) _)

variable (C : ToricChart k K)

private theorem monomial_nsmul_aux (n : ℕ) (v : Fin C.dim → ℤ) :
    C.monomial (n • v) = C.monomial v ^ n := by
  induction n with
  | zero => rw [zero_smul, monomial_zero, pow_zero]
  | succ n ih => rw [succ_nsmul, monomial_add, ih, pow_succ]

theorem monomial_sum_nsmul {ι : Type*} (H : Finset ι) (f : ι → ℕ) (v : ι → (Fin C.dim → ℤ)) :
    C.monomial (∑ i ∈ H, f i • v i) = ∏ i ∈ H, C.monomial (v i) ^ f i := by
  classical
  induction H using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, monomial_zero]
  | insert i H hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, monomial_add, ih, monomial_nsmul_aux]

theorem monomial_mem_of_root_closed (R' : Subalgebra k K) (hroot : ∀ y : K, ∀ m : ℕ, 0 < m → y ^ m ∈ R' → y ∈ R')
    (Q0 : AddSubmonoid (Fin C.dim → ℤ)) (hfg : Q0.FG) (hinM : ∀ q ∈ Q0, C.weight q = 0) (Fs : Finset (Fin C.dim))
    (hfree : ∀ q ∈ Q0, ∀ j ∈ Fs, q j = 0) (hQ0R : ∀ q ∈ Q0, C.monomial q ∈ R') (S : Set (Fin C.dim → ℤ))
    (hSf : S.Finite) (hSQ : S ⊆ Q0) (s₀ : Fin C.dim → ℤ) (hs₀ : s₀ ∈ Q0) (hsub : ∀ s ∈ S, C.monomial (s - s₀) ∈ R') :
    ∃ Q0' : AddSubmonoid (Fin C.dim → ℤ), Q0 ≤ Q0' ∧ Q0'.FG ∧ (∀ a, ∀ m : ℕ, 0 < m → m • a ∈ Q0' → a ∈ Q0') ∧
      (∀ q ∈ Q0', C.weight q = 0) ∧ (∀ q ∈ Q0', ∀ j ∈ Fs, q j = 0) ∧
      (∀ a₀ ∈ Q0, (∀ a ∈ Q0, ∃ N : ℕ, N • a₀ - a ∈ Q0) → ∀ a ∈ Q0', ∃ N : ℕ, N • a₀ - a ∈ Q0') ∧
      (∀ q ∈ Q0', _root_.Desingularization.LogRegularModels.IsUnitIn R' (C.monomial q) → -q ∈ Q0') ∧ (∀ q ∈ Q0', C.monomial q ∈ R') ∧ (∀ s ∈ S, s - s₀ ∈ Q0') := by
  classical
  obtain ⟨G, hG, -⟩ := AddSubmonoid.FG.exists_minimal_closure_eq hfg
  set T : Set (Fin C.dim → ℤ) := (↑G : Set (Fin C.dim → ℤ)) ∪ (fun s => s - s₀) '' S with hTdef
  set U : Set (Fin C.dim → ℤ) := {t | t ∈ T ∧ _root_.Desingularization.LogRegularModels.IsUnitIn R' (C.monomial t)} with hUdef
  set T' : Set (Fin C.dim → ℤ) := T ∪ (fun t => -t) '' U with hT'def
  have hGQ : ∀ g ∈ (↑G : Set (Fin C.dim → ℤ)), g ∈ Q0 := fun g hg => hG ▸ AddSubmonoid.subset_closure hg
  have hTT' : T ⊆ T' := Set.subset_union_left
  have hTfin : T.Finite := G.finite_toSet.union (hSf.image _)
  have hUfin : U.Finite := hTfin.subset (by intro t ht; exact ht.1)
  have hT'fin : T'.Finite := hTfin.union (hUfin.image _)
  
  have hTprop : ∀ t ∈ T, C.monomial t ∈ R' ∧ C.weight t = 0 ∧ ∀ j ∈ Fs, t j = 0 := by
    rintro t (ht | ⟨s, hs, rfl⟩)
    · exact ⟨hQ0R t (hGQ t ht), hinM t (hGQ t ht), hfree t (hGQ t ht)⟩
    · refine ⟨hsub s hs, ?_, ?_⟩
      · show C.weightHom (s - s₀) = 0
        rw [map_sub]
        have h1 : C.weightHom s = 0 := hinM s (hSQ hs)
        have h2 : C.weightHom s₀ = 0 := hinM s₀ hs₀
        rw [h1, h2, sub_zero]
      · intro j hj
        show s j - s₀ j = 0
        rw [hfree s (hSQ hs) j hj, hfree s₀ hs₀ j hj, sub_zero]
  have hT'prop : ∀ t ∈ T', C.monomial t ∈ R' ∧ C.weight t = 0 ∧ ∀ j ∈ Fs, t j = 0 := by
    rintro t (ht | ⟨u, ⟨huT, huU⟩, rfl⟩)
    · exact hTprop t ht
    · obtain ⟨-, hw, hz⟩ := hTprop u huT
      refine ⟨?_, ?_, ?_⟩
      · rw [monomial_neg]
        exact huU.2.2
      · show C.weightHom (-u) = 0
        rw [map_neg]
        have h1 : C.weightHom u = 0 := hw
        rw [h1, neg_zero]
      · intro j hj
        show -(u j) = 0
        rw [hz j hj, neg_zero]
  set Q0' := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation (AddSubmonoid.closure T') with hQ0'def
  have hcl : AddSubmonoid.closure T' ≤ Q0' := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.le_saturation _
  have hT'Q : ∀ t ∈ T', t ∈ Q0' := fun t ht => hcl (AddSubmonoid.subset_closure ht)
  have hsat : ∀ a, ∀ m : ℕ, 0 < m → m • a ∈ Q0' → a ∈ Q0' :=
    fun a m hm h => Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.mem_saturation_of_nsmul_mem _ a m hm h
  have hQ0le : Q0 ≤ Q0' := by
    rw [← hG]
    exact le_trans (AddSubmonoid.closure_mono (fun g hg => hTT' (Or.inl hg))) hcl
  
  have hunit_cl : ∀ y ∈ AddSubmonoid.closure T', y ∈ AddSubmonoid.closure T' ∧
      (_root_.Desingularization.LogRegularModels.IsUnitIn R' (C.monomial y) → -y ∈ AddSubmonoid.closure T') := by
    intro y hy
    induction hy using AddSubmonoid.closure_induction with
    | mem t ht =>
      refine ⟨AddSubmonoid.subset_closure ht, fun hu => ?_⟩
      rcases ht with htT | ⟨u, ⟨huT, -⟩, rfl⟩
      · exact AddSubmonoid.subset_closure (Or.inr ⟨t, ⟨htT, hu⟩, rfl⟩)
      · rw [neg_neg]
        exact AddSubmonoid.subset_closure (hTT' huT)
    | zero =>
      exact ⟨zero_mem _, fun _ => by rw [neg_zero]; exact zero_mem _⟩
    | add y₁ y₂ _ _ ih₁ ih₂ =>
      refine ⟨add_mem ih₁.1 ih₂.1, fun hu => ?_⟩
      have hm₁ : C.monomial y₁ ∈ R' := monomial_mem_of_mem_closure C (fun t ht => (hT'prop t ht).1) ih₁.1
      have hm₂ : C.monomial y₂ ∈ R' := monomial_mem_of_mem_closure C (fun t ht => (hT'prop t ht).1) ih₂.1
      rw [monomial_add] at hu
      have hu₁ := isUnitIn_left_of_mul hm₁ hm₂ hu
      rw [mul_comm] at hu
      have hu₂ := isUnitIn_left_of_mul hm₂ hm₁ hu
      rw [neg_add]
      exact add_mem (ih₁.2 hu₁) (ih₂.2 hu₂)
  refine ⟨Q0', hQ0le, ?_, hsat, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · 
    apply Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.fg_saturation
    exact (AddSubmonoid.fg_iff _).2 ⟨T', rfl, hT'fin⟩
  · 
    intro q hq
    exact Desingularization.WeakFactorization.FreeFactorSplitting.eq_zero_on_saturation_of_eq_zero C.weightHom
      (fun t ht => (hT'prop t ht).2.1) q hq
  · 
    intro q hq j hj
    exact eq_zero_on_saturation_of_eq_zero (Pi.evalAddMonoidHom (fun _ => ℤ) j)
      (fun t ht => (hT'prop t ht).2.2 j hj) q hq
  · 
    intro a₀ ha₀ hint a ha
    refine exists_nsmul_sub_mem_of_mem_saturation hsat (hQ0le ha₀) ?_ a ha
    rintro t ((htG | ⟨s, hs, rfl⟩) | ⟨u, ⟨huT, -⟩, rfl⟩)
    · obtain ⟨N, hN⟩ := hint t (hGQ t htG)
      exact ⟨N, hQ0le hN⟩
    · obtain ⟨N, hN⟩ := hint s (hSQ hs)
      refine ⟨N, hQ0le ?_⟩
      have : N • a₀ - (s - s₀) = (N • a₀ - s) + s₀ := by abel
      rw [this]
      exact add_mem hN hs₀
    · refine ⟨0, ?_⟩
      rw [zero_smul, zero_sub, neg_neg]
      exact hT'Q u (hTT' huT)
  · 
    intro q hq hu
    obtain ⟨n, hn, hnq⟩ := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.mem_saturation.mp hq
    have hun : _root_.Desingularization.LogRegularModels.IsUnitIn R' (C.monomial (n • q)) := by
      rw [monomial_nsmul_aux]
      exact isUnitIn_pow hu n
    have hneg := (hunit_cl _ hnq).2 hun
    refine Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.mem_saturation.mpr ⟨n, hn, ?_⟩
    rw [smul_neg]
    exact hneg
  · 
    intro q hq
    obtain ⟨n, hn, hnq⟩ := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.mem_saturation.mp hq
    have hmem : C.monomial (n • q) ∈ R' :=
      monomial_mem_of_mem_closure C (fun t ht => (hT'prop t ht).1) hnq
    rw [monomial_nsmul_aux] at hmem
    exact hroot _ n hn hmem
  · 
    intro s hs
    exact hT'Q _ (hTT' (Or.inr ⟨s, hs, rfl⟩))

end
end Desingularization.WeakFactorization.FreeFactorSplitting
