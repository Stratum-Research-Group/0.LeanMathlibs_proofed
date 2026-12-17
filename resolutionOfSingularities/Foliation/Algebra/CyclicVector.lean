import Foliation.Algebra.CyclicVectorStatement
import Foliation.Algebra.CyclicVectorIterates

open Module Submodule Set Polynomial

namespace Foliation.Algebra

section Main

variable {F : Type*} {M : Type*} [Field F] [AddCommGroup M] [Module F M]
variable {δ : F → F} {D : M → M}

theorem diffModule_iterate_add (hadd : ∀ x y, D (x + y) = D x + D y) (i : ℕ) (x y : M) :
    D^[i] (x + y) = D^[i] x + D^[i] y := by
  induction i with
  | zero => simp
  | succ i ih => simp [Function.iterate_succ_apply', ih, hadd]

theorem diffModule_map_nsmul (hadd : ∀ x y, D (x + y) = D x + D y) (n : ℕ) (x : M) : D (n • x) = n • D x :=
  map_nsmul (AddMonoidHom.mk' D hadd) n x

theorem diffModule_iterate_nsmul (hadd : ∀ x y, D (x + y) = D x + D y) (i n : ℕ) (x : M) :
    D^[i] (n • x) = n • D^[i] x := by
  induction i with
  | zero => simp
  | succ i ih => simp [Function.iterate_succ_apply', ih, diffModule_map_nsmul hadd]

theorem diffModule_iterate_smul_of_deriv_eq_one (hadd : ∀ x y, D (x + y) = D x + D y)
    (hL : ∀ (g : F) (m : M), D (g • m) = δ g • m + g • D m) {t : F} (ht : δ t = 1) (u : M) :
    ∀ n : ℕ, D^[n + 1] (t • u) = t • D^[n + 1] u + (n + 1) • D^[n] u := by
  intro n
  induction n with
  | zero => simp [hL, ht, add_comm]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, hadd, hL, ht, _root_.one_smul, diffModule_map_nsmul hadd,
      ← Function.iterate_succ_apply' D (n + 1), ← Function.iterate_succ_apply' D n]
    rw [succ_nsmul _ (n + 1)]
    abel

variable (D) in

noncomputable def polyEvalIterate (p : F[X]) (u : M) : M :=
  Polynomial.lsum (R := F) (fun j => LinearMap.toSpanSingleton F M (D^[j] u)) p

theorem polyEvalIterate_monomial (n : ℕ) (c : F) (u : M) : polyEvalIterate D (monomial n c) u = c • D^[n] u := by
  simp [polyEvalIterate, sum_monomial_index]

theorem polyEvalIterate_add (p q : F[X]) (u : M) : polyEvalIterate D (p + q) u = polyEvalIterate D p u + polyEvalIterate D q u :=
  _root_.map_add _ p q

theorem polyEvalIterate_sub (p q : F[X]) (u : M) : polyEvalIterate D (p - q) u = polyEvalIterate D p u - polyEvalIterate D q u :=
  _root_.map_sub _ p q

theorem polyEvalIterate_sum {ι : Type*} (s : Finset ι) (f : ι → F[X]) (u : M) :
    polyEvalIterate D (∑ i ∈ s, f i) u = ∑ i ∈ s, polyEvalIterate D (f i) u :=
  _root_.map_sum _ f s

theorem polyEvalIterate_smul_of_deriv_eq_one (hadd : ∀ x y, D (x + y) = D x + D y)
    (hL : ∀ (g : F) (m : M), D (g • m) = δ g • m + g • D m) {t : F} (ht : δ t = 1) (p : F[X])
    (u : M) : polyEvalIterate D p (t • u) = t • polyEvalIterate D p u + polyEvalIterate D (derivative p) u := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [polyEvalIterate_add, polyEvalIterate_add, hp, hq, derivative_add, polyEvalIterate_add, smul_add]
    abel
  | monomial n c =>
    rcases n with _ | n
    · rw [polyEvalIterate_monomial, polyEvalIterate_monomial, derivative_monomial, polyEvalIterate_monomial]
      simp [smul_comm c t]
    · rw [polyEvalIterate_monomial, polyEvalIterate_monomial, derivative_monomial, polyEvalIterate_monomial, diffModule_iterate_smul_of_deriv_eq_one hadd hL ht u n]
      simp only [Nat.add_sub_cancel]
      rw [← Nat.cast_smul_eq_nsmul F, smul_add, smul_comm c t, smul_smul]
      push_cast
      rw [SemigroupAction.mul_smul, SemigroupAction.mul_smul c]

end Main

section Final

variable {F : Type*} {M : Type*} [Field F] [CharZero F] [AddCommGroup M] [Module F M]
  [FiniteDimensional F M]
variable {δ : F → F} {D : M → M}

theorem exists_iterateSpan_eq_top_of_deriv_eq_one (hadd : ∀ x y, D (x + y) = D x + D y)
    (hL : ∀ (g : F) (m : M), D (g • m) = δ g • m + g • D m) {t : F} (ht : δ t = 1) :
    ∃ m : M, iterateSpan F D m = ⊤ := by
  classical
  set s := range fun u : M => Module.finrank F (iterateSpan F D u)
  have hbdd : BddAbove s := ⟨Module.finrank F M, by rintro _ ⟨u, rfl⟩; exact Submodule.finrank_le _⟩
  have hne : s.Nonempty := ⟨_, 0, rfl⟩
  obtain ⟨e, he⟩ := Nat.sSup_mem hne hbdd
  have he' : Module.finrank F (iterateSpan F D e) = sSup s := he
  have hmax : ∀ u, Module.finrank F (iterateSpan F D u) ≤ Module.finrank F (iterateSpan F D e) := fun u => by
    rw [he']; exact le_csSup hbdd ⟨u, rfl⟩
  refine ⟨e, ?_⟩
  obtain ⟨j, hLI, hspan⟩ := exists_basis_iterateSpan hadd hL e
  have hfin := finrank_iterateSpan hLI hspan
  rw [hfin] at hmax
  have hDj : D^[j] e ∈ span F (range (iterateFamily D e j)) := by
    rw [hspan]; exact subset_span ⟨j, rfl⟩
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun F).mp hDj

  have step1 : ∀ u, D^[j] u - ∑ i : Fin j, c i • D^[(i : ℕ)] u ∈ iterateSpan F D e := by
    intro u
    by_contra hy
    set y := D^[j] u - ∑ i : Fin j, c i • D^[(i : ℕ)] u with hydef
    have hA : LinearIndependent F (Fin.snoc (α := fun _ => M) (iterateFamily D e j) y) :=
      linearIndependent_finSnoc.mpr ⟨hLI, by rwa [hspan]⟩
    have hfinite := finite_setOf_not_linearIndependent_add_smul _ (Fin.snoc (α := fun _ => M) (iterateFamily D u j) 0) hA
    refine (Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((n + 1 : ℕ) : F))
      ((Nat.cast_injective).comp (Nat.succ_injective)) ?_) hfinite
    intro n
    simp only [mem_ofPred_eq]
    set N : ℕ := n + 1 with hN
    have hsnoc : Fin.snoc (α := fun _ => M) (iterateFamily D e j) y + (N : F) • Fin.snoc (α := fun _ => M)
        (iterateFamily D u j) 0 = Fin.snoc (α := fun _ => M) (iterateFamily D e j + (N : F) • iterateFamily D u j) y := by
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp
      · simp
    rw [hsnoc, linearIndependent_finSnoc]
    rintro ⟨_, hy'⟩
    apply hy'
    set Z := span F (range (iterateFamily D e j + (N : F) • iterateFamily D u j))
    set v := e + N • u
    have hv : D^[j] v ∈ span F (range (iterateFamily D v j)) := iterate_mem_span_iterateFamily_of_finrank_le hadd hL v j (hmax v)
    have hits : iterateFamily D v j = iterateFamily D e j + (N : F) • iterateFamily D u j := by
      funext i
      simp [iterateFamily, v, diffModule_iterate_add hadd, diffModule_iterate_nsmul hadd, Nat.cast_smul_eq_nsmul]
    rw [hits] at hv
    have hsum : ∑ i, c i • (iterateFamily D e j + (N : F) • iterateFamily D u j) i ∈ Z :=
      _root_.sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩)
    have hsum' : ∑ i, c i • (iterateFamily D e j + (N : F) • iterateFamily D u j) i =
        D^[j] e + (N : F) • ∑ i : Fin j, c i • D^[(i : ℕ)] u := by
      rw [← hc]
      simp [iterateFamily, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_comm (N : F)]
    have hDv : D^[j] v = D^[j] e + (N : F) • D^[j] u := by
      simp [v, diffModule_iterate_add hadd, diffModule_iterate_nsmul hadd, Nat.cast_smul_eq_nsmul]
    have hNy : (N : F) • y = D^[j] v - ∑ i, c i • (iterateFamily D e j + (N : F) • iterateFamily D u j) i := by
      rw [hsum', hDv, hydef, smul_sub]
      abel
    have h1 : (N : F) • y ∈ Z := hNy ▸ _root_.sub_mem hv hsum
    have hN0 : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    exact (Submodule.smul_mem_iff _ hN0).mp h1

  set p : F[X] := X ^ j - ∑ i : Fin j, C (c i) * X ^ (i : ℕ) with hp
  have hLp : ∀ u, polyEvalIterate D p u ∈ iterateSpan F D e := by
    intro u
    have : polyEvalIterate D p u = D^[j] u - ∑ i : Fin j, c i • D^[(i : ℕ)] u := by
      rw [hp, polyEvalIterate_sub, polyEvalIterate_sum, X_pow_eq_monomial, polyEvalIterate_monomial, _root_.one_smul]
      simp [C_mul_X_pow_eq_monomial, polyEvalIterate_monomial]
    rw [this]; exact step1 u
  have hiter : ∀ r u, polyEvalIterate D (derivative^[r] p) u ∈ iterateSpan F D e := by
    intro r
    induction r with
    | zero => simpa using hLp
    | succ r ih =>
      intro u
      rw [Function.iterate_succ_apply']
      have h := polyEvalIterate_smul_of_deriv_eq_one hadd hL ht (derivative^[r] p) u
      have : polyEvalIterate D (derivative (derivative^[r] p)) u =
          polyEvalIterate D (derivative^[r] p) (t • u) - t • polyEvalIterate D (derivative^[r] p) u := by
        rw [h]; abel
      rw [this]
      exact _root_.sub_mem (ih _) (smul_mem _ _ (ih u))
  have hder : derivative^[j] p = C ((j.factorial : ℕ) : F) := by
    rw [hp, iterate_derivative_sub, iterate_derivative_sum, iterate_derivative_X_pow_eq_smul,
      Nat.descFactorial_self, Nat.sub_self, _root_.pow_zero]
    have h0 : ∀ i : Fin j, derivative^[j] (C (c i) * X ^ (i : ℕ)) = 0 := by
      intro i
      rw [iterate_derivative_C_mul, iterate_derivative_X_pow_eq_smul,
        Nat.descFactorial_eq_zero_iff_lt.mpr i.isLt]
      simp
    simp [h0, smul_eq_C_mul]
  have hall : ∀ u : M, u ∈ iterateSpan F D e := by
    intro u
    have h := hiter j u
    rw [hder, ← monomial_zero_left, polyEvalIterate_monomial, Function.iterate_zero, id] at h
    exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))).mp h
  exact eq_top_iff.mpr fun u _ => hall u

end Final

end Foliation.Algebra

namespace Foliation.Algebra

open Module Submodule Algebra

universe u v

theorem cyclicVectorExists : CyclicVectorExists.{u, v} := by
  intro F M _ _ _ _ _ δ nabla hδ hL
  obtain ⟨t, ht⟩ : ∃ t, δ t ≠ 0 := by
    by_contra h
    push Not at h
    exact hδ (Derivation.ext fun a => by simp [h a])
  set s := δ t
  set D' : M → M := fun x => s⁻¹ • nabla x with hD'
  set δ' : F → F := fun g => s⁻¹ * δ g with hδ'
  have hadd' : ∀ x y, D' (x + y) = D' x + D' y := by
    intro x y; simp [D', smul_add]
  have hL' : ∀ (g : F) (m : M), D' (g • m) = δ' g • m + g • D' m := by
    intro g m
    simp only [D', δ', hL, smul_add, smul_smul, _root_.mul_comm]
  have ht' : δ' t = 1 := inv_mul_cancel₀ ht
  obtain ⟨m, hm⟩ := exists_iterateSpan_eq_top_of_deriv_eq_one hadd' hL' ht'
  have hadd : ∀ x y, nabla (x + y) = nabla x + nabla y := _root_.map_add nabla
  have hL0 : ∀ (g : F) (m : M), nabla (g • m) = (⇑δ) g • m + g • nabla m := hL
  have hstab : ∀ x ∈ iterateSpan F (⇑nabla) m, D' x ∈ iterateSpan F (⇑nabla) m := fun x hx =>
    smul_mem _ _ (iterateSpan_stable hadd hL0 m x hx)
  have hmem : m ∈ iterateSpan F (⇑nabla) m := subset_span ⟨0, rfl⟩
  have htop : iterateSpan F (⇑nabla) m = ⊤ := eq_top_iff.mpr (hm ▸ iterateSpan_le hstab hmem)
  obtain ⟨j, hLI, hspan⟩ := exists_basis_iterateSpan hadd hL0 m
  have hj : j = Module.finrank F M := by
    rw [← finrank_top F M, ← htop, finrank_iterateSpan hLI hspan]
  subst hj
  refine ⟨m, basisOfLinearIndependentOfCardEqFinrank' (iterateFamily (⇑nabla) m _) hLI
    (Fintype.card_fin _), fun i => ?_⟩
  simp [basisOfLinearIndependentOfCardEqFinrank', iterateFamily]

end Foliation.Algebra
