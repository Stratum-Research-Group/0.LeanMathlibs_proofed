import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.TowerMap
open scoped NNReal Topology
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerData

section
variable {α β : Type*}

lemma encard_le_mul (s : Set α) (t : Set β) (f : α → β) (hst : Set.MapsTo f s t) {A B : ℕ}
    (ht : t.encard ≤ A) (hfib : ∀ b ∈ t, (s ∩ f ⁻¹' {b}).encard ≤ B) : s.encard ≤ (A * B : ℕ) := by
  classical
  have htf : t.Finite := Set.finite_of_encard_le_coe ht
  have hs : s = ⋃ b ∈ t, s ∩ f ⁻¹' {b} := by
    ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun hx => ⟨f x, hst hx, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
  rw [hs]
  refine (htf.encard_biUnion_le _).trans ?_
  rw [finsum_mem_eq_finite_toFinset_sum _ htf]
  refine (Finset.sum_le_sum fun b hb => hfib b ((Set.Finite.mem_toFinset htf).1 hb)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]
  refine mul_le_mul_left ?_ _
  rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]; exact ht

lemma encard_eq_mul (s : Set α) (t : Set β) (f : α → β) (hst : Set.MapsTo f s t) {A B : ℕ}
    (ht : t.encard = A) (hfib : ∀ b ∈ t, (s ∩ f ⁻¹' {b}).encard = B) : s.encard = (A * B : ℕ) := by
  classical
  have htf : t.Finite := Set.finite_of_encard_eq_coe ht
  have hs : s = ⋃ b ∈ t, s ∩ f ⁻¹' {b} := by
    ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun hx => ⟨f x, hst hx, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
  rw [hs, htf.encard_biUnion]
  · rw [finsum_mem_eq_finite_toFinset_sum _ htf,
      Finset.sum_congr rfl fun b hb => hfib b ((Set.Finite.mem_toFinset htf).1 hb),
      Finset.sum_const, nsmul_eq_mul, Nat.cast_mul, ← Set.encard_coe_eq_coe_finsetCard,
      Set.Finite.coe_toFinset, ht]
  · intro b _ b' _ hbb'
    refine Set.disjoint_left.2 fun x hx hx' => hbb' ?_
    exact hx.2.symm.trans hx'.2

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

noncomputable def eval (τ : Fin j → series j P) (a : Fin j → P) : Fin j → P := fun m => evalAt a (τ m)

lemma eval_mem_domain {τ : Fin j → series j P} (hτ : IsAdmissible 0 τ) {a : Fin j → P} (ha : IsInDomain a) : IsInDomain (eval τ a) := by
  obtain ⟨ρ, h0, h1, hr⟩ := exists_radius ha
  exact fun m => (norm_evalAt_le (isAdmissible_mono hτ h0) h0 h1.le hr m).trans_lt h1

lemma eval_compose_zero {τ : Fin j → series j P} (hτ : IsAdmissible 0 τ) {a : Fin j → P} (ha : IsInDomain a) {f : series j P}
    (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded f) : evalAt a (comparison τ f) = evalAt (eval τ a) f := by
  obtain ⟨ρ, h0, h1, hr⟩ := exists_radius ha
  exact evalAt_comp (isAdmissible_mono hτ h0) h0 h1 hr hf

lemma eval_comp {w u : Fin j → series j P} (hw : IsAdmissible 0 w) (hu : IsAdmissible 0 u) {a : Fin j → P} (ha : IsInDomain a) :
    eval (fun m => comparison w (u m)) a = eval u (eval w a) := by
  funext m; exact eval_compose_zero hw ha (HasIntegralCoeffs.hasBoundedCoeffs (hu m).1)

lemma eval_X (a : Fin j → P) : eval (fun m => (X m : series j P)) a = a := by
  funext m; exact Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.eval_X a m

lemma eval_inv {v u : Fin j → series j P} (hv : IsAdmissible 0 v) (hu : IsAdmissible 0 u) (h : ∀ m, comparison v (u m) = X m)
    {a : Fin j → P} (ha : IsInDomain a) : eval u (eval v a) = a := by
  rw [← eval_comp hv hu ha, funext h, eval_X]

lemma eval_rootSet {p : ℕ} (a : Fin j) (π : P) {b : Fin j → P} (hb : IsInDomain b) :
    eval (artinSchreier p a π) b = fun m => if m = a then b a ^ p - π ^ (p - 1) * b a else b m := by
  funext m
  by_cases h : m = a
  · subst h
    simp only [eval, aeval_self, if_true]
    rw [eval_sub hb (hasBoundedCoeffs_pow (hasBoundedCoeffs_X _) _) (hasBoundedCoeffs_mul (hasBoundedCoeffs_C _) (hasBoundedCoeffs_X _)),
      eval_pow hb (hasBoundedCoeffs_X _), eval_mul hb (hasBoundedCoeffs_C _) (hasBoundedCoeffs_X _), eval_C, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.eval_X]
  · simp only [eval, aeval_ne_zero p π h, if_neg h, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.eval_X]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [hp : Fact p.Prime]

variable (p) in
noncomputable def toPolynomial (c y : P) : Polynomial P :=
  Polynomial.X ^ p - Polynomial.C c * Polynomial.X - Polynomial.C y

lemma natDegree_definingPolynomial (c y : P) : (toPolynomial p c y).natDegree = p := by
  have h2 := hp.out.two_le
  have h1 : (Polynomial.C c * Polynomial.X + Polynomial.C y : Polynomial P).natDegree < p := by
    refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) ?_
    refine max_lt (lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) ?_) ?_
    · rw [Polynomial.natDegree_X]; omega
    · rw [Polynomial.natDegree_C]; omega
  have e : toPolynomial p c y = Polynomial.X ^ p - (Polynomial.C c * Polynomial.X + Polynomial.C y) := by
    unfold toPolynomial; ring
  rw [e, Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rwa [Polynomial.natDegree_X_pow]),
    Polynomial.natDegree_X_pow]

lemma definingPolynomial_ne_zero (c y : P) : toPolynomial p c y ≠ 0 := by
  intro h; have := natDegree_definingPolynomial (p := p) c y; rw [h, Polynomial.natDegree_zero] at this
  exact hp.out.ne_zero this.symm

lemma mem_roots_definingPolynomial {c y x : P} : x ∈ (toPolynomial p c y).roots ↔ x ^ p - c * x = y := by
  rw [Polynomial.mem_roots (definingPolynomial_ne_zero c y), Polynomial.IsRoot.def]
  simp [toPolynomial, sub_eq_zero]

lemma encard_rootSet_le (c y : P) : {x : P | x ^ p - c * x = y}.encard ≤ p := by
  classical
  have : {x : P | x ^ p - c * x = y} = ((toPolynomial p c y).roots.toFinset : Set P) := by
    ext x; rw [Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset, mem_roots_definingPolynomial]
  rw [this, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (natDegree_definingPolynomial (p := p) c y).le)

lemma encard_rootSet_eq [IsAlgClosed P] [CharP P p] {c : P} (hc : c ≠ 0) (y : P) :
    {x : P | x ^ p - c * x = y}.encard = p := by
  classical
  have hset : {x : P | x ^ p - c * x = y} = ((toPolynomial p c y).roots.toFinset : Set P) := by
    ext x; rw [Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset, mem_roots_definingPolynomial]
  have hder : Polynomial.derivative (toPolynomial p c y) = -Polynomial.C c := by
    simp [toPolynomial, Polynomial.derivative_X_pow, CharP.cast_eq_zero]
  have hsep : (toPolynomial p c y).Separable := by
    rw [Polynomial.separable_def, hder]
    refine ⟨0, -Polynomial.C c⁻¹, ?_⟩
    rw [zero_mul, zero_add, neg_mul_neg, ← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1]
  rw [hset, Set.encard_coe_eq_coe_finsetCard,
    Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
    Polynomial.splits_iff_card_roots.1 (IsAlgClosed.splits _), natDegree_definingPolynomial]

lemma norm_lt_one_of_mem_rootSet {c y x : P} (hc : ‖c‖ < 1) (hy : ‖y‖ < 1) (hx : x ^ p - c * x = y) :
    ‖x‖ < 1 := by
  by_contra h
  push Not at h
  have h1 : ‖x‖ ≤ ‖x ^ p‖ := by
    rw [norm_pow]; exact le_self_pow₀ h hp.out.ne_zero
  have h2 : ‖c * x‖ < ‖x ^ p‖ := by
    rw [norm_mul]
    calc ‖c‖ * ‖x‖ < 1 * ‖x‖ := mul_lt_mul_of_pos_right hc (lt_of_lt_of_le zero_lt_one h)
      _ ≤ ‖x ^ p‖ := by rw [one_mul]; exact h1
  have h3 : ‖x ^ p‖ ≤ max ‖x ^ p - c * x‖ ‖c * x‖ := by
    have := IsUltrametricDist.norm_add_le_max (x ^ p - c * x) (c * x)
    rwa [sub_add_cancel] at this
  rw [hx] at h3
  have : ‖x ^ p‖ ≤ ‖y‖ := by
    rcases le_max_iff.1 h3 with h4 | h4
    · exact h4
    · exact absurd h4 (not_le.2 h2)
  linarith [h1, h, this, hy]

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerData
