import Mathlib

namespace Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness

open MvPolynomial

theorem exists_eq_zero_or_mem_dvd_forall_mem {O : Type*} [CommRing O] [IsDomain O] [ValuationRing O] (s : Finset O) :
    ∃ a, (a = 0 ∨ a ∈ s) ∧ ∀ x ∈ s, a ∣ x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, Or.inl rfl, by simp⟩
  | insert b s _ ih =>
    obtain ⟨a, ha, hd⟩ := ih
    rcases ValuationRing.dvd_total a b with h | h
    · refine ⟨a, ha.imp id (Finset.mem_insert_of_mem), ?_⟩
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact h
      · exact hd x hx
    · refine ⟨b, Or.inr (Finset.mem_insert_self _ _), ?_⟩
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact dvd_rfl
      · exact h.trans (hd x hx)

theorem free_of_finite_of_torsionFree {O : Type*} [CommRing O] [IsDomain O] [ValuationRing O] (P : Type*) [AddCommGroup P] [Module O P]
    [Module.Finite O P] (ht : ∀ (a : O) (q : P), a • q = 0 → a = 0 ∨ q = 0) : Module.Free O P := by
  classical
  have hex : ∃ n, ∃ s : Finset P, s.card = n ∧ Submodule.span O (s : Set P) = ⊤ := by
    obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule O P).FG)
    exact ⟨_, s, rfl, hs⟩
  obtain ⟨s, hcard, hs⟩ := Nat.find_spec hex
  have hmin := fun m (hm : m < Nat.find hex) => Nat.find_min hex hm
  have hli : LinearIndepOn O id (s : Set P) := by
    by_contra hli
    rw [linearIndepOn_finset_iff] at hli
    push Not at hli
    obtain ⟨g, hg, i, hi, hi0⟩ := hli
    obtain ⟨a, ha, hd⟩ := exists_eq_zero_or_mem_dvd_forall_mem (s.image g)
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hi0 (zero_dvd_iff.1 (hd _ (Finset.mem_image_of_mem g hi)))
    obtain ⟨j, hj, rfl⟩ : ∃ j ∈ s, g j = a := by
      rcases ha with h | h
      · exact absurd h ha0
      · simpa using h
    have hd' : ∀ x, x ∈ s → ∃ b, g x = g j * b := fun x hx => hd (g x) (Finset.mem_image_of_mem g hx)
    choose! b hb using hd'
    have hbj : b j = 1 := mul_left_cancel₀ ha0 (by rw [← hb j hj, mul_one])
    have hsum : ∑ x ∈ s, b x • x = 0 := by
      have h1 : g j • ∑ x ∈ s, b x • x = 0 := by
        rw [Finset.smul_sum, ← hg]
        apply Finset.sum_congr rfl
        intro x hx
        rw [smul_smul, ← hb x hx]; rfl
      exact (ht _ _ h1).resolve_left ha0
    have hjmem : j ∈ Submodule.span O ((s.erase j : Finset P) : Set P) := by
      rw [← Finset.add_sum_erase s _ hj, hbj, one_smul] at hsum
      have hmem : -∑ x ∈ s.erase j, b x • x ∈ Submodule.span O ((s.erase j : Finset P) : Set P) :=
        Submodule.neg_mem _ (Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ (Submodule.subset_span hx))
      rwa [← eq_neg_of_add_eq_zero_left hsum] at hmem
    have htop : Submodule.span O ((s.erase j : Finset P) : Set P) = ⊤ := by
      rw [eq_top_iff, ← hs, Submodule.span_le]
      intro x hx
      by_cases h : x = j
      · subst h; exact hjmem
      · exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨h, hx⟩))
    exact hmin (s.erase j).card (by rw [← hcard]; exact Finset.card_erase_lt_of_mem hj) ⟨_, rfl, htop⟩
  exact Module.Free.of_basis (Module.Basis.mk (v := fun x : (s : Set P) => (x : P)) hli (by simpa using hs.ge))

theorem fg_of_le_fg_of_saturated {O : Type*} [CommRing O] [IsDomain O] [ValuationRing O] {V : Type*} [AddCommGroup V] [Module O V]
    (P H : Submodule O V) (hP : P.FG) (hHP : H ≤ P) (hsat : ∀ (a : O) (x : V), a ≠ 0 → a • x ∈ H → x ∈ H) : H.FG := by
  have : Module.Finite O P := Module.Finite.of_fg hP
  have ht : ∀ (a : O) (q : P ⧸ H.comap P.subtype), a • q = 0 → a = 0 ∨ q = 0 := by
    intro a q
    induction q using Submodule.Quotient.induction_on with
    | _ x =>
      intro h
      by_cases ha : a = 0
      · exact Or.inl ha
      · right
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h
        rw [Submodule.Quotient.mk_eq_zero]
        exact hsat a x ha h
  have := free_of_finite_of_torsionFree (P ⧸ H.comap P.subtype) ht
  have : Module.FinitePresentation O (P ⧸ H.comap P.subtype) := Module.finitePresentation_of_projective _ _
  have hk : (LinearMap.ker (H.comap P.subtype).mkQ).FG := Module.FinitePresentation.fg_ker _ (Submodule.mkQ_surjective _)
  rw [Submodule.ker_mkQ] at hk
  have h2 := hk.map P.subtype
  rwa [Submodule.map_comap_subtype, inf_eq_right.2 hHP] at h2

theorem exists_mem_maximalIdeal_eq_smul_of_coeff_mem_maximalIdeal {O : Type*} [CommRing O] [IsDomain O] [ValuationRing O] {σ ι : Type*} [Fintype ι] (f : ι → MvPolynomial σ O)
    (hf : ∀ i m, (f i).coeff m ∈ IsLocalRing.maximalIdeal O) :
    ∃ a ∈ IsLocalRing.maximalIdeal O, ∃ f' : ι → MvPolynomial σ O, f = a • f' := by
  classical
  obtain ⟨a, ha, hd⟩ := exists_eq_zero_or_mem_dvd_forall_mem (Finset.univ.biUnion fun i => (f i).support.image fun m => (f i).coeff m)
  have ham : a ∈ IsLocalRing.maximalIdeal O := by
    rcases ha with rfl | h
    · exact zero_mem _
    · obtain ⟨i, _, h⟩ := Finset.mem_biUnion.1 h
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.1 h
      exact hf i m
  have hdv : ∀ i, C a ∣ f i := fun i => (C_dvd_iff_dvd_coeff _ _).2 fun m => by
    by_cases hm : m ∈ (f i).support
    · exact hd _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hm⟩)
    · rw [notMem_support_iff.1 hm]; exact dvd_zero _
  choose f' hf' using hdv
  exact ⟨a, ham, f', funext fun i => by rw [Pi.smul_apply, hf' i, smul_eq_C_mul]⟩

theorem isHomogeneous_of_smul_isHomogeneous {O : Type*} [CommRing O] [IsDomain O] {σ : Type*} {a : O} (ha : a ≠ 0) {p : MvPolynomial σ O} {d : ℕ}
    (h : (a • p).IsHomogeneous d) : p.IsHomogeneous d := by
  intro m hm
  exact h (by rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]; exact mul_ne_zero ha hm)

theorem homogeneousComponent_mul_of_isHomogeneous {R σ : Type*} [CommSemiring R] (d n : ℕ) (c g : MvPolynomial σ R) (hg : g.IsHomogeneous n) :
    homogeneousComponent d (c * g) = if n ≤ d then homogeneousComponent (d - n) c * g else 0 := by
  have hc := sum_homogeneousComponent c
  have h1 : homogeneousComponent d (c * g)
      = ∑ i ∈ Finset.range (c.totalDegree + 1), (if d = i + n then homogeneousComponent i c * g else 0) := by
    have h0 : c * g = ∑ i ∈ Finset.range (c.totalDegree + 1), homogeneousComponent i c * g := by
      rw [← Finset.sum_mul, hc]
    rw [h0, map_sum]
    exact Finset.sum_congr rfl fun i _ => homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous i c).mul hg)
  rw [h1]
  split_ifs with h
  · rw [Finset.sum_eq_single (d - n)]
    · rw [if_pos (by omega)]
    · intro i _ hi; rw [if_neg (by omega)]
    · intro hnot
      have h5 : ¬ (d - n < c.totalDegree + 1) := by simpa using hnot
      have h6 : c.totalDegree < d - n := by omega
      rw [if_pos (by omega), homogeneousComponent_eq_zero _ _ h6, zero_mul]
  · apply Finset.sum_eq_zero; intro i _; rw [if_neg (by omega)]

theorem map_homogeneousComponent {R S σ : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S) (n : ℕ) (p : MvPolynomial σ R) :
    map φ (homogeneousComponent n p) = homogeneousComponent n (map φ p) := by
  ext m
  simp only [coeff_map, coeff_homogeneousComponent]
  split_ifs <;> simp

noncomputable def dehomogenize (O : Type*) [CommRing O] (τ : Type*) : MvPolynomial (Option τ) O →ₐ[O] MvPolynomial τ O :=
  aeval (fun o => o.elim 1 X)

theorem exists_isHomogeneous_dehomogenize_eq {O : Type*} [CommRing O] {τ : Type*} (p : MvPolynomial τ O) :
    ∃ D, ∀ d, D ≤ d → ∃ P : MvPolynomial (Option τ) O, P.IsHomogeneous d ∧ dehomogenize O τ P = p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, fun d _ => ⟨C a * X none ^ d, ?_, by simp [dehomogenize]⟩⟩
    simpa using (isHomogeneous_C _ a).mul (isHomogeneous_X_pow (R := O) (none : Option τ) d)
  | add p q hp hq =>
    obtain ⟨D1, h1⟩ := hp
    obtain ⟨D2, h2⟩ := hq
    refine ⟨max D1 D2, fun d hd => ?_⟩
    obtain ⟨P, hP, rfl⟩ := h1 d (le_of_max_le_left hd)
    obtain ⟨Q, hQ, rfl⟩ := h2 d (le_of_max_le_right hd)
    exact ⟨P + Q, hP.add hQ, map_add _ _ _⟩
  | mul_X p i hp =>
    obtain ⟨D, h⟩ := hp
    refine ⟨D + 1, fun d hd => ?_⟩
    obtain ⟨P, hP, rfl⟩ := h (d - 1) (by omega)
    refine ⟨P * X (some i), ?_, by simp [dehomogenize]⟩
    have h3 := hP.mul (isHomogeneous_X O (some i))
    rwa [show d - 1 + 1 = d by omega] at h3

theorem exists_forall_isHomogeneous_dehomogenize_eq {O : Type*} [CommRing O] {τ ι : Type*} [Fintype ι] (f : ι → MvPolynomial τ O) :
    ∃ d, ∃ h : ι → MvPolynomial (Option τ) O, (∀ i, (h i).IsHomogeneous d) ∧ ∀ i, dehomogenize O τ (h i) = f i := by
  choose D hD using fun i => exists_isHomogeneous_dehomogenize_eq (f i)
  choose h hh using fun i => hD i (Finset.univ.sup D) (Finset.le_sup (Finset.mem_univ i))
  exact ⟨_, h, fun i => (hh i).1, fun i => (hh i).2⟩

end Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness
