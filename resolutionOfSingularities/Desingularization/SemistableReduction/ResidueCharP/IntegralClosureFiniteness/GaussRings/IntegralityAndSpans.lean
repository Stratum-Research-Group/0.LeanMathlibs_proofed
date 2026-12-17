import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.IntegralClosureFiniteness
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness

theorem mem_span_of_forall_smul_eq_smul {R P K : Type*} [Semiring R] [Semiring P] [AddCommMonoid K] [Module R K] [Module P K]
    (h : ∀ r : R, ∃ p : P, ∀ x : K, r • x = p • x) (s : Set K) {x : K} (hx : x ∈ Submodule.span R s) :
    x ∈ Submodule.span P s := by
  induction hx using Submodule.span_induction with
  | mem x h => exact Submodule.subset_span h
  | zero => exact zero_mem _
  | add _ _ _ _ hx hy => exact add_mem hx hy
  | smul r x _ hx =>
    obtain ⟨p, hp⟩ := h r
    rw [hp]
    exact Submodule.smul_mem _ _ hx

theorem isIntegral_of_algebraMap_comp_eq {A B K : Type*} [CommRing A] [CommRing B] [CommRing K] [Algebra A K] [Algebra B K]
    (j : A →+* B) (hj : ∀ a, algebraMap B K (j a) = algebraMap A K a) {x : K} (hx : IsIntegral A x) :
    IsIntegral B x := by
  obtain ⟨f, hf, h⟩ := hx
  refine ⟨f.map j, hf.map j, ?_⟩
  rw [Polynomial.eval₂_map]
  have hc : (algebraMap B K).comp j = algebraMap A K := RingHom.ext hj
  rw [hc]
  exact h

theorem isIntegral_mono_subalgebra {O O' K : Type*} [CommRing O] [CommRing O'] [CommRing K] [Algebra O K] [Algebra O' K]
    (A : Subalgebra O K) (B : Subalgebra O' K) (h : ∀ x ∈ A, x ∈ B) {x : K} (hx : IsIntegral A x) : IsIntegral B x :=
  isIntegral_of_algebraMap_comp_eq ((algebraMap A K).codRestrict B (fun y => h y y.2)) (fun _ => rfl) hx

theorem isIntegrallyClosed_of_valuationRing (A F : Type*) [CommRing A] [IsDomain A] [ValuationRing A] [Field F] [Algebra A F]
    [IsFractionRing A F] : IsIntegrallyClosed A :=
  Valuation.Integers.isIntegrallyClosed (v := ValuationRing.valuation A F)
    ⟨IsFractionRing.injective A F, fun a => (ValuationRing.mem_integer_iff A F _).2 ⟨a, rfl⟩,
      fun {_} hx => (ValuationRing.mem_integer_iff A F _).1 hx⟩

theorem fg_of_le_fg_of_saturated_mvPolynomial_valuationRing (hFinitePresentation : FinitePresentationOfFiniteTorsionFreeMvPolynomial.{u}) {O : Type u} [CommRing O] [IsDomain O] [ValuationRing O] (n : ℕ) {K : Type u}
    [AddCommGroup K] [Module O K] [Module (MvPolynomial (Fin n) O) K] [IsScalarTower O (MvPolynomial (Fin n) O) K]
    (N M₁ : Submodule (MvPolynomial (Fin n) O) K) (hle : N ≤ M₁) (hfg : M₁.FG)
    (hsat : ∀ (a : O) (m : K), a ≠ 0 → m ∈ M₁ → a • m ∈ N → m ∈ N) : N.FG := by
  let N' : Submodule (MvPolynomial (Fin n) O) M₁ := N.comap M₁.subtype
  haveI : Module.Finite (MvPolynomial (Fin n) O) M₁ := Module.Finite.iff_fg.2 hfg
  haveI hfp : Module.FinitePresentation (MvPolynomial (Fin n) O) (M₁ ⧸ N') := by
    refine hFinitePresentation O n (M₁ ⧸ N') inferInstance ?_
    intro a q h
    by_cases ha : a = 0
    · exact Or.inl ha
    right
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h
    rw [Submodule.Quotient.mk_eq_zero]
    exact hsat a m ha m.2 h
  have h1 := Module.FinitePresentation.fg_ker N'.mkQ (Submodule.mkQ_surjective _)
  rw [Submodule.ker_mkQ] at h1
  have h2 := h1.map M₁.subtype
  rwa [Submodule.map_comap_subtype, inf_eq_right.2 hle] at h2

theorem exists_dvd_forall_of_dvd_total {A ι : Type*} [CommRing A] (hA : ∀ a b : A, a ∣ b ∨ b ∣ a) (g : ι → A) (s : Finset ι)
    (hs : s.Nonempty) : ∃ i ∈ s, ∀ j ∈ s, g i ∣ g j := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, by simp, by simp⟩
  | cons a s ha hs ih =>
    obtain ⟨i, hi, hij⟩ := ih
    rcases hA (g a) (g i) with h | h
    · refine ⟨a, by simp, fun j hj => ?_⟩
      rcases Finset.mem_cons.1 hj with rfl | hj
      · exact dvd_rfl
      · exact h.trans (hij j hj)
    · refine ⟨i, by simp [hi], fun j hj => ?_⟩
      rcases Finset.mem_cons.1 hj with rfl | hj
      · exact h
      · exact hij j hj

theorem exists_linearIndependent_span_eq_of_dvd_total {A M : Type*} [CommRing A] [IsDomain A] [AddCommGroup M] [Module A M]
    (htf : ∀ (a : A) (m : M), a • m = 0 → a = 0 ∨ m = 0) (hA : ∀ a b : A, a ∣ b ∨ b ∣ a) (s : Finset M) :
    ∃ s' : Finset M, Submodule.span A (s' : Set M) = Submodule.span A (s : Set M) ∧
      ∀ g : M → A, ∑ m ∈ s', g m • m = 0 → ∀ m ∈ s', g m = 0 := by
  classical
  induction' hc : s.card using Nat.strong_induction_on with k ih generalizing s
  by_cases hli : ∀ g : M → A, ∑ m ∈ s, g m • m = 0 → ∀ m ∈ s, g m = 0
  · exact ⟨s, rfl, hli⟩
  push Not at hli
  obtain ⟨g, hg, m₁, hm₁, hgm₁⟩ := hli
  obtain ⟨m₀, hm₀, hdvd⟩ := exists_dvd_forall_of_dvd_total hA g s ⟨m₁, hm₁⟩
  have hg0 : g m₀ ≠ 0 := fun h => hgm₁ (by simpa [h] using hdvd m₁ hm₁)
  choose! c hc' using hdvd
  have h1 : g m₀ • ∑ m ∈ s, c m • m = 0 := by
    rw [Finset.smul_sum, ← hg]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [smul_smul, ← hc' m hm]
  have h2 : ∑ m ∈ s, c m • m = 0 := (htf _ _ h1).resolve_left hg0
  have hc0 : c m₀ = 1 := by
    have e := hc' m₀ hm₀
    exact (mul_right_cancel₀ hg0 (by rw [one_mul, mul_comm]; exact e)).symm
  rw [← Finset.add_sum_erase s _ hm₀, hc0, one_smul] at h2
  have h3 : m₀ ∈ Submodule.span A ((s.erase m₀ : Finset M) : Set M) := by
    have h5 : m₀ = -∑ m ∈ s.erase m₀, c m • m := eq_neg_of_add_eq_zero_left h2
    have h6 : -∑ m ∈ s.erase m₀, c m • m ∈ Submodule.span A ((s.erase m₀ : Finset M) : Set M) :=
      neg_mem (Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ (Submodule.subset_span hm))
    rwa [← h5] at h6
  have h4 : Submodule.span A ((s.erase m₀ : Finset M) : Set M) = Submodule.span A (s : Set M) := by
    apply le_antisymm
    · exact Submodule.span_mono (by exact_mod_cast Finset.erase_subset _ _)
    · rw [Submodule.span_le]
      intro m hm
      by_cases h : m = m₀
      · rw [h]; exact h3
      · exact Submodule.subset_span (by exact_mod_cast Finset.mem_erase.2 ⟨h, hm⟩)
  obtain ⟨s', hs', hli'⟩ := ih (s.erase m₀).card
    (by rw [Finset.card_erase_of_mem hm₀, ← hc]; exact Nat.sub_lt (Finset.card_pos.2 ⟨m₀, hm₀⟩) one_pos)
    (s.erase m₀) rfl
  exact ⟨s', hs'.trans h4, hli'⟩

theorem isIntegral_of_minpoly_coeff_mem {O F K : Type*} [CommRing O] [Field F] [Field K] [Algebra F K] [Algebra O K]
    (P : Subalgebra O K) {x : K} (hx : IsIntegral F x) (h : ∀ i, algebraMap F K ((minpoly F x).coeff i) ∈ P) :
    IsIntegral P x := by
  have hl : (minpoly F x).map (algebraMap F K) ∈ Polynomial.lifts (algebraMap P K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [Polynomial.coeff_map]
    exact ⟨⟨_, h i⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl ((minpoly.monic hx).map _)
  refine ⟨q, hqm, ?_⟩
  rw [← Polynomial.eval_map, hq, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]

theorem exists_algebraMap_eq_minpoly_coeff_of_isIntegral {A F K : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field F] [Field K] [Algebra A F]
    [IsFractionRing A F] [Algebra F K] [Algebra A K] [IsScalarTower A F K] {x : K} (hx : IsIntegral A x) (i : ℕ) :
    ∃ a : A, algebraMap A K a = algebraMap F K ((minpoly F x).coeff i) := by
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' F hx, Polynomial.coeff_map]
  exact ⟨_, IsScalarTower.algebraMap_apply A F K _⟩

end Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness
