import Desingularization.WeakFactorization.Cobordism.DegreeCharts.ExceptionalIdealPrincipal
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.Cobordism.DegreeCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Submodule
universe u
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

def degreeChart (i : K →ₐ[k] L) (z : L) (V : Subalgebra k K) (E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (n d : ℕ) (h : L) : Subalgebra k L :=
  Algebra.adjoin k ((V.map i : Set L) ∪ (fun f => f / h) '' _root_.Desingularization.WeakFactorization.BirationalCobordism.homogeneousSections i z V E n d)

theorem normalizedDegreeChart_eq (i : K →ₐ[k] L) (z : L) (V : Subalgebra k K) (E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (n d : ℕ) (h : L) :
    _root_.Desingularization.WeakFactorization.BirationalCobordism.chartAlgebra i z V E n d h = _root_.Desingularization.LogRegularModels.normalization (degreeChart i z V E n d h) := rfl

theorem map_le_degreeChart (i : K →ₐ[k] L) (z : L) (V : Subalgebra k K) (E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (n d : ℕ) (h : L) :
    V.map i ≤ degreeChart i z V E n d h := by
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

theorem div_mem_degreeChart {i : K →ₐ[k] L} {z : L} {V : Subalgebra k K} {E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {n d : ℕ} {h f : L}
    (hf : f ∈ _root_.Desingularization.WeakFactorization.BirationalCobordism.homogeneousSections i z V E n d) : f / h ∈ degreeChart i z V E n d h := by
  exact Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)

section
variable {F : GradedExtension k K L} {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {a₀ b₀ : ℕ} {J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k L}

theorem levelIdeal_eq_zero_side (H : _root_.Desingularization.WeakFactorization.BirationalCobordism.CobordismConditions k F Y I a₀ b₀ J0 Jinf D) {c : ℕ} (hc : c ≤ a₀ + 1) {R : Subalgebra k K} (hR : R ∈ Y) :
    _root_.Desingularization.WeakFactorization.BirationalCobordism.interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) c R = J0 c R := by
  have hmono : ∀ m, J0 c R ⊆ J0 (c + m) R := by
    intro m
    induction m with
    | zero => exact fun _ hx => hx
    | succ m ih => exact ih.trans (H.monomial_at_zero (c + m) R hR)
  have h1 : J0 c R ⊆ J0 a₀ R := by
    have := hmono (a₀ + 1 - c)
    rw [show c + (a₀ + 1 - c) = a₀ + 1 by omega, H.generates_at_zero (a₀ + 1) (by omega) R hR] at this
    exact this
  have h2 : Jinf (a₀ + b₀ + 1 - c) R = J0 a₀ R := by
    rw [H.generates_at_infinity _ (by omega) R hR, H.same_field R hR]
  show J0 c R ∩ Jinf (a₀ + b₀ + 1 - c) R = J0 c R
  rw [h2]
  exact Set.inter_eq_left.mpr h1

theorem levelIdeal_eq_infinity_side (H : _root_.Desingularization.WeakFactorization.BirationalCobordism.CobordismConditions k F Y I a₀ b₀ J0 Jinf D) {c : ℕ} (hc : a₀ ≤ c) (hcn : c ≤ a₀ + b₀ + 1)
    {R : Subalgebra k K} (hR : R ∈ Y) : _root_.Desingularization.WeakFactorization.BirationalCobordism.interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) c R = Jinf (a₀ + b₀ + 1 - c) R := by
  have hmono : ∀ m, Jinf (a₀ + b₀ + 1 - c) R ⊆ Jinf (a₀ + b₀ + 1 - c + m) R := by
    intro m
    induction m with
    | zero => exact fun _ hx => hx
    | succ m ih => exact ih.trans (H.monomial_at_infinity (a₀ + b₀ + 1 - c + m) R hR)
  have h1 : Jinf (a₀ + b₀ + 1 - c) R ⊆ J0 c R := by
    have := hmono (b₀ + 1 - (a₀ + b₀ + 1 - c))
    rw [show a₀ + b₀ + 1 - c + (b₀ + 1 - (a₀ + b₀ + 1 - c)) = b₀ + 1 by omega,
      H.generates_at_infinity (b₀ + 1) (by omega) R hR, ← H.same_field R hR,
      ← H.generates_at_zero c hc R hR] at this
    exact this
  show J0 c R ∩ Jinf (a₀ + b₀ + 1 - c) R = Jinf (a₀ + b₀ + 1 - c) R
  exact Set.inter_eq_right.mpr h1

end

theorem sections_congr {V : Subalgebra k K} {J J' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (h : ∀ R ∈ _root_.Desingularization.LogRegularModels.spec V, J R = J' R) : _root_.Desingularization.WeakFactorization.BirationalCobordism.sections V J = _root_.Desingularization.WeakFactorization.BirationalCobordism.sections V J' := by
  ext g
  simp only [_root_.Desingularization.WeakFactorization.BirationalCobordism.sections, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hg, hJ⟩
    exact ⟨hg, fun R hR => h R hR ▸ hJ R hR⟩
  · rintro ⟨hg, hJ⟩
    exact ⟨hg, fun R hR => (h R hR).symm ▸ hJ R hR⟩

theorem eq_spanIn_sections {V : Subalgebra k K} {Y : _root_.Desingularization.LogRegularModels.Model k K} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y J) (hV : Desingularization.LogRegularModels.IsAffineChart V)
    (hVY : _root_.Desingularization.LogRegularModels.spec V ⊆ Y) : ∀ R ∈ _root_.Desingularization.LogRegularModels.spec V, J R = _root_.Desingularization.LogRegularModels.spanIn R (_root_.Desingularization.WeakFactorization.BirationalCobordism.sections V J) := by
  intro R hR
  obtain ⟨S, -, hSA, -, hS⟩ := hJ V hV hVY
  have hSsec : S ⊆ _root_.Desingularization.WeakFactorization.BirationalCobordism.sections V J := by
    intro s hs
    simp only [_root_.Desingularization.WeakFactorization.BirationalCobordism.sections, Set.mem_ofPred_eq]
    refine ⟨hSA hs, fun R' hR' => ?_⟩
    rw [hS R' hR']
    exact Submodule.subset_span hs
  have hsecJ : _root_.Desingularization.WeakFactorization.BirationalCobordism.sections V J ⊆ J R := by
    intro g hg
    simp only [_root_.Desingularization.WeakFactorization.BirationalCobordism.sections, Set.mem_ofPred_eq] at hg
    exact hg.2 R hR
  rw [hS R hR] at hsecJ ⊢
  unfold _root_.Desingularization.LogRegularModels.spanIn at hsecJ ⊢
  apply Set.Subset.antisymm
  · exact SetLike.coe_subset_coe.mpr (Submodule.span_mono hSsec)
  · exact SetLike.coe_subset_coe.mpr (Submodule.span_le.mpr hsecJ)

theorem levelIdeal_eq_spanIn_sections {F : GradedExtension k K L} {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {a₀ b₀ : ℕ} {J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k L}
    (H : _root_.Desingularization.WeakFactorization.BirationalCobordism.CobordismConditions k F Y I a₀ b₀ J0 Jinf D) {V : Subalgebra k K} (hV : Desingularization.LogRegularModels.IsAffineChart V) (hVY : _root_.Desingularization.LogRegularModels.spec V ⊆ Y) {c : ℕ}
    (hc : c ≤ a₀ + b₀ + 1) : ∀ R ∈ _root_.Desingularization.LogRegularModels.spec V,
      _root_.Desingularization.WeakFactorization.BirationalCobordism.interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) c R = _root_.Desingularization.LogRegularModels.spanIn R (_root_.Desingularization.WeakFactorization.BirationalCobordism.sections V (_root_.Desingularization.WeakFactorization.BirationalCobordism.interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) c)) := by
  intro R hR
  rcases (show c ≤ a₀ + 1 ∨ a₀ ≤ c by omega) with h1 | h1
  · have heq : ∀ R' ∈ _root_.Desingularization.LogRegularModels.spec V,
        _root_.Desingularization.WeakFactorization.BirationalCobordism.interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) c R' = J0 c R' :=
      fun R' hR' => levelIdeal_eq_zero_side H h1 (hVY hR')
    rw [sections_congr heq, heq R hR]
    exact eq_spanIn_sections (H.ideal_at_zero c) hV hVY R hR
  · have heq : ∀ R' ∈ _root_.Desingularization.LogRegularModels.spec V,
        _root_.Desingularization.WeakFactorization.BirationalCobordism.interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) c R' = Jinf (a₀ + b₀ + 1 - c) R' :=
      fun R' hR' => levelIdeal_eq_infinity_side H h1 hc (hVY hR')
    rw [sections_congr heq, heq R hR]
    exact eq_spanIn_sections (H.ideal_at_infinity _) hV hVY R hR

theorem mul_prod_erase_mem_homogeneousPart (i : K →ₐ[k] L) (z : L) (V : Subalgebra k K) (E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (n d : ℕ) (a : Fin d → ℕ)
    (ha : ∀ l, a l ≤ n) (g : Fin d → K) (hg : ∀ l, g l ∈ _root_.Desingularization.WeakFactorization.BirationalCobordism.sections V (E (a l))) (l₀ : Fin d) {c : ℕ} (hc : c ≤ n)
    {s : K} (hs : s ∈ _root_.Desingularization.WeakFactorization.BirationalCobordism.sections V (E c)) :
    (i s * z ^ c) * ∏ l ∈ Finset.univ.erase l₀, (i (g l) * z ^ a l) ∈ _root_.Desingularization.WeakFactorization.BirationalCobordism.homogeneousSections i z V E n d := by
  classical
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by have := l₀.2; omega⟩
  refine ⟨c + ∑ l ∈ Finset.univ.erase l₀, a l, ?_, s * ∏ l ∈ Finset.univ.erase l₀, g l, ?_, ?_⟩
  · have h1 : ∑ l ∈ Finset.univ.erase l₀, a l ≤ ∑ l ∈ Finset.univ.erase l₀, n :=
      Finset.sum_le_sum fun l _ => ha l
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, Nat.add_sub_cancel] at h1
    have h2 : n * (d' + 1) = d' * n + n := by ring
    rw [h2]
    omega
  · simp only [_root_.Desingularization.WeakFactorization.BirationalCobordism.sections, Set.mem_ofPred_eq] at hs hg ⊢
    refine ⟨V.mul_mem hs.1 (prod_mem fun l _ => (hg l).1), fun R hR => ?_⟩
    unfold _root_.Desingularization.WeakFactorization.BirationalCobordism.coefficientPower
      _root_.Desingularization.LogRegularModels.spanIn
    apply Submodule.subset_span
    refine ⟨Function.update a l₀ c, fun l => ?_, ?_, Function.update g l₀ s, fun l => ?_, ?_⟩
    · by_cases hl : l = l₀
      · subst hl; simpa using hc
      · simpa [hl] using ha l
    · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l₀)]
      simp only [Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun l hl => by simp [Finset.ne_of_mem_erase hl]
    · by_cases hl : l = l₀
      · subst hl; simpa using hs.2 R hR
      · simpa [hl] using (hg l).2 R hR
    · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l₀)]
      simp only [Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun l hl => by simp [Finset.ne_of_mem_erase hl]
  · rw [map_mul, map_prod, pow_add, ← Finset.prod_pow_eq_pow_sum, Finset.prod_mul_distrib]
    ring

theorem ratio_mem_degreeChart (i : K →ₐ[k] L) {z : L} (hz : z ≠ 0) (V : Subalgebra k K) (E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (n d : ℕ)
    (a : Fin d → ℕ) (ha : ∀ l, a l ≤ n) (g : Fin d → K) (hg : ∀ l, g l ∈ _root_.Desingularization.WeakFactorization.BirationalCobordism.sections V (E (a l))) (hg0 : ∀ l, g l ≠ 0)
    (l₀ : Fin d) {c : ℕ} (hc : c ≤ n) {s : K} (hs : s ∈ _root_.Desingularization.WeakFactorization.BirationalCobordism.sections V (E c)) :
    (i s * z ^ c) / (i (g l₀) * z ^ a l₀) ∈ degreeChart i z V E n d (∏ l, (i (g l) * z ^ a l)) := by
  classical
  have hP : ∏ l ∈ Finset.univ.erase l₀, (i (g l) * z ^ a l) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l _ => mul_ne_zero ((map_ne_zero i).mpr (hg0 l)) (pow_ne_zero _ hz)
  have hh : ∏ l, (i (g l) * z ^ a l) =
      (i (g l₀) * z ^ a l₀) * ∏ l ∈ Finset.univ.erase l₀, (i (g l) * z ^ a l) :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ l₀)).symm
  have hx : (i s * z ^ c) / (i (g l₀) * z ^ a l₀) =
      ((i s * z ^ c) * ∏ l ∈ Finset.univ.erase l₀, (i (g l) * z ^ a l)) / ∏ l, (i (g l) * z ^ a l) := by
    rw [hh, mul_div_mul_right _ _ hP]
  rw [hx]
  exact div_mem_degreeChart (mul_prod_erase_mem_homogeneousPart i z V E n d a ha g hg l₀ hc hs)

end Desingularization.WeakFactorization.Cobordism.DegreeCharts
