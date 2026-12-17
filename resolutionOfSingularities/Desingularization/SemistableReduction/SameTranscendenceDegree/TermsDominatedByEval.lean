import Desingularization.SemistableReduction.SameTranscendenceDegree.GoodCharts
import Desingularization.SemistableReduction.ChartsOfValuations.LocalUniformizationReductions
import Desingularization.SemistableReduction.ChartsOfValuations.MonomialDomination
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.GoodCharts.DominatedTerms
open Desingularization.SemistableReduction.LocalMonomialization

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

def TermsDominatedByEval (z : Ω) (g : Polynomial Ω) : Prop := ∀ j, w (g.coeff j) * w z ^ j ≤ w (g.eval z)

theorem termsDominatedByEval_C (z a : Ω) : TermsDominatedByEval w z (C a) := by
  intro j
  rcases j with _ | j
  · simp
  · simp

theorem termsDominatedByEval_C_mul {z : Ω} {g : Polynomial Ω} (a : Ω) (hg : TermsDominatedByEval w z g) : TermsDominatedByEval w z (C a * g) := by
  intro j
  rw [coeff_C_mul, eval_mul, eval_C, map_mul, map_mul, mul_assoc]
  exact mul_le_mul' le_rfl (hg j)

theorem termsDominatedByEval_X_sub_C_mul {z s : Ω} {g : Polynomial Ω} (hg : TermsDominatedByEval w z g) (hs : w z ≤ w (z - s)) :
    TermsDominatedByEval w z ((X - C s) * g) := by
  have hs' : w s ≤ w (z - s) := by
    calc w s = w (z - (z - s)) := by rw [sub_sub_cancel]
      _ ≤ w (z - s) := Valuation.map_sub_le _ hs le_rfl
  intro j
  rw [eval_mul, eval_sub, eval_X, eval_C, map_mul, sub_mul, coeff_sub, coeff_C_mul]
  rcases j with _ | j
  · rw [coeff_X_mul_zero, zero_sub, Valuation.map_neg, map_mul, pow_zero, mul_one]
    have := hg 0
    rw [pow_zero, mul_one] at this
    exact mul_le_mul' hs' this
  · rw [coeff_X_mul]
    calc w (g.coeff j - s * g.coeff (j + 1)) * w z ^ (j + 1)
        ≤ max (w (g.coeff j)) (w (s * g.coeff (j + 1))) * w z ^ (j + 1) :=
          mul_le_mul' (Valuation.map_sub _ _ _) le_rfl
      _ = max (w (g.coeff j) * w z ^ (j + 1)) (w (s * g.coeff (j + 1)) * w z ^ (j + 1)) :=
          max_mul_of_nonneg _ _ (by simp)
      _ ≤ w (z - s) * w (g.eval z) := by
          apply max_le
          · calc w (g.coeff j) * w z ^ (j + 1) = w z * (w (g.coeff j) * w z ^ j) := by ring
              _ ≤ w (z - s) * w (g.eval z) := mul_le_mul' hs (hg j)
          · rw [map_mul, mul_assoc]
            exact mul_le_mul' hs' (hg (j + 1))

theorem termsDominatedByEval_prod_X_sub_C (z : Ω) (m : Multiset Ω) (hm : ∀ s ∈ m, w z ≤ w (z - s)) :
    TermsDominatedByEval w z (m.map fun a => X - C a).prod := by
  induction m using Multiset.induction_on with
  | empty =>
    have := termsDominatedByEval_C w z 1
    simpa using this
  | cons s m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact termsDominatedByEval_X_sub_C_mul w (ih fun t ht => hm t (Multiset.mem_cons_of_mem ht))
      (hm s (Multiset.mem_cons_self _ _))

theorem termsDominatedByEval_of_roots [IsAlgClosed Ω] (z : Ω) (g : Polynomial Ω) (h : ∀ s ∈ g.roots, w z ≤ w (z - s)) :
    TermsDominatedByEval w z g := by
  have e := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := g) IsAlgClosed.card_roots_eq_natDegree
  rw [← e]
  exact termsDominatedByEval_C_mul w _ (termsDominatedByEval_prod_X_sub_C w z _ h)

theorem valuation_eval_le_of_forall_le (z : Ω) (g : Polynomial Ω) (j0 : ℕ)
    (h : ∀ j ∈ g.support, w (g.coeff j) * w z ^ j ≤ w (g.coeff j0) * w z ^ j0) :
    w (g.eval z) ≤ w (g.coeff j0) * w z ^ j0 := by
  rw [eval_eq_sum, Polynomial.sum_def]
  apply Valuation.map_sum_le
  intro j hj
  rw [map_mul, map_pow]
  exact h j hj

end

section
variable {Ω : Type u} [Field Ω]

theorem laurentMonomial_single {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → Ω) (o : ι) :
    laurentMonomial x (Pi.single o 1) = x o := by
  unfold laurentMonomial
  rw [Finset.prod_eq_single o]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ o) h

theorem laurentMonomial_sub {ι : Type} [Fintype ι] (x : ι → Ω) (hx : ∀ i, x i ≠ 0) (a b : ι → ℤ) :
    laurentMonomial x (a - b) = laurentMonomial x a / laurentMonomial x b := by
  unfold laurentMonomial
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.sub_apply, zpow_sub₀ (hx i)]

theorem laurentMonomial_option_elim {r : ℕ} (U : Ω) (x : Fin r → Ω) (b : Option (Fin r) → ℤ) :
    laurentMonomial (fun o => Option.elim o U x) b = U ^ b none * laurentMonomial x (fun i => b (some i)) := by
  unfold laurentMonomial
  rw [Fintype.prod_option]
  rfl

theorem laurentMonomial_zero {ι : Type} [Fintype ι] (x : ι → Ω) : laurentMonomial x 0 = 1 := by
  simp [laurentMonomial]

theorem valuation_laurentMonomial (w : Valuation Ω ℝ≥0) {ι : Type} [Fintype ι] (x : ι → Ω) (a : ι → ℤ) :
    w (laurentMonomial x a) = ∏ i, w (x i) ^ a i := by
  unfold laurentMonomial
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => map_zpow₀ w _ _

theorem laurentMonomial_mem {k : Type u} [Field k] [Algebra k Ω] (R : Subalgebra k Ω) {ι : Type} [Fintype ι]
    (x : ι → Ω) (hx : ∀ i, x i ∈ R) (a : ι → ℤ) (ha : ∀ i, 0 ≤ a i) : laurentMonomial x a ∈ R := by
  unfold laurentMonomial
  refine prod_mem fun i _ => ?_
  rw [← Int.toNat_of_nonneg (ha i), zpow_natCast]
  exact pow_mem (hx i) _

theorem zpow_mem_of_inv_mem {k : Type u} [Field k] [Algebra k Ω] (R : Subalgebra k Ω) {f : Ω} (hf : f ∈ R)
    (hf' : f⁻¹ ∈ R) (n : ℤ) : f ^ n ∈ R := by
  rcases n with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast]; exact pow_mem hf n
  · rw [zpow_negSucc, ← inv_pow]; exact pow_mem hf' _

end

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

theorem le_centerSubalgebra (B : Subalgebra k Ω) : B ≤ localizationAtCenterSubalgebra w B :=
  fun f hf => ⟨f, hf, 1, one_mem _, by simp, by simp⟩

theorem exists_mem_valuation_sub_le_of_potential_eq_zero (l : IntermediateField k Ω) (U : Ω) (ψ : Polynomial Ω) (hpot : potential w l U ψ = 0) :
    ∃ c ∈ l, (∀ τ ∈ ψ.roots, w (U - c) ≤ w (U - τ)) ∧ (c = 0 ∨ w (U - c) < w U) := by
  classical
  have h1 : ∀ τ ∈ ψ.roots, ∃ c ∈ l, w (U - c) ≤ w (U - τ) := by
    intro τ hτ
    unfold potential at hpot
    rw [Multiset.card_eq_zero, Multiset.filter_eq_nil] at hpot
    have := hpot τ hτ
    push Not at this
    exact this
  choose! f hf using h1
  obtain ⟨c1, hc1, hmin⟩ := (insert 0 (ψ.roots.toFinset.image f)).exists_min_image
    (fun c => w (U - c)) ⟨0, Finset.mem_insert_self _ _⟩
  have hc1l : c1 ∈ l := by
    rcases Finset.mem_insert.1 hc1 with rfl | h
    · exact zero_mem _
    · obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 h
      exact (hf τ (Multiset.mem_toFinset.1 hτ)).1
  have hb : ∀ τ ∈ ψ.roots, w (U - c1) ≤ w (U - τ) := fun τ hτ =>
    (hmin (f τ) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Multiset.mem_toFinset.2 hτ)))).trans
      (hf τ hτ).2
  by_cases hlt : w (U - c1) < w U
  · exact ⟨c1, hc1l, hb, Or.inr hlt⟩
  · refine ⟨0, zero_mem _, fun τ hτ => ?_, Or.inl rfl⟩
    rw [sub_zero]; exact (not_lt.1 hlt).trans (hb τ hτ)

theorem taylor_coeff_mem (l : IntermediateField k Ω) (ψ : Polynomial Ω) (hψ : CoeffsMem l ψ) {c : Ω}
    (hc : c ∈ l) (n : ℕ) : (taylor c ψ).coeff n ∈ l := by
  rw [taylor_coeff, eval_eq_sum_range]
  refine sum_mem fun i _ => mul_mem ?_ (pow_mem hc _)
  rw [hasseDeriv_coeff]
  exact mul_mem (_root_.natCast_mem _ _) (hψ _)

theorem isAffineModel_sup_adjoin (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) {l : IntermediateField k Ω} {A : Subalgebra k Ω}
    (hA : IsAffineModel w l A) {c : Ω} (hc : c ∈ l) (hc1 : w c ≤ 1) : IsAffineModel w l (A ⊔ Algebra.adjoin k {c}) := by
  obtain ⟨hfg, hle, hfrac⟩ := hA
  let V : Subalgebra k Ω :=
    { carrier := {f | w f ≤ 1}
      mul_mem' := fun {a b} (ha : w a ≤ 1) (hb : w b ≤ 1) =>
        show w (a * b) ≤ 1 by rw [map_mul]; exact mul_le_one' ha hb
      add_mem' := fun {a b} (ha : w a ≤ 1) (hb : w b ≤ 1) => Valuation.map_add_le _ ha hb
      algebraMap_mem' := fun r => by
        show w (algebraMap k Ω r) ≤ 1
        by_cases hr : r = 0
        · simp [hr]
        · exact (hw r hr).le }
  have hAl : ∀ g ∈ A, g ∈ l := fun g hg => (hfrac g).2 ⟨g, hg, 1, one_mem _, by simp⟩
  have hA'l : ∀ g ∈ A ⊔ Algebra.adjoin k {c}, g ∈ l := by
    intro g hg
    have : A ⊔ Algebra.adjoin k {c} ≤ l.toSubalgebra :=
      sup_le (fun g hg => hAl g hg) (Algebra.adjoin_le (Set.singleton_subset_iff.2 hc))
    exact this hg
  refine ⟨hfg.sup (by simpa using Subalgebra.fg_adjoin_finset ({c} : Finset Ω)), ?_, ?_⟩
  · have : A ⊔ Algebra.adjoin k {c} ≤ V :=
      sup_le (fun f hf => hle f hf) (Algebra.adjoin_le (Set.singleton_subset_iff.2 hc1))
    exact fun f hf => this hf
  · intro f
    constructor
    · intro hf
      obtain ⟨g, hg, h, hh, rfl⟩ := (hfrac f).1 hf
      exact ⟨g, le_sup_left (a := A) hg, h, le_sup_left (a := A) hh, rfl⟩
    · rintro ⟨g, hg, h, hh, rfl⟩
      exact div_mem (hA'l g hg) (hA'l h hh)

theorem transcendental_sub {l : IntermediateField k Ω} {U c : Ω} (hU : Transcendental l U) (hc : c ∈ l) :
    Transcendental l (U - c) := by
  intro h
  apply hU
  have : U = (U - c) + algebraMap l Ω ⟨c, hc⟩ := by simp
  rw [this]
  exact h.add (isAlgebraic_algebraMap _)

theorem sup_adjoin_sub_eq {l : IntermediateField k Ω} {U c : Ω} (hc : c ∈ l) : l ⊔ k⟮U - c⟯ = l ⊔ k⟮U⟯ := by
  apply le_antisymm
  · refine sup_le le_sup_left ?_
    rw [adjoin_simple_le_iff]
    exact sub_mem ((le_sup_right : k⟮U⟯ ≤ l ⊔ k⟮U⟯) (mem_adjoin_simple_self k U))
      ((le_sup_left : l ≤ l ⊔ k⟮U⟯) hc)
  · refine sup_le le_sup_left ?_
    rw [adjoin_simple_le_iff]
    have hmem : (U - c) + c ∈ l ⊔ k⟮U - c⟯ :=
      add_mem ((le_sup_right : k⟮U - c⟯ ≤ l ⊔ k⟮U - c⟯) (mem_adjoin_simple_self k (U - c)))
        ((le_sup_left : l ≤ l ⊔ k⟮U - c⟯) hc)
    simpa using hmem

end

end Desingularization.SemistableReduction.GoodCharts.DominatedTerms
