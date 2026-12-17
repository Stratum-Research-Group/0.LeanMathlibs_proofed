import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussExtensionsAndInvariantCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
universe rbu
private theorem Desingularization.SemistableReduction.toFun_algebraMap_of_mem_integer_le_one {k K : Type rbu} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]
    (w : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint vk K) (c : vk.integer) : w.v (algebraMap k K (c : k)) ≤ 1 := by
  rcases w.triv with h | h
  · rw [h]; exact_mod_cast (Valuation.mem_integer_iff _ _).mp c.2
  · by_cases h0 : (c : k) = 0
    · rw [h0, map_zero]
      have h1 := w.mul 0 w.R.zero_mem 0 w.R.zero_mem
      rw [mul_zero] at h1
      nlinarith [w.nonneg 0]
    · exact (h _ h0).le

noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussExtensionProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

section
variable (w : SeminormPoint vk K)

theorem toFun_zero : w.v 0 = 0 := (w.supp 0 w.R.zero_mem).2 (fun h => h.2.1 rfl)

theorem isUnitIn_of_toFun_ne_zero {x : K} (hx : x ∈ w.R) (h : w.v x ≠ 0) : IsUnitIn w.R x := by
  by_contra hc
  exact h ((w.supp x hx).2 hc)

theorem toFun_ne_zero_of_isUnitIn {x : K} (hx : IsUnitIn w.R x) : w.v x ≠ 0 := fun h => ((w.supp x hx.1).1 h) hx

theorem toFun_neg_one : w.v (-1) = 1 := by
  have h1 := w.mul (-1) (w.R.neg_mem w.R.one_mem) (-1) (w.R.neg_mem w.R.one_mem)
  rw [neg_one_mul, neg_neg, w.one] at h1
  rcases mul_self_eq_one_iff.mp h1.symm with h | h
  · exact h
  · linarith [w.nonneg (-1)]

theorem toFun_neg {x : K} (hx : x ∈ w.R) : w.v (-x) = w.v x := by
  rw [← neg_one_mul, w.mul _ (w.R.neg_mem w.R.one_mem) _ hx, toFun_neg_one, one_mul]

theorem toFun_sub_le_max {x y : K} (hx : x ∈ w.R) (hy : y ∈ w.R) : w.v (x - y) ≤ max (w.v x) (w.v y) := by
  rw [sub_eq_add_neg]
  have := w.add x hx (-y) (w.R.neg_mem hy)
  rwa [toFun_neg w hy] at this

theorem sum_mem_support_and_toFun_sum_le {α : Type*} (s : Finset α) (f : α → K) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ j ∈ s, f j ∈ w.R ∧ w.v (f j) ≤ t) : (∑ j ∈ s, f j) ∈ w.R ∧ w.v (∑ j ∈ s, f j) ≤ t := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact ⟨w.R.zero_mem, by rw [toFun_zero]; exact ht⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    exact ⟨w.R.add_mem h1.1 h2.1, (w.add _ h1.1 _ h2.1).trans (max_le h1.2 h2.2)⟩

theorem prod_mem_support_and_toFun_prod {α : Type*} (s : Finset α) (f : α → K) (h : ∀ j ∈ s, f j ∈ w.R) :
    (∏ j ∈ s, f j) ∈ w.R ∧ w.v (∏ j ∈ s, f j) = ∏ j ∈ s, w.v (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact ⟨w.R.one_mem, w.one⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    exact ⟨w.R.mul_mem h1 h2.1, by rw [w.mul _ h1 _ h2.1, h2.2]⟩

theorem toFun_pow {x : K} (hx : x ∈ w.R) (n : ℕ) : w.v (x ^ n) = w.v x ^ n := by
  have := (prod_mem_support_and_toFun_prod w (Finset.range n) (fun _ => x) (fun _ _ => hx)).2
  simpa using this

theorem mem_support_and_toFun_le_one_of_mem_bot {x : K} (hx : x ∈ (⊥ : Subalgebra vk.integer K)) : x ∈ w.R ∧ w.v x ≤ 1 := by
  obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp hx
  exact ⟨w.R.algebraMap_mem c, (Desingularization.SemistableReduction.toFun_algebraMap_of_mem_integer_le_one w c)⟩

end

def CoeffsIn (S : Subalgebra vk.integer K) {ι : Type} (P : MvPolynomial ι K) : Prop := ∀ d, P.coeff d ∈ S

section
variable {ι : Type} {S : Subalgebra vk.integer K}

theorem coeffsIn_add {P Q : MvPolynomial ι K} (hP : CoeffsIn S P) (hQ : CoeffsIn S Q) : CoeffsIn S (P + Q) :=
  fun d => by rw [MvPolynomial.coeff_add_apply]; exact S.add_mem (hP d) (hQ d)

theorem coeffsIn_mul {P Q : MvPolynomial ι K} (hP : CoeffsIn S P) (hQ : CoeffsIn S Q) : CoeffsIn S (P * Q) := fun d => by
  classical
  rw [MvPolynomial.coeff_mul]
  exact S.sum_mem fun x _ => S.mul_mem (hP _) (hQ _)

theorem coeffsIn_C {f : K} (hf : f ∈ S) : CoeffsIn S (MvPolynomial.C f : MvPolynomial ι K) := fun d => by
  classical
  rw [MvPolynomial.coeff_C]
  split_ifs
  · exact hf
  · exact S.zero_mem

theorem coeffsIn_X (a : ι) : CoeffsIn S (MvPolynomial.X a : MvPolynomial ι K) := fun d => by
  classical
  rw [MvPolynomial.coeff_X']
  split_ifs
  · exact S.one_mem
  · exact S.zero_mem

variable (i : K →ₐ[k] K') (v : ι → K')

theorem eval₂_mem_adjoin_of_coeffsIn {P : MvPolynomial ι K} (hP : CoeffsIn S P) :
    MvPolynomial.eval₂ (i : K →+* K') v P ∈ Algebra.adjoin vk.integer (i '' (S : Set K) ∪ Set.range v) := by
  rw [MvPolynomial.eval₂_eq]
  refine Subalgebra.sum_mem _ fun d _ => Subalgebra.mul_mem _ ?_
    (Subalgebra.prod_mem _ fun a _ => Subalgebra.pow_mem _ ?_ _)
  · exact Algebra.subset_adjoin (Or.inl ⟨_, hP d, rfl⟩)
  · exact Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)

theorem exists_coeffsIn_eval₂_eq_of_mem_adjoin {x : K'} (hx : x ∈ Algebra.adjoin vk.integer (i '' (S : Set K) ∪ Set.range v)) :
    ∃ P : MvPolynomial ι K, CoeffsIn S P ∧ MvPolynomial.eval₂ (i : K →+* K') v P = x := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨f, hf, rfl⟩ | ⟨a, rfl⟩
    · exact ⟨MvPolynomial.C f, coeffsIn_C hf, by simp⟩
    · exact ⟨MvPolynomial.X a, coeffsIn_X a, by simp⟩
  | algebraMap c =>
    exact ⟨MvPolynomial.C (algebraMap vk.integer K c), coeffsIn_C (S.algebraMap_mem c), by
      rw [MvPolynomial.eval₂_C]; exact (i.restrictScalars vk.integer).commutes c⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    exact ⟨P + Q, coeffsIn_add hP hQ, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    exact ⟨P * Q, coeffsIn_mul hP hQ, by simp⟩

theorem eval₂Hom_injective_of_isPurelyTranscendentalBy (hV : IsPurelyTranscendentalBy i v) : Function.Injective (MvPolynomial.eval₂Hom (i : K →+* K') v) := by
  let g : K →+* i.fieldRange :=
    { toFun := fun f => ⟨i f, (AlgHom.mem_fieldRange).2 ⟨f, rfl⟩⟩
      map_one' := Subtype.ext (map_one i)
      map_mul' := fun a b => Subtype.ext (map_mul i a b)
      map_zero' := Subtype.ext (map_zero i)
      map_add' := fun a b => Subtype.ext (map_add i a b) }
  have hg : Function.Injective g := fun a b h => i.toRingHom.injective (congrArg Subtype.val h)
  rw [injective_iff_map_eq_zero]
  intro P hP
  have h1 : MvPolynomial.aeval v (MvPolynomial.map g P) = 0 := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    exact hP
  have h2 := hV.1.eq_zero_of_aeval_eq_zero _ h1
  exact MvPolynomial.map_injective g hg (by rw [h2, map_zero])

theorem exists_eq_eval₂_div_eval₂ (hV : IsPurelyTranscendentalBy i v) (x : K') : ∃ P Q : MvPolynomial ι K, Q ≠ 0 ∧
    x = MvPolynomial.eval₂ (i : K →+* K') v P / MvPolynomial.eval₂ (i : K →+* K') v Q := by
  have hx : x ∈ IntermediateField.adjoin k (Set.range i ∪ Set.range v) := by rw [hV.2]; trivial
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hx
  have key : ∀ r ∈ Algebra.adjoin k (Set.range i ∪ Set.range v),
      ∃ P : MvPolynomial ι K, MvPolynomial.eval₂ (i : K →+* K') v P = r := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨f, rfl⟩ | ⟨a, rfl⟩
      · exact ⟨MvPolynomial.C f, by simp⟩
      · exact ⟨MvPolynomial.X a, by simp⟩
    | algebraMap c => exact ⟨MvPolynomial.C (algebraMap k K c), by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨P, rfl⟩ := hx
      obtain ⟨Q, rfl⟩ := hy
      exact ⟨P + Q, by simp⟩
    | mul x y _ _ hx hy =>
      obtain ⟨P, rfl⟩ := hx
      obtain ⟨Q, rfl⟩ := hy
      exact ⟨P * Q, by simp⟩
  obtain ⟨P, rfl⟩ := key r hr
  obtain ⟨Q, rfl⟩ := key s hs
  by_cases hQ : Q = 0
  · refine ⟨0, 1, one_ne_zero, ?_⟩
    simp [hQ]
  · exact ⟨P, Q, hQ, rfl⟩

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussExtensionProperties
