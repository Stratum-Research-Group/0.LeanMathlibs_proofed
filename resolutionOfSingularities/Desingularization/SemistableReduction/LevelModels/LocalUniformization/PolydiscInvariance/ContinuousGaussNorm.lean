import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussPointLocalStructure
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormsContinuousAlongGaussPoints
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

theorem mem_support_and_le_one_of_mem_adjoin {G : Set K} (hG : ∀ g ∈ G, g ∈ w.R ∧ w.v g ≤ 1) {x : K} (hx : x ∈ Algebra.adjoin vk.integer G) :
    x ∈ w.R ∧ w.v x ≤ 1 := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hG x hx
  | algebraMap c =>
    refine ⟨w.R.algebraMap_mem c, ?_⟩
    change w.v (algebraMap k K (c : k)) ≤ 1
    rcases w.triv with h | h
    · rw [h]; exact_mod_cast (Valuation.mem_integer_iff _ _).1 c.2
    · by_cases hc : (c : k) = 0
      · rw [hc, map_zero, (w.supp 0 w.R.zero_mem).2 (fun h => h.2.1 rfl)]; exact zero_le_one
      · rw [h _ hc]
  | add x y _ _ hx hy => exact ⟨w.R.add_mem hx.1 hy.1, (w.add _ hx.1 _ hy.1).trans (max_le hx.2 hy.2)⟩
  | mul x y _ _ hx hy =>
    refine ⟨w.R.mul_mem hx.1 hy.1, ?_⟩
    rw [w.mul _ hx.1 _ hy.1]
    exact mul_le_one₀ hx.2 (w.nonneg _) hy.2

end

def CoeffsMem (S : Subalgebra vk.integer K) {ι : Type} (P : MvPolynomial ι K) : Prop := ∀ d, P.coeff d ∈ S

section
variable {ι : Type} {S : Subalgebra vk.integer K}

theorem coeffsMem_add {P Q : MvPolynomial ι K} (hP : CoeffsMem S P) (hQ : CoeffsMem S Q) : CoeffsMem S (P + Q) :=
  fun d => by rw [MvPolynomial.coeff_add_apply]; exact S.add_mem (hP d) (hQ d)

theorem coeffsMem_mul {P Q : MvPolynomial ι K} (hP : CoeffsMem S P) (hQ : CoeffsMem S Q) : CoeffsMem S (P * Q) := fun d => by
  classical
  rw [MvPolynomial.coeff_mul]
  exact S.sum_mem fun x _ => S.mul_mem (hP _) (hQ _)

theorem coeffsMem_C {f : K} (hf : f ∈ S) : CoeffsMem S (MvPolynomial.C f : MvPolynomial ι K) := fun d => by
  classical
  rw [MvPolynomial.coeff_C]
  split_ifs
  · exact hf
  · exact S.zero_mem

theorem coeffsMem_X (a : ι) : CoeffsMem S (MvPolynomial.X a : MvPolynomial ι K) := fun d => by
  classical
  rw [MvPolynomial.coeff_X']
  split_ifs
  · exact S.one_mem
  · exact S.zero_mem

variable (i : K →ₐ[k] K') (v : ι → K')

theorem eval₂_mem_adjoin_of_coeffsMem {P : MvPolynomial ι K} (hP : CoeffsMem S P) :
    MvPolynomial.eval₂ (i : K →+* K') v P ∈ Algebra.adjoin vk.integer (i '' (S : Set K) ∪ Set.range v) := by
  rw [MvPolynomial.eval₂_eq]
  refine Subalgebra.sum_mem _ fun d _ => Subalgebra.mul_mem _ ?_
    (Subalgebra.prod_mem _ fun a _ => Subalgebra.pow_mem _ ?_ _)
  · exact Algebra.subset_adjoin (Or.inl ⟨_, hP d, rfl⟩)
  · exact Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)

theorem exists_coeffsMem_eval₂_eq_of_mem_adjoin {x : K'} (hx : x ∈ Algebra.adjoin vk.integer (i '' (S : Set K) ∪ Set.range v)) :
    ∃ P : MvPolynomial ι K, CoeffsMem S P ∧ MvPolynomial.eval₂ (i : K →+* K') v P = x := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨f, hf, rfl⟩ | ⟨a, rfl⟩
    · exact ⟨MvPolynomial.C f, coeffsMem_C hf, by simp⟩
    · exact ⟨MvPolynomial.X a, coeffsMem_X a, by simp⟩
  | algebraMap c =>
    exact ⟨MvPolynomial.C (algebraMap k K c), coeffsMem_C (S.algebraMap_mem c), by rw [MvPolynomial.eval₂_C]; exact i.commutes _⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    exact ⟨P + Q, coeffsMem_add hP hQ, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    exact ⟨P * Q, coeffsMem_mul hP hQ, by simp⟩

end

section
variable {ι : Type} (c : ι → ℝ)

theorem radiusPow_nonneg (hc : ∀ a, 0 ≤ c a) (d : ι →₀ ℕ) : 0 ≤ radiusPow c d := by
  unfold radiusPow Finsupp.prod
  exact Finset.prod_nonneg fun a _ => pow_nonneg (hc a) _

theorem radiusPow_pos (hc : ∀ a, 0 < c a) (d : ι →₀ ℕ) : 0 < radiusPow c d := by
  unfold radiusPow Finsupp.prod
  exact Finset.prod_pos fun a _ => pow_pos (hc a) _

variable (w : SeminormPoint vk K)

noncomputable def gaussNorm (P : MvPolynomial ι K) : ℝ := P.support.fold max 0 fun d => w.v (P.coeff d) * radiusPow c d

theorem coeff_eq_zero_of_not_mem_support {P : MvPolynomial ι K} {d : ι →₀ ℕ} (hd : d ∉ P.support) : P.coeff d = 0 := by
  by_contra h
  exact hd (MvPolynomial.mem_support_iff.mpr h)

theorem gaussNorm_le_iff (P : MvPolynomial ι K) {t : ℝ} : gaussNorm c w P ≤ t ↔ 0 ≤ t ∧ ∀ d, w.v (P.coeff d) * radiusPow c d ≤ t := by
  unfold gaussNorm
  rw [Finset.fold_max_le]
  refine and_congr_right fun ht => ⟨fun h d => ?_, fun h d _ => h d⟩
  by_cases hd : d ∈ P.support
  · exact h d hd
  · rw [coeff_eq_zero_of_not_mem_support hd, toFun_zero, zero_mul]; exact ht

theorem gaussNorm_nonneg (P : MvPolynomial ι K) : 0 ≤ gaussNorm c w P := by
  unfold gaussNorm
  rw [Finset.le_fold_max]
  exact Or.inl le_rfl

theorem toFun_coeff_mul_radiusPow_le_gaussNorm (P : MvPolynomial ι K) (d : ι →₀ ℕ) : w.v (P.coeff d) * radiusPow c d ≤ gaussNorm c w P :=
  ((gaussNorm_le_iff c w P).1 le_rfl).2 d

theorem gaussNorm_ne_zero_iff (hc : ∀ a, 0 < c a) (P : MvPolynomial ι K) :
    gaussNorm c w P ≠ 0 ↔ ∃ d, w.v (P.coeff d) ≠ 0 := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    exact h (le_antisymm ((gaussNorm_le_iff c w P).2 ⟨le_rfl, fun d => by rw [hn d, zero_mul]⟩) (gaussNorm_nonneg c w P))
  · rintro ⟨d, hd⟩ h0
    have h1 := toFun_coeff_mul_radiusPow_le_gaussNorm c w P d
    rw [h0] at h1
    have h2 : 0 < w.v (P.coeff d) * radiusPow c d :=
      mul_pos (lt_of_le_of_ne (w.nonneg _) (Ne.symm hd)) (radiusPow_pos c hc d)
    linarith

end

section
variable {ι : Type}

theorem continuous_radiusPow (d : ι →₀ ℕ) : Continuous fun c : ι → ℝ => radiusPow c d := by
  unfold radiusPow Finsupp.prod
  exact continuous_finsetProd _ fun a _ => (continuous_apply a).pow _

theorem continuousOn_finset_fold_max {α β : Type*} [TopologicalSpace β] (s : Finset α) (f : α → β → ℝ) (b : ℝ) {T : Set β}
    (hf : ∀ a ∈ s, ContinuousOn (f a) T) : ContinuousOn (fun c => s.fold max b fun a => f a c) T := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp only [Finset.fold_insert ha]
    exact ContinuousOn.sup (hf a (Finset.mem_insert_self a s)) (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

theorem continuous_gaussNorm (w : SeminormPoint vk K) (P : MvPolynomial ι K) : Continuous fun c : ι → ℝ => gaussNorm c w P := by
  unfold gaussNorm
  have := continuousOn_finset_fold_max (T := Set.univ) P.support (fun d c => w.v (P.coeff d) * radiusPow c d) 0
    (fun d _ => (continuous_const.mul (continuous_radiusPow d)).continuousOn)
  exact continuousOn_univ.mp this

end

section
variable {ι : Type} {i : K →ₐ[k] K'} {v : ι → K'} {c : ι → ℝ} {η : SeminormPoint vk K} {η' : SeminormPoint vk K'}

theorem eval₂_mem_support_and_toFun_eq_gaussNorm (hG : IsGaussExtension i v c η η') {P : MvPolynomial ι K} (hP : CoeffsMem η.R P) :
    MvPolynomial.eval₂ (i : K →+* K') v P ∈ η'.R ∧
      η'.v (MvPolynomial.eval₂ (i : K →+* K') v P) = gaussNorm c η P := by
  obtain ⟨⟨hR, hv⟩, hL, hc, hlow⟩ := hG
  have hmem : MvPolynomial.eval₂ (i : K →+* K') v P ∈ η'.R := hL.1 (eval₂_mem_adjoin_of_coeffsMem i v hP)
  refine ⟨hmem, le_antisymm ?_ ((gaussNorm_le_iff c η P).2 ⟨η'.nonneg _, hlow P hP⟩)⟩
  have hva : ∀ a, v a ∈ η'.R := fun a => hL.1 (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩))
  rw [MvPolynomial.eval₂_eq]
  refine (sum_mem_support_and_toFun_sum_le η' _ _ (gaussNorm_nonneg c η P) fun d _ => ?_).2
  have hpr := prod_mem_support_and_toFun_prod η' d.support (fun a => v a ^ d a) (fun a _ => η'.R.pow_mem (hva a) _)
  have hi : (i : K →+* K') (P.coeff d) ∈ η'.R := by
    have := hP d
    rw [hR] at this
    exact this
  have hvi : η'.v ((i : K →+* K') (P.coeff d)) = η.v (P.coeff d) := (hv _).symm
  refine ⟨η'.R.mul_mem hi hpr.1, ?_⟩
  rw [η'.mul _ hi _ hpr.1, hpr.2, hvi]
  refine le_trans (le_of_eq ?_) (toFun_coeff_mul_radiusPow_le_gaussNorm c η P d)
  congr 1
  unfold radiusPow Finsupp.prod
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [toFun_pow η' (hva a), hc]

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormsContinuousAlongGaussPoints
