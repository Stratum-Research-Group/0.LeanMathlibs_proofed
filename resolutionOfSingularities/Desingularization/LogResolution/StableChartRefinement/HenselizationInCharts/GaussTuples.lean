import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.StableToricRefinement
open IntermediateField
open scoped NNReal
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts Desingularization.LogResolution.ThickLocalUniformization.henselValues Desingularization.LogResolution.FFiniteRings.SharpClosureProperties
open Desingularization.LogResolution.PushedBall (normValuation adjoinTuple IsGaussTuple)

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
open Polynomial

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} {K : IntermediateField k Ω}

def evalTuple (K : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) (P : MvPolynomial (Fin N) K) : Ω := MvPolynomial.eval₂ (K.val : K →+* Ω) a P

theorem exists_eq_evalTuple_div_of_mem_sup_adjoin {N : ℕ} {a : Fin N → Ω} {ψ : Ω} (hψ : ψ ∈ K ⊔ adjoin k (Set.range a)) : ∃ P Q : MvPolynomial (Fin N) K, ψ = evalTuple K a P / evalTuple K a Q := by
  let T : Subalgebra k Ω := ((MvPolynomial.aeval a : MvPolynomial (Fin N) K →ₐ[K] Ω).range).restrictScalars k
  have hT : ∀ x ∈ T, ∃ P : MvPolynomial (Fin N) K, x = evalTuple K a P := by
    rintro x ⟨P, rfl⟩
    exact ⟨P, by show MvPolynomial.aeval a P = _; rw [MvPolynomial.aeval_def]; rfl⟩
  have hle : K ⊔ adjoin k (Set.range a) ≤ IntermediateField.adjoin k (T : Set Ω) := by
    refine sup_le (fun x hx => subset_adjoin k _ ?_) ((IntermediateField.adjoin_le_iff).2 ?_)
    · exact ⟨MvPolynomial.C ⟨x, hx⟩, by simp⟩
    · rintro _ ⟨i, rfl⟩
      exact subset_adjoin k _ ⟨MvPolynomial.X i, by simp⟩
  obtain ⟨g, hg, h, hh, rfl⟩ := AdjoinFractions.mem_adjoin_iff_exists_div.1 (hle hψ)
  obtain ⟨P, rfl⟩ := hT g hg
  obtain ⟨Q, rfl⟩ := hT h hh
  exact ⟨P, Q, rfl⟩

theorem evalTuple_le_of_coeff_le {m : ℕ} {b : Fin m → Ω} (hb : ∀ i, w (b i) = 1) (p : MvPolynomial (Fin m) K) (M : ℝ≥0)
    (h : ∀ d, w ((p.coeff d : K) : Ω) ≤ M) : w (evalTuple K b p) ≤ M := by
  rw [evalTuple, MvPolynomial.eval₂_eq]
  refine Valuation.map_sum_le _ fun d _ => ?_
  rw [map_mul, map_prod]
  simp only [map_pow, hb, one_pow, Finset.prod_const_one, mul_one]
  exact h d

theorem finSuccEquiv_rename_succ {R : Type u} [CommRing R] {n : ℕ} (p : MvPolynomial (Fin n) R) :
    MvPolynomial.finSuccEquiv R n (MvPolynomial.rename Fin.succ p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.finSuccEquiv_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, MvPolynomial.rename_X, hp, MvPolynomial.finSuccEquiv_X_succ]

theorem isGaussTuple_tail {N : ℕ} {a : Fin (N + 1) → Ω} (hG : Desingularization.LogResolution.PushedBall.IsGaussTuple w K.val a 1) :
    Desingularization.LogResolution.PushedBall.IsGaussTuple w K.val (Fin.tail a) 1 := by
  refine ⟨fun i => hG.1 i.succ, fun p d => ?_⟩
  have h := hG.2 (MvPolynomial.rename Fin.succ p) (d.mapDomain Fin.succ)
  rw [MvPolynomial.coeff_rename_mapDomain _ (Fin.succ_injective _), MvPolynomial.eval₂_rename] at h
  simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one] at h ⊢
  exact h

theorem isGaussVariable_zero_of_isGaussTuple {N : ℕ} {a : Fin (N + 1) → Ω} (hG : Desingularization.LogResolution.PushedBall.IsGaussTuple w K.val a 1) :
    IsGaussVariable w (K ⊔ adjoin k (Set.range (Fin.tail a))) (a 0) := by
  classical
  have ha0 : w (a 0) = 1 := hG.1 0
  have hta : ∀ i, w (Fin.tail a i) = 1 := fun i => hG.1 i.succ
  refine ⟨fun h => by rw [h, map_zero] at ha0; exact zero_ne_one ha0, fun G hGK i => ?_⟩
  rw [ha0, one_pow, mul_one]
  have key : ∀ j, ∃ P Q : MvPolynomial (Fin N) K, evalTuple K (Fin.tail a) Q ≠ 0 ∧
      G.coeff j = evalTuple K (Fin.tail a) P / evalTuple K (Fin.tail a) Q := by
    intro j
    obtain ⟨P, Q, hPQ⟩ := exists_eq_evalTuple_div_of_mem_sup_adjoin (hGK j)
    by_cases hQ : evalTuple K (Fin.tail a) Q = 0
    · refine ⟨0, 1, by simp [evalTuple], ?_⟩
      rw [hPQ, hQ, div_zero]; simp [evalTuple]
    · exact ⟨P, Q, hQ, hPQ⟩
  choose P Q hQ hPQ using key
  set d := G.natDegree
  by_cases hid : d < i
  · rw [G.coeff_eq_zero_of_natDegree_lt hid, map_zero]; exact bot_le
  push Not at hid
  set T := Finset.range (d + 1) with hT
  have hiT : i ∈ T := Finset.mem_range.2 (Nat.lt_succ_of_le hid)
  set evt := evalTuple K (Fin.tail a) with hevt
  have evt_mul : ∀ p q, evt (p * q) = evt p * evt q := fun p q => by simp [evt, evalTuple]
  have evt_prod : ∀ (s : Finset ℕ) (f : ℕ → MvPolynomial (Fin N) K), evt (∏ j ∈ s, f j) = ∏ j ∈ s, evt (f j) :=
    fun s f => by simp [evt, evalTuple, MvPolynomial.eval₂_prod]
  let Qt := ∏ j ∈ T, Q j
  let Pt : ℕ → MvPolynomial (Fin N) K := fun j => P j * ∏ l ∈ T.erase j, Q l
  have hQt : evt Qt ≠ 0 := by rw [evt_prod]; exact Finset.prod_ne_zero_iff.2 fun j _ => hQ j
  have hcoef : ∀ j ∈ T, G.coeff j * evt Qt = evt (Pt j) := by
    intro j hj
    have hQj := hQ j
    show G.coeff j * evt (∏ l ∈ T, Q l) = evt (P j * ∏ l ∈ T.erase j, Q l)
    rw [evt_mul, evt_prod, evt_prod, ← Finset.mul_prod_erase T (fun l => evt (Q l)) hj, hPQ j]
    field_simp
  let F : MvPolynomial (Fin (N + 1)) K := ∑ j ∈ T, MvPolynomial.rename Fin.succ (Pt j) * MvPolynomial.X 0 ^ j
  have hFev : evalTuple K a F = evt Qt * G.eval (a 0) := by
    rw [eval_eq_sum_range, Finset.mul_sum]
    simp only [F, evalTuple, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_rename,
      MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X]
    refine Finset.sum_congr rfl fun j hj => ?_
    change evt (Pt j) * a 0 ^ j = evt Qt * (G.coeff j * a 0 ^ j)
    rw [← hcoef j hj]; ring
  have hFc : ∀ m : Fin N →₀ ℕ, F.coeff (m.cons i) = (Pt i).coeff m := by
    intro m
    rw [← MvPolynomial.finSuccEquiv_coeff_coeff]
    simp only [F, map_sum, map_mul, map_pow, finSuccEquiv_rename_succ, MvPolynomial.finSuccEquiv_X_zero,
      Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i (fun j _ hji => if_neg (Ne.symm hji)) (fun h => absurd hiT h), if_pos rfl]
  have hP : w (evt (Pt i)) ≤ w (evalTuple K a F) := by
    refine evalTuple_le_of_coeff_le hta _ _ fun m => ?_
    have := hG.2 F (m.cons i)
    simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one] at this
    rw [← hFc]; exact this
  have hw0 : w (evt Qt) ≠ 0 := (map_ne_zero w).2 hQt
  have h1 : w (G.coeff i) * w (evt Qt) ≤ w (G.eval (a 0)) * w (evt Qt) := by
    rw [← map_mul, hcoef i hiT, ← map_mul, mul_comm, ← hFev]; exact hP
  exact le_of_mul_le_mul_right h1 (pos_iff_ne_zero.2 hw0)

theorem range_append {N M : ℕ} (a : Fin N → Ω) (c : Fin M → Ω) :
    Set.range (Fin.append a c) = Set.range a ∪ Set.range c := by
  ext x; constructor
  · rintro ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left j => left; exact ⟨j, (Fin.append_left a c j).symm⟩
    | right j => right; exact ⟨j, (Fin.append_right a c j).symm⟩
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Fin.castAdd M j, Fin.append_left a c j⟩
    · exact ⟨Fin.natAdd N j, Fin.append_right a c j⟩

theorem range_snoc {n : ℕ} (v : Fin n → Ω) (l : Ω) :
    Set.range (Fin.snoc v l : Fin (n + 1) → Ω) = insert l (Set.range v) := by
  rw [Fin.snoc_eq_cons_rotate]
  rw [show (fun i => (Fin.cons l v : Fin (n + 1) → Ω) (finRotate _ i)) =
    (Fin.cons l v : Fin (n + 1) → Ω) ∘ (finRotate (n + 1)) from rfl,
    (finRotate (n + 1)).surjective.range_comp, Fin.range_cons]

theorem isGaussTuple_comp_equiv {n : ℕ} {u : Fin n → Ω} (hG : Desingularization.LogResolution.PushedBall.IsGaussTuple w K.val u 1) (e : Fin n ≃ Fin n) :
    Desingularization.LogResolution.PushedBall.IsGaussTuple w K.val (u ∘ e) 1 := by
  refine ⟨fun i => hG.1 (e i), fun p d => ?_⟩
  have h := hG.2 (MvPolynomial.rename e p) (d.mapDomain e)
  rw [MvPolynomial.coeff_rename_mapDomain _ e.injective, MvPolynomial.eval₂_rename] at h
  simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one] at h ⊢
  exact h

theorem isGaussTuple_isGaussVariable_of_snoc {n : ℕ} {v : Fin n → Ω} {l : Ω} (hG : Desingularization.LogResolution.PushedBall.IsGaussTuple w K.val (Fin.snoc v l : Fin (n + 1) → Ω) 1) :
    Desingularization.LogResolution.PushedBall.IsGaussTuple w K.val v 1 ∧ IsGaussVariable w (K ⊔ adjoin k (Set.range v)) l ∧ w l = 1 := by
  have hc : (Fin.snoc v l : Fin (n + 1) → Ω) ∘ (finRotate (n + 1)).symm = (Fin.cons l v : Fin (n + 1) → Ω) := by
    funext i
    have := congrFun (Fin.snoc_eq_cons_rotate v l) ((finRotate (n + 1)).symm i)
    rw [Function.comp_apply, this, Equiv.apply_symm_apply]
  have h' := isGaussTuple_comp_equiv hG (finRotate (n + 1)).symm
  rw [hc] at h'
  refine ⟨?_, ?_, ?_⟩
  · have := isGaussTuple_tail h'; rwa [Fin.tail_cons] at this
  · have := isGaussVariable_zero_of_isGaussTuple h'; rwa [Fin.tail_cons, Fin.cons_zero] at this
  · have := h'.1 0; rwa [Fin.cons_zero] at this

theorem sup_adjoin_insert (R₀ : Subalgebra k Ω) (S : Set Ω) (l : Ω) :
    R₀ ⊔ Algebra.adjoin k (insert l S) = R₀ ⊔ Algebra.adjoin k S ⊔ Algebra.adjoin k {l} := by
  apply le_antisymm
  · refine sup_le (le_sup_left.trans le_sup_left) (Algebra.adjoin_le ?_)
    rintro x (rfl | hx)
    · exact (le_sup_right : Algebra.adjoin k {x} ≤ _) (Algebra.subset_adjoin rfl)
    · exact (le_sup_left : R₀ ⊔ Algebra.adjoin k S ≤ _)
        ((le_sup_right : Algebra.adjoin k S ≤ R₀ ⊔ _) (Algebra.subset_adjoin hx))
  · refine sup_le (sup_le le_sup_left ((Algebra.adjoin_mono (Set.subset_insert l S)).trans le_sup_right))
      ((Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert l S))).trans le_sup_right)

theorem range_aeval_infinite_and_pairwise_sub_eq_one {ω : Ω} (hω : ∀ g : Polynomial k, g ≠ 0 → w (aeval ω g) = 1) :
    (Set.range fun g : Polynomial k => aeval ω g).Infinite ∧
    (∀ s ∈ Set.range (fun g : Polynomial k => aeval ω g), w s ≤ 1) ∧
    ∀ s ∈ Set.range (fun g : Polynomial k => aeval ω g), ∀ s' ∈ Set.range (fun g : Polynomial k => aeval ω g),
      s ≠ s' → w (s - s') = 1 := by
  refine ⟨Set.infinite_range_of_injective fun g g' h => ?_, ?_, ?_⟩
  · by_contra hne
    have h1 := hω (g - g') (sub_ne_zero.2 hne)
    rw [map_sub, h, sub_self, map_zero] at h1; exact zero_ne_one h1
  · rintro _ ⟨g, rfl⟩
    by_cases hg : g = 0
    · simp [hg]
    · exact (hω g hg).le
  · rintro _ ⟨g, rfl⟩ _ ⟨g', rfl⟩ hne
    rw [← map_sub]
    exact hω _ (sub_ne_zero.2 fun h => hne (by rw [h]))

end

end Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
