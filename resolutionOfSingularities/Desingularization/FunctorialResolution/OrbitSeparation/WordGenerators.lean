import Desingularization.FunctorialResolution.OrbitSeparation.LocalizedQuotientPoints
universe u

namespace Desingularization.FunctorialResolution.OrbitSeparation

open Desingularization.FunctorialResolution.GroupoidSmoothness TensorProduct

noncomputable section

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] {r : ℕ}

lemma isNoetherianRing_pairCoordinateRing [Algebra.FiniteType k R] : IsNoetherianRing (FrameGroupoidRing k R r) := by
  haveI : Algebra.FiniteType R (R ⊗[k] R) := Algebra.FiniteType.baseChange (R := k) (A := R) R
  haveI : Algebra.FiniteType k (R ⊗[k] R) := Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  haveI : IsNoetherianRing (R ⊗[k] R) := Algebra.FiniteType.isNoetherianRing k _
  exact IsLocalization.isNoetherianRing (Submonoid.powers (genericMatrixPolynomial k R r).det) _ inferInstance

def monomialTerm (t : R × R × List (Fin r × Fin r)) : FrameGroupoidRing k R r :=
  sourceMap k R r t.1 * targetMap k R r t.2.1 * (t.2.2.map fun ij => _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.genericMatrix k R r ij.1 ij.2).prod

private lemma algebraMap_C_tmul_eq_source_mul_target (a b : R) :
    algebraMap (MvPolynomial (Fin r × Fin r) (R ⊗[k] R)) (FrameGroupoidRing k R r) (MvPolynomial.C (a ⊗ₜ[k] b)) =
      sourceMap k R r a * targetMap k R r b := by
  change _ = algebraMap (MvPolynomial (Fin r × Fin r) (R ⊗[k] R)) (FrameGroupoidRing k R r) (MvPolynomial.C (a ⊗ₜ[k] (1 : R))) *
    algebraMap (MvPolynomial (Fin r × Fin r) (R ⊗[k] R)) (FrameGroupoidRing k R r) (MvPolynomial.C ((1 : R) ⊗ₜ[k] b))
  rw [← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

lemma exists_eq_sum_monomialTerms (p : MvPolynomial (Fin r × Fin r) (R ⊗[k] R)) :
    ∃ L : List (R × R × List (Fin r × Fin r)),
      algebraMap _ (FrameGroupoidRing k R r) p = (L.map (monomialTerm (k := k))).sum := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    induction c using TensorProduct.induction_on with
    | zero => exact ⟨[], by simp⟩
    | tmul a b =>
      refine ⟨[(a, b, [])], ?_⟩
      simp [monomialTerm, algebraMap_C_tmul_eq_source_mul_target]
    | add x y hx hy =>
      obtain ⟨L₁, h₁⟩ := hx
      obtain ⟨L₂, h₂⟩ := hy
      exact ⟨L₁ ++ L₂, by rw [MvPolynomial.C_add, map_add, h₁, h₂, List.map_append, List.sum_append]⟩
  | add p q hp hq =>
    obtain ⟨L₁, h₁⟩ := hp
    obtain ⟨L₂, h₂⟩ := hq
    exact ⟨L₁ ++ L₂, by rw [map_add, h₁, h₂, List.map_append, List.sum_append]⟩
  | mul_X p ij hp =>
    obtain ⟨L, hL⟩ := hp
    refine ⟨L.map fun t => (t.1, t.2.1, t.2.2 ++ [ij]), ?_⟩
    rw [map_mul, hL, ← List.sum_map_mul_right, List.map_map]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    simp only [Function.comp_apply, monomialTerm, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, mul_assoc]
    rfl

lemma sum_fin_dite_eq_list_sum {M α : Type*} [AddCommMonoid M] (L : List α) (F : α → M) (N : ℕ) (h : L.length ≤ N) :
    ∑ p : Fin N, (if hp : (p : ℕ) < L.length then F (L.get ⟨p, hp⟩) else 0) = (L.map F).sum := by
  induction L generalizing N with
  | nil => simp
  | cons a L ih =>
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by simp at h; omega⟩
    rw [Fin.sum_univ_succ]
    simp only [List.length_cons, Fin.val_zero, Fin.val_succ, List.map_cons, List.sum_cons]
    simp only [List.length_cons] at h
    rw [← ih n (by omega)]
    simp [Nat.add_lt_add_iff_right]

lemma prod_fin_dite_eq_list_prod {M α : Type*} [CommMonoid M] (L : List α) (F : α → M) (N : ℕ) (h : L.length ≤ N) :
    ∏ p : Fin N, (if hp : (p : ℕ) < L.length then F (L.get ⟨p, hp⟩) else 1) = (L.map F).prod := by
  induction L generalizing N with
  | nil => simp
  | cons a L ih =>
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by simp at h; omega⟩
    rw [Fin.prod_univ_succ]
    simp only [List.length_cons, Fin.val_zero, Fin.val_succ, List.map_cons, List.prod_cons]
    simp only [List.length_cons] at h
    rw [← ih n (by omega)]
    simp [Nat.add_lt_add_iff_right]

def padWord (d : ℕ) (w : List (Fin r × Fin r)) : Word r d :=
  fun l => if h : (l : ℕ) < w.length then some (w.get ⟨l, h⟩) else none

lemma prod_letterEntry_padWord (d : ℕ) (w : List (Fin r × Fin r)) (h : w.length ≤ d) :
    ∏ l, letterEntry (k := k) (R := R) (padWord d w l) = (w.map fun ij => _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.genericMatrix k R r ij.1 ij.2).prod := by
  rw [← prod_fin_dite_eq_list_prod w _ d h]
  refine Finset.prod_congr rfl fun l _ => ?_
  unfold padWord
  split_ifs <;> rfl

variable [IsDomain R]

private lemma span_range_mul_isUnit_eq {A : Type*} [CommRing A] {q : ℕ} (g u : Fin q → A) (hu : ∀ l, IsUnit (u l)) :
    Ideal.span (Set.range fun l => g l * u l) = Ideal.span (Set.range g) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨l, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    obtain ⟨v, hv⟩ := hu l
    have hgl : g l = (g l * u l) * ↑v⁻¹ := by rw [← hv, mul_assoc, Units.mul_inv, mul_one]
    rw [SetLike.mem_coe, hgl]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨l, rfl⟩)

theorem exists_word_generators [Algebra.FiniteType k R] (I : Ideal (FrameGroupoidRing k R r)) :
    ∃ (P d q : ℕ) (ρs : Fin P → R) (C : Fin q → Fin P × Word r d → R),
      Ideal.span (Set.range fun l => ∑ i, sourceMap k R r (C l i) * wordElement (k := k) ρs i) = separablePart k R r I := by
  classical
  haveI := isNoetherianRing_pairCoordinateRing (k := k) (R := R) (r := r)
  obtain ⟨q, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian (separablePart k R r I))
  have hs : ∀ l, ∃ x : MvPolynomial (Fin r × Fin r) (R ⊗[k] R) × Submonoid.powers (genericMatrixPolynomial k R r).det,
      g l * algebraMap _ (FrameGroupoidRing k R r) (x.2 : MvPolynomial (Fin r × Fin r) (R ⊗[k] R)) =
        algebraMap _ (FrameGroupoidRing k R r) x.1 := fun l => IsLocalization.surj _ (g l)
  choose x hx using hs
  choose L hL using fun l => exists_eq_sum_monomialTerms (k := k) (x l).1
  let M := ∑ l, (L l).length
  let d := ∑ l, ((L l).map fun t => t.2.2.length).sum
  have hM : ∀ l, (L l).length ≤ M := fun l =>
    Finset.single_le_sum (f := fun l => (L l).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
  have hd : ∀ l (j : Fin (L l).length), ((L l).get j).2.2.length ≤ d := by
    intro l j
    refine le_trans ?_ (Finset.single_le_sum (f := fun l => ((L l).map fun t => t.2.2.length).sum)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
    exact List.le_sum_of_mem (List.mem_map.mpr ⟨_, List.get_mem _ _, rfl⟩)
  let e : Fin q × Fin M ≃ Fin (q * M) := finProdFinEquiv
  let ρ' : Fin q × Fin M → R := fun lj =>
    if h : (lj.2 : ℕ) < (L lj.1).length then ((L lj.1).get ⟨_, h⟩).2.1 else 0
  let ρs : Fin (q * M) → R := fun p => ρ' (e.symm p)
  let C : Fin q → Fin (q * M) × Word r d → R := fun l i =>
    if (e.symm i.1).1 = l then
      (if h : ((e.symm i.1).2 : ℕ) < (L l).length then
        (if i.2 = padWord d ((L l).get ⟨_, h⟩).2.2 then ((L l).get ⟨_, h⟩).1 else 0) else 0)
    else 0
  refine ⟨q * M, d, q, ρs, C, ?_⟩
  have reindex : ∀ f : Fin (q * M) × Word r d → FrameGroupoidRing k R r,
      ∑ i, f i = ∑ l' : Fin q, ∑ j : Fin M, ∑ w : Word r d, f (e (l', j), w) := by
    intro f
    rw [Fintype.sum_prod_type, ← e.sum_comp, Fintype.sum_prod_type]
  have key : ∀ l, ∑ i, sourceMap k R r (C l i) * wordElement (k := k) ρs i =
      g l * algebraMap _ (FrameGroupoidRing k R r) ((x l).2 : MvPolynomial (Fin r × Fin r) (R ⊗[k] R)) := by
    intro l
    rw [hx l, hL l, ← sum_fin_dite_eq_list_sum (L l) (monomialTerm (k := k)) M (hM l), reindex]
    rw [Finset.sum_eq_single l]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [C, ρs, wordElement, Equiv.symm_apply_apply, ↓reduceIte]
      simp only [ρ']
      split_ifs with h
      · rw [Finset.sum_eq_single (padWord d ((L l).get ⟨_, h⟩).2.2)]
        · rw [if_pos rfl, prod_letterEntry_padWord d _ (hd l _), monomialTerm, mul_assoc]
        · intro w _ hw
          rw [if_neg hw, map_zero, zero_mul]
        · intro hw
          exact absurd (Finset.mem_univ _) hw
      · simp
    · intro l' _ hl'
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun w _ => ?_
      simp [C, hl']
    · intro hl
      exact absurd (Finset.mem_univ _) hl
  rw [funext key, span_range_mul_isUnit_eq g _ fun l => IsLocalization.map_units _ (x l).2]
  exact hg

end

end Desingularization.FunctorialResolution.OrbitSeparation
