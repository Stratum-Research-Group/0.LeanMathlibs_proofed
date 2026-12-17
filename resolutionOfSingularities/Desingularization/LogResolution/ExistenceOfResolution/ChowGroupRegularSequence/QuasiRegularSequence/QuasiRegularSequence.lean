import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.IdealPowers.IdealPowers
import Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.IdealPowers.WeaklyRegularTuple
import Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.IdealPowersDefs
namespace Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.QuasiRegularSequence.QuasiRegularSequence
noncomputable section

section

universe u

open MvPolynomial

variable {S : Type u} [CommRing S]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.QuasiRegularSequence.IsQuasiRegular {c : ℕ} (f : Fin c → S) : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin c) S), F.IsHomogeneous n →
    eval f F ∈ Ideal.span (Set.range f) ^ (n + 1) → F ∈ Ideal.map C (Ideal.span (Set.range f))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.QuasiRegularSequence.IsSplitHomogeneous {c : ℕ} (n : ℕ) (F : MvPolynomial (Fin (c + 1)) S) : Prop :=
  ∃ (G : MvPolynomial (Fin c) S) (H : MvPolynomial (Fin (c + 1)) S),
    G.IsHomogeneous (n + 1) ∧ H.IsHomogeneous n ∧ F = rename Fin.castSucc G + X (Fin.last c) * H

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.QuasiRegularSequence.isSplitHomogeneous_add {c n : ℕ} {F F' : MvPolynomial (Fin (c + 1)) S} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.QuasiRegularSequence.IsSplitHomogeneous n F) (h' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.QuasiRegularSequence.IsSplitHomogeneous n F') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.QuasiRegularSequence.IsSplitHomogeneous n (F + F') := by
  obtain ⟨G, H, hG, hH, rfl⟩ := h
  obtain ⟨G', H', hG', hH', rfl⟩ := h'
  exact ⟨G + G', H + H', hG.add hG', hH.add hH', by rw [map_add]; ring⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.QuasiRegularSequence.isSplitHomogeneous_zero {c n : ℕ} : _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.QuasiRegularSequence.IsSplitHomogeneous (S := S) (c := c) n 0 :=
  ⟨0, 0, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, by simp⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.QuasiRegularSequence.isSplitHomogeneous_monomial {c n : ℕ} (d : Fin (c + 1) →₀ ℕ) (a : S) (hd : ∑ i, d i = n + 1) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.QuasiRegularSequence.IsSplitHomogeneous n (monomial d a) := by
  have hprod : monomial d a = C a * ((∏ j : Fin c, X (Fin.castSucc j) ^ d j.castSucc) *
      X (Fin.last c) ^ d (Fin.last c)) := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_castSucc]
  rw [Fin.sum_univ_castSucc] at hd
  have hG : (C a * ∏ j : Fin c, X j ^ d j.castSucc : MvPolynomial (Fin c) S).IsHomogeneous
      (∑ j : Fin c, d j.castSucc) := by
    simpa using (isHomogeneous_C (Fin c) a).mul
      (IsHomogeneous.prod _ _ _ fun j _ => by simpa using (isHomogeneous_X S j).pow (d j.castSucc))
  rcases hk : d (Fin.last c) with _ | k
  · rw [hk, add_zero] at hd
    refine ⟨C a * ∏ j : Fin c, X j ^ d j.castSucc, 0, hd ▸ hG, isHomogeneous_zero _ _ _, ?_⟩
    rw [hprod, hk]; simp [map_prod]
  · refine ⟨0, C a * (∏ j : Fin c, X (Fin.castSucc j) ^ d j.castSucc) * X (Fin.last c) ^ k,
      isHomogeneous_zero _ _ _, ?_, ?_⟩
    · have := (isHomogeneous_C (Fin (c + 1)) a).mul ((IsHomogeneous.prod Finset.univ _ _ fun j _ =>
        (isHomogeneous_X S (Fin.castSucc j)).pow (d j.castSucc)).mul
          ((isHomogeneous_X S (Fin.last c)).pow k))
      convert this using 1
      all_goals first | rw [mul_assoc] | (simp only [zero_add, one_mul]; omega)
    · rw [hprod, hk]; simp only [map_zero, zero_add, pow_succ]; ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.QuasiRegularSequence.isSplitHomogeneous_of_isHomogeneous {c n : ℕ} {F : MvPolynomial (Fin (c + 1)) S}
    (hF : F.IsHomogeneous (n + 1)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.QuasiRegularSequence.IsSplitHomogeneous n F := by
  rw [F.as_sum]
  refine Finset.sum_induction _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.QuasiRegularSequence.IsSplitHomogeneous n) (fun _ _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.QuasiRegularSequence.isSplitHomogeneous_add) _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.QuasiRegularSequence.isSplitHomogeneous_zero fun d hd =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.QuasiRegularSequence.isSplitHomogeneous_monomial d _ ?_
  have h := (hF.degree_eq_sum_deg_support hd).symm
  rw [← h]
  exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by simpa using hi).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.QuasiRegularSequence.exists_homogeneous_sum_of_mem_pow_succ {c : ℕ} (f : Fin c → S) (n : ℕ) {y : S}
    (hy : y ∈ Ideal.span (Set.range f) ^ (n + 1)) :
    ∃ P : Fin c → MvPolynomial (Fin c) S, (∀ i, (P i).IsHomogeneous n) ∧
      y = ∑ i, f i * eval f (P i) := by
  rw [pow_succ'] at hy
  refine Submodule.mul_induction_on hy ?_ ?_
  · intro a ha b hb
    obtain ⟨Q, hQ, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.IdealPowers.exists_homogeneous_eval_eq_of_mem_pow f n hb
    obtain ⟨r, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun).mp ha
    refine ⟨fun i => C (r i) * Q, fun i => by simpa using (isHomogeneous_C _ (r i)).mul hQ, ?_⟩
    simp only [eval_mul, eval_C, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  · rintro _ _ ⟨P, hP, rfl⟩ ⟨P', hP', rfl⟩
    exact ⟨fun i => P i + P' i, fun i => (hP i).add (hP' i),
      by simp [mul_add, Finset.sum_add_distrib]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.QuasiRegularSequence.mem_map_C_of_homogeneous_eval_mem_pow_succ {c : ℕ} (f : Fin c → S) (n : ℕ)
    (hZ : ∀ F : MvPolynomial (Fin c) S, F.IsHomogeneous n → eval f F = 0 →
      F ∈ Ideal.map C (Ideal.span (Set.range f)))
    (F : MvPolynomial (Fin c) S) (hF : F.IsHomogeneous n)
    (hev : eval f F ∈ Ideal.span (Set.range f) ^ (n + 1)) :
    F ∈ Ideal.map C (Ideal.span (Set.range f)) := by
  obtain ⟨P, hP, hsum⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.QuasiRegularSequence.exists_homogeneous_sum_of_mem_pow_succ f n hev
  have hmem : ∑ i, C (f i) * P i ∈ Ideal.map C (Ideal.span (Set.range f)) :=
    Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _
      (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩))
  have hS : (∑ i, C (f i) * P i).IsHomogeneous n :=
    IsHomogeneous.sum _ _ _ fun i _ => by simpa using (isHomogeneous_C _ (f i)).mul (hP i)
  have h1 := hZ (F - ∑ i, C (f i) * P i) (by simpa [sub_eq_add_neg] using hF.add hS.neg)
    (by simp [hsum])
  simpa using Ideal.add_mem _ h1 hmem

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.QuasiRegularSequence.mem_pow_of_mul_mem_pow_of_isQuasiRegular {c : ℕ} (f : Fin c → S) (hQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.QuasiRegularSequence.IsQuasiRegular f) (x : S)
    (hx : ∀ a, a * x ∈ Ideal.span (Set.range f) → a ∈ Ideal.span (Set.range f)) :
    ∀ (d : ℕ) (y : S), x * y ∈ Ideal.span (Set.range f) ^ d →
      y ∈ Ideal.span (Set.range f) ^ d := by
  intro d
  induction d with
  | zero => intro y _; simp
  | succ d ih =>
    intro y hy
    obtain ⟨P, hP, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.IdealPowers.exists_homogeneous_eval_eq_of_mem_pow f d
      (ih y (Ideal.pow_le_pow_right (Nat.le_succ d) hy))
    have h1 := hQ d (C x * P) (by simpa using (isHomogeneous_C _ x).mul hP) (by simpa using hy)
    rw [mem_map_C_iff] at h1
    have h2 : ∀ e, coeff e P ∈ Ideal.span (Set.range f) := fun e =>
      hx _ (by rw [mul_comm]; simpa only [coeff_C_mul] using h1 e)
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.IdealPowers.eval_mem_mul_pow_of_coeff_mem f hP _ h2
    rwa [← pow_succ'] at this

end

end

end Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.QuasiRegularSequence.QuasiRegularSequence
