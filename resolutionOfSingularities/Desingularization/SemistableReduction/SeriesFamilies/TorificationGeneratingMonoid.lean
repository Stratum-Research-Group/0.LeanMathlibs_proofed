import Desingularization.SemistableReduction.SeriesFamilies.ZeroExponentProjection
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.TorificationLatticeSplits

variable {r c M : ℕ}

theorem regularBasisVector_mem_coneVanishingOn (Q : AddSubmonoid (Fin r → ℤ)) {F : Set (Fin c)} {j : Fin c} (hj : j ∉ F) :
    regularBasisVector r j ∈ coneVanishingOn Q c F := by
  refine mem_coneVanishingOn.2 ⟨Q.zero_mem, fun j' => ?_, fun j' hj' => ?_⟩
  · simp only [regularBasisVector, Pi.single_apply]; split_ifs <;> norm_num
  · have : j' ≠ j := fun h => hj (h ▸ hj')
    simp [regularBasisVector, this]

theorem zsmul_nu_mem_coneVanishingOn (Q : AddSubmonoid (Fin r → ℤ)) (F : Set (Fin c)) (k : ℤ) : k • nu r c ∈ coneVanishingOn Q c F :=
  zsmul_mem_of_neg_mem (nu_mem_coneVanishingOn Q F) (neg_nu_mem_coneVanishingOn Q F) k

variable (Q : AddSubmonoid (Fin r → ℤ)) (wt : ExponentLattice r c →+ ℤ) (g : Fin M → ExponentLattice r c) (q : ℤ) (hM : 0 < M)

def torificationGeneratingMonoid : AddSubmonoid (ExponentLattice r c) :=
  AddSubmonoid.closure (augmentedMonoid Q c ∪ {z | ∃ l : Fin M, ∃ m ∈ augmentedMonoid Q c, wt m = (l : ℕ) ∧ z = m - g l})

def torificationGeneratingMonoidFree : AddSubmonoid (ExponentLattice r c) :=
  AddSubmonoid.closure ((coneVanishingOn Q c (zeroExponentDirections g) : Set (ExponentLattice r c)) ∪
    {z | ∃ l : Fin M, ∃ m ∈ coneVanishingOn Q c (zeroExponentDirections g), wt m = (l : ℕ) ∧ z = m - g l})

theorem generator_coord_eq_zero (l : Fin M) : ∀ i ∈ zeroExponentDirections g, (g l).2.1 i = 0 := fun _ hi => mem_zeroExponentDirections.1 hi l

theorem generator_mem_coneVanishingOn (hgQ : ∀ l, g l ∈ augmentedMonoid Q c) (l : Fin M) : g l ∈ coneVanishingOn Q c (zeroExponentDirections g) :=
  mem_coneVanishingOn.2 ⟨(hgQ l).1, (hgQ l).2, fun i hi => mem_zeroExponentDirections.1 (Finset.mem_coe.1 hi) l⟩

theorem shiftedGenerator_mem_coneVanishingOn (hgQ : ∀ l, g l ∈ augmentedMonoid Q c) (j : Fin c) : shiftedGenerator wt g q hM j ∈ coneVanishingOn Q c (zeroExponentDirections g) :=
  add_mem (generator_mem_coneVanishingOn Q g hgQ _) (zsmul_nu_mem_coneVanishingOn Q _ _)

theorem projection_mem_coneVanishingOn (hgQ : ∀ l, g l ∈ augmentedMonoid Q c) {x : ExponentLattice r c} (hx : x ∈ augmentedMonoid Q c) :
    projection wt g q hM x ∈ coneVanishingOn Q c (zeroExponentDirections g) := by
  have heq : projection wt g q hM x = (x - ∑ j ∈ zeroExponentDirections g, x.2.1 j • regularBasisVector r j) + ∑ j ∈ zeroExponentDirections g, x.2.1 j • shiftedGenerator wt g q hM j := by
    simp only [projection_apply, basisVectorSubShifted, smul_sub, Finset.sum_sub_distrib]; abel
  rw [heq]
  refine add_mem ?_ (AddSubmonoid.sum_mem _ fun j _ => ?_)
  · refine mem_coneVanishingOn.2 ⟨?_, fun i => ?_, fun i hi => ?_⟩
    · simp only [Prod.fst_sub, Prod.fst_sum, Prod.smul_fst, regularBasisVector, smul_zero, Finset.sum_const_zero, sub_zero]
      exact hx.1
    · simp only [Prod.snd_sub, Prod.fst_sub, Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, Prod.smul_snd,
        Prod.smul_fst, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, regularBasisVector, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq]
      split_ifs
      · simp
      · simpa using hx.2 i
    · simp only [Prod.snd_sub, Prod.fst_sub, Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, Prod.smul_snd,
        Prod.smul_fst, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, regularBasisVector, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq]
      rw [if_pos (Finset.mem_coe.1 hi), sub_self]
  · have : x.2.1 j • shiftedGenerator wt g q hM j = (x.2.1 j).toNat • shiftedGenerator wt g q hM j := by
      rw [← natCast_zsmul, Int.toNat_of_nonneg (hx.2 j)]
    rw [this]; exact AddSubmonoid.nsmul_mem _ (shiftedGenerator_mem_coneVanishingOn Q wt g q hM hgQ j) _

theorem basisVectorSubShifted_mem (hq : q * wt (nu r c) = M) (j : Fin c) :
    basisVectorSubShifted wt g q hM j ∈ torificationGeneratingMonoid Q wt g := by
  refine AddSubmonoid.subset_closure (Or.inr ⟨weightResidue wt hM j, regularBasisVector r j + (-((wt (regularBasisVector r j) / M) * q)) • nu r c,
    mem_augmentedMonoid_of_mem_coneVanishingOn (F := (∅ : Set (Fin c))) (add_mem (regularBasisVector_mem_coneVanishingOn Q (Set.notMem_empty j)) (zsmul_nu_mem_coneVanishingOn Q _ _)), ?_, ?_⟩)
  · rw [coe_weightResidue, map_add, map_zsmul, smul_eq_mul]
    have := Int.emod_add_ediv_mul (wt (regularBasisVector r j)) (M : ℤ)
    linear_combination (-1 : ℤ) * this - (wt (regularBasisVector r j) / M) * hq
  · rw [basisVectorSubShifted, shiftedGenerator, neg_smul]; abel

theorem torificationGeneratingMonoidFree_le : torificationGeneratingMonoidFree Q wt g ≤ torificationGeneratingMonoid Q wt g := by
  rw [torificationGeneratingMonoidFree, AddSubmonoid.closure_le]
  rintro x (hx | ⟨l, m, hm, hml, rfl⟩)
  · exact AddSubmonoid.subset_closure (Or.inl (mem_augmentedMonoid_of_mem_coneVanishingOn hx))
  · exact AddSubmonoid.subset_closure (Or.inr ⟨l, m, mem_augmentedMonoid_of_mem_coneVanishingOn hm, hml, rfl⟩)

theorem mem_torificationGeneratingMonoid_iff (hgQ : ∀ l, g l ∈ augmentedMonoid Q c) (hg : ∀ l, wt (g l) = (l : ℕ)) (hq : q * wt (nu r c) = M)
    (x : ExponentLattice r c) : x ∈ torificationGeneratingMonoid Q wt g ↔ projection wt g q hM x ∈ torificationGeneratingMonoidFree Q wt g ∧ ∀ i ∈ zeroExponentDirections g, 0 ≤ x.2.1 i := by
  constructor
  · intro hx
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx =>
      rcases hx with hx | ⟨l, m, hm, hml, rfl⟩
      · exact ⟨AddSubmonoid.subset_closure (Or.inl (projection_mem_coneVanishingOn Q wt g q hM hgQ hx)), fun i _ => hx.2 i⟩
      · refine ⟨?_, fun i hi => ?_⟩
        · rw [map_sub, projection_eq_self_of_coord_eq_zero wt g q hM (generator_coord_eq_zero g l)]
          exact AddSubmonoid.subset_closure (Or.inr ⟨l, projection wt g q hM m, projection_mem_coneVanishingOn Q wt g q hM hgQ hm,
            by rw [weight_projection wt g q hM hg hq, hml], rfl⟩)
        · rw [Prod.snd_sub, Prod.fst_sub, Pi.sub_apply, generator_coord_eq_zero g l i hi, sub_zero]; exact hm.2 i
    | zero => exact ⟨by rw [map_zero]; exact zero_mem _, fun _ _ => le_refl _⟩
    | add x y _ _ hx hy =>
      refine ⟨by rw [map_add]; exact add_mem hx.1 hy.1, fun i hi => ?_⟩
      show 0 ≤ x.2.1 i + y.2.1 i
      linarith [hx.2 i hi, hy.2 i hi]
  · rintro ⟨h1, h2⟩
    rw [← projection_add_sum wt g q hM x]
    refine add_mem (torificationGeneratingMonoidFree_le Q wt g h1) (AddSubmonoid.sum_mem _ fun j hj => ?_)
    have : x.2.1 j • basisVectorSubShifted wt g q hM j = (x.2.1 j).toNat • basisVectorSubShifted wt g q hM j := by
      rw [← natCast_zsmul, Int.toNat_of_nonneg (h2 j hj)]
    rw [this]; exact AddSubmonoid.nsmul_mem _ (basisVectorSubShifted_mem Q wt g q hM hq j) _

end Desingularization.SemistableReduction.BallFamilies.TorificationLatticeSplits
