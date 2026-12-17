import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RegularLocalRingCriterion
open scoped BigOperators
open IsLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal

variable {B : Type*} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]

theorem prod_pow_mem_pow_sum {ι : Type*} {I : Ideal B} {x : ι → B} (hx : ∀ i, x i ∈ I) (a : ι → ℕ) (s : Finset ι) :
    ∏ i ∈ s, x i ^ a i ∈ I ^ (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert t s ht ih =>
    rw [Finset.prod_insert ht, Finset.sum_insert ht, pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hx t) _) ih

theorem monomialDegreeIdeal_le_maximalIdeal_pow {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → B} (hx : ∀ i, x i ∈ maximalIdeal B) (n : ℕ) :
    monomialDegreeIdeal x Finset.univ n ≤ maximalIdeal B ^ n := by
  unfold monomialDegreeIdeal; rw [Ideal.span_le]
  rintro _ ⟨a, ⟨_, ha⟩, rfl⟩
  exact Ideal.pow_le_pow_right ha (prod_pow_mem_pow_sum hx a Finset.univ)

theorem mem_of_forall_mem_sup_maximalIdeal_pow (I : Ideal B) (g : B) (h : ∀ n : ℕ, g ∈ I ⊔ maximalIdeal B ^ n) : g ∈ I := by
  have hK := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (R := B) (M := B ⧸ I) (maximalIdeal B)
    (maximalIdeal.isMaximal B).ne_top
  have hmem : (Ideal.Quotient.mk I g : B ⧸ I) ∈ (⨅ i : ℕ, (maximalIdeal B) ^ i • ⊤ : Submodule B (B ⧸ I)) := by
    refine (Submodule.mem_iInf _).mpr fun n => ?_
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (h n)
    have e : (Ideal.Quotient.mk I g : B ⧸ I) = b • (Ideal.Quotient.mk I 1) := by
      rw [← hab, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add, Algebra.smul_def, map_one, mul_one,
        Ideal.Quotient.algebraMap_eq]
    rw [e]; exact Submodule.smul_mem_smul hb Submodule.mem_top
  rw [hK, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hmem
  exact hmem

variable {r c : ℕ} (f : Fin r ⊕ Fin c → B) (hf : ∀ i, f i ∈ maximalIdeal B)
  (hspan : Ideal.span (Set.range f) = maximalIdeal B)
  (hdim : ringKrullDim B = ((r + c : ℕ) : WithBot ℕ∞))
include hf hspan hdim

theorem isRegularLocalRing : IsRegularLocalRing B := isRegularLocalRing_of_span_eq_maximalIdeal f hspan (by rw [hdim]; simp)

theorem linearIndependent_toCotangent : LinearIndependent (ResidueField B) (fun i => (maximalIdeal B).toCotangent ⟨f i, hf i⟩) :=
  linearIndependent_toCotangent_of_span_eq_maximalIdeal f hf hspan (by rw [hdim]; simp)

theorem isPrime_span_image_comp_inl (S : Set (Fin r)) : (Ideal.span ((fun i => f (Sum.inl i)) '' S)).IsPrime := by
  have := isPrime_span_image_of_isRegularLocalRing f hf (linearIndependent_toCotangent f hf hspan hdim) (isRegularLocalRing f hf hspan hdim) (Sum.inl '' S)
  rwa [Set.image_image] at this

theorem notMem_span_image_comp_inl {S : Set (Fin r)} {i : Fin r} (hi : i ∉ S) :
    f (Sum.inl i) ∉ Ideal.span ((fun i => f (Sum.inl i)) '' S) := by
  have := notMem_span_image_of_notMem f hf (linearIndependent_toCotangent f hf hspan hdim) (S := Sum.inl '' S) (i := Sum.inl i)
    (fun h => hi (Sum.inl_injective.mem_set_image.mp h))
  rwa [Set.image_image] at this

theorem nonZeroDivisorCondition_comp_inl : NonZeroDivisorCondition (fun i => f (Sum.inl i)) ⊥ Finset.univ := by
  intro S _ i _ hiS g hg
  rw [bot_sup_eq, monomialDegreeIdeal_one] at hg ⊢
  have hp := isPrime_span_image_comp_inl f hf hspan hdim ↑S
  rcases hp.mem_or_mem hg with h | h
  · exact absurd h (notMem_span_image_comp_inl f hf hspan hdim (S := ↑S) (by simpa using hiS))
  · exact h

theorem isQuasiRegular_comp_inl : IsQuasiRegular (fun i => f (Sum.inl i)) ⊥ Finset.univ :=
  isQuasiRegular_of_nonZeroDivisorCondition _ Finset.univ ⊥ (nonZeroDivisorCondition_comp_inl f hf hspan hdim)

theorem mem_of_forall_mem_sup_monomialDegreeIdeal (I : Ideal B) (g : B) (h : ∀ n, g ∈ I ⊔ monomialDegreeIdeal (fun i => f (Sum.inl i)) Finset.univ n) : g ∈ I :=
  mem_of_forall_mem_sup_maximalIdeal_pow I g fun n => sup_le_sup_left (monomialDegreeIdeal_le_maximalIdeal_pow (fun i => hf (Sum.inl i)) n) _ (h n)

theorem mem_monomialIdeal_inter_of_mem_of_mem {E F : Set (Fin r → ℕ)} (hE : IsUpperSet E) (hF : IsUpperSet F) {g : B}
    (hgE : g ∈ monomialIdeal (fun i => f (Sum.inl i)) E) (hgF : g ∈ monomialIdeal (fun i => f (Sum.inl i)) F) :
    g ∈ monomialIdeal (fun i => f (Sum.inl i)) (E ∩ F) :=
  mem_monomialIdeal_inter _ (isQuasiRegular_comp_inl f hf hspan hdim) (mem_of_forall_mem_sup_monomialDegreeIdeal f hf hspan hdim) hE hF hgE hgF

theorem mem_monomialIdeal_shift_of_monomial_mul_mem {E : Set (Fin r → ℕ)} (hE : IsUpperSet E) (b : Fin r → ℕ) {g : B}
    (hg : monomial (fun i => f (Sum.inl i)) b * g ∈ monomialIdeal (fun i => f (Sum.inl i)) E) :
    g ∈ monomialIdeal (fun i => f (Sum.inl i)) {a | a + b ∈ E} :=
  mem_monomialIdeal_preimage_add_of_monomial_mul_mem _ (isQuasiRegular_comp_inl f hf hspan hdim) (mem_of_forall_mem_sup_monomialDegreeIdeal f hf hspan hdim) hE b hg

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal
