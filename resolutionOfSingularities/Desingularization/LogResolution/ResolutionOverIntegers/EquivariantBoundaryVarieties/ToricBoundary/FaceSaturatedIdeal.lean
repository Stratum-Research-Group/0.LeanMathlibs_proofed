import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.DivisorsModFace
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.FaceSaturation
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart
universe u

def IsFaceSaturatedIdeal {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (F : Set (Fin r → ℤ)) (E : Set (Fin r → ℤ)) : Prop :=
  IsMonoidIdeal Q E ∧ ∀ x ∈ Q, ∀ f ∈ F, x + f ∈ E → x ∈ E

theorem exists_mem_chain_not_mem_of_not_mem_sInter {α : Type*} (c : Set (Set α)) (hch : IsChain (· ⊆ ·) c) (hne : c.Nonempty)
    (X : Finset α) : ∃ E ∈ c, ∀ b ∈ X, b ∉ ⋂₀ c → b ∉ E := by
  classical
  induction X using Finset.induction_on with
  | empty => obtain ⟨E, hE⟩ := hne; exact ⟨E, hE, by simp⟩
  | insert x X hx ih =>
    obtain ⟨E, hE, hEX⟩ := ih
    by_cases hxI : x ∈ ⋂₀ c
    · refine ⟨E, hE, ?_⟩
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · intro h; exact absurd hxI h
      · exact hEX b hb
    · obtain ⟨E', hE', hxE'⟩ : ∃ E' ∈ c, x ∉ E' := by
        by_contra hcon; push Not at hcon; exact hxI (Set.mem_sInter.mpr hcon)
      rcases hch.total hE hE' with h | h
      · refine ⟨E, hE, ?_⟩
        intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hb
        · intro _ hbE; exact hxE' (h hbE)
        · exact hEX b hb
      · refine ⟨E', hE', ?_⟩
        intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hb
        · intro _; exact hxE'
        · intro hI hbE'; exact hEX b hb hI (h hbE')

theorem nsmul_mem_of_isFaceOfSaturated {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {F : Set (Fin r → ℤ)} (hF : IsFaceOfSaturated Q F)
    {a : Fin r → ℤ} (ha : a ∈ F) (n : ℕ) : n • a ∈ F := by
  induction n with
  | zero => rw [zero_smul]; exact hF.zero
  | succ n ih => rw [succ_nsmul]; exact hF.add _ ih _ ha

theorem sum_nsmul_mem_of_isFaceOfSaturated {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {F : Set (Fin r → ℤ)} (hF : IsFaceOfSaturated Q F)
    (s : Finset (Fin r → ℤ)) (hs : ∀ g ∈ s, g ∈ F) (cc : (Fin r → ℤ) → ℕ) : ∑ g ∈ s, cc g • g ∈ F := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact hF.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hF.add _ (nsmul_mem_of_isFaceOfSaturated hF (hs a (Finset.mem_insert_self _ _)) _) _
      (ih (fun g hg => hs g (Finset.mem_insert_of_mem hg)))

section
variable {k : Type u} [CommRing k] {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {p : k} {S : Type u}
  [CommRing S] [Algebra (AddMonoidAlgebra k Q) S] {z : Ideal S} [z.IsPrime] {FF : S}

theorem monomialOrZero_zero (T : Type u) [CommRing T] [Algebra (AddMonoidAlgebra k Q) T] :
    monomialOrZero k Q T (0 : Fin r → ℤ) = 1 := by
  rw [monomialOrZero_eq_monomial_of_mem T Q.zero_mem]; exact monomial_zero T

theorem monomialOrZero_nsmul (T : Type u) [CommRing T] [Algebra (AddMonoidAlgebra k Q) T] {a : Fin r → ℤ}
    (ha : a ∈ Q) (n : ℕ) : monomialOrZero k Q T (n • a) = monomialOrZero k Q T a ^ n := by
  induction n with
  | zero => rw [zero_smul, pow_zero]; exact monomialOrZero_zero T
  | succ n ih => rw [succ_nsmul, monomialOrZero_add T (Q.nsmul_mem ha n) ha, ih, pow_succ]

theorem monomialOrZero_sum_nsmul (T : Type u) [CommRing T] [Algebra (AddMonoidAlgebra k Q) T] (s : Finset (Fin r → ℤ))
    (hs : ∀ g ∈ s, g ∈ Q) (cc : (Fin r → ℤ) → ℕ) :
    monomialOrZero k Q T (∑ g ∈ s, cc g • g) = ∏ g ∈ s, monomialOrZero k Q T g ^ cc g := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty]; exact monomialOrZero_zero T
  | insert a s ha ih =>
    have has : ∀ g ∈ s, g ∈ Q := fun g hg => hs g (Finset.mem_insert_of_mem hg)
    have haQ : a ∈ Q := hs a (Finset.mem_insert_self _ _)
    rw [Finset.sum_insert ha, Finset.prod_insert ha,
      monomialOrZero_add T (Q.nsmul_mem haQ _) (sum_mem (fun g hg => Q.nsmul_mem (has g hg) _)),
      monomialOrZero_nsmul T haQ, ih has]

theorem mem_of_forall_mem_sup_monomialIdeal_pow (hyp : FlatToricBoundaryHypotheses k Q p S z FF) (I : Ideal (LocalizationQuotient z FF)) (f : LocalizationQuotient z FF)
    (h : ∀ n : ℕ, f ∈ I ⊔ monomialIdeal k Q (LocalizationQuotient z FF) (nonUnitExponents k Q S z) ^ n) : f ∈ I := by
  have hloc := isLocalRing_localizationQuotient hyp
  have hnoeth := isNoetherianRing_localizationQuotient hyp
  have haa : monomialIdeal k Q (LocalizationQuotient z FF) (nonUnitExponents k Q S z) ≠ ⊤ := (monomialIdeal_nonUnitExponents_isPrime hyp).ne_top
  have hK := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := LocalizationQuotient z FF ⧸ I) _ haa
  have hmem : Ideal.Quotient.mk I f ∈
      ⨅ i : ℕ, monomialIdeal k Q (LocalizationQuotient z FF) (nonUnitExponents k Q S z) ^ i • (⊤ : Submodule (LocalizationQuotient z FF) (LocalizationQuotient z FF ⧸ I)) := by
    rw [Submodule.mem_iInf]; intro n
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp (h n)
    have : Ideal.Quotient.mk I (x + y) = y • (1 : LocalizationQuotient z FF ⧸ I) := by
      rw [RingHom.map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hx, zero_add, Algebra.smul_def, mul_one]; rfl
    rw [this]; exact Submodule.smul_mem_smul hy Submodule.mem_top
  rw [hK, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hmem
  exact hmem

theorem exists_finset_generators_nsmul_sum (hyp : FlatToricBoundaryHypotheses k Q p S z FF) :
    ∃ G : Finset (Fin r → ℤ), (∀ g ∈ G, g ∈ Q) ∧ ∀ q ∈ Q, ∃ cc : (Fin r → ℤ) → ℕ, q = ∑ g ∈ G, cc g • g := by
  obtain ⟨G, hG, -⟩ := hyp.toric.1.exists_minimal_closure_eq
  refine ⟨G, fun g hg => hG ▸ AddSubmonoid.subset_closure hg, fun q hq => ?_⟩
  rw [← hG] at hq
  obtain ⟨cc, -, hcc⟩ := AddSubmonoid.mem_closure_finset.mp hq
  exact ⟨cc, hcc.symm⟩

theorem mem_monomialIdeal_sInter_of_isChain (hyp : FlatToricBoundaryHypotheses k Q p S z FF) (f : LocalizationQuotient z FF) (c : Set (Set (Fin r → ℤ)))
    (hc : ∀ E ∈ c, IsFaceSaturatedIdeal Q (unitFace k Q S z) E ∧ f ∈ monomialIdeal k Q (LocalizationQuotient z FF) E)
    (hch : IsChain (· ⊆ ·) c) (hne : c.Nonempty) : f ∈ monomialIdeal k Q (LocalizationQuotient z FF) (⋂₀ c) := by
  classical
  have hF := isFaceOfSaturated_unitFace hyp
  obtain ⟨G, hGQ, hG⟩ := exists_finset_generators_nsmul_sum hyp
  refine mem_of_forall_mem_sup_monomialIdeal_pow hyp _ f (fun n => ?_)
  set F := unitFace k Q S z with hFdef
  set G' := G.filter (fun g => g ∉ F) with hG'def
  let X : Finset (Fin r → ℤ) :=
    Finset.univ.image (fun d : G' → Fin n => ∑ g : G', ((d g : ℕ)) • (g : Fin r → ℤ))
  obtain ⟨E, hEc, hE⟩ := exists_mem_chain_not_mem_of_not_mem_sInter c hch hne X
  refine (show monomialIdeal k Q (LocalizationQuotient z FF) E ≤ _ from ?_) (hc E hEc).2
  apply Ideal.span_le.mpr
  rintro t ⟨q, hqE, rfl⟩
  obtain ⟨cc, hq⟩ := hG q q.2
  have hsplit : (q : Fin r → ℤ) =
      (∑ g ∈ G', cc g • g) + ∑ g ∈ G.filter (fun g => ¬ (g ∉ F)), cc g • g := by
    rw [hq, hG'def, Finset.sum_filter_add_sum_filter_not]
  have hbQ : (∑ g ∈ G', cc g • g) ∈ Q :=
    sum_mem (fun g hg => Q.nsmul_mem (hGQ g (Finset.mem_filter.mp hg).1) _)
  have hf'F : (∑ g ∈ G.filter (fun g => ¬ (g ∉ F)), cc g • g) ∈ F :=
    sum_nsmul_mem_of_isFaceOfSaturated hF _ (fun g hg => not_not.mp (Finset.mem_filter.mp hg).2) cc
  by_cases hlen : n ≤ ∑ g ∈ G', cc g
  · apply Ideal.mem_sup_right
    have hq' : monomial k Q (LocalizationQuotient z FF) q = monomialOrZero k Q (LocalizationQuotient z FF) (∑ g ∈ G', cc g • g) *
        monomialOrZero k Q (LocalizationQuotient z FF) (∑ g ∈ G.filter (fun g => ¬ (g ∉ F)), cc g • g) := by
      rw [← monomialOrZero_add _ hbQ (hF.sub _ hf'F), ← hsplit, monomialOrZero_eq_monomial_of_mem _ q.2]
    rw [hq', monomialOrZero_sum_nsmul _ G' (fun g hg => hGQ g (Finset.mem_filter.mp hg).1)]
    apply Ideal.mul_mem_right
    refine Ideal.pow_le_pow_right hlen ?_
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Ideal.prod_mem_prod (fun g hg => Ideal.pow_mem_pow ?_ _)
    have hgQ := hGQ g (Finset.mem_filter.mp hg).1
    rw [monomialOrZero_eq_monomial_of_mem _ hgQ]
    exact monomial_mem_monomialIdeal _ ⟨g, hgQ⟩ ⟨hgQ, (Finset.mem_filter.mp hg).2⟩
  · apply Ideal.mem_sup_left
    push Not at hlen
    have hbX : (∑ g ∈ G', cc g • g) ∈ X := by
      refine Finset.mem_image.mpr ⟨fun g => ⟨cc g, lt_of_le_of_lt
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) g.2) hlen⟩, Finset.mem_univ _, ?_⟩
      exact Finset.sum_coe_sort G' (fun g => cc g • g)
    have hbE : (∑ g ∈ G', cc g • g) ∈ E :=
      (hc E hEc).1.2 _ hbQ _ hf'F (by rw [← hsplit]; exact hqE)
    have hbI : (∑ g ∈ G', cc g • g) ∈ ⋂₀ c := by
      by_contra hb; exact hE _ hbX hb hbE
    have hqI : (q : Fin r → ℤ) ∈ ⋂₀ c := by
      rw [hsplit]; intro E' hE'
      exact (hc E' hE').1.1.2 _ (hbI E' hE') _ (hF.sub _ hf'F)
    exact monomial_mem_monomialIdeal _ q hqI

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.FaceSaturation
