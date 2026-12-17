import Desingularization.BoundedPowerSeries.MulMemOfPowMem

universe u
namespace Desingularization.PolydiscAutomorphisms.AdditiveGroupInvariants

section
variable {R : Type u} [CommRing R] [IsDomain R] {p : ℕ} [hp : Fact p.Prime] [CharP R p]

def PowIndependent (p : ℕ) {s : ℕ} (w : Fin s → R) (A : Set R) : Prop :=
  ∀ c : (Fin s → Fin p) → R, (∀ I, c I ∈ A) → ∑ I, monomialProd w I * c I ^ p = 0 → c = 0

lemma powIndependent_of_isEmpty (A : Set R) : PowIndependent p (Fin.elim0 : Fin 0 → R) A := by
  intro c _ h
  have hu : ∀ I : Fin 0 → Fin p, I = default := fun I => Subsingleton.elim _ _
  rw [Fintype.sum_subsingleton _ default] at h
  simp only [monomialProd, Finset.univ_eq_empty, Finset.prod_empty, one_mul] at h
  funext I
  rw [hu I]
  exact pow_eq_zero_iff hp.out.ne_zero |>.1 h

lemma monomialProd_cons {s : ℕ} (g : R) (w : Fin s → R) (j : Fin p) (J : Fin s → Fin p) :
    monomialProd (Fin.cons g w : Fin (s + 1) → R) (Fin.cons j J : Fin (s + 1) → Fin p) =
      g ^ (j : ℕ) * monomialProd w J := by
  simp [monomialProd, Fin.prod_univ_succ]

lemma sum_eq_sum_sum_cons {s : ℕ} (f : (Fin (s + 1) → Fin p) → R) :
    ∑ I, f I = ∑ j : Fin p, ∑ J : Fin s → Fin p, f (Fin.cons j J) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin p) _ _ (fun x => rfl)).symm

lemma exists_powIndependent_pow_mul_isPowCombination_list (A : Subring R) : ∀ G : List R, (∀ g ∈ G, g ∈ A) →
    ∃ (s : ℕ) (w : Fin s → R) (hw : ∀ i, w i ∈ A) (d : R), PowIndependent p w A ∧ d ∈ A ∧ d ≠ 0 ∧
      ∀ g ∈ G, IsPowCombination p w A (d ^ p * g)
  | [], _ => ⟨0, Fin.elim0, fun i => i.elim0, 1, powIndependent_of_isEmpty _, A.one_mem, one_ne_zero,
      fun g hg => by simp at hg⟩
  | g :: G, hG => by
    obtain ⟨s, w, hw, d, hind, hd, hd0, hsp⟩ := exists_powIndependent_pow_mul_isPowCombination_list A G fun g' hg' => hG g' (by simp [hg'])
    have hgA : g ∈ A := hG g (by simp)
    let z : Fin (s + 1) → R := Fin.cons g w
    have hz : ∀ i, z i ∈ A := fun i => Fin.cases (by simpa [z] using hgA) (fun i => by simpa [z] using hw i) i
    by_cases hI : PowIndependent p z A
    · refine ⟨s + 1, z, hz, d, hI, hd, hd0, fun g' hg' => ?_⟩
      rcases List.mem_cons.1 hg' with rfl | hg'
      · exact (powCombinationSubring p z A hz).mul_mem (pow_mem_powCombinationSubring hz hd) (by simpa [z] using apply_mem_powCombinationSubring hz 0)
      · refine isPowCombination_of_forall_mem_powCombinationSubring hz (fun i => ?_) (hsp g' hg')
        simpa [z] using apply_mem_powCombinationSubring hz i.succ
    · simp only [PowIndependent, not_forall] at hI
      obtain ⟨c, hcA, hsum, hc0⟩ := hI
      let b : Fin p → R := fun j => ∑ J : Fin s → Fin p, monomialProd w J * c (Fin.cons j J) ^ p
      have hb : ∀ j, b j ∈ powCombinationSubring p w A hw := fun j => ⟨fun J => c (Fin.cons j J), fun J => hcA _, rfl⟩
      have hrel : ∑ j, b j * g ^ (j : ℕ) = 0 := by
        rw [← hsum, sum_eq_sum_sum_cons]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [monomialProd_cons]; ring
      have hne : ∃ j, b j ≠ 0 := by
        by_contra hne
        push Not at hne
        apply hc0
        funext I
        have h1 := hind (fun J => c (Fin.cons (I 0) J)) (fun J => hcA _) (hne (I 0))
        have h2 := congrFun h1 (Fin.tail I)
        simpa [Fin.cons_self_tail] using h2
      obtain ⟨e, he, he0, heg⟩ := exists_ne_zero_mul_mem_of_pow_mem (powCombinationSubring p w A hw) g (pow_mem_powCombinationSubring hw hgA) b hb hne hrel
      have heA : e ∈ A := mem_of_isPowCombination hw he
      refine ⟨s, w, hw, d * e, hind, A.mul_mem hd heA, mul_ne_zero hd0 he0, fun g' hg' => ?_⟩
      rcases List.mem_cons.1 hg' with rfl | hg'
      · have : (d * e) ^ p * g' = d ^ p * e ^ (p - 1) * (e * g') := by
          have h3 : e ^ p = e ^ (p - 1) * e := by
            rw [← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le]
          rw [mul_pow, h3]; ring
        rw [this]
        exact (powCombinationSubring p w A hw).mul_mem ((powCombinationSubring p w A hw).mul_mem (pow_mem_powCombinationSubring hw hd)
          ((powCombinationSubring p w A hw).pow_mem he _)) heg
      · have := isPowCombination_mul_pow (hsp g' hg') heA
        rwa [show d ^ p * g' * e ^ p = (d * e) ^ p * g' by ring] at this

lemma exists_powIndependent_pow_mul_isPowCombination (A : Subring R) {t : ℕ} (v : Fin t → R) (hv : ∀ i, v i ∈ A)
    (hspan : ∀ y ∈ A, IsPowCombination p v A y) :
    ∃ (s : ℕ) (w : Fin s → R) (hw : ∀ i, w i ∈ A) (d : R), PowIndependent p w A ∧ d ∈ A ∧ d ≠ 0 ∧
      ∀ y ∈ A, IsPowCombination p w A (d ^ p * y) := by
  classical
  obtain ⟨s, w, hw, d, hind, hd, hd0, hsp⟩ :=
    exists_powIndependent_pow_mul_isPowCombination_list (p := p) A ((Finset.univ : Finset (Fin t → Fin p)).toList.map (monomialProd v))
      (by
        intro g hg
        obtain ⟨I, -, rfl⟩ := List.mem_map.1 hg
        exact A.prod_mem fun i _ => A.pow_mem (hv i) _)
  refine ⟨s, w, hw, d, hind, hd, hd0, fun y hy => ?_⟩
  obtain ⟨c, hc, rfl⟩ := hspan y hy
  rw [Finset.mul_sum]
  refine isPowCombination_sum _ _ fun I _ => ?_
  rw [← mul_assoc]
  exact isPowCombination_mul_pow (hsp _ (List.mem_map.2 ⟨I, by simp, rfl⟩)) (hc I)

end

section
variable {κ R : Type u} [Field κ] [CommRing R] [IsDomain R] [Algebra κ R] {p : ℕ} [hp : Fact p.Prime]
  [CharP R p]

lemma isPowCombination_of_mem_adjoin {j n : ℕ} (u : Fin j → κ) (hu : ∀ x : κ, ∃ c : (Fin j → Fin p) → κ, x = ∑ I, monomialProd u I * c I ^ p)
    (x : Fin n → R) :
    ∃ hv : ∀ i, Fin.append (fun i => algebraMap κ R (u i)) x i ∈ (Algebra.adjoin κ (Set.range x)).toSubring,
      ∀ y ∈ (Algebra.adjoin κ (Set.range x)).toSubring,
        IsPowCombination p (Fin.append (fun i => algebraMap κ R (u i)) x) (Algebra.adjoin κ (Set.range x)).toSubring y := by
  set A := (Algebra.adjoin κ (Set.range x)).toSubring with hA
  set v := Fin.append (fun i => algebraMap κ R (u i)) x
  have hv : ∀ i, v i ∈ A := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [v, Fin.append_left]
      exact Subalgebra.algebraMap_mem _ _
    · simp only [v, Fin.append_right]
      exact Algebra.subset_adjoin ⟨i, rfl⟩
  refine ⟨hv, fun y hy => ?_⟩
  show y ∈ powCombinationSubring p v A hv
  rw [hA, Algebra.adjoin_eq_ring_closure] at hy
  refine (Subring.closure_le.2 ?_) hy
  rintro z (⟨r, rfl⟩ | ⟨i, rfl⟩)
  · obtain ⟨c, hc⟩ := hu r
    have h1 : IsPowCombination p (fun i => algebraMap κ R (u i)) A (algebraMap κ R r) := by
      refine ⟨fun I => algebraMap κ R (c I), fun I => Subalgebra.algebraMap_mem _ _, ?_⟩
      rw [hc]
      simp [monomialProd, map_sum, map_mul, map_prod, map_pow]
    refine isPowCombination_of_forall_mem_powCombinationSubring hv (fun i => ?_) h1
    have := apply_mem_powCombinationSubring hv (Fin.castAdd n i)
    simpa [v] using this
  · have := apply_mem_powCombinationSubring hv (Fin.natAdd j i)
    simpa [v] using this

end
end Desingularization.PolydiscAutomorphisms.AdditiveGroupInvariants
