import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydisc
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.OpenAndClosedMoves
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LocalizationAt
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K']

noncomputable def laurentMonomial {l : ℕ} (v : Fin l → K') (d : Fin l →₀ ℤ) : K' := ∏ i, v i ^ d i

theorem laurentMonomial_add {l : ℕ} {v : Fin l → K'} (hv : ∀ i, v i ≠ 0) (d e : Fin l →₀ ℤ) :
    laurentMonomial v (d + e) = laurentMonomial v d * laurentMonomial v e := by
  unfold laurentMonomial
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finsupp.add_apply, zpow_add₀ (hv i)]

theorem laurentMonomial_ne_zero {l : ℕ} {v : Fin l → K'} (hv : ∀ i, v i ≠ 0) (d : Fin l →₀ ℤ) : laurentMonomial v d ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hv i)

theorem laurentMonomial_zero {l : ℕ} (v : Fin l → K') : laurentMonomial v 0 = 1 := by simp [laurentMonomial]

theorem laurentMonomial_neg {l : ℕ} {v : Fin l → K'} (hv : ∀ i, v i ≠ 0) (d : Fin l →₀ ℤ) :
    laurentMonomial v (-d) = (laurentMonomial v d)⁻¹ := by
  have h := laurentMonomial_add hv d (-d)
  rw [add_neg_cancel, laurentMonomial_zero] at h
  exact eq_inv_of_mul_eq_one_right h.symm

variable {l : ℕ} (G : TorusGrading k K' l)

theorem zpow_mem_piece {x : K'} (hx0 : x ≠ 0) {d : Fin l → ℤ} (hx : x ∈ G.pc d) (n : ℤ) :
    x ^ n ∈ G.pc (n • d) := by
  induction n using Int.induction_on with
  | zero => simpa using G.one
  | succ n ih =>
    rw [zpow_add_one₀ hx0, add_smul, one_smul]
    exact G.mul _ _ _ _ ih hx
  | pred n ih =>
    rw [zpow_sub_one₀ hx0, sub_smul, one_smul, sub_eq_add_neg]
    exact G.mul _ _ _ _ ih (G.inv _ _ hx)

theorem laurentMonomial_mem_piece {v : Fin l → K'} (hv : ∀ i, v i ≠ 0) (hdeg : ∀ i, v i ∈ G.pc (Pi.single i 1))
    (d : Fin l →₀ ℤ) : laurentMonomial v d ∈ G.pc (⇑d) := by
  have key : ∀ s : Finset (Fin l), ∏ i ∈ s, v i ^ d i ∈ G.pc (∑ i ∈ s, Pi.single i (d i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using G.one
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      refine G.mul _ _ _ _ ?_ ih
      have h := zpow_mem_piece G (hv a) (hdeg a) (d a)
      have e : (d a) • (Pi.single a (1 : ℤ) : Fin l → ℤ) = Pi.single a (d a) := by
        ext j
        by_cases h : j = a
        · subst h; simp
        · simp [h]
      rwa [e] at h
  have e2 : (∑ i, Pi.single i (d i) : Fin l → ℤ) = ⇑d := Finset.univ_sum_single (⇑d)
  have := key Finset.univ
  rwa [e2] at this

theorem eq_zero_of_sum_eq_zero_of_injOn_degree {ι : Type*} (s : Finset ι) (deg : ι → (Fin l → ℤ)) (hdeg : Set.InjOn deg s)
    (x : ι → K') (hx : ∀ i ∈ s, x i ∈ G.pc (deg i)) (h0 : ∑ i ∈ s, x i = 0) :
    ∀ i ∈ s, x i = 0 := by
  classical
  intro i hi
  have hsplit : x i = -∑ j ∈ s.erase i, x j := by
    rw [← Finset.add_sum_erase s x hi] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hmem : x i ∈ ⨆ (e : Fin l → ℤ) (_ : e ≠ deg i), G.pc e := by
    rw [hsplit]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj => ?_)
    have hne : deg j ≠ deg i := fun h =>
      (Finset.ne_of_mem_erase hj) (hdeg (Finset.mem_of_mem_erase hj) hi h)
    exact Submodule.mem_iSup_of_mem (deg j)
      (Submodule.mem_iSup_of_mem hne (hx j (Finset.mem_of_mem_erase hj)))
  have hd := G.indep (deg i)
  exact (Submodule.disjoint_def.1 hd) _ (hx i hi) hmem
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  [Algebra K K'] [IsScalarTower k K K']

theorem exists_algebraMap_eq_of_mem_piece_zero {l : ℕ} (G : TorusGrading k K' l) (v : Fin l → K') (hv : ∀ i, v i ≠ 0)
    (hdeg : ∀ i, v i ∈ G.pc (Pi.single i 1)) (hK : ∀ f : K, algebraMap K K' f ∈ G.pc 0)
    (hgen : IntermediateField.adjoin K (Set.range v) = ⊤) {x : K'} (hx : x ∈ G.pc 0) :
    ∃ β : K, algebraMap K K' β = x := by
  classical
  have hxt : x ∈ IntermediateField.adjoin K (Set.range v) := by rw [hgen]; trivial
  obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_range_iff K v x).1 hxt
  by_cases hs : MvPolynomial.aeval v s = 0
  · refine ⟨0, ?_⟩
    rw [hrs, hs, div_zero, map_zero]
  have hxs : x * MvPolynomial.aeval v s = MvPolynomial.aeval v r := by
    rw [hrs, div_mul_cancel₀ _ hs]
  set mon : (Fin l →₀ ℕ) → K' := fun m => ∏ i, v i ^ m i with hmon
  have hmonm : ∀ m : Fin l →₀ ℕ, m.prod (fun n e => v n ^ e) = mon m := fun m =>
    Finsupp.prod_fintype _ _ (fun i => pow_zero _)
  have hev : ∀ (q : MvPolynomial (Fin l) K) (T : Finset (Fin l →₀ ℕ)), q.support ⊆ T →
      MvPolynomial.aeval v q = ∑ m ∈ T, algebraMap K K' (q.coeff m) * mon m := by
    intro q T hqT
    conv_lhs => rw [q.as_sum]
    rw [map_sum, Finset.sum_subset hqT
      (fun m _ hm => by rw [MvPolynomial.notMem_support_iff.1 hm]; simp)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.aeval_monomial, hmonm]
  set T := r.support ∪ s.support
  have hT : ∀ q, q = r ∨ q = s →
      MvPolynomial.aeval v q = ∑ m ∈ T, algebraMap K K' (q.coeff m) * mon m := by
    rintro q (rfl | rfl)
    · exact hev _ T Finset.subset_union_left
    · exact hev _ T Finset.subset_union_right
  have hsum : ∑ m ∈ T, (x * algebraMap K K' (s.coeff m) - algebraMap K K' (r.coeff m)) * mon m
      = 0 := by
    have := hxs
    rw [hT s (Or.inr rfl), hT r (Or.inl rfl), Finset.mul_sum] at this
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at this
    rw [← this]
    exact Finset.sum_congr rfl fun m _ => by ring
  have hmondeg : ∀ m : Fin l →₀ ℕ, mon m ∈ G.pc (fun i => (m i : ℤ)) := by
    intro m
    have h := laurentMonomial_mem_piece G hv hdeg (m.mapRange (fun n : ℕ => (n : ℤ)) (by simp))
    have e : laurentMonomial v (m.mapRange (fun n : ℕ => (n : ℤ)) (by simp)) = mon m := by
      simp only [laurentMonomial, hmon, Finsupp.mapRange_apply, zpow_natCast]
    rw [e] at h
    convert h using 2
    ext i; simp
  have hind := eq_zero_of_sum_eq_zero_of_injOn_degree G T (fun m i => (m i : ℤ))
    (fun m _ m' _ h => Finsupp.ext fun i => by
      have := congrFun h i; simp only at this; exact_mod_cast this) _
    (fun m _ => by
      have h1 : x * algebraMap K K' (s.coeff m) - algebraMap K K' (r.coeff m) ∈ G.pc 0 :=
        Submodule.sub_mem _ (by simpa using G.mul 0 0 _ _ hx (hK _)) (hK _)
      simpa using G.mul 0 _ _ _ h1 (hmondeg m)) hsum
  have hs0 : s ≠ 0 := by rintro rfl; exact hs (map_zero _)
  obtain ⟨m, hm'⟩ := MvPolynomial.ne_zero_iff.1 hs0
  have hm : m ∈ s.support := MvPolynomial.mem_support_iff.2 hm'
  have hmT : m ∈ T := by simp [T, hm]
  have hmon0 : mon m ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hv i)
  have e := hind m hmT
  rw [mul_eq_zero, or_iff_left hmon0, sub_eq_zero] at e
  have hsm : algebraMap K K' (s.coeff m) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (algebraMap K K').injective]; exact hm'
  refine ⟨r.coeff m / s.coeff m, ?_⟩
  rw [map_div₀, ← e, mul_div_cancel_right₀ _ hsm]

theorem exists_eq_algebraMap_mul_laurentMonomial_of_mem_piece {l : ℕ} (G : TorusGrading k K' l) (v : Fin l → K') (hv : ∀ i, v i ≠ 0)
    (hdeg : ∀ i, v i ∈ G.pc (Pi.single i 1)) (hK : ∀ f : K, algebraMap K K' f ∈ G.pc 0)
    (hgen : IntermediateField.adjoin K (Set.range v) = ⊤) (d : Fin l →₀ ℤ) {x : K'}
    (hx : x ∈ G.pc (⇑d)) :
    ∃ β : K, x = algebraMap K K' β * laurentMonomial v d := by
  have h1 : x * (laurentMonomial v d)⁻¹ ∈ G.pc 0 := by
    have := G.mul _ _ _ _ hx (G.inv _ _ (laurentMonomial_mem_piece G hv hdeg d))
    rwa [add_neg_cancel] at this
  obtain ⟨β, hβ⟩ := exists_algebraMap_eq_of_mem_piece_zero G v hv hdeg hK hgen h1
  exact ⟨β, by rw [hβ, inv_mul_cancel_right₀ (laurentMonomial_ne_zero hv d)]⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation
