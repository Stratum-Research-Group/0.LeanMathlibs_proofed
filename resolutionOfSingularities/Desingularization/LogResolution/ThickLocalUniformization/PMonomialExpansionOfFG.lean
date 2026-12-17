import Desingularization.LogResolution.ThickLocalUniformization.GaussTupleDefs
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisComponents
open scoped NNReal

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.GaussTupleExponents
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

variable {p : ℕ} [hp : Fact p.Prime] {κ K : Type u} [Field κ] [CharP κ p] [Field K] [CharP K p] [Algebra κ K]
  {ι : Type} [Fintype ι] [DecidableEq ι]

theorem exists_pow_mul_eq_sum_pMonomial_of_fg (hκ : IsFrobeniusFinite p κ) (t : ι → K) (A : Subalgebra κ K) (hA : A.FG)
    (hfr : ∀ f : K, ∃ g ∈ A, ∃ h ∈ A, f = g / h) (hsp : ∀ f ∈ A, ∃ a : (ι → Fin p) → K, f = ∑ I, pMonomial p t I * a I ^ p) :
    ∃ j ∈ A, j ≠ 0 ∧ ∀ a ∈ A, ∃ b : (ι → Fin p) → K, (∀ I, b I ∈ A) ∧ j ^ p * a = ∑ I, pMonomial p t I * b I ^ p := by
  classical
  obtain ⟨s, hs⟩ := exists_finset_eq_sum_pow_mul_of_isFrobeniusFinite hκ
  obtain ⟨g0, hg0⟩ := hA
  let G : Finset K := g0 ∪ s.image (algebraMap κ K)
  let g : Fin G.card → K := fun i => (G.equivFin.symm i : K)
  have hgA : ∀ i, g i ∈ A := fun i => by
    rcases Finset.mem_union.1 (G.equivFin.symm i).2 with h | h
    · exact hg0 ▸ Algebra.subset_adjoin h
    · obtain ⟨u, -, hu⟩ := Finset.mem_image.1 h
      show (G.equivFin.symm i : K) ∈ A
      rw [← hu]; exact A.algebraMap_mem u
  have hvar : ∀ x ∈ G, HasPBasisComponentsIn p g A x := fun x hx => by
    have := hasPBasisComponentsIn_prod_pow (p := p) g A hgA (Pi.single (G.equivFin ⟨x, hx⟩) 1)
    rw [Finset.prod_eq_single (G.equivFin ⟨x, hx⟩) (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp),
      Pi.single_eq_same, pow_one] at this
    simpa [g] using this
  have hall : ∀ x ∈ Algebra.adjoin κ (g0 : Set K), HasPBasisComponentsIn p g A x := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact hvar x (Finset.mem_union_left _ hx)
    | algebraMap c =>
      obtain ⟨f, hf⟩ := hs c
      rw [hf, map_sum]
      refine hasPBasisComponentsIn_sum g A _ _ fun u hu => ?_
      rw [map_mul, map_pow, mul_comm]
      exact hasPBasisComponentsIn_mul_pow g A (hvar _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu))) (A.algebraMap_mem _)
    | add x y _ _ hx hy => exact hasPBasisComponentsIn_add g A hx hy
    | mul x y _ _ hx hy => exact hasPBasisComponentsIn_mul g A hgA hx hy
  have hfr' : ∀ x : K, ∃ d ∈ A, d ≠ 0 ∧ x * d ∈ A := fun x => by
    obtain ⟨n, hn, d, hd, rfl⟩ := hfr x
    by_cases h0 : d = 0
    · exact ⟨1, A.one_mem, one_ne_zero, by simp [h0]⟩
    · exact ⟨d, hd, h0, by rwa [div_mul_cancel₀ _ h0]⟩
  choose d hdA hd0 hdx using hfr'
  have hm : ∀ J, pMonomial p g J ∈ A := fun J => Subalgebra.prod_mem _ fun i _ => A.pow_mem (hgA i) _
  choose c hc using fun J => hsp _ (hm J)
  let j : K := ∏ z : (Fin G.card → Fin p) × (ι → Fin p), d (c z.1 z.2)
  have hj : ∀ J I, c J I * j ∈ A := fun J I => by
    rw [show j = d (c J I) * ∏ z ∈ Finset.univ.erase (J, I), d (c z.1 z.2) from
      (Finset.mul_prod_erase Finset.univ (fun z : (Fin G.card → Fin p) × (ι → Fin p) => d (c z.1 z.2))
        (Finset.mem_univ (J, I))).symm, ← mul_assoc]
    exact A.mul_mem (hdx _) (Subalgebra.prod_mem _ fun z _ => hdA _)
  refine ⟨j, Subalgebra.prod_mem _ fun z _ => hdA _, Finset.prod_ne_zero_iff.2 fun z _ => hd0 _, fun a ha => ?_⟩
  obtain ⟨y, hy, rfl⟩ := hall a (hg0.symm ▸ ha)
  rw [Finset.mul_sum]
  refine hasPBasisComponentsIn_sum t A _ _ fun J _ => ?_
  rw [← mul_assoc]
  refine hasPBasisComponentsIn_mul_pow t A ⟨fun I => c J I * j, hj J, ?_⟩ (hy J)
  rw [hc J, Finset.mul_sum]
  exact Finset.sum_congr rfl fun I _ => by ring

theorem exists_mem_eq_mul_of_mul_eq_sum_pMonomial {t : ι → K} (hI : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPIndependent p t) (R : Subalgebra κ K) (hR : PSpansWithin p (R : Set K) t) (i₀ : ι)
    (c : K) (hc : c ∈ R) (b : (ι → Fin p) → K) (hb : t i₀ * c = ∑ I, pMonomial p t I * b I ^ p) (I : ι → Fin p)
    (h0 : (I i₀ : ℕ) = 0) : ∃ y ∈ R, b I = t i₀ * y := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨a, ha, rfl⟩ := hR c hc
  let sh : (ι → Fin p) ≃ (ι → Fin p) := Equiv.addRight (Pi.single i₀ 1)
  let b' : (ι → Fin p) → K := fun J => if (J i₀ : ℕ) = 0 then t i₀ * a (sh.symm J) else a (sh.symm J)
  have key : t i₀ * ∑ I, pMonomial p t I * a I ^ p = ∑ J, pMonomial p t J * b' J ^ p := by
    rw [← sh.sum_comp (fun J => pMonomial p t J * b' J ^ p), Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    have hs : ∀ i, i ≠ i₀ → sh J i = J i := fun i hi => by simp [sh, Pi.single_eq_of_ne hi]
    have hs0 : ((sh J i₀ : Fin p) : ℕ) = (J i₀ + 1) % p := by
      simp [sh, Fin.val_add, Nat.mod_eq_of_lt hp.out.one_lt]
    have e1 : ∀ L : ι → Fin p, pMonomial p t L = t i₀ ^ (L i₀ : ℕ) * ∏ i ∈ Finset.univ.erase i₀, t i ^ (L i : ℕ) := fun L =>
      (Finset.mul_prod_erase Finset.univ (fun i => t i ^ (L i : ℕ)) (Finset.mem_univ i₀)).symm
    have e2 : ∏ i ∈ Finset.univ.erase i₀, t i ^ (sh J i : ℕ) = ∏ i ∈ Finset.univ.erase i₀, t i ^ (J i : ℕ) :=
      Finset.prod_congr rfl fun i hi => by rw [hs i (Finset.ne_of_mem_erase hi)]
    simp only [b', Equiv.symm_apply_apply]
    rw [e1 (sh J), e1 J, e2, hs0]
    rcases (Nat.succ_le_of_lt (J i₀).2).lt_or_eq with h | h
    · have h' : (J i₀ : ℕ) + 1 < p := h
      rw [Nat.mod_eq_of_lt h', if_neg (Nat.succ_ne_zero _), pow_succ]; ring
    · have h' : (J i₀ : ℕ) + 1 = p := h
      rw [h', Nat.mod_self, if_pos rfl, mul_pow]
      have : t i₀ ^ p = t i₀ * t i₀ ^ (J i₀ : ℕ) := by rw [← pow_succ', h']
      rw [this]; ring
  have := congrFun (eq_of_sum_pMonomial_mul_pow_eq_of_isPIndependent hI b b' (hb.symm.trans key)) I
  exact ⟨a (sh.symm I), ha _, by rw [this]; simp only [b', h0, if_true]⟩

end Desingularization.LogResolution.ThickLocalUniformization.GaussTupleExponents
