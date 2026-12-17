import Desingularization.LogResolution.ThickLocalUniformization.CountableNearbyFiberDefs
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ThickComponents
open scoped NNReal
universe u v
namespace Desingularization.LogResolution.ThickLocalUniformization.FrobeniusComponents

section
variable {p : ℕ} [hp : Fact p.Prime] {K : Type u} [Field K] [CharP K p] {D : ℕ}

noncomputable def ofComponents (p : ℕ) (t : Fin D → K) (a : (Fin D → Fin p) → K) : K :=
  ∑ I, (∏ i, t i ^ (I i : ℕ)) * a I ^ p

theorem ofComponents_add (t : Fin D → K) (a b : (Fin D → Fin p) → K) :
    ofComponents p t (fun I => a I + b I) = ofComponents p t a + ofComponents p t b := by
  simp only [ofComponents, add_pow_char, mul_add, Finset.sum_add_distrib]

theorem ofComponents_const_mul (t : Fin D → K) (c : K) (a : (Fin D → Fin p) → K) :
    ofComponents p t (fun I => c * a I) = c ^ p * ofComponents p t a := by
  simp only [ofComponents, mul_pow, Finset.mul_sum]
  exact Finset.sum_congr rfl fun I _ => by ring

theorem natCast_pow_char (n : ℕ) : (n : K) ^ p = n := by
  rw [← frobenius_def, map_natCast]

theorem ofComponents_eq_of_eq_zero_of_ne (t : Fin D → K) (J : Fin D → Fin p) (a : (Fin D → Fin p) → K) (h : ∀ I, I ≠ J → a I = 0) :
    ofComponents p t a = (∏ i, t i ^ (J i : ℕ)) * a J ^ p := by
  unfold ofComponents
  refine Finset.sum_eq_single J (fun I _ hI => ?_) (fun h => absurd (Finset.mem_univ _) h)
  rw [h I hI, zero_pow hp.out.ne_zero, mul_zero]

theorem eq_zero_of_ofComponents_eq_zero {t : Fin D → K} (ht : IsPBasis p t) (a : (Fin D → Fin p) → K) (h : ofComponents p t a = 0) : a = 0 := by
  obtain ⟨a₀, -, hu⟩ := ht 0
  have h1 := hu a h.symm
  have h2 := hu 0 (by simp [hp.out.ne_zero])
  rw [h1, h2]

theorem prod_pow_ne_zero_of_isPBasis {t : Fin D → K} (ht : IsPBasis p t) (J : Fin D → Fin p) : (∏ i, t i ^ (J i : ℕ)) ≠ 0 := by
  classical
  intro h0
  have := eq_zero_of_ofComponents_eq_zero ht (fun I => if I = J then 1 else 0) (by
    rw [ofComponents_eq_of_eq_zero_of_ne t J _ (fun I hI => if_neg hI), h0, zero_mul])
  have h1 := congrFun this J
  simp at h1

theorem ne_zero_of_isPBasis {t : Fin D → K} (ht : IsPBasis p t) (i : Fin D) : t i ≠ 0 := by
  classical
  intro h0
  apply prod_pow_ne_zero_of_isPBasis ht (fun _ => ⟨1, hp.out.one_lt⟩)
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0])

def BoundedMultipliers (p : ℕ) (v : Valuation K ℝ≥0) (t : Fin D → K) (l : (Fin D → Fin p) → K) : Prop :=
  ∃ C : ℝ≥0, ∀ a, v (ofComponents p t fun I => l I * a I) ≤ C * v (ofComponents p t a)

variable {v : Valuation K ℝ≥0} {t : Fin D → K}

theorem BoundedMultipliers.const (c : K) : BoundedMultipliers p v t fun _ => c :=
  ⟨v c ^ p, fun a => by rw [ofComponents_const_mul, map_mul, map_pow]⟩

theorem BoundedMultipliers.add {l m : (Fin D → Fin p) → K} (hl : BoundedMultipliers p v t l) (hm : BoundedMultipliers p v t m) :
    BoundedMultipliers p v t fun I => l I + m I := by
  obtain ⟨C, hC⟩ := hl
  obtain ⟨C', hC'⟩ := hm
  refine ⟨C + C', fun a => ?_⟩
  have : (fun I => (l I + m I) * a I) = fun I => l I * a I + m I * a I := funext fun I => by ring
  rw [this, ofComponents_add]
  refine (v.map_add _ _).trans (max_le ((hC a).trans ?_) ((hC' a).trans ?_))
  · gcongr; exact le_self_add
  · gcongr; exact le_add_self

theorem BoundedMultipliers.mul {l m : (Fin D → Fin p) → K} (hl : BoundedMultipliers p v t l) (hm : BoundedMultipliers p v t m) :
    BoundedMultipliers p v t fun I => l I * m I := by
  obtain ⟨C, hC⟩ := hl
  obtain ⟨C', hC'⟩ := hm
  refine ⟨C * C', fun a => ?_⟩
  have : (fun I => (l I * m I) * a I) = fun I => l I * (m I * a I) := funext fun I => by ring
  rw [this, mul_assoc]
  refine (hC _).trans ?_
  gcongr
  exact hC' a

theorem BoundedMultipliers.prod {ι : Type} (s : Finset ι) (l : ι → (Fin D → Fin p) → K) (h : ∀ x ∈ s, BoundedMultipliers p v t (l x)) :
    BoundedMultipliers p v t fun I => ∏ x ∈ s, l x I := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using BoundedMultipliers.const (p := p) (v := v) (t := t) 1
  | insert x s hx ih =>
    simp only [Finset.prod_insert hx]
    exact (h x (Finset.mem_insert_self _ _)).mul (ih fun y hy => h y (Finset.mem_insert_of_mem hy))

theorem eq_of_natCast_val_eq {m n : Fin p} (h : ((m : ℕ) : K) = ((n : ℕ) : K)) : m = n :=
  Fin.ext (CharP.natCast_injOn_Iio K p m.2 n.2 h)

theorem isThick_of_boundedMultipliers_natCast (ht : IsPBasis p t) (h : ∀ i, BoundedMultipliers p v t fun I => ((I i : ℕ) : K)) : IsThick p v := by
  classical
  have key : ∀ J : Fin D → Fin p, ∃ c : ℝ≥0, 0 < c ∧ ∀ a, c * v (a J) ^ p ≤ v (ofComponents p t a) := by
    intro J
    let l : (Fin D → Fin p) → K := fun I => ∏ i, ∏ m ∈ Finset.univ.erase (J i), (((I i : ℕ) : K) + -((m : ℕ) : K))
    have hl : BoundedMultipliers p v t l :=
      BoundedMultipliers.prod Finset.univ (fun i I => ∏ m ∈ Finset.univ.erase (J i), (((I i : ℕ) : K) + -((m : ℕ) : K)))
        fun i _ => BoundedMultipliers.prod _ (fun (m : Fin p) I => ((I i : ℕ) : K) + -((m : ℕ) : K))
          fun m _ => (h i).add (BoundedMultipliers.const _)
    have h0 : ∀ I, I ≠ J → l I = 0 := by
      intro I hI
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hI
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩) (by ring))
    have h1 : l J ≠ 0 := by
      refine Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun m hm hz => ?_
      exact (Finset.mem_erase.1 hm).1 (eq_of_natCast_val_eq (K := K) (by linear_combination hz)).symm
    obtain ⟨C, hC⟩ := hl
    have hx : 0 < v (∏ i, t i ^ (J i : ℕ)) * v (l J) ^ p :=
      mul_pos (pos_iff_ne_zero.2 ((v.ne_zero_iff).2 (prod_pow_ne_zero_of_isPBasis ht J)))
        (pow_pos (pos_iff_ne_zero.2 ((v.ne_zero_iff).2 h1)) _)
    refine ⟨v (∏ i, t i ^ (J i : ℕ)) * v (l J) ^ p / (C + 1), div_pos hx (by positivity), fun a => ?_⟩
    have h2 := hC a
    rw [ofComponents_eq_of_eq_zero_of_ne t J _ (fun I hI => by rw [h0 I hI, zero_mul]), map_mul, map_pow, map_mul, mul_pow] at h2
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
    refine h2.trans ?_
    rw [mul_comm]
    gcongr
    exact le_self_add
  choose c hc0 hc using key
  have hne : (Finset.univ : Finset (Fin D → Fin p)).Nonempty := ⟨fun _ => ⟨0, hp.out.pos⟩, Finset.mem_univ _⟩
  obtain ⟨J₀, -, hJ₀⟩ := Finset.exists_min_image Finset.univ c hne
  refine Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.isThick_of_components p v t ht (c J₀) (hc0 J₀) fun a I => le_trans ?_ (hc I a)
  gcongr
  exact hJ₀ I (Finset.mem_univ _)
end

end Desingularization.LogResolution.ThickLocalUniformization.FrobeniusComponents
