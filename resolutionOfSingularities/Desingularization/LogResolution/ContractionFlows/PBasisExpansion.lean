import Desingularization.LogResolution.ContractionFlows.PBasisExpChar
open IntermediateField
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.PBasisExpansion

section
variable {k L : Type u} [Field k] [Field L] [Algebra k L] {p : ℕ} [hp : Fact p.Prime] [CharP L p]
  {l : ℕ} (tb : Fin l → L)

noncomputable def basisMonomial (I : Fin l → Fin p) : L := ∏ i, tb i ^ (I i : ℕ)

def HasPBasisExpansion (B : IntermediateField k L) (x : L) : Prop :=
  ∃ β : (Fin l → Fin p) → L, (∀ I, β I ∈ B) ∧ x = ∑ I, basisMonomial tb I * β I ^ p

variable {tb} (B : IntermediateField k L)

theorem hasPBasisExpansion_zero : HasPBasisExpansion (p := p) tb B 0 :=
  ⟨fun _ => 0, fun _ => zero_mem B, by simp [zero_pow hp.out.ne_zero]⟩

theorem hasPBasisExpansion_add {x y : L} (hx : HasPBasisExpansion (p := p) tb B x) (hy : HasPBasisExpansion (p := p) tb B y) :
    HasPBasisExpansion (p := p) tb B (x + y) := by
  obtain ⟨β, hβ, rfl⟩ := hx
  obtain ⟨γ, hγ, rfl⟩ := hy
  refine ⟨β + γ, fun I => add_mem (hβ I) (hγ I), ?_⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Pi.add_apply, add_pow_char, mul_add]

theorem hasPBasisExpansion_mul_pow {x c : L} (hx : HasPBasisExpansion (p := p) tb B x) (hc : c ∈ B) :
    HasPBasisExpansion (p := p) tb B (x * c ^ p) := by
  obtain ⟨β, hβ, rfl⟩ := hx
  refine ⟨fun I => β I * c, fun I => mul_mem (hβ I) hc, ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [mul_pow, mul_assoc]

def zeroExponent : Fin l → Fin p := fun _ => ⟨0, hp.out.pos⟩

theorem basisMonomial_zeroExponent : basisMonomial (p := p) tb zeroExponent = 1 := by simp [basisMonomial, zeroExponent]

theorem hasPBasisExpansion_one : HasPBasisExpansion (p := p) tb B 1 := by
  refine ⟨fun I => if I = zeroExponent then 1 else 0, fun I => by dsimp only; split_ifs <;> simp, ?_⟩
  have : ∀ I : Fin l → Fin p, basisMonomial tb I * (if I = zeroExponent then (1 : L) else 0) ^ p =
      if I = zeroExponent then basisMonomial tb I else 0 := fun I => by
    split_ifs <;> simp [zero_pow hp.out.ne_zero]
  simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, if_true, basisMonomial_zeroExponent]

def unitExponent (i : Fin l) : Fin l → Fin p := fun j => if j = i then ⟨1, hp.out.one_lt⟩ else ⟨0, hp.out.pos⟩

theorem basisMonomial_unitExponent (i : Fin l) : basisMonomial (p := p) tb (unitExponent i) = tb i := by
  rw [basisMonomial, Finset.prod_eq_single i]
  · simp [unitExponent]
  · intro j _ hj; simp [unitExponent, hj]
  · simp

theorem hasPBasisExpansion_generator (htb : ∀ i, tb i ∈ B) (i : Fin l) : HasPBasisExpansion (p := p) tb B (tb i) := by
  refine ⟨fun I => if I = unitExponent i then 1 else 0, fun I => by dsimp only; split_ifs <;> simp, ?_⟩
  have : ∀ I : Fin l → Fin p, basisMonomial tb I * (if I = unitExponent i then (1 : L) else 0) ^ p =
      if I = unitExponent i then basisMonomial tb I else 0 := fun I => by
    split_ifs <;> simp [zero_pow hp.out.ne_zero]
  simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, if_true, basisMonomial_unitExponent]

def digitSum (I J : Fin l → Fin p) : Fin l → Fin p := fun i => ⟨((I i : ℕ) + J i) % p, Nat.mod_lt _ hp.out.pos⟩

theorem basisMonomial_mul (I J : Fin l → Fin p) :
    basisMonomial tb I * basisMonomial tb J = basisMonomial tb (digitSum I J) * (∏ i, tb i ^ (((I i : ℕ) + J i) / p)) ^ p := by
  simp only [basisMonomial, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_add, ← pow_mul, ← pow_add]
  congr 1
  simp only [digitSum]
  exact (Nat.mod_add_div' _ p).symm

theorem hasPBasisExpansion_mul (htb : ∀ i, tb i ∈ B) {x y : L} (hx : HasPBasisExpansion (p := p) tb B x)
    (hy : HasPBasisExpansion (p := p) tb B y) : HasPBasisExpansion (p := p) tb B (x * y) := by
  classical
  obtain ⟨β, hβ, rfl⟩ := hx
  obtain ⟨γ, hγ, rfl⟩ := hy
  let w : (Fin l → Fin p) × (Fin l → Fin p) → L := fun IJ =>
    β IJ.1 * γ IJ.2 * ∏ i, tb i ^ (((IJ.1 i : ℕ) + IJ.2 i) / p)
  have hw : ∀ IJ, w IJ ∈ B := fun IJ =>
    mul_mem (mul_mem (hβ _) (hγ _)) (prod_mem fun i _ => pow_mem (htb i) _)
  refine ⟨fun K => ∑ IJ ∈ Finset.univ.filter (fun IJ => digitSum IJ.1 IJ.2 = K), w IJ,
    fun K => sum_mem fun IJ _ => hw IJ, ?_⟩
  have h1 : (∑ I, basisMonomial tb I * β I ^ p) * (∑ J, basisMonomial tb J * γ J ^ p) =
      ∑ IJ : (Fin l → Fin p) × (Fin l → Fin p), basisMonomial tb (digitSum IJ.1 IJ.2) * w IJ ^ p := by
    rw [Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
    have := basisMonomial_mul (tb := tb) I J
    simp only [w, mul_pow]
    calc basisMonomial tb I * β I ^ p * (basisMonomial tb J * γ J ^ p) = (basisMonomial tb I * basisMonomial tb J) * (β I ^ p * γ J ^ p) := by ring
      _ = _ := by rw [this]; ring
  rw [h1, ← Finset.sum_fiberwise Finset.univ (fun IJ => digitSum IJ.1 IJ.2)]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [sum_pow_char, Finset.mul_sum]
  refine Finset.sum_congr rfl fun IJ hMemFilter => ?_
  rw [(Finset.mem_filter.1 hMemFilter).2]

theorem hasPBasisExpansion_pow (htb : ∀ i, tb i ∈ B) {x : L} (hx : HasPBasisExpansion (p := p) tb B x) (n : ℕ) :
    HasPBasisExpansion (p := p) tb B (x ^ n) := by
  induction n with
  | zero => simpa using hasPBasisExpansion_one B
  | succ n ih => rw [pow_succ]; exact hasPBasisExpansion_mul B htb ih hx

theorem hasPBasisExpansion_inv (htb : ∀ i, tb i ∈ B) {x : L} (hxB : x ∈ B) (hx : HasPBasisExpansion (p := p) tb B x) :
    HasPBasisExpansion (p := p) tb B x⁻¹ := by
  rcases eq_or_ne x 0 with rfl | h0
  · simpa using hasPBasisExpansion_zero (p := p) (tb := tb) B
  have e : x⁻¹ = x ^ (p - 1) * (x⁻¹) ^ p := by
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.out.one_lt; omega⟩
    rw [hq, Nat.add_sub_cancel, pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ h0, one_pow, one_mul]
  rw [e]
  exact hasPBasisExpansion_mul_pow B (hasPBasisExpansion_pow B htb hx _) (inv_mem hxB)

theorem hasPBasisExpansion_of_mem_adjoin [PerfectField k] {x : L} (hx : x ∈ adjoin k (Set.range tb)) :
    HasPBasisExpansion (p := p) tb (adjoin k (Set.range tb)) x := by
  set B := adjoin k (Set.range tb)
  have htb : ∀ i, tb i ∈ B := fun i => subset_adjoin k _ ⟨i, rfl⟩
  haveI : CharP k p := (algebraMap k L).charP (algebraMap k L).injective p
  haveI : PerfectRing k p := PerfectField.toPerfectRing p
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hasPBasisExpansion_generator B htb i
  | algebraMap c =>
    obtain ⟨c', rfl⟩ := surjective_frobenius k p c
    have := hasPBasisExpansion_mul_pow B (hasPBasisExpansion_one (p := p) (tb := tb) B) (IntermediateField.algebraMap_mem B c')
    simpa [frobenius_def] using this
  | add x y _ _ hx hy => exact hasPBasisExpansion_add B hx hy
  | inv x hxm hx => exact hasPBasisExpansion_inv B htb hxm hx
  | mul x y _ _ hx hy => exact hasPBasisExpansion_mul B htb hx hy
end

section
variable {L : Type u} [Field L] {p : ℕ} [hp : Fact p.Prime] {l m : ℕ} {tb : Fin l → L} {y : Fin m → L}

theorem coeff_eq_zero_of_sum_basisMonomial_mul_pow_eq_zero (h : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim tb y)) (c : (Fin l → Fin p) → L)
    (hc : ∑ I, basisMonomial tb I * c I ^ p = 0) (I : Fin l → Fin p) : c I = 0 := by
  classical
  let J0 : Fin m → Fin p := fun _ => ⟨0, hp.out.pos⟩
  let e := (Equiv.sumArrowEquivProdArrow (Fin l) (Fin m) (Fin p)).symm
  let a : (Fin l ⊕ Fin m → Fin p) → L := fun I' =>
    if (fun j => I' (Sum.inr j)) = J0 then c (fun i => I' (Sum.inl i)) else 0
  have hmon : ∀ (I : Fin l → Fin p) (J : Fin m → Fin p),
      (∏ s, Sum.elim tb y s ^ (e (I, J) s : ℕ)) = basisMonomial tb I * ∏ j, y j ^ (J j : ℕ) := by
    intro I J
    rw [Fintype.prod_sum_type]
    simp [e, basisMonomial, Equiv.sumArrowEquivProdArrow]
  have hrep : (0 : L) = ∑ I', (∏ s, Sum.elim tb y s ^ (I' s : ℕ)) * a I' ^ p := by
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    rw [← hc]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.sum_eq_single J0]
    · rw [hmon]
      have ha : a (e (I, J0)) = c I := by
        simp [a, e, Equiv.sumArrowEquivProdArrow]
      rw [ha]
      simp [J0]
    · intro J _ hJ
      have ha : a (e (I, J)) = 0 := by
        simp [a, e, Equiv.sumArrowEquivProdArrow, hJ]
      rw [ha, zero_pow hp.out.ne_zero, mul_zero]
    · simp
  have hrep0 : (0 : L) = ∑ I' : (Fin l ⊕ Fin m → Fin p), (∏ s, Sum.elim tb y s ^ (I' s : ℕ)) *
      (0 : (Fin l ⊕ Fin m → Fin p) → L) I' ^ p := by
    simp [zero_pow hp.out.ne_zero]
  obtain ⟨a0, -, hu⟩ := h 0
  have h1 := hu a hrep
  have h2 := hu _ hrep0
  have h3 : a (e (I, J0)) = 0 := by rw [h1, ← h2]; rfl
  simpa [a, e, Equiv.sumArrowEquivProdArrow] using h3
end

end Desingularization.LogResolution.ArtinSchreierFlows.PBasisExpansion
