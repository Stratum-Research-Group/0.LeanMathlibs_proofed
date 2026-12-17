import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisExpansion
open Finset

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

universe u

variable {p : ℕ} [hp : Fact p.Prime]

section
variable {R : Type u} [CommRing R] [CharP R p] {ι : Type} [Fintype ι] [DecidableEq ι] {t : ι → R}
variable {C : Type u} [CommRing C] [CharP C p]

noncomputable def frobeniusQuotient (J J' : Ideal C) (h : ∀ x ∈ J, x ^ p ∈ J') : C ⧸ J →+* C ⧸ J' :=
  Ideal.Quotient.lift J ((Ideal.Quotient.mk J').comp (frobenius C p))
    (fun x hx => by simpa [frobenius_def] using Ideal.Quotient.eq_zero_iff_mem.mpr (h x hx))

theorem frobeniusQuotient_mk (J J' : Ideal C) (h : ∀ x ∈ J, x ^ p ∈ J') (x : C) :
    frobeniusQuotient J J' h (Ideal.Quotient.mk J x) = Ideal.Quotient.mk J' (x ^ p) := by
  simp [frobeniusQuotient, frobenius_def]

theorem factor_frobeniusQuotient (J J' : Ideal C) (h : ∀ x ∈ J, x ^ p ∈ J') (hle : J' ≤ J) (x : C ⧸ J) :
    Ideal.Quotient.factor hle (frobeniusQuotient J J' h x) = x ^ p := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [frobeniusQuotient_mk, Ideal.Quotient.factor_mk, map_pow]

theorem exists_lift_quotient_of_pow_mem (ht : IsPBasis p t) (J J' : Ideal C) (h : ∀ x ∈ J, x ^ p ∈ J') (hle : J' ≤ J)
    (v : ι → C) (ψ : R →+* C ⧸ J) (hψ : ∀ i, ψ (t i) = Ideal.Quotient.mk J (v i)) :
    ∃ ψ' : R →+* C ⧸ J', (∀ i, ψ' (t i) = Ideal.Quotient.mk J' (v i)) ∧
      (Ideal.Quotient.factor hle).comp ψ' = ψ := by
  set u : ι → C ⧸ J' := fun i => Ideal.Quotient.mk J' (v i) with hu
  set F : R → C ⧸ J' := fun f => ∑ I, pMonomial p u I * frobeniusQuotient J J' h (ψ (components ht f I)) with hF
  have hadd : ∀ f g, F (f + g) = F f + F g := by
    intro f g; simp only [F, components_add, Pi.add_apply, map_add, mul_add, sum_add_distrib]
  have hfrob_t : ∀ i, frobeniusQuotient J J' h (ψ (t i)) = u i ^ p := by
    intro i; rw [hψ, frobeniusQuotient_mk, map_pow]
  have hmul : ∀ f g, F (f * g) = F f * F g := by
    intro f g
    simp only [F]
    rw [sum_pMonomial_mul_sum_pMonomial]
    refine sum_congr rfl fun K _ => ?_
    rw [components_mul ht, map_sum, map_sum]
    congr 1
    refine sum_congr rfl fun IJ _ => ?_
    rw [map_mul, map_mul, map_mul, map_mul, map_prod, map_prod, ← prod_pow]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    rw [map_pow, map_pow, hfrob_t, ← pow_mul, ← pow_mul, mul_comm]
  have hone : F 1 = 1 := by
    simp only [F, components_one ht]
    rw [Finset.sum_eq_single (0 : ι → Fin p)]
    · simp [pMonomial]
    · intro I _ hI; simp [hI]
    · simp
  refine ⟨{ toFun := F, map_one' := hone, map_mul' := hmul,
            map_zero' := by have := hadd 0 0; rw [add_zero] at this; linear_combination -this,
            map_add' := hadd }, ?_, ?_⟩
  · intro i
    show F (t i) = u i
    simp only [F, components_self ht]
    rw [Finset.sum_eq_single (singleExponent p i)]
    · simp [pMonomial_singleExponent]
    · intro I _ hI; simp [hI]
    · simp
  · have hu' : (Ideal.Quotient.factor hle) ∘ u = ψ ∘ t := funext fun i => by simp [u, hψ]
    refine RingHom.ext fun f => ?_
    show Ideal.Quotient.factor hle (F f) = ψ f
    conv_rhs => rw [eq_sum_pMonomial_mul_components_pow ht f]
    simp only [F, map_sum, map_mul, map_pMonomial, factor_frobeniusQuotient, map_pow, hu']

theorem sub_mem_of_pow_mem_of_eq_on_pBasis (ht : IsPBasis p t) (J J' : Ideal C) (h : ∀ x ∈ J, x ^ p ∈ J') (φ ψ : R →+* C)
    (h1 : ∀ i, φ (t i) = ψ (t i)) (h2 : ∀ x, φ x - ψ x ∈ J) (f : R) : φ f - ψ f ∈ J' := by
  rw [eq_sum_pMonomial_mul_components_pow ht f]
  simp only [map_sum, map_mul, map_pow, map_pMonomial]
  rw [show φ ∘ t = ψ ∘ t from funext h1, ← sum_sub_distrib]
  refine J'.sum_mem fun I _ => ?_
  rw [← mul_sub, ← sub_pow_char]
  exact J'.mul_mem_left _ (h _ (h2 _))

theorem sub_mem_of_le_of_forall_succ_sub_mem (J : ℕ → Ideal C) (hJle : ∀ k, J (k+1) ≤ J k) (f : ℕ → C)
    (hf : ∀ k, f (k+1) - f k ∈ J k) {m n : ℕ} (hmn : m ≤ n) : f n - f m ∈ J m := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    have hmono : J n ≤ J m := by
      clear ih; induction n, hmn using Nat.le_induction with
      | base => exact le_rfl
      | succ n _ ih2 => exact (hJle n).trans ih2
    have := (J m).add_mem ih (hmono (hf n))
    rwa [show f n - f m + (f (n+1) - f n) = f (n+1) - f m by ring] at this

theorem ringHom_eq_of_filtration (ht : IsPBasis p t) (J : ℕ → Ideal C) (hJp : ∀ k, ∀ x ∈ J k, x ^ p ∈ J (k+1))
    (haus : ∀ x, (∀ k, x ∈ J k) → x = 0) (φ ψ : R →+* C) (h1 : ∀ i, φ (t i) = ψ (t i))
    (h0 : ∀ x, φ x - ψ x ∈ J 0) : φ = ψ := by
  have key : ∀ k x, φ x - ψ x ∈ J k := by
    intro k; induction k with
    | zero => exact h0
    | succ k ih => exact sub_mem_of_pow_mem_of_eq_on_pBasis ht (J k) (J (k+1)) (hJp k) φ ψ h1 ih
  exact RingHom.ext fun x => sub_eq_zero.mp (haus _ fun k => key k x)

theorem exists_ringHom_lift_of_filtration (ht : IsPBasis p t) (J : ℕ → Ideal C) (hJp : ∀ k, ∀ x ∈ J k, x ^ p ∈ J (k+1))
    (hJle : ∀ k, J (k+1) ≤ J k) (haus : ∀ x, (∀ k, x ∈ J k) → x = 0)
    (cpl : ∀ f : ℕ → C, (∀ k, f (k+1) - f k ∈ J k) → ∃ L, ∀ k, L - f k ∈ J k)
    (v : ι → C) (ψ₀ : R →+* C ⧸ J 0) (hψ₀ : ∀ i, ψ₀ (t i) = Ideal.Quotient.mk _ (v i)) :
    ∃ φ : R →+* C, (Ideal.Quotient.mk (J 0)).comp φ = ψ₀ ∧ ∀ i, φ (t i) = v i := by
  have key : ∀ k (ψ : R →+* C ⧸ J k), (∀ i, ψ (t i) = Ideal.Quotient.mk _ (v i)) →
      ∃ ψ' : R →+* C ⧸ J (k+1), (∀ i, ψ' (t i) = Ideal.Quotient.mk _ (v i)) ∧
        (Ideal.Quotient.factor (hJle k)).comp ψ' = ψ :=
    fun k ψ hψ => exists_lift_quotient_of_pow_mem ht _ _ (hJp k) (hJle k) v ψ hψ
  choose! nxt hnxt1 hnxt2 using key
  let sq' : (k : ℕ) → {ψ : R →+* C ⧸ J k // ∀ i, ψ (t i) = Ideal.Quotient.mk _ (v i)} :=
    fun k => Nat.rec ⟨ψ₀, hψ₀⟩ (fun k s => ⟨nxt k s.1 s.2, hnxt1 k s.1 s.2⟩) k
  let sq : (k : ℕ) → (R →+* C ⧸ J k) := fun k => (sq' k).1
  have hsq0 : sq 0 = ψ₀ := rfl
  have hsq_t : ∀ k i, sq k (t i) = Ideal.Quotient.mk _ (v i) := fun k => (sq' k).2
  have hsq_f : ∀ k, (Ideal.Quotient.factor (hJle k)).comp (sq (k+1)) = sq k := fun k =>
    hnxt2 k (sq' k).1 (sq' k).2
  let r : ℕ → R → C := fun k f => Function.surjInv (Ideal.Quotient.mk_surjective (I := J k)) (sq k f)
  have hr : ∀ k f, Ideal.Quotient.mk (J k) (r k f) = sq k f := fun k f =>
    Function.surjInv_eq (Ideal.Quotient.mk_surjective (I := J k)) _
  have hcons : ∀ f k, r (k+1) f - r k f ∈ J k := by
    intro f k
    rw [← Ideal.Quotient.eq, ← Ideal.Quotient.factor_mk (hJle k), hr, hr, ← hsq_f k]; rfl
  choose L hL using fun f => cpl (fun k => r k f) (hcons f)
  have hLk : ∀ k f, Ideal.Quotient.mk (J k) (L f) = sq k f := by
    intro k f; rw [← hr, Ideal.Quotient.eq]; exact hL f k
  have ext0 : ∀ x y : C, (∀ k, Ideal.Quotient.mk (J k) x = Ideal.Quotient.mk (J k) y) → x = y := by
    intro x y h; exact sub_eq_zero.mp (haus _ fun k => Ideal.Quotient.eq.mp (h k))
  refine ⟨{ toFun := L,
            map_one' := ext0 _ _ fun k => by rw [hLk, map_one, map_one],
            map_mul' := fun f g => ext0 _ _ fun k => by rw [hLk, map_mul, map_mul, hLk, hLk],
            map_zero' := ext0 _ _ fun k => by rw [hLk, map_zero, map_zero],
            map_add' := fun f g => ext0 _ _ fun k => by rw [hLk, map_add, map_add, hLk, hLk] }, ?_, ?_⟩
  · exact RingHom.ext fun f => hLk 0 f
  · intro i; exact ext0 _ _ fun k => by
      show Ideal.Quotient.mk (J k) (L (t i)) = _
      rw [hLk, hsq_t]

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents
