import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.TaylorLift
import Mathlib.RingTheory.Perfection
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltPointConstruction

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

universe u

section

variable {R : Type*} [CommRing R]

theorem isAdicComplete_of_pow_eq_bot (I : Ideal R) (k : ℕ) (h : I ^ k = ⊥) : IsAdicComplete I R := by
  have hk : ∀ n, k ≤ n → (I ^ n • ⊤ : Submodule R R) = ⊥ := by
    intro n hn
    rw [smul_eq_mul, Ideal.mul_top]
    exact le_bot_iff.1 ((Ideal.pow_le_pow_right hn).trans h.le)
  refine { haus' := fun x hx => ?_, prec' := fun f hf => ?_ }
  · have h1 := hx k
    rw [SModEq.sub_mem, sub_zero, hk k le_rfl, Submodule.mem_bot] at h1
    exact h1
  · refine ⟨f k, fun n => ?_⟩
    rcases le_total n k with hn | hn
    · exact hf hn
    · have e := hf hn
      rw [SModEq.sub_mem, hk k le_rfl, Submodule.mem_bot, sub_eq_zero] at e
      rw [SModEq.sub_mem, ← e, sub_self]
      exact Submodule.zero_mem _

theorem isAdicClosed_self (I : Ideal R) : NilpotentLifting.IsAdicClosed I I := by
  unfold NilpotentLifting.IsAdicClosed
  apply le_antisymm
  · exact (iInf_le _ 1).trans (by rw [pow_one, sup_idem])
  · exact le_iInf fun m => le_sup_left

theorem isAdicClosed_of_pow_eq_bot (I : Ideal R) (k : ℕ) (h : I ^ k = ⊥) (J : Ideal R) :
    NilpotentLifting.IsAdicClosed I J := by
  unfold NilpotentLifting.IsAdicClosed
  apply le_antisymm
  · exact (iInf_le _ k).trans (by rw [h, sup_bot_eq])
  · exact le_iInf fun m => le_sup_left

end

section

variable {p : ℕ} [hp : Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {e : ℕ} {sb : Fin e → κ}

theorem monomial_pow_eq {B : Type u} [CommRing B] (g : κ →+* B) (r : Fin e → B) (hr : ∀ i, r i ^ p = g (sb i))
    (α : Fin e → Fin p) : NilpotentLifting.monomial r α ^ p = g (NilpotentLifting.monomial sb α) := by
  simp only [NilpotentLifting.monomial, map_prod, map_pow, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← hr i, ← pow_mul, ← pow_mul, mul_comm]

theorem exists_frobeniusRoot_of_isAdicComplete (hsb : IsPBasisOfRing p sb) {B : Type u} [CommRing B] [CharP B p]
    (hK : IsAdicComplete (RingHom.ker (frobenius B p)) B) (g : κ →+* B) (r : Fin e → B)
    (hr : ∀ i, r i ^ p = g (sb i)) :
    ∃ g' : κ →+* B, (∀ a, g' a ^ p = g a) ∧ ∀ i, g' (sb i) = r i := by
  set F := frobenius B p with hF
  have hrange : ∀ a, g a ∈ F.range := by
    intro a
    obtain ⟨c, hc, -⟩ := hsb a
    refine ⟨∑ α, g (c α) * NilpotentLifting.monomial r α, ?_⟩
    show F _ = g a
    conv_rhs => rw [hc]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_mul, map_mul, map_pow, hF, frobenius_def, frobenius_def, monomial_pow_eq g r hr α]
  let eqv := RingHom.quotientKerEquivRange F
  let gR : κ →+* F.range := g.codRestrict F.range hrange
  let φ0 : κ →+* B ⧸ RingHom.ker F := eqv.symm.toRingHom.comp gR
  have he : ∀ x : B, (eqv (Ideal.Quotient.mk _ x) : B) = F x := fun x => rfl
  have hlift : ∀ i, Ideal.Quotient.mk (RingHom.ker F) (r i) = φ0 (sb i) := by
    intro i
    show _ = eqv.symm (gR (sb i))
    rw [RingEquiv.eq_symm_apply]
    apply Subtype.ext
    rw [he]
    show frobenius B p (r i) = g (sb i)
    rw [frobenius_def, hr]
  obtain ⟨f, hf1, hf2⟩ := taylorLiftExists p κ e sb hsb B (RingHom.ker F) (RingHom.ker F)
    ⟨hK, le_rfl, isAdicClosed_self _⟩ φ0 r hlift
  refine ⟨f, fun a => ?_, hf2⟩
  have h1 : Ideal.Quotient.mk _ (f a) = φ0 a := RingHom.congr_fun hf1 a
  have h2 : (eqv (Ideal.Quotient.mk _ (f a)) : B) = g a := by
    rw [h1]
    show ((eqv (eqv.symm (gR a))) : B) = g a
    rw [RingEquiv.apply_symm_apply]
    rfl
  rw [he] at h2
  rw [← frobenius_def]
  exact h2

variable (hsb : IsPBasisOfRing p sb) {B : Type u} [CommRing B] [CharP B p]
  (hK : IsAdicComplete (RingHom.ker (frobenius B p)) B) (r : Fin e → ℕ → B)
  (hr : ∀ i k, r i (k + 1) ^ p = r i k)

noncomputable def frobeniusRootLift (n : ℕ) (g : {h : κ →+* B // ∀ i, h (sb i) = r i n}) :
    {h : κ →+* B // ∀ i, h (sb i) = r i (n + 1)} :=
  ⟨Classical.choose (exists_frobeniusRoot_of_isAdicComplete hsb hK g.1 (fun i => r i (n + 1)) (fun i => by rw [hr, g.2])),
    (Classical.choose_spec (exists_frobeniusRoot_of_isAdicComplete hsb hK g.1 (fun i => r i (n + 1))
      (fun i => by rw [hr, g.2]))).2⟩

theorem frobeniusRootLift_apply_pow (n : ℕ) (g : {h : κ →+* B // ∀ i, h (sb i) = r i n}) (a : κ) :
    (frobeniusRootLift hsb hK r hr n g).1 a ^ p = g.1 a :=
  (Classical.choose_spec (exists_frobeniusRoot_of_isAdicComplete hsb hK g.1 (fun i => r i (n + 1))
    (fun i => by rw [hr, g.2]))).1 a

noncomputable def compatibleRingHomSeq (g0 : κ →+* B) (h0 : ∀ i, g0 (sb i) = r i 0) :
    (n : ℕ) → {h : κ →+* B // ∀ i, h (sb i) = r i n}
  | 0 => ⟨g0, h0⟩
  | n + 1 => frobeniusRootLift hsb hK r hr n (compatibleRingHomSeq g0 h0 n)

include hsb hK hr in
theorem exists_ringHom_perfection_coeff_eq (g0 : κ →+* B) (h0 : ∀ i, g0 (sb i) = r i 0) :
    ∃ G : κ →+* Perfection B p, (∀ a, Perfection.coeff B p 0 (G a) = g0 a) ∧
      ∀ i k, Perfection.coeff B p k (G (sb i)) = r i k := by
  let gs := compatibleRingHomSeq hsb hK r hr g0 h0
  have hs : ∀ n a, (gs (n + 1)).1 a ^ p = (gs n).1 a := fun n a => frobeniusRootLift_apply_pow hsb hK r hr n _ a
  let G : κ →+* Perfection B p :=
    { toFun := fun a => ⟨fun n => (gs n).1 a, fun n => hs n a⟩
      map_one' := Perfection.ext fun n => by simp only [Perfection.coeff_mk, map_one]
      map_mul' := fun a b => Perfection.ext fun n => by simp only [Perfection.coeff_mk, map_mul]; rfl
      map_zero' := Perfection.ext fun n => by simp only [Perfection.coeff_mk, map_zero]
      map_add' := fun a b => Perfection.ext fun n => by simp only [Perfection.coeff_mk, map_add]; rfl }
  refine ⟨G, fun a => rfl, fun i k => ?_⟩
  exact (gs k).2 i

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltPointConstruction
