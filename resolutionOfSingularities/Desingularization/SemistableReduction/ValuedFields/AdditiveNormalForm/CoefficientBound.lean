import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.DigitMonomialExpansion
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.CoefficientBound

section
variable {E : Type u} [NormedField E] {σ : Type} [Fintype σ] [DecidableEq σ]
variable {p : ℕ} [hp : Fact p.Prime] [CharP E p]

def HasCoefficient (p : ℕ) (L : Set E) (z : σ → E) (x : E) : Prop :=
  ∃ a : (σ → Fin p) → E, (∀ I, a I ∈ L) ∧ x = ∑ I, monomial z I * a I ^ p

variable (L : Subfield E) {z : σ → E}

lemma hasCoeffBound_sum {ι : Type*} (s : Finset ι) (k : ι → σ → Fin p) (c : ι → E) (hc : ∀ i ∈ s, c i ∈ L) :
    HasCoefficient p L z (∑ i ∈ s, monomial z (k i) * c i ^ p) := by
  have e := sum_regroup (p := p) (N := 1) z s k c
  simp only [pow_one] at e
  exact ⟨_, fun K => L.sum_mem fun i hi => hc i (Finset.mem_filter.mp hi).1, e⟩

lemma monomial_mem (hz : ∀ m, z m ∈ L) {B : ℕ} (K : σ → Fin B) : monomial z K ∈ L :=
  L.prod_mem fun m _ => L.pow_mem (hz m) _

lemma hasCoeffBound_monomial (K : σ → Fin p) {c : E} (hc : c ∈ L) : HasCoefficient p L z (monomial z K * c ^ p) := by
  simpa using hasCoeffBound_sum L (Finset.univ : Finset Unit) (fun _ => K) (fun _ => c) (fun _ _ => hc)

lemma hasCoeffBound_zero : HasCoefficient p L z 0 := by
  simpa using hasCoeffBound_sum L (∅ : Finset Unit) (fun _ => fun _ => ⟨0, hp.out.pos⟩) (fun _ => 0)
    (fun _ h => absurd h (Finset.notMem_empty _))

lemma hasCoeffBound_one : HasCoefficient p L z 1 := by
  have h1 : monomial z (fun _ : σ => (⟨0, hp.out.pos⟩ : Fin p)) = 1 := by unfold monomial; simp
  have := hasCoeffBound_monomial L (z := z) (fun _ => ⟨0, hp.out.pos⟩) L.one_mem
  rwa [one_pow, mul_one, h1] at this

lemma hasCoeffBound_add {x y : E} (hx : HasCoefficient p L z x) (hy : HasCoefficient p L z y) : HasCoefficient p L z (x + y) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  have e := sum_monomial_add (p := p) (k := 1) z a b
  simp only [pow_one] at e
  exact ⟨_, fun I => L.add_mem (ha I) (hb I), e.symm⟩

lemma hasCoeffBound_mul_pow {x c : E} (hx : HasCoefficient p L z x) (hc : c ∈ L) : HasCoefficient p L z (x * c ^ p) := by
  obtain ⟨a, ha, rfl⟩ := hx
  refine ⟨fun I => a I * c, fun I => L.mul_mem (ha I) hc, ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [mul_pow]; ring

lemma hasCoeffBound_neg {x : E} (hx : HasCoefficient p L z x) : HasCoefficient p L z (-x) := by
  have := hasCoeffBound_mul_pow L hx (L.neg_mem L.one_mem)
  rwa [neg_one_pow_char, mul_neg_one] at this

lemma monomial_mul (I J : σ → Fin p) : monomial z I * monomial z J =
    monomial z (fun m => (⟨(I m + J m) % p, Nat.mod_lt _ hp.out.pos⟩ : Fin p)) *
      monomial z (fun m => (⟨(I m + J m) / p, Nat.div_lt_of_lt_mul (by
        have := (I m).2; have := (J m).2; have := hp.out.two_le; nlinarith)⟩ : Fin p)) ^ p := by
  unfold monomial
  rw [← Finset.prod_mul_distrib, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun m _ => ?_
  rw [← pow_add, ← pow_mul, ← pow_add]
  congr 1
  simp only
  rw [mul_comm, Nat.mod_add_div]

lemma hasCoeffBound_mul (hz : ∀ m, z m ∈ L) {x y : E} (hx : HasCoefficient p L z x) (hy : HasCoefficient p L z y) :
    HasCoefficient p L z (x * y) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have e : ∀ x ∈ (Finset.univ ×ˢ Finset.univ : Finset ((σ → Fin p) × (σ → Fin p))),
      monomial z x.1 * a x.1 ^ p * (monomial z x.2 * b x.2 ^ p) =
      monomial z (fun m => (⟨(x.1 m + x.2 m) % p, Nat.mod_lt _ hp.out.pos⟩ : Fin p)) *
        (monomial z (fun m => (⟨(x.1 m + x.2 m) / p, Nat.div_lt_of_lt_mul (by
          have := (x.1 m).2; have := (x.2 m).2; have := hp.out.two_le; nlinarith)⟩ : Fin p)) *
          a x.1 * b x.2) ^ p := by
    intro x _x
    have := monomial_mul (z := z) x.1 x.2
    rw [mul_pow, mul_pow]
    calc monomial z x.1 * a x.1 ^ p * (monomial z x.2 * b x.2 ^ p)
        = (monomial z x.1 * monomial z x.2) * a x.1 ^ p * b x.2 ^ p := by ring
      _ = _ := by rw [this]; ring
  rw [Finset.sum_congr rfl e]
  exact hasCoeffBound_sum L _ _ _ fun x _ => L.mul_mem (L.mul_mem (monomial_mem L hz _) (ha _)) (hb _)

lemma hasCoeffBound_pow (hz : ∀ m, z m ∈ L) {x : E} (hx : HasCoefficient p L z x) (n : ℕ) : HasCoefficient p L z (x ^ n) := by
  induction n with
  | zero => simpa using hasCoeffBound_one L (z := z)
  | succ n ih => rw [pow_succ]; exact hasCoeffBound_mul L hz ih hx

lemma hasCoeffBound_inv (hz : ∀ m, z m ∈ L) {x : E} (hxL : x ∈ L) (hx : HasCoefficient p L z x) : HasCoefficient p L z x⁻¹ := by
  by_cases h0 : x = 0
  · subst h0; simpa using hasCoeffBound_zero L (z := z)
  · have e : x⁻¹ = x ^ (p - 1) * x⁻¹ ^ p := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hp.out.ne_zero
      rw [hk, Nat.succ_sub_one, inv_pow, pow_succ, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ h0), one_mul]
    rw [e]
    exact hasCoeffBound_mul_pow L (hasCoeffBound_pow L hz hx _) (L.inv_mem hxL)

def substitutionCoefficient (hz : ∀ m, z m ∈ L) : Subfield E where
  carrier := {x | x ∈ L ∧ HasCoefficient p L z x}
  mul_mem' ha hb := ⟨L.mul_mem ha.1 hb.1, hasCoeffBound_mul L hz ha.2 hb.2⟩
  one_mem' := ⟨L.one_mem, hasCoeffBound_one L⟩
  add_mem' ha hb := ⟨L.add_mem ha.1 hb.1, hasCoeffBound_add L ha.2 hb.2⟩
  zero_mem' := ⟨L.zero_mem, hasCoeffBound_zero L⟩
  neg_mem' ha := ⟨L.neg_mem ha.1, hasCoeffBound_neg L ha.2⟩
  inv_mem' _ ha := ⟨L.inv_mem ha.1, hasCoeffBound_inv L hz ha.1 ha.2⟩

end

section
variable {E : Type u} [NormedField E] {σ : Type} [Fintype σ] [DecidableEq σ]
variable {p : ℕ} [hp : Fact p.Prime]

lemma comap_le (L : Subfield E) (z : σ → L) (h : IsOrthogonalBasis p (fun s => (z s : E)))
    (hc : ∀ x ∈ L, HasCoefficient p (L : Set E) (fun s => (z s : E)) x) : IsOrthogonalBasis p z := by
  refine ⟨fun x => ?_, fun a J => ⟨?_, fun m => (h.2 (fun _ => 0) (fun _ => ⟨0, hp.out.pos⟩)).2 m⟩⟩
  · obtain ⟨a, ha, hx⟩ := hc x x.2
    refine ⟨fun I => ⟨a I, ha I⟩, Subtype.ext ?_⟩
    rw [hx]; push_cast; rfl
  · have := (h.2 (fun I => (a I : E)) J).1
    change ‖(a J : E)‖ ^ p ≤ ‖((∑ I, (∏ m, z m ^ (I m : ℕ)) * a I ^ p : L) : E)‖
    push_cast; exact this

variable [CharP E p] [IsUltrametricDist E]

lemma hasCoeffBound_closure {z : σ → E} (h : IsOrthogonalBasis p z) {L : Set E} (hL : ∀ y ∈ L, HasCoefficient p L z y) {x : E}
    (hx : x ∈ closure L) : HasCoefficient p (closure L) z x := by
  obtain ⟨a, ha⟩ := h.1 x
  refine ⟨a, fun I => Metric.mem_closure_iff.mpr fun ε hε => ?_, ha⟩
  obtain ⟨y, hyL, hxy⟩ := Metric.mem_closure_iff.mp hx (ε ^ p) (pow_pos hε _)
  obtain ⟨c, hcL, hy⟩ := hL y hyL
  refine ⟨c I, hcL I, ?_⟩
  have e := sum_monomial_sub (p := p) (k := 1) z a c
  simp only [pow_one, monomial] at e hy
  have h2 := (h.2 (fun I => a I - c I) I).1
  rw [e, ← ha, ← hy] at h2
  rw [dist_eq_norm]; rw [dist_eq_norm] at hxy
  exact lt_of_pow_lt_pow_left₀ p hε.le (lt_of_le_of_lt h2 hxy)

end

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.CoefficientBound
