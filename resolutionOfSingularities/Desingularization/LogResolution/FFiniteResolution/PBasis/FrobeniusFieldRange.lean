import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisOfFields
namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Polynomial

universe u

variable (p : ℕ) [hp : Fact p.Prime]

section
variable {k : Type u} [Field k] [CharP k p]

abbrev frobeniusFieldRange (k : Type u) [Field k] [CharP k p] : Subfield k := (frobenius k p).fieldRange

theorem pow_mem_frobeniusFieldRange (x : k) : x ^ p ∈ frobeniusFieldRange p k :=
  RingHom.mem_fieldRange.2 ⟨x, frobenius_def p x⟩

theorem exists_pow_eq_of_mem_frobeniusFieldRange {c : k} (h : c ∈ frobeniusFieldRange p k) : ∃ b, b ^ p = c := by
  obtain ⟨b, rfl⟩ := RingHom.mem_fieldRange.1 h
  exact ⟨b, (frobenius_def p b).symm⟩

theorem isFrobeniusFinite_iff_moduleFinite : IsFrobeniusFinite p k ↔ Module.Finite (frobeniusFieldRange p k) k := by
  have hcomp : frobenius k p = (frobeniusFieldRange p k).subtype.comp (frobenius k p).rangeRestrictField := by
    ext x; rfl
  unfold IsFrobeniusFinite
  constructor
  · intro h
    rw [hcomp] at h
    exact RingHom.finite_algebraMap.mp (RingHom.Finite.of_comp_finite h)
  · intro h
    rw [hcomp]
    exact RingHom.Finite.comp (RingHom.finite_algebraMap.mpr h)
      (RingHom.Finite.of_surjective _ (RingHom.rangeRestrictField_bijective _).2)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem linearIndependent_pMonomial_of_isPIndependent {t : ι → k} (h : IsPIndependent p t) : LinearIndependent (frobeniusFieldRange p k) (pMonomial p t) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg I
  choose b hb using fun J => exists_pow_eq_of_mem_frobeniusFieldRange p (g J).2
  have h0 : ∑ J, pMonomial p t J * b J ^ p = 0 := by
    rw [← hg]; refine Finset.sum_congr rfl fun J _ => ?_
    rw [hb, mul_comm, Subfield.smul_def]; rfl
  have := h b h0 I
  apply Subtype.ext
  rw [← hb I, this, zero_pow hp.out.ne_zero]; rfl

theorem mem_span_pMonomial_iff_exists_sum {t : ι → k} (f : k) :
    f ∈ Submodule.span (frobeniusFieldRange p k) (Set.range (pMonomial p t)) ↔ ∃ a : (ι → Fin p) → k, f = ∑ I, pMonomial p t I * a I ^ p := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨g, hg⟩
    choose b hb using fun J => exists_pow_eq_of_mem_frobeniusFieldRange p (g J).2
    refine ⟨b, ?_⟩
    rw [← hg]; refine Finset.sum_congr rfl fun J _ => ?_
    rw [hb, mul_comm, Subfield.smul_def]; rfl
  · rintro ⟨a, ha⟩
    refine ⟨fun J => ⟨a J ^ p, pow_mem_frobeniusFieldRange p _⟩, ?_⟩
    rw [ha]; refine Finset.sum_congr rfl fun J _ => ?_
    rw [mul_comm, Subfield.smul_def]; rfl

noncomputable def monomialBasis {t : ι → k} (h : IsPBasis p t) : Module.Basis (ι → Fin p) (frobeniusFieldRange p k) k :=
  Module.Basis.mk (linearIndependent_pMonomial_of_isPIndependent p (isPIndependent_of_isPBasis p h))
    (fun f _ => (mem_span_pMonomial_iff_exists_sum p f).2 (h f).exists)

theorem finrank_frobeniusFieldRange_eq_pow_card_of_isPBasis {t : ι → k} (h : IsPBasis p t) :
    Module.finrank (frobeniusFieldRange p k) k = p ^ Fintype.card ι := by
  rw [Module.finrank_eq_card_basis (monomialBasis p h)]
  simp

theorem pMonomial_mul_pMonomial_mem_span (t : ι → k) (I J : ι → Fin p) :
    pMonomial p t I * pMonomial p t J ∈ Submodule.span (frobeniusFieldRange p k) (Set.range (pMonomial p t)) := by
  let K : ι → Fin p := fun i => ⟨((I i : ℕ) + J i) % p, Nat.mod_lt _ hp.out.pos⟩
  have he : pMonomial p t I * pMonomial p t J = (∏ i, t i ^ (((I i : ℕ) + J i) / p)) ^ p * pMonomial p t K := by
    simp only [pMonomial, ← Finset.prod_mul_distrib, ← Finset.prod_pow, ← pow_mul, ← pow_add, K]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Nat.div_add_mod']
  rw [he]
  have := Submodule.smul_mem (Submodule.span (frobeniusFieldRange p k) (Set.range (pMonomial p t)))
    (⟨_, pow_mem_frobeniusFieldRange p (∏ i, t i ^ (((I i : ℕ) + J i) / p))⟩ : frobeniusFieldRange p k) (Submodule.subset_span ⟨K, rfl⟩)
  rwa [Subfield.smul_def] at this

theorem mul_mem_span_pMonomial (t : ι → k) {x y : k} (hx : x ∈ Submodule.span (frobeniusFieldRange p k) (Set.range (pMonomial p t)))
    (hy : y ∈ Submodule.span (frobeniusFieldRange p k) (Set.range (pMonomial p t))) :
    x * y ∈ Submodule.span (frobeniusFieldRange p k) (Set.range (pMonomial p t)) := by
  induction hx using Submodule.span_induction with
  | mem a ha =>
    induction hy using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨I, rfl⟩ := ha; obtain ⟨J, rfl⟩ := hb; exact pMonomial_mul_pMonomial_mem_span p t I J
    | zero => rw [mul_zero]; exact zero_mem _
    | add b c _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
    | smul c b _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
  | zero => rw [zero_mul]; exact zero_mem _
  | add a b _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
  | smul c a _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h

theorem mem_span_pMonomial_of_mem_frobeniusFieldRange (t : ι → k) {c : k} (hc : c ∈ frobeniusFieldRange p k) : c ∈ Submodule.span (frobeniusFieldRange p k) (Set.range (pMonomial p t)) := by
  have h1 : pMonomial p t 0 = 1 := by simp [pMonomial]
  have := Submodule.smul_mem (Submodule.span (frobeniusFieldRange p k) (Set.range (pMonomial p t))) (⟨c, hc⟩ : frobeniusFieldRange p k)
    (Submodule.subset_span ⟨0, h1⟩)
  rwa [Subfield.smul_def, smul_eq_mul, mul_one] at this

theorem pow_mem_span_pMonomial (t : ι → k) {x : k} (hx : x ∈ Submodule.span (frobeniusFieldRange p k) (Set.range (pMonomial p t))) (m : ℕ) :
    x ^ m ∈ Submodule.span (frobeniusFieldRange p k) (Set.range (pMonomial p t)) := by
  induction m with
  | zero => rw [pow_zero]; exact mem_span_pMonomial_of_mem_frobeniusFieldRange p t (one_mem _)
  | succ m ih => rw [pow_succ]; exact mul_mem_span_pMonomial p t ih hx

theorem inv_mem_span_pMonomial (t : ι → k) {x : k} (hx : x ∈ Submodule.span (frobeniusFieldRange p k) (Set.range (pMonomial p t))) :
    x⁻¹ ∈ Submodule.span (frobeniusFieldRange p k) (Set.range (pMonomial p t)) := by
  rcases eq_or_ne x 0 with rfl | h0
  · rw [inv_zero]; exact zero_mem _
  have he : x⁻¹ = (x ^ p)⁻¹ * x ^ (p - 1) := by
    have : x ^ p = x ^ (p - 1) * x := by rw [← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le]
    rw [this, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ h0), mul_one]
  rw [he]
  have := Submodule.smul_mem (Submodule.span (frobeniusFieldRange p k) (Set.range (pMonomial p t)))
    (⟨_, inv_mem (pow_mem_frobeniusFieldRange p x)⟩ : frobeniusFieldRange p k) (pow_mem_span_pMonomial p t hx (p - 1))
  rwa [Subfield.smul_def] at this

def pMonomialSubfield (t : ι → k) : Subfield k where
  carrier := Submodule.span (frobeniusFieldRange p k) (Set.range (pMonomial p t))
  mul_mem' := mul_mem_span_pMonomial p t
  one_mem' := mem_span_pMonomial_of_mem_frobeniusFieldRange p t (one_mem _)
  add_mem' := add_mem
  zero_mem' := zero_mem _
  neg_mem' := neg_mem
  inv_mem' := fun _ hx => inv_mem_span_pMonomial p t hx

theorem eq_zero_of_sum_pow_mul_eq_zero_of_not_mem (E : Subfield k) (s : k) (hs : s ∉ E) (hsp : s ^ p ∈ E) (c : Fin p → k)
    (hc : ∀ j, c j ∈ E) (h : ∑ j : Fin p, s ^ (j : ℕ) * c j = 0) : ∀ j, c j = 0 := by
  have hirr : Irreducible (X ^ p - C (⟨s ^ p, hsp⟩ : E)) := by
    apply X_pow_sub_C_irreducible_of_prime hp.out
    intro b hb
    apply hs
    have h1 : (b : k) ^ p = s ^ p := by simpa using congrArg Subtype.val hb
    have h2 : (b : k) = s := frobenius_inj k p (by rw [frobenius_def, frobenius_def, h1])
    rw [← h2]; exact b.2
  have hmin : minpoly E s = X ^ p - C ⟨s ^ p, hsp⟩ :=
    (minpoly.eq_of_irreducible_of_monic hirr
      (by rw [map_sub, aeval_X_pow, aeval_C, sub_eq_zero]; rfl) (monic_X_pow_sub_C _ hp.out.ne_zero)).symm
  have hdeg : (minpoly E s).natDegree = p := by rw [hmin, natDegree_X_pow_sub_C]
  have hli := linearIndependent_pow (K := E) s
  rw [hdeg] at hli
  intro j
  have := Fintype.linearIndependent_iff.mp hli (fun j => ⟨c j, hc j⟩)
    (by rw [← h]; refine Finset.sum_congr rfl fun j _ => ?_; rw [mul_comm, Subfield.smul_def]; rfl) j
  exact congrArg Subtype.val this

theorem isPIndependent_cons {n : ℕ} {t : Fin n → k} (ht : IsPIndependent p t) {s : k}
    (hs : s ∉ Submodule.span (frobeniusFieldRange p k) (Set.range (pMonomial p t))) :
    IsPIndependent p (Fin.cons s t : Fin (n + 1) → k) := by
  intro a ha
  have hsplit : ∀ (j : Fin p) (J : Fin n → Fin p),
      pMonomial p (Fin.cons s t : Fin (n + 1) → k) (Fin.cons j J) = s ^ (j : ℕ) * pMonomial p t J := by
    intro j J; simp [pMonomial, Fin.prod_univ_succ]
  have hsum : ∑ j : Fin p, s ^ (j : ℕ) * (∑ J, pMonomial p t J * a (Fin.cons j J) ^ p)
      = ∑ I, pMonomial p (Fin.cons s t : Fin (n + 1) → k) I * a I ^ p := by
    rw [← (Fin.consEquiv fun _ => Fin p).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun J _ => ?_
    show _ = pMonomial p (Fin.cons s t : Fin (n + 1) → k) (Fin.cons j J) * a (Fin.cons j J) ^ p
    rw [hsplit, mul_assoc]
  rw [ha] at hsum
  have hc : ∀ j : Fin p, (∑ J, pMonomial p t J * a (Fin.cons j J) ^ p) ∈ pMonomialSubfield p t := by
    intro j
    refine Submodule.sum_mem _ fun J _ => ?_
    have := Submodule.smul_mem (Submodule.span (frobeniusFieldRange p k) (Set.range (pMonomial p t)))
      (⟨_, pow_mem_frobeniusFieldRange p (a (Fin.cons j J))⟩ : frobeniusFieldRange p k) (Submodule.subset_span ⟨J, rfl⟩)
    rw [Subfield.smul_def, smul_eq_mul, mul_comm] at this
    exact this
  have h0 := eq_zero_of_sum_pow_mul_eq_zero_of_not_mem p (pMonomialSubfield p t) s hs (mem_span_pMonomial_of_mem_frobeniusFieldRange p t (pow_mem_frobeniusFieldRange p s)) _ hc hsum
  intro I
  have := ht _ (h0 (I 0)) (Fin.tail I)
  rwa [Fin.cons_self_tail] at this

theorem exists_hasPDegree_of_moduleFinite (hf : Module.Finite (frobeniusFieldRange p k) k) : ∃ e, HasPDegree p k e := by
  classical
  have hbound : ∀ m (t : Fin m → k), IsPIndependent p t → m ≤ Module.finrank (frobeniusFieldRange p k) k := by
    intro m t ht
    have h1 := (linearIndependent_pMonomial_of_isPIndependent p ht).fintype_card_le_finrank
    simp only [Fintype.card_fun, Fintype.card_fin] at h1
    exact (Nat.lt_pow_self hp.out.one_lt).le.trans h1
  let P : ℕ → Prop := fun m => ∃ t : Fin m → k, IsPIndependent p t
  have hP0 : P 0 := by
    refine ⟨Fin.elim0, fun a ha I => ?_⟩
    rw [Fintype.sum_unique] at ha
    simp only [pMonomial, Finset.univ_eq_empty, Finset.prod_empty, one_mul] at ha
    convert (pow_eq_zero_iff hp.out.ne_zero).mp ha
  obtain ⟨t, ht⟩ : P (Nat.findGreatest P (Module.finrank (frobeniusFieldRange p k) k)) :=
    Nat.findGreatest_spec (Nat.zero_le _) hP0
  refine ⟨_, t, isPBasis_of_forall_eq_sum_of_isPIndependent p (fun f => (mem_span_pMonomial_iff_exists_sum p f).1 ?_) ht⟩
  by_contra hfs
  have h1 := isPIndependent_cons p ht hfs
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (hbound _ _ h1) ⟨_, h1⟩

end

theorem frobeniusFiniteOfHasPDegree : FrobeniusFiniteOfHasPDegree.{u} p := by
  rintro k _ _ e ⟨t, ht⟩
  rw [isFrobeniusFinite_iff_moduleFinite]
  exact Module.Finite.of_basis (monomialBasis p ht)

theorem hasUniquePDegreeOfFrobeniusFinite : HasUniquePDegreeOfFrobeniusFinite.{u} p := by
  intro k _ _ hf
  refine ⟨exists_hasPDegree_of_moduleFinite p ((isFrobeniusFinite_iff_moduleFinite p).1 hf), ?_⟩
  rintro e e' ⟨t, ht⟩ ⟨t', ht'⟩
  have h1 := finrank_frobeniusFieldRange_eq_pow_card_of_isPBasis p ht
  have h2 := finrank_frobeniusFieldRange_eq_pow_card_of_isPBasis p ht'
  simp only [Fintype.card_fin] at h1 h2
  exact Nat.pow_right_injective hp.out.two_le (h1.symm.trans h2)

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents
