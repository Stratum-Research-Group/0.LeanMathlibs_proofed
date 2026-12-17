import Desingularization.LogResolution.FFiniteResolution.GroundChange.CompletedCompositum
universe u

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

namespace PBasisPowerSpanRing.PBasisPowSpan

variable (p : ℕ) {L : Type u} [Field L] {N : ℕ} (τ : Fin N → L)

def pBasisPowSpan (R : Subring L) : Set L :=
  {f | ∃ e : (Fin N → Fin p) → L, (∀ I, e I ∈ R) ∧ f = ∑ I, (∏ i, τ i ^ (I i : ℕ)) * e I ^ p}

variable [CharP L p] [hp : Fact p.Prime] {R : Subring L}

theorem add_mem_pBasisPowSpan {f g : L} (hf : f ∈ pBasisPowSpan p τ R) (hg : g ∈ pBasisPowSpan p τ R) : f + g ∈ pBasisPowSpan p τ R := by
  obtain ⟨e, he, rfl⟩ := hf
  obtain ⟨e', he', rfl⟩ := hg
  refine ⟨fun I => e I + e' I, fun I => R.add_mem (he I) (he' I), ?_⟩
  simp only [add_pow_char, mul_add, Finset.sum_add_distrib]

theorem zero_mem_pBasisPowSpan : (0 : L) ∈ pBasisPowSpan p τ R :=
  ⟨fun _ => 0, fun _ => R.zero_mem, by simp [zero_pow hp.out.ne_zero]⟩

theorem mul_pow_mem_pBasisPowSpan {f r : L} (hf : f ∈ pBasisPowSpan p τ R) (hr : r ∈ R) : f * r ^ p ∈ pBasisPowSpan p τ R := by
  obtain ⟨e, he, rfl⟩ := hf
  refine ⟨fun I => e I * r, fun I => R.mul_mem (he I) hr, ?_⟩
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun I _ => by rw [mul_pow]; ring

theorem monomial_mul_pow_mem_pBasisPowSpan (I0 : Fin N → Fin p) {x : L} (hx : x ∈ R) : (∏ i, τ i ^ (I0 i : ℕ)) * x ^ p ∈ pBasisPowSpan p τ R := by
  classical
  refine ⟨fun I => if I = I0 then x else 0, fun I => ?_, ?_⟩
  · by_cases hI : I = I0
    · simp only [hI, if_true]; exact hx
    · simp only [hI, if_false]; exact R.zero_mem
  · rw [Finset.sum_eq_single I0 (fun I _ hI => by simp [hI, zero_pow hp.out.ne_zero])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp

theorem prod_pow_mem_pBasisPowSpan (hτ : ∀ i, τ i ∈ R) (K : Fin N → ℕ) : (∏ i, τ i ^ K i) ∈ pBasisPowSpan p τ R := by
  have hp0 := hp.out.pos
  have key : ∏ i, τ i ^ K i =
      (∏ i, τ i ^ (((⟨K i % p, Nat.mod_lt _ hp0⟩ : Fin p)) : ℕ)) * (∏ i, τ i ^ (K i / p)) ^ p := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul, ← pow_add, Fin.val_mk, Nat.mod_add_div']
  rw [key]
  exact monomial_mul_pow_mem_pBasisPowSpan p τ _ (prod_mem fun i _ => pow_mem (hτ i) _)

theorem sum_mem_pBasisPowSpan {ι : Type} (s : Finset ι) (f : ι → L) (hf : ∀ i ∈ s, f i ∈ pBasisPowSpan p τ R) :
    ∑ i ∈ s, f i ∈ pBasisPowSpan p τ R :=
  Finset.sum_induction _ (· ∈ pBasisPowSpan p τ R) (fun _ _ => add_mem_pBasisPowSpan p τ) (zero_mem_pBasisPowSpan p τ) hf

theorem mul_mem_pBasisPowSpan (hτ : ∀ i, τ i ∈ R) {f g : L} (hf : f ∈ pBasisPowSpan p τ R) (hg : g ∈ pBasisPowSpan p τ R) : f * g ∈ pBasisPowSpan p τ R := by
  obtain ⟨e, he, rfl⟩ := hf
  obtain ⟨e', he', rfl⟩ := hg
  rw [Finset.sum_mul_sum]
  refine sum_mem_pBasisPowSpan p τ _ _ fun I _ => sum_mem_pBasisPowSpan p τ _ _ fun J _ => ?_
  have : (∏ i, τ i ^ (I i : ℕ)) * e I ^ p * ((∏ i, τ i ^ (J i : ℕ)) * e' J ^ p) =
      (∏ i, τ i ^ ((I i : ℕ) + J i)) * (e I * e' J) ^ p := by
    rw [mul_pow]; simp only [pow_add, Finset.prod_mul_distrib]; ring
  rw [this]
  exact mul_pow_mem_pBasisPowSpan p τ (prod_pow_mem_pBasisPowSpan p τ hτ _) (R.mul_mem (he I) (he' J))

def pBasisPowSpanSubring (hτ : ∀ i, τ i ∈ R) : Subring L where
  carrier := pBasisPowSpan p τ R
  mul_mem' := mul_mem_pBasisPowSpan p τ hτ
  one_mem' := by simpa using prod_pow_mem_pBasisPowSpan p τ hτ (fun _ => 0)
  add_mem' := add_mem_pBasisPowSpan p τ
  zero_mem' := zero_mem_pBasisPowSpan p τ
  neg_mem' := fun {f} hf => by
    have := mul_pow_mem_pBasisPowSpan p τ hf (R.neg_mem R.one_mem)
    rwa [neg_one_pow_char, mul_neg_one] at this

theorem mem_pBasisPowSpanSubring (hτ : ∀ i, τ i ∈ R) {x : L} : x ∈ pBasisPowSpanSubring p τ hτ ↔ x ∈ pBasisPowSpan p τ R := Iff.rfl

theorem inv_eq_pow_mul_inv_pow_succ {d : L} (hd : d ≠ 0) (n : ℕ) : d⁻¹ = d ^ n * d⁻¹ ^ (n + 1) := by
  rw [pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hd, one_pow, one_mul]

end PBasisPowerSpanRing.PBasisPowSpan

open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.PBasisPowerSpanRing.PBasisPowSpan in
theorem existsRingPBasisGenerators (p : ℕ) : ExistsRingPBasisGenerators.{u} p := by
  classical
  intro L _ _ kst e s hs hfg N τ hτ S
  have hp0 : p ≠ 0 := by
    rintro rfl
    obtain ⟨a0, ha0, -⟩ := hτ 0
    obtain ⟨a1, ha1, -⟩ := hτ 1
    simp only [pow_zero, mul_one] at ha0 ha1
    exact zero_ne_one (ha0.trans ha1.symm)
  have hp : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero L p).resolve_right hp0⟩
  obtain ⟨S0, hS0⟩ := hfg
  let gens : Finset L := S ∪ S0 ∪ Finset.univ.image τ
  let genSubring : Subring L := Subring.closure ((kst : Set L) ∪ (gens : Set L))
  have hfrac : ∀ g : L, ∃ a ∈ genSubring, ∃ b ∈ genSubring, b ≠ 0 ∧ g = a / b := by
    intro g
    have hg : g ∈ Subfield.closure ((kst : Set L) ∪ (S0 : Set L)) := by rw [hS0]; exact Subfield.mem_top g
    rw [Subfield.mem_closure_iff] at hg
    obtain ⟨y, hy, z, hz, rfl⟩ := hg
    have hmono : Subring.closure ((kst : Set L) ∪ (S0 : Set L)) ≤ genSubring :=
      Subring.closure_mono (Set.union_subset_union_right _ (fun x hx => by simp [gens, hx]))
    by_cases hz0 : z = 0
    · exact ⟨0, genSubring.zero_mem, 1, genSubring.one_mem, one_ne_zero, by simp [hz0]⟩
    · exact ⟨y, hmono hy, z, hmono hz, hz0, rfl⟩
  choose comp hcomp using fun g : L => (hτ g).exists
  choose num hnum den hden hden0 hnd using hfrac
  let X : Finset L := Finset.univ.image (fun a : Fin e → Fin p => ∏ i, ((s i : kst) : L) ^ (a i : ℕ)) ∪ gens
  let Dn : Finset L := X.biUnion (fun x => Finset.univ.image (fun I => (den (comp x I))⁻¹))
  let T : Finset L := gens ∪ Dn
  let h : Fin T.card → L := fun i => (T.equivFin.symm i : L)
  have hrange : Set.range h = (T : Set L) := by
    ext x; constructor
    · rintro ⟨i, rfl⟩; exact (T.equivFin.symm i).2
    · intro hx; exact ⟨T.equivFin ⟨x, hx⟩, by simp [h]⟩
  have hMemRingAdjoin : ∀ x ∈ T, x ∈ ringAdjoin kst h := fun x hx =>
    Subring.subset_closure (Or.inr (by rw [hrange]; exact hx))
  have hkB : ∀ x ∈ kst, x ∈ ringAdjoin kst h := fun x hx => Subring.subset_closure (Or.inl hx)
  have hA0B : genSubring ≤ ringAdjoin kst h := Subring.closure_le.2
    (Set.union_subset (fun x hx => hkB x hx) (fun x hx => hMemRingAdjoin x (Finset.mem_union_left _ hx)))
  have hτB : ∀ i, τ i ∈ ringAdjoin kst h := fun i => hMemRingAdjoin _ (by simp [T, gens])
  have hcompB : ∀ x ∈ X, ∀ I, comp x I ∈ ringAdjoin kst h := by
    intro x hx I
    rw [hnd (comp x I), div_eq_mul_inv]
    exact mul_mem (hA0B (hnum _)) (hMemRingAdjoin _ (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_image.2 ⟨I, Finset.mem_univ _, rfl⟩⟩)))
  let P := pBasisPowSpanSubring p τ hτB
  have hXP : ∀ x ∈ X, x ∈ P := fun x hx => (mem_pBasisPowSpanSubring p τ hτB).2 ⟨comp x, hcompB x hx, hcomp x⟩
  have hkP : ∀ c ∈ kst, c ∈ P := by
    intro c hc
    obtain ⟨a, ha, -⟩ := hs ⟨c, hc⟩
    have hc' : c = ∑ I, (∏ i, ((s i : kst) : L) ^ (I i : ℕ)) * ((a I : kst) : L) ^ p := by
      have := congrArg (fun x : kst => (x : L)) ha
      push_cast at this
      exact this
    rw [hc']
    refine P.sum_mem fun I _ => (mem_pBasisPowSpanSubring p τ hτB).2 ?_
    exact mul_pow_mem_pBasisPowSpan p τ ((mem_pBasisPowSpanSubring p τ hτB).1 (hXP _ (Finset.mem_union_left _
      (Finset.mem_image.2 ⟨I, Finset.mem_univ _, rfl⟩)))) (hkB _ (a I).2)
  have hA0P : genSubring ≤ P := Subring.closure_le.2
    (Set.union_subset hkP (fun x hx => hXP x (Finset.mem_union_right _ hx)))
  have hDnP : ∀ x ∈ Dn, x ∈ P := by
    intro x hx
    have hxB : x ∈ ringAdjoin kst h := hMemRingAdjoin _ (Finset.mem_union_right _ hx)
    obtain ⟨y, -, hx'⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨I, -, hI⟩ := Finset.mem_image.1 hx'
    have heq := inv_eq_pow_mul_inv_pow_succ (hden0 (comp y I)) (p - 1)
    rw [Nat.sub_add_cancel hp.out.one_le, hI] at heq
    rw [heq]
    refine (mem_pBasisPowSpanSubring p τ hτB).2 (mul_pow_mem_pBasisPowSpan p τ ((mem_pBasisPowSpanSubring p τ hτB).1 (P.pow_mem (hA0P (hden _)) _)) ?_)
    exact hxB
  have hBP : ringAdjoin kst h ≤ P := by
    unfold ringAdjoin
    refine Subring.closure_le.2 (Set.union_subset hkP ?_)
    rw [hrange]
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact hXP x (Finset.mem_union_right _ hx)
    · exact hDnP x hx
  refine ⟨T.card, h, fun g hg => ⟨T.equivFin ⟨g, by simp [T, gens, hg]⟩, by simp [h]⟩,
    fun i => ⟨T.equivFin ⟨τ i, by simp [T, gens]⟩, by simp [h]⟩,
    fun g => ⟨num g, hA0B (hnum g), den g, hA0B (hden g), hden0 g, hnd g⟩,
    fun i => ⟨τ i, hτB i⟩, fun i => rfl, ?_⟩
  intro f
  obtain ⟨e', he', hfe⟩ := (mem_pBasisPowSpanSubring p τ hτB).1 (hBP f.2)
  refine ⟨fun I => ⟨e' I, he' I⟩, ?_, ?_⟩
  · apply Subtype.ext
    push_cast
    exact hfe
  · intro a' ha'
    have h1 : (f : L) = ∑ I, (∏ i, τ i ^ (I i : ℕ)) * ((a' I : ringAdjoin kst h) : L) ^ p := by
      have := congrArg (fun x : ringAdjoin kst h => (x : L)) ha'
      push_cast at this
      exact this
    have := (hτ (f : L)).unique (y₁ := fun I => ((a' I : ringAdjoin kst h) : L)) (y₂ := e') h1 hfe
    funext I
    exact Subtype.ext (congrFun this I)

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
