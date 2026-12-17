import Foliation.AllRanks.Local.Uniformization.EveryValuation
import Foliation.AllRanks.Local.Uniformization.SpreadingStatements

universe u

namespace Foliation.AllRanks.Local.Uniformization

open Statement.RationalCharts Foliation.Statement

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def centreIdeal {K : IntermediateField k E} {V : Subalgebra k E} (hVK : ∀ x ∈ V, x ∈ K) (hV : ∀ x ∈ K, x ∈ V ∨ x⁻¹ ∈ V)
    {A : Subalgebra k E} (h : A ≤ V) : Ideal A where
  carrier := {a | (a : E) = 0 ∨ (a : E)⁻¹ ∉ V}
  zero_mem' := Or.inl rfl
  smul_mem' c a ha := or_iff_not_imp_left.2 fun h0 hi => by
    have h0' : (c : E) * a ≠ 0 := h0
    refine ha.elim (right_ne_zero_of_mul h0') fun hn => hn ?_
    have : (a : E)⁻¹ = c * ((c : E) * a)⁻¹ := by
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (left_ne_zero_of_mul h0'), one_mul]
    rw [this]; exact mul_mem (h c.2) hi
  add_mem' {a b} ha hb := or_iff_not_imp_left.2 fun h0 hi => by
    have hi' : ((a : E) + b)⁻¹ ∈ V := hi
    have h0' : (a : E) + b ≠ 0 := h0
    by_cases ha0 : (a : E) = 0
    · rw [ha0, zero_add] at hi' h0'; exact hb.elim h0' fun hn => hn hi'
    by_cases hb0 : (b : E) = 0
    · rw [hb0, add_zero] at hi'; exact ha.elim ha0 fun hn => hn hi'
    rcases hV ((a : E) / b) (div_mem (hVK _ (h a.2)) (hVK _ (h b.2))) with e | e
    · refine hb.elim hb0 fun hn => hn ?_
      have : (b : E)⁻¹ = ((a : E) / b + 1) * ((a : E) + b)⁻¹ := by field_simp
      rw [this]; exact mul_mem (add_mem e (one_mem _)) hi'
    · refine ha.elim ha0 fun hn => hn ?_
      have : (a : E)⁻¹ = (1 + ((a : E) / b)⁻¹) * ((a : E) + b)⁻¹ := by field_simp
      rw [this]; exact mul_mem (add_mem (one_mem _) e) hi'

theorem isPrime_of_mem_iff_inv_not_mem {V A : Subalgebra k E} (_h : A ≤ V) {p : Ideal A} (hp : ∀ a : A, a ∈ p ↔ (a : E) = 0 ∨ (a : E)⁻¹ ∉ V) :
    p.IsPrime := by
  refine ⟨(Ideal.ne_top_iff_one p).2 fun h1 => ((hp 1).1 h1).elim one_ne_zero fun hn => hn (by simp), fun {a b} hab => ?_⟩
  by_contra hn
  rw [not_or, hp, hp, not_or, not_or, not_not, not_not] at hn
  refine ((hp _).1 hab).elim (mul_ne_zero hn.1.1 hn.2.1) fun h' => h' ?_
  rw [Subalgebra.coe_mul, mul_inv]; exact mul_mem hn.1.2 hn.2.2

theorem localUniformizationUpToKummerCovers_finite_of_weakVGSpreads (hS : WeakVGSpreads.{u}) : LocalUniformizationUpToKummerCoversFinite.{u} := by
  intro k E _ _ _ _ K hE halg F hF A₀ hfg hAK hfr
  classical
  let Z : Set (E → Bool) := {v | (∀ x y, v x → v y → v (x + y) ∧ v (x * y)) ∧ (∀ x, v x → x ∈ K) ∧
    (∀ x ∈ K, v x ∨ v x⁻¹) ∧ ∀ x ∈ A₀, v x}
  have c1 : ∀ (x : E) (P : Bool → Prop), IsClopen {v : E → Bool | P (v x)} := fun x P =>
    (isClopen_discrete {b | P b}).preimage (continuous_apply x)
  have c4 : ∀ (x y z w : E) (P : Bool × Bool × Bool × Bool → Prop),
      IsClosed {v : E → Bool | P (v x, v y, v z, v w)} := fun x y z w P =>
    (isClosed_discrete {b | P b}).preimage (f := fun v : E → Bool => (v x, v y, v z, v w)) (by fun_prop)
  have hZ : IsClosed Z := by
    simp only [Z, Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_iInter fun x => isClosed_iInter fun y => ?_).inter ((isClosed_iInter fun x => ?_).inter
      ((isClosed_iInter fun x => isClosed_iInter fun _ => c4 x x⁻¹ x x fun b => b.1 ∨ b.2.1).inter
        (isClosed_iInter fun x => isClosed_iInter fun _ => (c1 x fun b => b).1)))
    · convert c4 x y (x + y) (x * y) fun b => b.1 → b.2.1 → b.2.2.1 ∧ b.2.2.2 using 1
    · convert (c1 x fun b => b → x ∈ K).1 using 1
  let toV : Z → Subalgebra k E := fun v =>
    { carrier := {x | v.1 x}
      mul_mem' := fun hx hy => (v.2.1 _ _ hx hy).2
      add_mem' := fun hx hy => (v.2.1 _ _ hx hy).1
      algebraMap_mem' := fun c => v.2.2.2.2 _ (A₀.algebraMap_mem c) }
  choose A p hAfg hAn hA0 hAV hp r m G n hW using fun v : Z =>
    localUniformizationUpToKummerCovers_everyValuation k E K hE halg F hF (toV v) v.2.2.1 v.2.2.2.1 A₀ hfg v.2.2.2.2 hfr
  have hAKv : ∀ v, ∀ x ∈ A v, x ∈ K := fun v x hx => v.2.2.1 x (hAV v hx)
  choose f hf hsp using fun v : Z => hS k E K hE halg F hF (A v) (hAfg v) (hAn v) (hAKv v)
    (fun z hz => by
      obtain ⟨a, ha, b, hb, h⟩ := hfr z hz
      exact ⟨a, hA0 v ha, b, hA0 v hb, h⟩) (p v) (isPrime_of_mem_iff_inv_not_mem (hAV v) (hp v)) _ _ _ _ (hW v)
  choose s hs using hAfg
  have hpf : ∀ v, (p v).FG := fun v => by
    haveI : Algebra.FiniteType k (A v) := (Subalgebra.fg_iff_finiteType _).1 ⟨s v, hs v⟩
    haveI := Algebra.FiniteType.isNoetherianRing k (A v)
    exact IsNoetherian.noetherian _
  choose t ht using hpf
  let U : Z → Set (E → Bool) := fun v => (⋂ x ∈ s v, {w | w x}) ∩
    ((⋂ a ∈ t v, {w | (a : E) = 0 ∨ ¬ w (a : E)⁻¹}) ∩ {w | w (f v : E)⁻¹})
  have hU : ∀ v, IsOpen (U v) := fun v => (isOpen_biInter_finset fun x _ => (c1 x fun b => b).2).inter
    ((isOpen_biInter_finset fun (a : A v) _ => (c1 (a : E)⁻¹ fun b => (a : E) = 0 ∨ ¬ b).2).inter (c1 _ fun b => b).2)
  have hf' : ∀ v, (f v : E) ≠ 0 ∧ (f v : E)⁻¹ ∈ toV v := fun v => by
    have := (hp v (f v)).not.1 (hf v)
    rwa [not_or, not_not] at this
  obtain ⟨T, hT⟩ := hZ.isCompact.elim_finite_subcover U hU fun w hw => Set.mem_iUnion.2 ⟨⟨w, hw⟩,
    Set.mem_iInter₂.2 fun x hx => hAV ⟨w, hw⟩ (hs ⟨w, hw⟩ ▸ Algebra.subset_adjoin hx),
    Set.mem_iInter₂.2 fun a ha => (hp _ a).1 (ht ⟨w, hw⟩ ▸ Ideal.subset_span ha), (hf' ⟨w, hw⟩).2⟩
  let e : Fin T.card → Z := fun i => T.equivFin.symm i
  refine ⟨T.card, fun i => A (e i), fun i => r (e i), fun i => m (e i), fun i => G (e i), fun i => n (e i),
    fun i => ⟨⟨_, hs _⟩, hAn _, hA0 _, hAKv _⟩, fun V hVK hV hA => ?_⟩
  have hw : (fun x => decide (x ∈ V)) ∈ Z := by
    refine ⟨fun x y hx hy => ?_, fun x hx => hVK x (by simpa using hx), fun x hx => by simpa using hV x hx,
      fun x hx => by simpa using hA hx⟩
    simp only [decide_eq_true_eq] at hx hy ⊢
    exact ⟨add_mem hx hy, mul_mem hx hy⟩
  obtain ⟨v, hv, h1, h2, h3⟩ := Set.mem_iUnion₂.1 (hT hw)
  obtain ⟨i, rfl⟩ : ∃ i, e i = v := ⟨T.equivFin ⟨v, hv⟩, by simp [e]⟩
  have hle : A (e i) ≤ V := hs (e i) ▸ Algebra.adjoin_le fun x hx => by simpa using Set.mem_iInter₂.1 h1 x hx
  refine ⟨i, centreIdeal hVK hV hle, hle, fun _ => Iff.rfl, hsp _ _ (isPrime_of_mem_iff_inv_not_mem hle fun _ => Iff.rfl) ?_ ?_⟩
  · rw [← ht, Ideal.span_le]
    intro a ha
    simpa [centreIdeal] using Set.mem_iInter₂.1 h2 a ha
  · rintro (h | h)
    · exact (hf' _).1 h
    · exact h (by simpa using h3)

end Foliation.AllRanks.Local.Uniformization
