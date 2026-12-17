import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.WittVectorTeichmullerExpansion

open WittVector

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O]

theorem eq_teichmuller_add_verschiebung (y : WittVector p O) :
    y = teichmuller p (y.coeff 0) + verschiebung (mk p fun n => y.coeff (n + 1)) := by
  ext n
  rw [coeff_add_of_disjoint]
  · cases n with
    | zero => simp [teichmuller_coeff_zero, verschiebung_coeff_zero]
    | succ n =>
      rw [teichmuller_coeff_pos p _ (n + 1) (Nat.succ_pos n), verschiebung_coeff_succ, coeff_mk,
        zero_add]
  · intro n
    cases n with
    | zero => right; exact verschiebung_coeff_zero _
    | succ n => left; exact teichmuller_coeff_pos p _ (n + 1) (Nat.succ_pos n)

variable [CharP O p]

theorem coeff_teichmuller_mul : ∀ (i : ℕ) (c : O) (y : WittVector p O),
    (teichmuller p c * y).coeff i = c ^ (p ^ i) * y.coeff i := by
  intro i
  induction i with
  | zero =>
    intro c y
    conv_lhs => rw [eq_teichmuller_add_verschiebung y]
    rw [mul_add, ← map_mul, coeff_add_of_disjoint]
    · rw [teichmuller_coeff_zero, mul_comm (teichmuller p c), ← verschiebung_mul_frobenius,
        verschiebung_coeff_zero, add_zero, pow_zero, pow_one]
    · intro n
      cases n with
      | zero => right; rw [mul_comm, ← verschiebung_mul_frobenius]; exact verschiebung_coeff_zero _
      | succ n => left; exact teichmuller_coeff_pos p _ (n + 1) (Nat.succ_pos n)
  | succ i ih =>
    intro c y
    conv_lhs => rw [eq_teichmuller_add_verschiebung y]
    rw [mul_add, ← map_mul, coeff_add_of_disjoint]
    · rw [teichmuller_coeff_pos p _ (i + 1) (Nat.succ_pos i), zero_add,
        mul_comm (teichmuller p c), ← verschiebung_mul_frobenius, verschiebung_coeff_succ,
        frobenius_eq_map_frobenius, map_teichmuller, frobenius_def, mul_comm, ih, coeff_mk,
        ← pow_mul, ← pow_succ']
    · intro n
      cases n with
      | zero => right; rw [mul_comm, ← verschiebung_mul_frobenius]; exact verschiebung_coeff_zero _
      | succ n => left; exact teichmuller_coeff_pos p _ (n + 1) (Nat.succ_pos n)

theorem mem_span_teichmuller_iff (c : O) (x : WittVector p O) :
    x ∈ Ideal.span {teichmuller p c} ↔ ∀ i, c ^ (p ^ i) ∣ x.coeff i := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩ i
    rw [coeff_teichmuller_mul]
    exact dvd_mul_right _ _
  · intro h
    choose y hy using h
    refine ⟨mk p y, ?_⟩
    ext i
    rw [coeff_teichmuller_mul, coeff_mk, hy i]

theorem map_quotientMk_eq_iff (J : Ideal O) (x y : WittVector p O) :
    map (Ideal.Quotient.mk J) x = map (Ideal.Quotient.mk J) y ↔
      ∀ i, x.coeff i - y.coeff i ∈ J := by
  constructor
  · intro h i
    have := congrArg (fun z => z.coeff i) h
    simp only [map_coeff] at this
    exact Ideal.Quotient.eq.mp this
  · intro h
    ext i
    rw [map_coeff, map_coeff]
    exact Ideal.Quotient.eq.mpr (h i)

theorem map_quotientMk_eq_zero_iff (J : Ideal O) (x : WittVector p O) :
    map (Ideal.Quotient.mk J) x = 0 ↔ ∀ i, x.coeff i ∈ J := by
  rw [← map_zero (map (Ideal.Quotient.mk J) : WittVector p O →+* _), map_quotientMk_eq_iff]
  simp [zero_coeff]

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.WittVectorTeichmullerExpansion

namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open WittVector Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.WittVectorTeichmullerExpansion

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem wittIsAdicComplete (V : PerfectCompleteValuation p O) : WittIsAdicComplete V := by
  intro ϖ h0 h1
  have hO := V.complete ϖ h0 h1
  have key : ∀ (k : ℕ) (x : WittVector p O),
      x ∈ ((Ideal.span {teichmuller p ϖ}) ^ k • ⊤ : Submodule (WittVector p O) (WittVector p O)) ↔
        ∀ i, ϖ ^ (k * p ^ i) ∣ x.coeff i := by
    intro k x
    rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, ← map_pow,
      mem_span_teichmuller_iff]
    simp only [← pow_mul]
  have keyO : ∀ (k : ℕ) (a : O),
      a ∈ ((Ideal.span {ϖ}) ^ k • ⊤ : Submodule O O) ↔ ϖ ^ k ∣ a := by
    intro k a
    rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have hle : ∀ k i : ℕ, k ≤ k * p ^ i := fun k i => Nat.le_mul_of_pos_right _ (pow_pos hp.out.pos i)
  have cong : ∀ (k : ℕ) (x y : WittVector p O),
      x - y ∈ ((Ideal.span {teichmuller p ϖ}) ^ k • ⊤ :
        Submodule (WittVector p O) (WittVector p O)) → ∀ i, ϖ ^ k ∣ x.coeff i - y.coeff i := by
    intro k x y h i
    rw [← Ideal.mem_span_singleton]
    refine (map_quotientMk_eq_iff (Ideal.span {ϖ ^ k}) x y).mp ?_ i
    rw [← sub_eq_zero, ← map_sub, WittVectorTeichmullerExpansion.map_quotientMk_eq_zero_iff]
    intro j
    rw [Ideal.mem_span_singleton]
    exact (pow_dvd_pow ϖ (hle k j)).trans ((key k _).mp h j)
  refine { toIsHausdorff := ⟨fun x hx => ?_⟩, toIsPrecomplete := ⟨fun f hf => ?_⟩ }
  · ext i
    rw [zero_coeff]
    apply hO.toIsHausdorff.haus
    intro k
    rw [SModEq.sub_mem, sub_zero, keyO]
    have hxk := (key k x).mp (by simpa [SModEq.sub_mem] using hx k) i
    exact (pow_dvd_pow ϖ (hle k i)).trans hxk
  · have hc : ∀ i, ∃ L : O, ∀ n,
        (f n).coeff i ≡ L [SMOD ((Ideal.span {ϖ}) ^ n • ⊤ : Submodule O O)] := by
      intro i
      apply hO.toIsPrecomplete.prec
      intro m n hmn
      rw [SModEq.sub_mem, keyO]
      exact cong m _ _ (SModEq.sub_mem.mp (hf hmn)) i
    choose L hL using hc
    refine ⟨mk p L, fun n => ?_⟩
    rw [SModEq.sub_mem, key]
    intro i
    have h1 : ∀ j, (f (n * p ^ i)).coeff j - (mk p L).coeff j ∈ Ideal.span {ϖ ^ (n * p ^ i)} :=
      fun j => by
        rw [coeff_mk, Ideal.mem_span_singleton, ← keyO, ← SModEq.sub_mem]
        exact hL j _
    have h2 : (f n - f (n * p ^ i)).coeff i ∈ Ideal.span {ϖ ^ (n * p ^ i)} := by
      rw [Ideal.mem_span_singleton]
      exact (key n _).mp (SModEq.sub_mem.mp (hf (hle n i))) i
    rw [← Ideal.mem_span_singleton]
    have e : map (Ideal.Quotient.mk (Ideal.span {ϖ ^ (n * p ^ i)})) (f n - mk p L) =
        map (Ideal.Quotient.mk (Ideal.span {ϖ ^ (n * p ^ i)})) (f n - f (n * p ^ i)) := by
      have h3 := (map_quotientMk_eq_iff _ (f (n * p ^ i)) (mk p L)).mpr h1
      rw [map_sub, map_sub, h3]
    have e2 := congrArg (fun z => z.coeff i) e
    simp only [map_coeff] at e2
    rw [← Ideal.Quotient.eq_zero_iff_mem, e2, Ideal.Quotient.eq_zero_iff_mem]
    exact h2

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
