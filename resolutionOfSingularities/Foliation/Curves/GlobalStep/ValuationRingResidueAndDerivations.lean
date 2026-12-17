import Mathlib
import Foliation.Curves.GlobalStep.PhiMinimumFormula

namespace Foliation.Curves.GlobalStep
universe u

section Res
variable {k L : Type u} [Field k] [Field L] [Algebra k L] (μ : AddValuation L (WithTop ℤ))

def valuationRingOf : Subring L where
  carrier := {x | 0 ≤ μ x}
  mul_mem' := by
    intro x y hx hy; simp only [Set.mem_setOf_eq, AddValuation.map_mul] at *; exact add_nonneg hx hy
  one_mem' := by simp
  add_mem' := by
    intro x y hx hy; simp only [Set.mem_setOf_eq] at *; exact le_trans (le_min hx hy) (AddValuation.map_add μ x y)
  zero_mem' := by simp
  neg_mem' := by intro x hx; simp only [Set.mem_setOf_eq, AddValuation.map_neg] at *; exact hx

def valuationMaxIdealOf : Ideal (valuationRingOf μ) where
  carrier := {x | 0 < μ (x : L)}
  add_mem' := by
    intro x y hx hy; simp only [Set.mem_setOf_eq, Subring.coe_add] at *
    exact lt_of_lt_of_le (lt_min hx hy) (AddValuation.map_add μ _ _)
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx; simp only [Set.mem_setOf_eq, smul_eq_mul, Subring.coe_mul, AddValuation.map_mul] at *
    have hc : 0 ≤ μ (c : L) := c.2
    exact lt_of_lt_of_le hx (le_add_of_nonneg_left hc)

theorem valuation_eq_zero_of_nonneg_of_not_pos {x : L} (h0 : 0 ≤ μ x) (h1 : ¬ 0 < μ x) : μ x = 0 := le_antisymm (not_lt.1 h1) h0

theorem valuation_inv_nonneg_of_eq_zero {x : L} (hx : μ x = 0) : 0 ≤ μ x⁻¹ := by
  rw [AddValuation.map_inv, hx]; simp

theorem valuationMaxIdealOf_isMaximal : (valuationMaxIdealOf μ).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, ?_⟩
  · show ¬ (0 < μ ((1 : valuationRingOf μ) : L)); simp
  · intro J x hJ hx hxJ
    have hx0 : μ (x : L) = 0 := valuation_eq_zero_of_nonneg_of_not_pos μ x.2 hx
    have hne : (x : L) ≠ 0 := by intro h; rw [h] at hx0; simp at hx0
    let y : valuationRingOf μ := ⟨(x : L)⁻¹, valuation_inv_nonneg_of_eq_zero μ hx0⟩
    have : (1 : valuationRingOf μ) = y * x := by ext; simp [y, inv_mul_cancel₀ hne]
    rw [this]; exact J.mul_mem_left y hxJ

end Res

section Der
variable {k L : Type u} [Field k] [Field L] [Algebra k L] (μ : AddValuation L (WithTop ℤ))

def residueFieldOf : Type u := valuationRingOf μ ⧸ valuationMaxIdealOf μ

noncomputable instance instFieldResidueFieldOf : Field (residueFieldOf μ) := by
  haveI := valuationMaxIdealOf_isMaximal μ; exact Ideal.Quotient.field (valuationMaxIdealOf μ)

noncomputable def residueMapOf : valuationRingOf μ →+* residueFieldOf μ := Ideal.Quotient.mk (valuationMaxIdealOf μ)

theorem derivation_pos_of_isIntegral_of_pos_on_base [CharZero k] (hk : ∀ c : k, c ≠ 0 → μ (algebraMap k L c) = 0) (θ : Derivation k L L)
    (hO : ∀ x, 0 ≤ μ x → 0 ≤ μ (θ x)) (hM : ∀ x, 0 < μ x → 0 < μ (θ x))
    (B : Subalgebra k L) (hB : ∀ c ∈ B, 0 ≤ μ c ∧ 0 < μ (θ c))
    (a : L) (ha : 0 ≤ μ a) (hint : IsIntegral B a) : 0 < μ (θ a) := by
  classical
  haveI := valuationMaxIdealOf_isMaximal μ
  let π : valuationRingOf μ →+* residueFieldOf μ := residueMapOf μ
  have hπ0 : ∀ x : valuationRingOf μ, π x = 0 ↔ 0 < μ (x : L) := fun x => Ideal.Quotient.eq_zero_iff_mem
  let θO : valuationRingOf μ → valuationRingOf μ := fun x => ⟨θ x, hO _ x.2⟩
  have hsurj : Function.Surjective π := Ideal.Quotient.mk_surjective
  let sec : residueFieldOf μ → valuationRingOf μ := Function.surjInv hsurj
  have hsec : ∀ z, π (sec z) = z := Function.surjInv_eq hsurj
  let d : residueFieldOf μ → residueFieldOf μ := fun z => π (θO (sec z))
  have hd : ∀ x : valuationRingOf μ, d (π x) = π (θO x) := by
    intro x
    have h1 : π (sec (π x) - x) = 0 := by rw [map_sub, hsec, sub_self]
    rw [hπ0] at h1
    have h2 := hM _ h1
    show π (θO (sec (π x))) = π (θO x)
    rw [← sub_eq_zero, ← map_sub, hπ0]
    have : ((θO (sec (π x)) - θO x : valuationRingOf μ) : L) = θ ((sec (π x) - x : valuationRingOf μ) : L) := by
      simp [θO, map_sub]
    rw [this]; exact h2
  have d_add : ∀ z w, d (z + w) = d z + d w := by
    intro z w
    obtain ⟨x, rfl⟩ := hsurj z; obtain ⟨y, rfl⟩ := hsurj w
    rw [← map_add, hd, hd, hd, ← map_add]; congr 1; ext; simp [θO, map_add]
  have d_mul : ∀ z w, d (z * w) = z * d w + w * d z := by
    intro z w
    obtain ⟨x, rfl⟩ := hsurj z; obtain ⟨y, rfl⟩ := hsurj w
    rw [← map_mul, hd, hd, hd, ← map_mul, ← map_mul, ← map_add]; congr 1; ext
    simp [θO, Derivation.leibniz, smul_eq_mul]
  have d_one : d 1 = 0 := by
    rw [← map_one π, hd, hπ0]; simp [θO]

  obtain ⟨C, hC⟩ : ∃ C : Subfield (residueFieldOf μ), ∀ z, z ∈ C ↔ d z = 0 := ⟨
    { carrier := {z | d z = 0}
      mul_mem' := by intro z w hz hw; simp only [Set.mem_setOf_eq] at *; rw [d_mul, hz, hw]; ring
      one_mem' := d_one
      add_mem' := by intro z w hz hw; simp only [Set.mem_setOf_eq] at *; rw [d_add, hz, hw, add_zero]
      zero_mem' := by
        show d 0 = 0
        have := d_add 0 0; rw [add_zero] at this; linear_combination -this
      neg_mem' := by
        intro z hz; simp only [Set.mem_setOf_eq] at *
        have := d_add z (-z); rw [add_neg_cancel, hz, zero_add] at this
        have h0 : d 0 = 0 := by have := d_add 0 0; rw [add_zero] at this; linear_combination -this
        rw [h0] at this; exact this.symm
      inv_mem' := by
        intro z hz; simp only [Set.mem_setOf_eq] at *
        by_cases hz0 : z = 0
        · rw [hz0, inv_zero]; have := d_add 0 0; rw [add_zero] at this; linear_combination -this
        · have := d_mul z z⁻¹; rw [mul_inv_cancel₀ hz0, d_one, hz, mul_zero, add_zero] at this
          exact (mul_eq_zero.1 this.symm).resolve_left hz0 }, fun z => Iff.rfl⟩

  have d_smul : ∀ (c : C) (z : residueFieldOf μ), d (c • z) = c • d z := by
    intro c z
    rw [Subfield.smul_def, smul_eq_mul, Subfield.smul_def, smul_eq_mul, d_mul]
    have : d (c : residueFieldOf μ) = 0 := (hC _).1 c.2
    rw [this, mul_zero, add_zero]
  have d_zero : d 0 = 0 := by have := d_add 0 0; rw [add_zero] at this; linear_combination -this
  have d_pow : ∀ (x : residueFieldOf μ) (n : ℕ), d (x ^ (n + 1)) = ((n + 1 : ℕ) : residueFieldOf μ) * x ^ n * d x := by
    intro x n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, d_mul, ih]; push_cast; ring
  have d_aeval : ∀ (q : Polynomial C) (x : residueFieldOf μ),
      d (Polynomial.aeval x q) = Polynomial.aeval x (Polynomial.derivative q) * d x := by
    intro q x
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, d_add, hp, hq, map_add, map_add, add_mul]
    | monomial n c =>
      rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial]
      have hc : d (algebraMap C (residueFieldOf μ) c) = 0 := (hC _).1 c.2
      rcases n with _ | n
      · simp [hc]
      · rw [d_mul, hc, d_pow, mul_zero, add_zero]
        simp only [Nat.add_sub_cancel, map_mul, map_natCast]
        push_cast; ring

  haveI : CharZero (residueFieldOf μ) := by
    refine charZero_of_inj_zero (fun n hn => ?_)
    by_contra hne
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
    have hj : ((j + 1 : ℕ) : residueFieldOf μ) = 0 := hn
    have : ((j + 1 : ℕ) : residueFieldOf μ) = π ((j + 1 : ℕ) : valuationRingOf μ) := by simp
    rw [this, hπ0] at hj
    have hc : ((j + 1 : ℕ) : L) = algebraMap k L ((j + 1 : ℕ) : k) := by simp
    simp only [SubringClass.coe_natCast] at hj
    rw [hc, hk _ (by exact_mod_cast Nat.succ_ne_zero j)] at hj
    exact lt_irrefl _ hj
  haveI : CharZero C := ⟨fun m n h => by
    have := congrArg (fun x : C => (x : residueFieldOf μ)) h; simpa using this⟩

  let a' : valuationRingOf μ := ⟨a, ha⟩
  have hBO : ∀ c ∈ B, (0 : WithTop ℤ) ≤ μ c := fun c hc => (hB c hc).1
  let φ : B →+* C :=
    { toFun := fun c => ⟨π ⟨c, hBO c c.2⟩, by
        rw [hC, hd, hπ0]; exact (hB c c.2).2⟩
      map_one' := Subtype.ext (by show π 1 = 1; exact map_one π)
      map_mul' := fun x y => Subtype.ext (by
        show π (⟨x, hBO x x.2⟩ * ⟨y, hBO y y.2⟩) = π ⟨x, hBO x x.2⟩ * π ⟨y, hBO y y.2⟩
        exact map_mul π _ _)
      map_zero' := Subtype.ext (by show π 0 = 0; exact map_zero π)
      map_add' := fun x y => Subtype.ext (by
        show π (⟨x, hBO x x.2⟩ + ⟨y, hBO y y.2⟩) = π ⟨x, hBO x x.2⟩ + π ⟨y, hBO y y.2⟩
        exact map_add π _ _) }
  let ψ : B →+* valuationRingOf μ :=
    { toFun := fun c => ⟨c, hBO c c.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  obtain ⟨p, hpm, hp⟩ := hint
  have hcomp : ∀ c : B, ((φ c : C) : residueFieldOf μ) = π (ψ c) := fun c => rfl
  have hintC : IsIntegral C (π a') := by
    refine ⟨p.map φ, hpm.map φ, ?_⟩
    have e1 : Polynomial.eval₂ (Subring.subtype (valuationRingOf μ)) a' (p.map ψ) = 0 := by
      rw [Polynomial.eval₂_map]; exact hp
    have e2 : Polynomial.eval₂ ψ a' p = 0 := by
      apply Subtype.val_injective
      rw [Polynomial.eval₂_map] at e1
      simpa [Polynomial.eval₂, Polynomial.sum_def, Finset.sum_apply] using e1
    rw [Polynomial.eval₂_map]
    have : (algebraMap C (residueFieldOf μ)).comp φ = π.comp ψ := by ext c; exact hcomp c
    rw [this, ← Polynomial.hom_eval₂, e2, map_zero]

  have hsep : (minpoly C (π a')).Separable := PerfectField.separable_of_irreducible (minpoly.irreducible hintC)
  have hq0 := minpoly.aeval C (π a')
  have hqd := hsep.aeval_derivative_ne_zero hq0
  have hD := d_aeval (minpoly C (π a')) (π a')
  rw [hq0, d_zero] at hD
  have hda : d (π a') = 0 := (mul_eq_zero.1 hD.symm).resolve_left hqd
  rw [hd, hπ0] at hda
  exact hda

end Der

section Step9
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem exists_int_valuation_eq (ν : AddValuation L (WithTop ℤ)) {x : L} (hx : x ≠ 0) : ∃ a : ℤ, ν x = a := by
  have h1 : ν x ≠ ⊤ := by rw [Ne, AddValuation.top_iff]; exact hx
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 h1
  exact ⟨a, ha.symm⟩

theorem derivation_div_pos_of_pos (μ : AddValuation L (WithTop ℤ)) (θ : Derivation k L L) {a b : L} (ha : 0 ≤ μ a) (hb : μ b = 0)
    (hθa : 0 < μ (θ a)) (hθb : 0 < μ (θ b)) : 0 < μ (θ (a / b)) := by
  have hb0 : b ≠ 0 := by intro h; rw [h] at hb; simp at hb
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, AddValuation.map_mul]
  have h1 : μ (b⁻¹ ^ 2) = 0 := by rw [AddValuation.map_pow, AddValuation.map_inv, hb]; simp
  rw [h1, zero_add]
  refine lt_of_lt_of_le ?_ (AddValuation.map_sub μ _ _)
  refine lt_min ?_ ?_
  · rw [AddValuation.map_mul, hb, zero_add]; exact hθa
  · rw [AddValuation.map_mul]; exact lt_of_lt_of_le hθb (le_add_of_nonneg_left ha)

theorem not_exists_valuation_derivation_eq [CharZero k] (hFG : (⊤ : IntermediateField k L).FG) (n : ℕ) (bb : Fin (n + 1) → L)
    (hbb : IsTranscendenceBasis k bb) (μ : AddValuation L (WithTop ℤ))
    (hk : ∀ c : k, c ≠ 0 → μ (algebraMap k L c) = 0) (s : L) (hs : μ s = 1) (y : Fin n → L)
    (hy : ∀ P : MvPolynomial (Fin n) k, P ≠ 0 → μ (MvPolynomial.aeval y P) = 0)
    (θ : Derivation k L L) (B : Subalgebra k L)
    (hge : ∀ f : L, f ≠ 0 → μ f ≤ μ (θ f))
    (hOμ : ∀ x : L, 0 ≤ μ x → ∃ a b : L, IsIntegral B a ∧ IsIntegral B b ∧ 0 ≤ μ a ∧ μ b = 0 ∧ x = a / b)
    (hB : ∀ c ∈ B, 0 ≤ μ c ∧ 0 < μ (θ c))
    (fπ : L) (hfπ0 : fπ ≠ 0) (hfπ : 0 < μ fπ) (hθfπ : 0 < μ (θ fπ / fπ)) :
    ¬ ∃ f : L, f ≠ 0 ∧ μ (θ f) = μ f := by
  rintro ⟨f, hf0, hfeq⟩
  have hO : ∀ x, 0 ≤ μ x → 0 ≤ μ (θ x) := by
    intro x hx
    by_cases h0 : x = 0
    · rw [h0, map_zero, AddValuation.map_zero]; exact le_top
    · exact le_trans hx (hge x h0)
  have hM : ∀ x, 0 < μ x → 0 < μ (θ x) := by
    intro x hx
    by_cases h0 : x = 0
    · rw [h0, map_zero, AddValuation.map_zero]; exact WithTop.coe_lt_top 0
    · exact lt_of_lt_of_le hx (hge x h0)
  have hint : ∀ a, 0 ≤ μ a → IsIntegral B a → 0 < μ (θ a) := fun a ha hi => derivation_pos_of_isIntegral_of_pos_on_base μ hk θ hO hM B hB a ha hi
  have hall : ∀ x, 0 ≤ μ x → 0 < μ (θ x) := by
    intro x hx
    obtain ⟨a, b, hia, hib, ha, hb, rfl⟩ := hOμ x hx
    exact derivation_div_pos_of_pos μ θ ha hb (hint a ha hia) (hint b (by rw [hb]) hib)

  obtain ⟨e, he⟩ := exists_int_valuation_eq μ hfπ0
  have he0 : 0 < e := by rw [he] at hfπ; exact_mod_cast hfπ
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
  set u := fπ / s ^ e.toNat with hu
  have hfu : fπ = s ^ e.toNat * u := by rw [hu]; field_simp
  have hu0 : u ≠ 0 := by
    intro h; rw [h, mul_zero] at hfu; exact hfπ0 hfu
  have hμu : μ u = 0 := by
    obtain ⟨c', hc'⟩ := exists_int_valuation_eq μ hu0
    have := congrArg μ hfu
    rw [AddValuation.map_mul, AddValuation.map_pow, hs, he, hc', ← WithTop.coe_one, ← WithTop.coe_nsmul,
      ← WithTop.coe_add, WithTop.coe_inj] at this
    rw [hc']
    simp only [nsmul_eq_mul, mul_one, Int.toNat_of_nonneg he0.le] at this
    exact_mod_cast (show c' = 0 by omega)
  have hlog : θ fπ / fπ = (e.toNat : L) * (θ s / s) + θ u / u := by
    rw [hfu, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    have hpe : s ^ e.toNat ≠ 0 := pow_ne_zero _ hs0
    obtain ⟨m, hm⟩ : ∃ m, e.toNat = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    rw [hm]; field_simp; push_cast; ring
  have hθu : 0 < μ (θ u / u) := by
    rw [div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_inv, hμu, neg_zero, add_zero]
    exact hall u (by rw [hμu])
  have hes : 0 < μ ((e.toNat : L) * (θ s / s)) := by
    have : (e.toNat : L) * (θ s / s) = θ fπ / fπ - θ u / u := by rw [hlog]; ring
    rw [this]; exact lt_of_lt_of_le (lt_min hθfπ hθu) (AddValuation.map_sub μ _ _)
  have hen : μ (e.toNat : L) = 0 := by
    have : (e.toNat : L) = algebraMap k L (e.toNat : k) := by simp
    rw [this]; exact hk _ (by exact_mod_cast (show e.toNat ≠ 0 by omega))
  rw [AddValuation.map_mul, hen, zero_add] at hes

  have hθs : ((2 : ℤ) : WithTop ℤ) ≤ μ (θ s) := by
    by_cases h0 : θ s / s = 0
    · rw [div_eq_zero_iff] at h0
      rcases h0 with h0 | h0
      · rw [h0, AddValuation.map_zero]; exact le_top
      · exact absurd h0 hs0
    obtain ⟨c, hc⟩ := exists_int_valuation_eq μ h0
    have e1 : θ s = θ s / s * s := by field_simp
    rw [e1, AddValuation.map_mul, hc, hs, ← WithTop.coe_one, ← WithTop.coe_add, WithTop.coe_le_coe]
    rw [hc] at hes
    have : (0 : ℤ) < c := WithTop.coe_lt_coe.1 hes
    omega
  have hθy : ∀ j, (1 : WithTop ℤ) ≤ μ (θ (y j)) := by
    intro j
    have hyj : μ (y j) = 0 := by
      have := hy (MvPolynomial.X j) (MvPolynomial.X_ne_zero j); simpa using this
    have hp := hall (y j) (by rw [hyj])
    by_cases h0 : θ (y j) = 0
    · rw [h0, AddValuation.map_zero]; exact le_top
    obtain ⟨c, hc⟩ := exists_int_valuation_eq μ h0
    rw [hc] at hp ⊢
    have : (0 : ℤ) < c := WithTop.coe_lt_coe.1 hp
    rw [← WithTop.coe_one, WithTop.coe_le_coe]; omega

  obtain ⟨c, hc⟩ := exists_int_valuation_eq μ hf0
  have hθ0 : θ ≠ 0 := by
    intro h; rw [h] at hfeq; simp only [Derivation.zero_apply, AddValuation.map_zero] at hfeq
    rw [hc] at hfeq; exact WithTop.top_ne_coe hfeq
  obtain ⟨a, ⟨ha1, ha2⟩, hor, hphi⟩ := derivationOrderEqMinCoefficientValuation k L hFG n bb hbb μ hk s hs y hy θ hθ0
  have ha : 1 ≤ a := by
    rcases hor with h | ⟨j, h⟩
    · have := hθs; rw [h] at this; have : (2 : ℤ) ≤ a + 1 := WithTop.coe_le_coe.1 this
      omega
    · have := hθy j; rw [h, ← WithTop.coe_one] at this; exact WithTop.coe_le_coe.1 this
  have := hphi.1 f hf0
  simp only [one_nsmul, hfeq, hc] at this
  have : c + a ≤ c := by rw [← WithTop.coe_add, WithTop.coe_le_coe] at this; exact this
  omega

end Step9

end Foliation.Curves.GlobalStep
