import Mathlib

namespace Foliation.Algebra

section

open Polynomial IntermediateField
open scoped Pointwise

section Res

variable {A B' B : Type*} [CommRing A] [CommRing B'] [CommRing B] [Algebra A B'] [Algebra B' B]
  [Algebra A B] [IsScalarTower A B' B]
  (Q : Ideal B) [Q.IsPrime] (p : Ideal A) [Q.LiesOver p]
  (K0 L : Type*) [Field K0] [Field L]
  [Algebra (A ⧸ p) K0] [IsFractionRing (A ⧸ p) K0]
  [Algebra (B ⧸ Q) L] [IsFractionRing (B ⧸ Q) L]
  [Algebra (A ⧸ p) L] [IsScalarTower (A ⧸ p) (B ⧸ Q) L] [Algebra K0 L] [IsScalarTower (A ⧸ p) K0 L]

noncomputable def residueMapToFractionField : B' →+* L :=
  (algebraMap (B ⧸ Q) L).comp ((Ideal.Quotient.mk Q).comp (algebraMap B' B))

omit [Q.IsPrime] [IsFractionRing (B ⧸ Q) L] in
lemma residueMapToFractionField_apply (b : B') :
    residueMapToFractionField Q L b = algebraMap (B ⧸ Q) L (Ideal.Quotient.mk Q (algebraMap B' B b)) := rfl

omit [Q.IsPrime] in
lemma residueMapToFractionField_ne_zero_iff (b : B') : residueMapToFractionField Q L b ≠ 0 ↔ algebraMap B' B b ∉ Q := by
  rw [residueMapToFractionField_apply, Ne, _root_.map_eq_zero_iff _ (IsFractionRing.injective (B ⧸ Q) L),
    Ideal.Quotient.eq_zero_iff_mem]

omit [Q.IsPrime] [IsFractionRing (A ⧸ p) K0] [IsFractionRing (B ⧸ Q) L] in
lemma algebraMap_residueField_eq_residueMapToFractionField (a : A) :
    algebraMap K0 L (algebraMap (A ⧸ p) K0 (Ideal.Quotient.mk p a)) =
      residueMapToFractionField Q L (algebraMap A B' a) := by
  rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (A ⧸ p) (B ⧸ Q) L,
    Ideal.Quotient.algebraMap_mk_of_liesOver, residueMapToFractionField_apply, IsScalarTower.algebraMap_apply A B' B]

include p in

lemma mem_adjoin_residueMap_eq_div [FiniteDimensional K0 L] (x : L)
    (hx : x ∈ IntermediateField.adjoin K0 (Set.range (residueMapToFractionField Q L : B' → L))) :
    ∃ (b : B') (a : A), algebraMap B' B (algebraMap A B' a) ∉ Q ∧
      x * residueMapToFractionField Q L (algebraMap A B' a) = residueMapToFractionField Q L b := by
  have halg : ∀ y ∈ Set.range (residueMapToFractionField Q L : B' → L), IsAlgebraic K0 y :=
    fun y _ => Algebra.IsAlgebraic.isAlgebraic y
  rw [← IntermediateField.mem_toSubalgebra,
    IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg] at hx
  have hne : ∀ a : A, algebraMap B' B (algebraMap A B' a) ∉ Q →
      residueMapToFractionField Q L (algebraMap A B' a) ≠ 0 := fun a ha => (residueMapToFractionField_ne_zero_iff Q L _).2 ha
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨b, rfl⟩ := hy
    refine ⟨b, 1, ?_, by simp⟩
    simpa using (Ideal.ne_top_iff_one Q).1 (Ideal.IsPrime.ne_top inferInstance)
  | algebraMap k =>
    obtain ⟨u, v, hv, rfl⟩ := IsFractionRing.div_surjective (A ⧸ p) k
    obtain ⟨a1, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨a2, rfl⟩ := Ideal.Quotient.mk_surjective v
    have : p.IsPrime := Ideal.over_def Q p ▸ Ideal.IsPrime.under A Q
    have ha2 : algebraMap B' B (algebraMap A B' a2) ∉ Q := by
      rw [← IsScalarTower.algebraMap_apply A B' B]
      intro h
      have hp : a2 ∈ p := by
        rw [Ideal.over_def Q p, Ideal.under_def, Ideal.mem_comap]; exact h
      exact nonZeroDivisors.ne_zero hv (Ideal.Quotient.eq_zero_iff_mem.2 hp)
    refine ⟨algebraMap A B' a1, a2, ha2, ?_⟩
    rw [map_div₀, algebraMap_residueField_eq_residueMapToFractionField (B' := B') Q p K0 L, algebraMap_residueField_eq_residueMapToFractionField (B' := B') Q p K0 L,
      div_mul_cancel₀ _ (hne a2 ha2)]
  | add x y _ _ hx hy =>
    obtain ⟨b1, a1, h1, e1⟩ := hx
    obtain ⟨b2, a2, h2, e2⟩ := hy
    refine ⟨b1 * algebraMap A B' a2 + b2 * algebraMap A B' a1, a1 * a2, ?_, ?_⟩
    · rw [_root_.map_mul, _root_.map_mul]
      exact Ideal.IsPrime.mul_notMem inferInstance h1 h2
    · rw [_root_.map_add, _root_.map_mul, _root_.map_mul, _root_.map_mul, _root_.map_mul, ← e1, ← e2]
      ring
  | mul x y _ _ hx hy =>
    obtain ⟨b1, a1, h1, e1⟩ := hx
    obtain ⟨b2, a2, h2, e2⟩ := hy
    refine ⟨b1 * b2, a1 * a2, ?_, ?_⟩
    · rw [_root_.map_mul, _root_.map_mul]
      exact Ideal.IsPrime.mul_notMem inferInstance h1 h2
    · rw [_root_.map_mul, _root_.map_mul, _root_.map_mul, ← e1, ← e2]
      ring

variable {G : Type*} [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
  (H : Subgroup G) [SMulCommClass H B' B] [Algebra.IsInvariant B' B H]
  (q : Ideal B') [Q.LiesOver q]
  (K : Type*) [Field K] [Algebra (B' ⧸ q) K] [IsFractionRing (B' ⧸ q) K]
  [Algebra (B' ⧸ q) L] [IsScalarTower (B' ⧸ q) (B ⧸ Q) L] [Algebra K L]
  [IsScalarTower (B' ⧸ q) K L]

include p q K in

theorem exists_residue_generator_inertia_lift [FiniteDimensional K0 L] :
    ∃ b : B', algebraMap B' B b ∉ Q ∧ ∀ d : G, d • Q = Q →
      d • algebraMap B' B b - algebraMap B' B b ∈ Q →
        ∃ h : H, (h : G) • Q = Q ∧ ∀ x : B, d • x - (h : G) • x ∈ Q := by
  classical
  set S := Set.range (residueMapToFractionField Q L : B' → L) with hS
  set E := IntermediateField.adjoin K0 S with hE
  set Es := E ⊓ separableClosure K0 L with hEs
  have : Algebra.IsSeparable K0 Es := by
    rw [Algebra.isSeparable_iff]
    intro x
    refine ⟨Algebra.IsIntegral.isIntegral x, ?_⟩
    have hx : IsSeparable K0 (x : L) :=
      mem_separableClosure_iff.1 (IntermediateField.mem_inf.1 x.2).2
    exact IsSeparable.of_algHom _ Es.val hx
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K0 Es
  have hαE : (α : L) ∈ E := (IntermediateField.mem_inf.1 α.2).1
  obtain ⟨b0, a, ha, hba⟩ := mem_adjoin_residueMap_eq_div Q p K0 L (α : L) hαE
  obtain ⟨b, hbQ, hb⟩ : ∃ b : B', algebraMap B' B b ∉ Q ∧ (b = b0 ∨ b = b0 + 1) := by
    by_cases h0 : algebraMap B' B b0 ∈ Q
    · refine ⟨b0 + 1, ?_, Or.inr rfl⟩
      intro h1
      have : (1 : B) ∈ Q := by
        have := Q.sub_mem h1 h0
        simpa using this
      exact (Ideal.IsPrime.ne_top inferInstance) ((Ideal.eq_top_iff_one Q).2 this)
    · exact ⟨b0, h0, Or.inl rfl⟩
  refine ⟨b, hbQ, ?_⟩
  intro d hdQ hdb
  have hdS : d ∈ MulAction.stabilizer G Q := MulAction.mem_stabilizer_iff.2 hdQ
  set ψ := IsFractionRing.stabilizerHom G p Q K0 L ⟨d, hdS⟩ with hψdef
  have hψ : ∀ x : B, ψ (algebraMap (B ⧸ Q) L (Ideal.Quotient.mk Q x)) =
      algebraMap (B ⧸ Q) L (Ideal.Quotient.mk Q (d • x)) :=
    fun x => IsFractionRing.stabilizerHom_apply_apply_mk G p Q K0 L ⟨d, hdS⟩ x
  have hψb : ψ (residueMapToFractionField Q L b) = residueMapToFractionField Q L b := by
    rw [residueMapToFractionField_apply, hψ]
    congr 1
    exact Ideal.Quotient.eq.2 hdb
  have hψb0 : ψ (residueMapToFractionField Q L b0) = residueMapToFractionField Q L b0 := by
    rcases hb with rfl | rfl
    · exact hψb
    · rw [_root_.map_add, _root_.map_one, _root_.map_add, _root_.map_one] at hψb
      exact add_right_cancel hψb
  have hψa : ψ (residueMapToFractionField Q L (algebraMap A B' a)) = residueMapToFractionField Q L (algebraMap A B' a) := by
    rw [← algebraMap_residueField_eq_residueMapToFractionField (B' := B') Q p K0 L a]
    exact ψ.commutes _
  have hψα : ψ (α : L) = α := by
    have h1 := congrArg ψ hba
    rw [_root_.map_mul, hψa, hψb0, ← hba] at h1
    exact mul_right_cancel₀ ((residueMapToFractionField_ne_zero_iff Q L _).2 ha) h1
  have hψEs : ∀ y : Es, ψ (y : L) = y := by
    have hadj : Algebra.adjoin K0 {α} = ⊤ := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic α), hα, IntermediateField.top_toSubalgebra]
    have key := AlgHom.ext_of_adjoin_eq_top hadj
      (φ₁ := ((ψ : L ≃ₐ[K0] L) : L →ₐ[K0] L).comp Es.val) (φ₂ := Es.val) (by
        intro y hy
        rw [Set.mem_singleton_iff] at hy
        subst hy
        exact hψα)
    intro y
    exact DFunLike.congr_fun key y
  have hψS : ∀ b' : B', ψ (residueMapToFractionField Q L b') = residueMapToFractionField Q L b' := by
    intro b'
    obtain ⟨e, he⟩ := ExpChar.exists K0
    have : ExpChar L e := expChar_of_injective_algebraMap (algebraMap K0 L).injective e
    have : ExpChar (separableClosure K0 L) e :=
      expChar_of_injective_algebraMap (algebraMap K0 (separableClosure K0 L)).injective e
    obtain ⟨n, hn⟩ := IsPurelyInseparable.pow_mem (separableClosure K0 L) e (residueMapToFractionField Q L b')
    have hmemE : residueMapToFractionField Q L b' ^ e ^ n ∈ E :=
      _root_.pow_mem (IntermediateField.subset_adjoin K0 S ⟨b', rfl⟩) _
    have hmemS : residueMapToFractionField Q L b' ^ e ^ n ∈ separableClosure K0 L := by
      obtain ⟨y, hy⟩ := hn
      rw [← hy]
      exact y.2
    have h2 := hψEs ⟨_, IntermediateField.mem_inf.2 ⟨hmemE, hmemS⟩⟩
    simp only [_root_.map_pow] at h2
    exact iterateFrobenius_inj L e n (by simpa [iterateFrobenius_def] using h2)
  have hcomm : ∀ k : K, ψ (algebraMap K L k) = algebraMap K L k := by
    intro k
    obtain ⟨u, v, hv, rfl⟩ := IsFractionRing.div_surjective (B' ⧸ q) k
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v
    have key : ∀ w : B', algebraMap K L (algebraMap (B' ⧸ q) K (Ideal.Quotient.mk q w)) =
        residueMapToFractionField Q L w := by
      intro w
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (B' ⧸ q) (B ⧸ Q) L,
        Ideal.Quotient.algebraMap_mk_of_liesOver]
      rfl
    rw [map_div₀, map_div₀, key, key, hψS, hψS]
  let ψ' : L ≃ₐ[K] L := AlgEquiv.ofRingEquiv (f := (ψ : L ≃+* L)) hcomm
  obtain ⟨⟨h, hhS⟩, hh⟩ := IsFractionRing.stabilizerHom_surjective H q Q K L ψ'
  refine ⟨h, ?_, fun x => ?_⟩
  · exact MulAction.mem_stabilizer_iff.1 hhS
  · have e1 := IsFractionRing.stabilizerHom_apply_apply_mk H q Q K L ⟨h, hhS⟩ x
    rw [hh] at e1
    have e2 : ψ' (algebraMap (B ⧸ Q) L (Ideal.Quotient.mk Q x)) =
        ψ (algebraMap (B ⧸ Q) L (Ideal.Quotient.mk Q x)) := rfl
    rw [e2, hψ] at e1
    have e3 := IsFractionRing.injective (B ⧸ Q) L e1
    rw [Ideal.Quotient.eq] at e3
    exact e3

end Res

end

end Foliation.Algebra
