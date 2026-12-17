import LargeCharacteristic.Excellent.Defs

noncomputable section

universe u

open Polynomial

namespace LargeCharacteristic

namespace Excellent

theorem dimensionInequality_height_le_comap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Surjective f) (q : Ideal S) [q.IsPrime] :
    q.height ≤ (q.comap f).height := by
  have h1 : q.height = Order.height (⟨q, ‹_›⟩ : PrimeSpectrum S) :=
    PrimeSpectrum.height_eq_orderHeight ⟨q, ‹_›⟩
  have h2 : (q.comap f).height = Order.height (PrimeSpectrum.comap f ⟨q, ‹_›⟩) :=
    PrimeSpectrum.height_eq_orderHeight (PrimeSpectrum.comap f ⟨q, ‹_›⟩)
  rw [h1, h2]
  exact Order.height_le_height_apply_of_strictMono _ (RingHom.strictMono_comap_of_surjective hf) _

theorem dimensionInequality_height_add_one_le_comap {R S : Type*} [CommRing R] [CommRing S]
    [IsDomain R] (f : R →+* S) (hf : Function.Surjective f) (hker : RingHom.ker f ≠ ⊥)
    (q : Ideal S) [q.IsPrime] :
    q.height + 1 ≤ (q.comap f).height := by
  let b : PrimeSpectrum R := ⟨⊥, Ideal.isPrime_bot⟩
  let g : WithBot (PrimeSpectrum S) → PrimeSpectrum R :=
    fun o => WithBot.recBotCoe b (fun p => PrimeSpectrum.comap f p) o
  have hg : StrictMono g := by
    intro a c hac
    induction c using WithBot.recBotCoe with
    | bot => exact absurd hac not_lt_bot
    | coe c =>
      induction a using WithBot.recBotCoe with
      | bot =>
        show b < PrimeSpectrum.comap f c
        rw [← PrimeSpectrum.asIdeal_lt_asIdeal]
        show (⊥ : Ideal R) < c.asIdeal.comap f
        rw [bot_lt_iff_ne_bot]
        intro h
        apply hker
        rw [eq_bot_iff, ← h]
        intro r hr
        rw [RingHom.mem_ker] at hr
        rw [Ideal.mem_comap, hr]
        exact c.asIdeal.zero_mem
      | coe a => exact RingHom.strictMono_comap_of_surjective hf (WithBot.coe_lt_coe.mp hac)
  have h1 : q.height = Order.height (⟨q, ‹_›⟩ : PrimeSpectrum S) :=
    PrimeSpectrum.height_eq_orderHeight ⟨q, ‹_›⟩
  have h2 : (q.comap f).height = Order.height (g (⟨q, ‹_›⟩ : PrimeSpectrum S)) :=
    PrimeSpectrum.height_eq_orderHeight (PrimeSpectrum.comap f ⟨q, ‹_›⟩)
  rw [h1, h2, ← Order.height_coe_withBot]
  exact Order.height_le_height_apply_of_strictMono _ hg _

attribute [local instance] Polynomial.algebra Polynomial.isLocalization in
theorem dimensionInequality_height_le_one {D : Type*} [CommRing D] [IsDomain D] (P : Ideal D[X])
    [P.IsPrime] (hP : P.comap (C : D →+* D[X]) = ⊥) : P.height ≤ 1 := by
  let K := FractionRing D
  let M : Submonoid D[X] := (nonZeroDivisors D).map C
  have disj : Disjoint (M : Set D[X]) (P : Set D[X]) := by
    refine Set.disjoint_left.mpr fun a ⟨b, hb, hab⟩ ha => ?_
    have : b ∈ P.comap (C : D →+* D[X]) := by rw [Ideal.mem_comap, hab]; exact ha
    rw [hP, Ideal.mem_bot] at this
    exact nonZeroDivisors.ne_zero hb this
  rw [← IsLocalization.height_map_of_disjoint M (S := K[X]) P disj]
  have hpr : (P.map (algebraMap D[X] K[X])).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint M K[X] P ‹_› disj
  have h := Ideal.height_le_ringKrullDim_of_ne_top hpr.ne_top
  rw [Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add] at h
  exact_mod_cast h

theorem dimensionInequality_oneGen {A B : Type u} [CommRing A] [CommRing B] [IsDomain A]
    [IsDomain B] [IsNoetherianRing A] [IsNoetherianRing B] [Algebra A B] [FaithfulSMul A B]
    (y : B) (hy : Algebra.adjoin A {y} = ⊤) (x : Ideal A) (q : Ideal B) [x.IsPrime] [q.IsPrime]
    [q.LiesOver x] :
    q.height + (Algebra.trdeg (A ⧸ x) (B ⧸ q)).toENat ≤ x.height + (Algebra.trdeg A B).toENat := by
  classical
  let φ : A[X] →ₐ[A] B := aeval y
  have hφ : Function.Surjective φ := by
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_singleton_eq_range_aeval]
    exact hy
  let Q : Ideal A[X] := q.comap (φ : A[X] →+* B)
  have hQ : ∀ g : A[X], g ∈ Q ↔ aeval y g ∈ q := fun g => Iff.rfl
  have hx : ∀ a : A, a ∈ x ↔ algebraMap A B a ∈ q := fun a => Ideal.mem_of_liesOver q x a
  have : Q.IsPrime := Ideal.comap_isPrime _ _
  have : Q.LiesOver x := ⟨by
    ext a
    change a ∈ x ↔ aeval y (algebraMap A A[X] a) ∈ q
    rw [Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, aeval_C, ← hx]⟩
  have hqQ : q.height ≤ Q.height := dimensionInequality_height_le_comap _ hφ q
  have h00 := Ideal.height_le_height_add_of_liesOver x Q
  have hle : x.map (algebraMap A A[X]) ≤ Q := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, hQ, Polynomial.algebraMap_apply, aeval_C]
    exact (hx a).mp ha
  let Q' : Ideal (A[X] ⧸ x.map (algebraMap A A[X])) :=
    Q.map (Ideal.Quotient.mk (x.map (algebraMap A A[X])))
  have : Q'.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hle
  let e : (A ⧸ x)[X] ≃+* (A[X] ⧸ x.map (algebraMap A A[X])) :=
    x.polynomialQuotientEquivQuotientPolynomial
  have key : ∀ g : A[X], e (g.map (Ideal.Quotient.mk x)) ∈ Q' ↔ g ∈ Q := by
    intro g
    rw [show e (g.map (Ideal.Quotient.mk x)) = Ideal.Quotient.mk (x.map (algebraMap A A[X])) g from
      x.polynomialQuotientEquivQuotientPolynomial_map_mk g]
    exact Ideal.mem_quotient_iff_mem hle
  let Q'' : Ideal (A ⧸ x)[X] := Q'.comap e
  have : Q''.IsPrime := Ideal.comap_isPrime _ _
  have hQ'ht : Q'.height = Q''.height := (RingEquiv.height_comap e Q').symm
  have hQ''bot : Q''.comap (C : A ⧸ x →+* (A ⧸ x)[X]) = ⊥ := by
    ext d
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective d
    rw [Ideal.mem_comap, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, hx]
    constructor
    · intro h
      have h' : e ((C a).map (Ideal.Quotient.mk x)) ∈ Q' := by
        rw [Polynomial.map_C]
        exact h
      rw [key, hQ, aeval_C] at h'
      exact h'
    · intro h
      have h' : (C a) ∈ Q := by rw [hQ, aeval_C]; exact h
      rw [← key, Polynomial.map_C] at h'
      exact h'
  let yb : B ⧸ q := Ideal.Quotient.mk q y
  have hgenE : Algebra.adjoin (A ⧸ x) {yb} = ⊤ := by
    rw [eq_top_iff]
    rintro z -
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hb : b ∈ Algebra.adjoin A {y} := hy ▸ Algebra.mem_top
    have hmap : Ideal.Quotient.mkₐ A q b ∈ (Algebra.adjoin A {y}).map (Ideal.Quotient.mkₐ A q) :=
      Subalgebra.mem_map.mpr ⟨b, hb, rfl⟩
    rw [AlgHom.map_adjoin, Set.image_singleton, Ideal.Quotient.mkₐ_eq_mk] at hmap
    have hsub : Algebra.adjoin A {yb} ≤ (Algebra.adjoin (A ⧸ x) {yb}).restrictScalars A :=
      Algebra.adjoin_le (Set.singleton_subset_iff.mpr (Algebra.self_mem_adjoin_singleton (A ⧸ x) yb))
    exact hsub hmap
  have hres1 : (Algebra.trdeg (A ⧸ x) (B ⧸ q)).toENat ≤ 1 := by
    have : Algebra.IsAlgebraic (Algebra.adjoin (A ⧸ x) {yb}) (B ⧸ q) := by
      constructor
      intro z
      have hz : z ∈ Algebra.adjoin (A ⧸ x) {yb} := hgenE ▸ Algebra.mem_top
      exact isAlgebraic_algebraMap (R := Algebra.adjoin (A ⧸ x) {yb}) (A := B ⧸ q) ⟨z, hz⟩
    have h := Algebra.IsAlgebraic.trdeg_le_cardinalMk (A ⧸ x) ({yb} : Set (B ⧸ q))
    rw [Cardinal.mk_singleton] at h
    have h' := OrderHomClass.mono Cardinal.toENat h
    rwa [map_one] at h'
  have hT1 : RingHom.ker (φ : A[X] →+* B) = ⊥ → 1 ≤ (Algebra.trdeg A B).toENat := by
    intro hker
    have htr : Transcendental A y := by
      rw [transcendental_iff]
      intro p hp
      have : p ∈ RingHom.ker (φ : A[X] →+* B) := hp
      rw [hker, Ideal.mem_bot] at this
      exact this
    have : Algebra.Transcendental A B := ⟨⟨y, htr⟩⟩
    have h := Cardinal.one_le_iff_pos.mpr (trdeg_pos A B)
    have h' := OrderHomClass.mono Cardinal.toENat h
    rwa [map_one] at h'
  by_cases hQb : Q'' = ⊥
  · have hQx : Q.height ≤ x.height := by
      have h0 : Q'.height = 0 := by rw [hQ'ht, hQb, Ideal.height_bot]
      have := h00
      rw [show (Q.map (Ideal.Quotient.mk (x.map (algebraMap A A[X])))).height = 0 from h0,
        add_zero] at this
      exact this
    by_cases hker : RingHom.ker (φ : A[X] →+* B) = ⊥
    · calc q.height + (Algebra.trdeg (A ⧸ x) (B ⧸ q)).toENat ≤ Q.height + 1 :=
            add_le_add hqQ hres1
        _ ≤ x.height + (Algebra.trdeg A B).toENat := add_le_add hQx (hT1 hker)
    · have h1 := dimensionInequality_height_add_one_le_comap _ hφ hker q
      calc q.height + (Algebra.trdeg (A ⧸ x) (B ⧸ q)).toENat ≤ q.height + 1 :=
            add_le_add le_rfl hres1
        _ ≤ Q.height := h1
        _ ≤ x.height := hQx
        _ ≤ x.height + (Algebra.trdeg A B).toENat := le_self_add
  · have hQx : Q.height ≤ x.height + 1 := by
      refine h00.trans (add_le_add le_rfl ?_)
      change Q'.height ≤ 1
      rw [hQ'ht]
      exact dimensionInequality_height_le_one Q'' hQ''bot
    obtain ⟨h, hh, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQb
    obtain ⟨g, rfl⟩ := Polynomial.map_surjective _ Ideal.Quotient.mk_surjective h
    have hg : aeval y g ∈ q := (hQ g).mp ((key g).mp hh)
    have halg : IsAlgebraic (A ⧸ x) yb := by
      refine ⟨g.map (Ideal.Quotient.mk x), hne, ?_⟩
      rw [← Ideal.Quotient.algebraMap_eq, Polynomial.aeval_map_algebraMap]
      change aeval (Ideal.Quotient.mkₐ A q y) g = 0
      rw [Polynomial.aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem]
      exact hg
    have : Algebra.IsAlgebraic (A ⧸ x) (B ⧸ q) := by
      constructor
      intro z
      exact Algebra.isAlgebraic_adjoin_singleton_iff.mpr halg z (hgenE ▸ Algebra.mem_top)
    rw [trdeg_eq_zero, map_zero, add_zero]
    by_cases hker : RingHom.ker (φ : A[X] →+* B) = ⊥
    · calc q.height ≤ Q.height := hqQ
        _ ≤ x.height + 1 := hQx
        _ ≤ x.height + (Algebra.trdeg A B).toENat := add_le_add le_rfl (hT1 hker)
    · have h1 := dimensionInequality_height_add_one_le_comap _ hφ hker q
      have h2 : q.height + 1 ≤ x.height + 1 := h1.trans hQx
      have h3 : q.height ≤ x.height := (WithTop.add_le_add_iff_right WithTop.one_ne_top).mp h2
      exact h3.trans le_self_add

private theorem dimensionInequality_finset {B : Type u} [CommRing B] [IsDomain B]
    [IsNoetherianRing B] (s : Finset B) :
    ∀ (A : Type u) [CommRing A] [IsDomain A] [IsNoetherianRing A] [Algebra A B]
      [FaithfulSMul A B], Algebra.adjoin A (s : Set B) = ⊤ →
      ∀ (x : Ideal A) (q : Ideal B) [x.IsPrime] [q.IsPrime] [q.LiesOver x],
      q.height + (Algebra.trdeg (A ⧸ x) (B ⧸ q)).toENat ≤
        x.height + (Algebra.trdeg A B).toENat := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro A _ _ _ _ _ hs x q _ _ _
    refine dimensionInequality_oneGen (0 : B) ?_ x q
    rw [eq_top_iff, ← hs]
    exact Algebra.adjoin_mono (by simp)
  | insert y s hys ih =>
    intro A _ _ _ _ _ hs x q _ _ _
    let C : Subalgebra A B := Algebra.adjoin A {y}
    have : Algebra.FiniteType A C := ⟨(Subalgebra.fg_top _).mpr ⟨{y}, by simp [C]⟩⟩
    have : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing A C
    have : FaithfulSMul A C := (faithfulSMul_iff_algebraMap_injective A C).mpr
      (fun a b h => FaithfulSMul.algebraMap_injective A B (congrArg Subtype.val h))
    have : FaithfulSMul C B := (faithfulSMul_iff_algebraMap_injective C B).mpr
      Subtype.val_injective
    have hsC : Algebra.adjoin C (s : Set B) = ⊤ := by
      have h := Algebra.adjoin_union_eq_adjoin_adjoin A {y} (s : Set B)
      rw [← Set.insert_eq, ← Finset.coe_insert, hs] at h
      apply Subalgebra.restrictScalars_injective A
      rw [← h, Subalgebra.restrictScalars_top]
    let qC : Ideal C := q.under C
    have hxC : x = qC.under A := by
      rw [Ideal.under_under, ← Ideal.LiesOver.over (P := q) (p := x)]
    have : qC.LiesOver x := ⟨hxC⟩
    have : IsScalarTower (A ⧸ x) (C ⧸ qC) (B ⧸ q) := IsScalarTower.of_algebraMap_eq (fun a => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      simp only [Ideal.Quotient.algebraMap_mk_of_liesOver]
      rw [IsScalarTower.algebraMap_apply A C B])
    have h1 := ih C hsC qC q
    have hgen : Algebra.adjoin A {(⟨y, Algebra.self_mem_adjoin_singleton A y⟩ : C)} = ⊤ := by
      apply Subalgebra.map_injective (f := C.val) Subtype.val_injective
      rw [AlgHom.map_adjoin, Set.image_singleton, Algebra.map_top, Subalgebra.range_val]
      rfl
    have h2 := dimensionInequality_oneGen (A := A) (B := C) _ hgen x qC
    have htow : Algebra.trdeg (A ⧸ x) (C ⧸ qC) + Algebra.trdeg (C ⧸ qC) (B ⧸ q) =
        Algebra.trdeg (A ⧸ x) (B ⧸ q) := trdeg_add_eq _ _
    have htow2 : Algebra.trdeg A C + Algebra.trdeg C B ≤ Algebra.trdeg A B := trdeg_add_le
    have e1 : (Algebra.trdeg (A ⧸ x) (B ⧸ q)).toENat = (Algebra.trdeg (A ⧸ x) (C ⧸ qC)).toENat +
        (Algebra.trdeg (C ⧸ qC) (B ⧸ q)).toENat := by
      rw [← htow, map_add]
    have e2 : (Algebra.trdeg A C).toENat + (Algebra.trdeg C B).toENat ≤
        (Algebra.trdeg A B).toENat := by
      rw [← map_add]
      exact OrderHomClass.mono Cardinal.toENat htow2
    calc q.height + (Algebra.trdeg (A ⧸ x) (B ⧸ q)).toENat
        = (q.height + (Algebra.trdeg (C ⧸ qC) (B ⧸ q)).toENat) +
            (Algebra.trdeg (A ⧸ x) (C ⧸ qC)).toENat := by
          rw [e1]; ac_rfl
      _ ≤ (qC.height + (Algebra.trdeg C B).toENat) + (Algebra.trdeg (A ⧸ x) (C ⧸ qC)).toENat :=
          add_le_add h1 le_rfl
      _ = (qC.height + (Algebra.trdeg (A ⧸ x) (C ⧸ qC)).toENat) + (Algebra.trdeg C B).toENat := by
          ac_rfl
      _ ≤ (x.height + (Algebra.trdeg A C).toENat) + (Algebra.trdeg C B).toENat :=
          add_le_add h2 le_rfl
      _ ≤ x.height + (Algebra.trdeg A B).toENat := by
          rw [add_assoc]
          exact add_le_add le_rfl e2

theorem dimensionInequality {A B : Type u} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [IsNoetherianRing A] [Algebra A B] [Algebra.FiniteType A B] [FaithfulSMul A B]
    (x : Ideal A) (q : Ideal B) [x.IsPrime] [q.IsPrime] [q.LiesOver x] :
    q.height + (Algebra.trdeg (A ⧸ x) (B ⧸ q)).toENat ≤ x.height + (Algebra.trdeg A B).toENat := by
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := A) (A := B)
  exact dimensionInequality_finset s A hs x q

end Excellent

end LargeCharacteristic

end
