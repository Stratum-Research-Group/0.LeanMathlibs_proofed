import Mathlib
import Foliation.AllRanks.Global.InvariantIdeals.AdmissibleCoverFiniteness

universe u

open TensorProduct Polynomial

namespace Foliation.AllRanks.Global.InvariantIdeals

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem exists_poly_aeval_eq_zero_of_isAlgebraic_fractionFieldIn (A : Subalgebra k E) (x : E) (hx : IsAlgebraic (fractionFieldIn A) x) :
    ∃ p : A[X], p ≠ 0 ∧ aeval x p = 0 := by
  letI := algebraOfLe (fractionFieldIn A) A (fun a ha => mem_fractionFieldIn_of_mem A ha)
  haveI := algebraOfLe_isFractionRing (fractionFieldIn A) A (fun a ha => mem_fractionFieldIn_of_mem A ha) (fun y hy => exists_div_ne_zero_of_mem_fractionFieldIn y hy)
  haveI : IsScalarTower A (fractionFieldIn A) E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨q, hq0, hqx⟩ := hx
  refine ⟨IsLocalization.integerNormalization (nonZeroDivisors A) q, ?_, ?_⟩
  · intro h
    exact hq0 ((IsFractionRing.integerNormalization_eq_zero_iff (K := fractionFieldIn A)).1 h)
  · exact IsLocalization.integerNormalization_aeval_eq_zero (nonZeroDivisors A) q hqx

theorem exists_poly_coeff_zero_ne_zero_aeval_eq_zero (A : Subalgebra k E) (x : E) (hx0 : x ≠ 0)
    (hx : ∃ p : A[X], p ≠ 0 ∧ aeval x p = 0) : ∃ p : A[X], p.coeff 0 ≠ 0 ∧ aeval x p = 0 := by
  classical
  have hex : ∃ n, ∃ p : A[X], p ≠ 0 ∧ aeval x p = 0 ∧ p.natDegree = n := by
    obtain ⟨p, hp0, hpx⟩ := hx
    exact ⟨_, p, hp0, hpx, rfl⟩
  obtain ⟨p, hp0, hpx, hpn⟩ := Nat.find_spec hex
  refine ⟨p, fun hc => ?_, hpx⟩
  have hdecomp := X_mul_divX_add p
  rw [hc, _root_.map_zero, add_zero] at hdecomp
  have hd : aeval x p.divX = 0 := by
    have := congrArg (aeval x) hdecomp
    rw [_root_.map_mul, aeval_X, hpx] at this
    exact (mul_eq_zero.1 this).resolve_left hx0
  have hd0 : p.divX ≠ 0 := by
    intro h
    rw [h, mul_zero] at hdecomp
    exact hp0 hdecomp.symm
  have hpos : 0 < p.natDegree := by
    by_contra h0
    push_neg at h0
    have h1 := eq_C_of_natDegree_eq_zero (Nat.le_zero.1 h0)
    rw [hc, _root_.map_zero] at h1
    exact hp0 h1
  have hlt : p.divX.natDegree < Nat.find hex := by
    rw [natDegree_divX_eq_natDegree_tsub_one]
    omega
  exact Nat.find_min hex hlt ⟨p.divX, hd0, hd, rfl⟩

def subalgebraValuationSubring (O : Subalgebra k E) (hO : ∀ x : E, x ∈ O ∨ x⁻¹ ∈ O) : ValuationSubring E :=
  { O.toSubring with mem_or_inv_mem' := hO }

theorem mem_subalgebraValuationSubring (O : Subalgebra k E) (hO : ∀ x : E, x ∈ O ∨ x⁻¹ ∈ O) (x : E) : x ∈ subalgebraValuationSubring O hO ↔ x ∈ O := Iff.rfl

theorem aeval_inclusion_eq_zero (A S : Subalgebra k E) (hAS : A ≤ S) (s : S) (p : A[X])
    (hp : aeval (s : E) p = 0) :
    letI : Algebra A S := (Subalgebra.inclusion hAS).toRingHom.toAlgebra
    aeval s p = 0 := by
  letI : Algebra A S := (Subalgebra.inclusion hAS).toRingHom.toAlgebra
  let f : S →ₐ[A] E := { S.val with commutes' := fun _ => rfl }
  apply Subtype.val_injective
  have h := aeval_algHom_apply f s p
  show f (aeval s p) = (0 : S).1
  rw [← h]
  exact hp

def AlgebraTypeSynonym (E : Type u) : Type u := E

instance instFieldAlgebraTypeSynonym (E : Type u) [Field E] : Field (AlgebraTypeSynonym E) := inferInstanceAs (Field E)

instance instIsAlgClosedAlgebraTypeSynonym (E : Type u) [Field E] [IsAlgClosed E] : IsAlgClosed (AlgebraTypeSynonym E) := inferInstanceAs (IsAlgClosed E)

theorem exists_primes_tensor_valuationRing_of_flat {A V S : Type u} [CommRing A] [CommRing V] [CommRing S] [IsDomain V] [IsLocalRing V]
    [Algebra A V] [Algebra A S] [Module.Flat A S] (q : Ideal S) [q.IsPrime]
    (hq : (IsLocalRing.maximalIdeal V).comap (algebraMap A V) = q.comap (algebraMap A S)) :
    ∃ M P : Ideal (V ⊗[A] S), M.IsPrime ∧ P.IsPrime ∧ P ≤ M ∧
      M.comap (algebraMap V (V ⊗[A] S)) = IsLocalRing.maximalIdeal V ∧
      P.comap (algebraMap V (V ⊗[A] S)) = ⊥ := by
  classical
  set mV : Ideal V := IsLocalRing.maximalIdeal V with hmVdef
  set p : Ideal A := mV.comap (algebraMap A V) with hpdef
  haveI hmVl : mV.LiesOver p := ⟨rfl⟩
  haveI hql : q.LiesOver p := ⟨hq⟩
  haveI : p.IsPrime := Ideal.comap_isPrime _ _
  letI iQV : Algebra (A ⧸ p) (V ⧸ mV) := Ideal.Quotient.algebraOfLiesOver mV p
  letI iQS : Algebra (A ⧸ p) (S ⧸ q) := Ideal.Quotient.algebraOfLiesOver q p
  haveI : IsScalarTower A (A ⧸ p) (V ⧸ mV) := Ideal.Quotient.isScalarTower_of_liesOver A mV p
  haveI : IsScalarTower A (A ⧸ p) (S ⧸ q) := Ideal.Quotient.isScalarTower_of_liesOver A q p
  haveI : IsDomain (V ⧸ mV) := Ideal.Quotient.isDomain mV
  haveI : IsDomain (S ⧸ q) := Ideal.Quotient.isDomain q
  have hinjV : Function.Injective (algebraMap (A ⧸ p) (V ⧸ mV)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).1 (Ideal.Quotient.instFaithfulSMul mV p)
  have hinjS : Function.Injective (algebraMap (A ⧸ p) (S ⧸ q)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).1 (Ideal.Quotient.instFaithfulSMul q p)
  haveI hT : Nontrivial ((V ⧸ mV) ⊗[A ⧸ p] (S ⧸ q)) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain (A ⧸ p) (V ⧸ mV) (S ⧸ q) hinjV hinjS
  let f1 : V ⊗[A] S →ₐ[A] (V ⧸ mV) ⊗[A] (S ⧸ q) :=
    Algebra.TensorProduct.map (Ideal.Quotient.mkₐ A mV) (Ideal.Quotient.mkₐ A q)
  letI : CompatibleSMul (A ⧸ p) A (V ⧸ mV) (S ⧸ q) := CompatibleSMul.isScalarTower
  let f2 : (V ⧸ mV) ⊗[A] (S ⧸ q) →ₐ[A] (V ⧸ mV) ⊗[A ⧸ p] (S ⧸ q) :=
    Algebra.TensorProduct.mapOfCompatibleSMul (A ⧸ p) A A (V ⧸ mV) (S ⧸ q)
  let Φ : V ⊗[A] S →+* (V ⧸ mV) ⊗[A ⧸ p] (S ⧸ q) := (f2.comp f1).toRingHom
  obtain ⟨N, hN⟩ := Ideal.exists_maximal ((V ⧸ mV) ⊗[A ⧸ p] (S ⧸ q))
  haveI := hN.isPrime
  let M : Ideal (V ⊗[A] S) := N.comap Φ
  haveI hMp : M.IsPrime := Ideal.comap_isPrime Φ N
  have hMV : M.comap (algebraMap V (V ⊗[A] S)) = mV := by
    symm
    refine (IsLocalRing.maximalIdeal.isMaximal V).eq_of_le (Ideal.comap_isPrime _ M).ne_top ?_
    intro v hv
    show Φ (algebraMap V (V ⊗[A] S) v) ∈ N
    have : Φ (algebraMap V (V ⊗[A] S) v) = 0 := by
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
      show f2 (f1 (v ⊗ₜ 1)) = 0
      have e1 : f1 (v ⊗ₜ 1) = (Ideal.Quotient.mk mV v) ⊗ₜ (Ideal.Quotient.mk q 1) := rfl
      have e2 : Ideal.Quotient.mk mV v = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hv
      rw [e1, e2, TensorProduct.zero_tmul, _root_.map_zero]
    rw [this]
    exact N.zero_mem
  haveI hML : M.LiesOver mV := ⟨hMV.symm⟩
  obtain ⟨P, hPM, hPp, hPl⟩ := Ideal.exists_ideal_le_liesOver_of_le (R := V) (S := V ⊗[A] S) (p := ⊥) (q := mV) M
    bot_le
  exact ⟨M, P, hMp, hPp, hPM, hMV, hPl.over.symm⟩

theorem exists_injective_ringHom_into_valuationSubring [IsAlgClosed E] (A S : Subalgebra k E) (hAS : A ≤ S)
    (halg : ∀ x : E, IsAlgebraic (fractionFieldIn A) x) (V : ValuationSubring E) (hAV : ∀ a ∈ A, a ∈ V)
    {R : Type u} [CommRing R] (u : V →+* R) (w : S →+* R)
    (huw : ∀ a (ha : a ∈ A), u ⟨a, hAV a ha⟩ = w ⟨a, hAS ha⟩) (M P : Ideal R) (hMp : M.IsPrime) (hPp : P.IsPrime)
    (hPM : P ≤ M) (hMV : M.comap u = IsLocalRing.maximalIdeal V) (hPV : P.comap u = ⊥) :
    ∃ ψ : S →+* E, (∀ a (ha : a ∈ A), ψ ⟨a, hAS ha⟩ = a) ∧ (∀ s, ψ s ∈ V) ∧ Function.Injective ψ := by
  classical
  letI iAS : Algebra A S := (Subalgebra.inclusion hAS).toRingHom.toAlgebra
  haveI := hPp
  haveI : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
  let g : V →+* FractionRing (R ⧸ P) := (algebraMap (R ⧸ P) (FractionRing (R ⧸ P))).comp ((Ideal.Quotient.mk P).comp u)
  have hg : Function.Injective g := by
    intro v v' hvw
    have h1 : Ideal.Quotient.mk P (u v) = Ideal.Quotient.mk P (u v') :=
      IsFractionRing.injective (R ⧸ P) (FractionRing (R ⧸ P)) hvw
    rw [Ideal.Quotient.eq, ← _root_.map_sub] at h1
    have h2 : v - v' ∈ P.comap u := h1
    rw [hPV] at h2
    exact sub_eq_zero.1 (Ideal.mem_bot.1 h2)
  let ι : E →+* FractionRing (R ⧸ P) := IsFractionRing.lift hg
  have hι : ∀ v : V, ι (v : E) = g v := fun v => IsFractionRing.lift_algebraMap hg v
  let sbar : S →+* FractionRing (R ⧸ P) := (algebraMap (R ⧸ P) (FractionRing (R ⧸ P))).comp ((Ideal.Quotient.mk P).comp w)
  have hcompat : ∀ a : A, sbar (algebraMap A S a) = ι (a : E) := by
    intro a
    have e2 : ι (a : E) = g ⟨a, hAV a a.2⟩ := hι ⟨a, hAV a a.2⟩
    rw [e2]
    show (algebraMap (R ⧸ P) (FractionRing (R ⧸ P))) (Ideal.Quotient.mk P (w ⟨a, hAS a.2⟩)) =
      (algebraMap (R ⧸ P) (FractionRing (R ⧸ P))) (Ideal.Quotient.mk P (u ⟨a, hAV a a.2⟩))
    rw [huw a a.2]
  have hιA : ι.comp (algebraMap A E) = sbar.comp (algebraMap A S) := by
    ext a
    exact (hcompat a).symm
  have hrange : ∀ s : S, ∃ e : E, ι e = sbar s := by
    intro s
    obtain ⟨pp, hpp0, hppx⟩ := exists_poly_aeval_eq_zero_of_isAlgebraic_fractionFieldIn A (s : E) (halg s)
    have hS : aeval s pp = 0 := aeval_inclusion_eq_zero A S hAS s pp hppx
    letI : Algebra E (FractionRing (R ⧸ P)) := ι.toAlgebra
    have hroot : aeval (sbar s) (pp.map (algebraMap A E)) = 0 := by
      rw [aeval_def, eval₂_map]
      have : (algebraMap E (FractionRing (R ⧸ P))).comp (algebraMap A E) = sbar.comp (algebraMap A S) := hιA
      rw [this, ← hom_eval₂]
      rw [aeval_def] at hS
      rw [hS, _root_.map_zero]
    have hne : pp.map (algebraMap A E) ≠ 0 := by
      rw [Ne, Polynomial.map_eq_zero_iff (fun x y h => Subtype.ext h)]
      exact hpp0
    have hint : IsIntegral E (sbar s) := (IsAlgebraic.isIntegral ⟨_, hne, hroot⟩)
    have hdeg := IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible hint)
    obtain ⟨e, he⟩ := minpoly.mem_range_of_degree_eq_one E (sbar s) hdeg
    exact ⟨e, he⟩
  choose ψ0 hψ0 using hrange
  have hιinj : Function.Injective ι := ι.injective
  let ψ : S →+* E :=
    { toFun := ψ0
      map_one' := hιinj (by rw [hψ0, _root_.map_one, _root_.map_one])
      map_mul' := fun x y => hιinj (by rw [hψ0, _root_.map_mul, _root_.map_mul, hψ0, hψ0])
      map_zero' := hιinj (by rw [hψ0, _root_.map_zero, _root_.map_zero])
      map_add' := fun x y => hιinj (by rw [hψ0, _root_.map_add, _root_.map_add, hψ0, hψ0]) }
  have hψ : ∀ s, ι (ψ s) = sbar s := hψ0
  have hψA : ∀ a : A, ψ (algebraMap A S a) = (a : E) := fun a => hιinj (by rw [hψ, hcompat])
  have hψV : ∀ s : S, ψ s ∈ V := by
    intro s
    by_contra hs
    have hs0 : ψ s ≠ 0 := fun h => hs (by rw [h]; exact V.zero_mem)
    have ht : (ψ s)⁻¹ ∈ V := (V.mem_or_inv_mem (ψ s)).resolve_left hs
    let tv : V := ⟨(ψ s)⁻¹, ht⟩
    have htm : tv ∈ IsLocalRing.maximalIdeal V := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      obtain ⟨u', hu1⟩ := hu.exists_right_inv
      have : (u' : E) = ψ s := by
        have h1 : ((tv * u' : V) : E) = 1 := by rw [hu1]; rfl
        have h2 : (ψ s)⁻¹ * (u' : E) = 1 := h1
        have h3 := congrArg (fun z => ψ s * z) h2
        simp only [mul_one, ← mul_assoc, mul_inv_cancel₀ hs0, one_mul] at h3
        exact h3
      exact hs (by rw [← this]; exact u'.2)
    let e := u tv * w s
    have he1 : Ideal.Quotient.mk P e = 1 := by
      apply IsFractionRing.injective (R ⧸ P) (FractionRing (R ⧸ P))
      rw [_root_.map_one, _root_.map_mul, _root_.map_mul]
      show g tv * sbar s = 1
      rw [← hι, ← hψ, ← _root_.map_mul]
      show ι ((ψ s)⁻¹ * ψ s) = 1
      rw [inv_mul_cancel₀ hs0, _root_.map_one]
    have hP : e - 1 ∈ P := by
      rw [← Ideal.Quotient.eq, he1, _root_.map_one]
    have hMe : e ∈ M := by
      have : u tv ∈ M := by
        have : tv ∈ M.comap u := by rw [hMV]; exact htm
        exact this
      exact M.mul_mem_right _ this
    have h1M : (1 : R) ∈ M := by
      have := M.sub_mem hMe (hPM hP)
      simpa using this
    exact hMp.ne_top ((Ideal.eq_top_iff_one M).2 h1M)
  have hψinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro s hs0
    by_contra hsne
    have hsE : (s : E) ≠ 0 := fun h => hsne (Subtype.ext h)
    obtain ⟨pp, hpp0, hppx⟩ := exists_poly_coeff_zero_ne_zero_aeval_eq_zero A (s : E) hsE (exists_poly_aeval_eq_zero_of_isAlgebraic_fractionFieldIn A (s : E) (halg s))
    have hS : aeval s pp = 0 := aeval_inclusion_eq_zero A S hAS s pp hppx
    have h1 := congrArg ψ hS
    rw [_root_.map_zero, aeval_def, hom_eval₂, hs0, eval₂_at_zero] at h1
    have h2 : (ψ.comp (algebraMap A S)) (pp.coeff 0) = ((pp.coeff 0 : A) : E) := hψA _
    rw [h2] at h1
    exact hpp0 (Subtype.ext h1)
  exact ⟨ψ, fun a ha => hψA ⟨a, ha⟩, hψV, hψinj⟩

theorem exists_algEquiv_extending_injective [IsAlgClosed E] (A S : Subalgebra k E) (hAS : A ≤ S)
    (halg : ∀ x : E, IsAlgebraic (fractionFieldIn A) x) (ψ : S →+* E) (hψA : ∀ a (ha : a ∈ A), ψ ⟨a, hAS ha⟩ = a)
    (hψinj : Function.Injective ψ) : ∃ σ : E ≃ₐ[fractionFieldIn A] E, ∀ s : S, σ (s : E) = ψ s := by
  classical
  letI iAS : Algebra A S := (Subalgebra.inclusion hAS).toRingHom.toAlgebra
  letI iSM : Algebra S (AlgebraTypeSynonym E) := (ψ : S →+* E).toAlgebra
  haveI : FaithfulSMul S (AlgebraTypeSynonym E) := (faithfulSMul_iff_algebraMap_injective S (AlgebraTypeSynonym E)).2 hψinj
  haveI : IsScalarTower A S E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.IsAlgebraic S E := by
    refine ⟨fun x => ?_⟩
    obtain ⟨pp, hpp0, hppx⟩ := exists_poly_aeval_eq_zero_of_isAlgebraic_fractionFieldIn A x (halg x)
    refine ⟨pp.map (algebraMap A S), ?_, ?_⟩
    · have hinjAS : Function.Injective (algebraMap A S) := fun x y h =>
        Subtype.ext (congrArg (fun z : S => (z : E)) h)
      rw [Ne, Polynomial.map_eq_zero_iff hinjAS]
      exact hpp0
    · rw [aeval_map_algebraMap]
      exact hppx
  let φ : E →ₐ[S] AlgebraTypeSynonym E := IsAlgClosed.lift
  have hφS : ∀ s : S, φ (s : E) = ψ s := fun s => φ.commutes s
  let φ0 : E →+* E := φ.toRingHom
  have hφA : ∀ x ∈ fractionFieldIn A, φ0 x = x := by
    intro x hx
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := exists_div_ne_zero_of_mem_fractionFieldIn x hx
    rw [map_div₀]
    have ea : φ0 a = a := by
      show φ ((⟨a, hAS ha⟩ : S) : E) = a
      rw [hφS]
      exact hψA a ha
    have eb : φ0 b = b := by
      show φ ((⟨b, hAS hb⟩ : S) : E) = b
      rw [hφS]
      exact hψA b hb
    rw [ea, eb]
  let φ1 : E →ₐ[fractionFieldIn A] E :=
    { φ0 with commutes' := fun r => hφA (r : E) r.2 }
  haveI : Algebra.IsAlgebraic (fractionFieldIn A) E := ⟨halg⟩
  have hbij : Function.Bijective φ1 := Algebra.IsAlgebraic.algHom_bijective φ1
  exact ⟨AlgEquiv.ofBijective φ1 hbij, fun s => hφS s⟩

theorem exists_algEquiv_map_le_valuationSubring [IsAlgClosed E] (A S : Subalgebra k E) (hAS : A ≤ S)
    (hflat : letI : Algebra A S := (Subalgebra.inclusion hAS).toRingHom.toAlgebra; Module.Flat A S)
    (halg : ∀ x : E, IsAlgebraic (fractionFieldIn A) x)
    (V : ValuationSubring E) (hAV : ∀ a ∈ A, a ∈ V)
    (q : Ideal S) (hq : q.IsPrime) (hqp : ∀ a : A, (a : E) ∈ V.nonunits ↔ (⟨a, hAS a.2⟩ : S) ∈ q) :
    ∃ σ : E ≃ₐ[fractionFieldIn A] E, ∀ s ∈ S, σ s ∈ V := by
  classical
  letI iAS : Algebra A S := (Subalgebra.inclusion hAS).toRingHom.toAlgebra
  haveI := hflat
  haveI := hq
  let jAV : A →+* V :=
    { toFun := fun a => ⟨a, hAV a a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  letI iAV : Algebra A V := jAV.toAlgebra
  have hpq : (IsLocalRing.maximalIdeal V).comap (algebraMap A V) = q.comap (algebraMap A S) := by
    ext a
    show algebraMap A V a ∈ IsLocalRing.maximalIdeal V ↔ algebraMap A S a ∈ q
    rw [ValuationSubring.valuation_lt_one_iff]
    have h1 := hqp a
    rw [ValuationSubring.mem_nonunits_iff] at h1
    exact h1
  obtain ⟨M, P, hMp, hPp, hPM, hMV, hPbot⟩ := exists_primes_tensor_valuationRing_of_flat (A := A) (V := V) (S := S) q hpq
  let u : V →+* V ⊗[A] S := algebraMap V (V ⊗[A] S)
  let w : S →+* V ⊗[A] S := (Algebra.TensorProduct.includeRight : S →ₐ[A] V ⊗[A] S).toRingHom
  have huw : ∀ a (ha : a ∈ A), u ⟨a, hAV a ha⟩ = w ⟨a, hAS ha⟩ := by
    intro a ha
    have e1 : (Algebra.TensorProduct.includeRight : S →ₐ[A] V ⊗[A] S) (algebraMap A S ⟨a, ha⟩) =
        algebraMap V (V ⊗[A] S) (algebraMap A V ⟨a, ha⟩) := by
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply A V (V ⊗[A] S)]
    exact e1.symm
  obtain ⟨ψ, hψA, hψV, hψinj⟩ := exists_injective_ringHom_into_valuationSubring A S hAS halg V hAV u w huw M P hMp hPp hPM hMV hPbot
  obtain ⟨σ, hσ⟩ := exists_algEquiv_extending_injective A S hAS halg ψ hψA hψinj
  exact ⟨σ, fun s hs => by rw [show s = ((⟨s, hs⟩ : S) : E) from rfl, hσ]; exact hψV _⟩

end Foliation.AllRanks.Global.InvariantIdeals
