import Foliation.Curves.LocalToGlobal.StrictHenselisationHenselian
import Foliation.Algebra.EssentiallyEtaleDefs

open Polynomial IsLocalRing

universe u

namespace Foliation.Curves.LocalToGlobal

variable {k E : Type u} [Field k] [Field E] [Algebra k E] {V : ValuationSubring E}

theorem StrictHenselisationInClosure.essentiallyEtale_localizedAdjoin (S : Subalgebra k E) (hS : ∀ s ∈ S, s ∈ V) [IsIntegrallyClosed S]
    {η : E} (hη : Foliation.Curves.LocalToGlobal.IsIntegralWithUnitMinpolyDerivative V S η)
    {R : Type u} [CommRing R] [Algebra S R] (j : R →+* E) (hj : Function.Injective j)
    (hjA : ∀ a : S, j (algebraMap S R a) = a)
    (himg : ∀ x : E, x ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η ↔ ∃ r, j r = x) : Algebra.EssentiallyEtale S R := by
  classical
  have hjc : j.comp (algebraMap S R) = algebraMap S E := RingHom.ext fun a => hjA a
  have hjS : ∀ (p : Polynomial S) (r : R), j (aeval r p) = (p.map (algebraMap S E)).eval (j r) := by
    intro p r
    rw [aeval_def, hom_eval₂, hjc, eval_map]
  have hηV : η ∈ V := hη.mem hS
  have hV : ∀ r : R, V.valuation (j r) ≤ 1 := by
    intro r
    obtain ⟨x, hx⟩ : j r ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η := (himg _).2 ⟨r, rfl⟩
    exact (Foliation.Curves.LocalToGlobal.valuation_le_one_iff_mem V _).2 (Foliation.Curves.LocalToGlobal.mem_valuationSubring_of_mem_unitDenominatorSubalgebra hS hηV ⟨x, hx⟩)
  have hunit : ∀ r : R, IsUnit r ↔ V.valuation (j r) = 1 := by
    intro r
    constructor
    · rintro ⟨u, rfl⟩
      have e : V.valuation (j u) * V.valuation (j ↑u⁻¹) = 1 := by
        rw [← _root_.map_mul, ← _root_.map_mul, Units.mul_inv, _root_.map_one, _root_.map_one]
      exact Foliation.Curves.LocalToGlobal.valueGroup_eq_one_of_mul_eq_one V (hV _) (hV _) e
    · intro h1
      have hm : j r ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η := (himg _).2 ⟨r, rfl⟩
      obtain ⟨r', hr'⟩ := (himg _).1 (Foliation.Curves.LocalToGlobal.inv_mem_unitDenominatorSubalgebra hm h1)
      have h0 : j r ≠ 0 := Foliation.Curves.LocalToGlobal.ne_zero_of_valuation_eq_one V h1
      refine IsUnit.of_mul_eq_one r' (hj ?_)
      rw [_root_.map_mul, hr', _root_.map_one, mul_inv_cancel₀ h0]
  have hnt : Nontrivial R := ⟨⟨0, 1, fun h => by
    have := congrArg j h; rw [_root_.map_zero, _root_.map_one] at this; exact zero_ne_one this⟩⟩
  have hloc : IsLocalRing R := by
    refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
    by_cases h : V.valuation (j a) = 1
    · exact Or.inl ((hunit a).2 h)
    · right
      rw [hunit, _root_.map_sub, _root_.map_one, sub_eq_add_neg,
        Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg, _root_.map_one]; exact lt_of_le_of_ne (hV a) h),
        _root_.map_one]
  have hmax : ∀ r : R, r ∈ maximalIdeal R ↔ V.valuation (j r) < 1 := by
    intro r
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hunit]
    exact ⟨fun h => lt_of_le_of_ne (hV r) h, fun h => h.ne⟩

  set f : Polynomial S := minpoly S η with hf
  have hfm : f.Monic := minpoly.monic hη.1
  let P : StandardEtalePair S :=
    { f := f, monic_f := hfm, g := derivative f, cond := ⟨1, 0, 1, by simp⟩ }
  obtain ⟨ηR, hηR⟩ := (himg η).1 (Foliation.Curves.LocalToGlobal.self_mem_unitDenominatorSubalgebra S η)
  have hfη : aeval ηR f = 0 := by
    apply hj
    rw [hjS, hηR, _root_.map_zero, eval_map_algebraMap]
    exact minpoly.aeval S η
  have hgη : IsUnit (aeval ηR (derivative f)) := by
    rw [hunit, hjS, hηR, eval_map_algebraMap]
    exact hη.2
  have hmap : P.HasMap ηR := ⟨hfη, hgη⟩
  let ψ : P.Ring →ₐ[S] R := P.lift ηR hmap
  have hψX : ψ P.X = ηR := P.lift_X ηR hmap
  have hψa : ∀ p : Polynomial S, ψ (aeval P.X p) = aeval ηR p := by
    intro p; rw [← aeval_algHom_apply, hψX]
  let Pres : StandardEtalePresentation S P.Ring :=
    { P := P, x := P.X, hasMap := StandardEtalePair.hasMap_X,
      lift_bijective := by rw [StandardEtalePair.lift_X_left]; exact Function.bijective_id }
  have hψinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨p, n, e⟩ := Pres.exists_mul_aeval_x_g_pow_eq_aeval_x z
    have hp0 : aeval ηR p = 0 := by
      rw [← hψa]; change ψ (aeval P.X p) = 0
      rw [← show z * aeval P.X P.g ^ n = aeval P.X p from e, _root_.map_mul, hz, zero_mul]
    have hdvd : f ∣ p := by
      apply minpoly.isIntegrallyClosed_dvd hη.1
      have := congrArg j hp0
      rw [hjS, hηR, _root_.map_zero, eval_map_algebraMap] at this
      exact this
    have hX0 : aeval P.X p = 0 := by
      obtain ⟨c, rfl⟩ := hdvd
      rw [_root_.map_mul, (StandardEtalePair.hasMap_X (P := P)).1, zero_mul]
    have e' : z * aeval P.X P.g ^ n = 0 := by rw [show z * aeval P.X P.g ^ n = aeval P.X p from e, hX0]
    exact ((StandardEtalePair.hasMap_X (P := P)).2.pow n).mul_left_eq_zero.1 e'
  letI : Algebra P.Ring R := ψ.toRingHom.toAlgebra
  set q : Ideal P.Ring := (maximalIdeal R).comap ψ with hq
  haveI : q.IsPrime := Ideal.IsPrime.comap ψ
  have hqmem : ∀ z : P.Ring, z ∈ q ↔ V.valuation (j (ψ z)) < 1 := fun z => hmax _
  haveI : IsLocalization.AtPrime R q := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨y, hy⟩
      have : ¬ V.valuation (j (ψ y)) < 1 := fun h => hy ((hqmem y).2 h)
      exact (hunit _).2 (le_antisymm (hV _) (not_lt.1 this))
    · intro z
      obtain ⟨P0, Q0, hQ0, hz⟩ := (himg (j z)).2 ⟨z, rfl⟩
      have hQ0' : aeval P.X Q0 ∈ q.primeCompl := by
        show ¬ _ ∈ q
        rw [hqmem, hψa, hjS, hηR, eval_map_algebraMap, hQ0]; exact lt_irrefl 1
      refine ⟨⟨aeval P.X P0, ⟨_, hQ0'⟩⟩, hj ?_⟩
      show j (z * ψ (aeval P.X Q0)) = j (ψ (aeval P.X P0))
      have hQne : aeval η Q0 ≠ 0 := Foliation.Curves.LocalToGlobal.ne_zero_of_valuation_eq_one V hQ0
      rw [_root_.map_mul, hψa, hψa, hjS, hjS, hηR, eval_map_algebraMap, eval_map_algebraMap, hz,
        div_mul_cancel₀ _ hQne]
    · intro x y h
      exact ⟨1, by rw [hψinj h]⟩
  let e : Localization.AtPrime q ≃ₐ[P.Ring] R := IsLocalization.algEquiv q.primeCompl _ R
  haveI : IsScalarTower S P.Ring R := IsScalarTower.of_algebraMap_eq fun a => (ψ.commutes a).symm
  refine ⟨P.Ring, inferInstance, inferInstance, inferInstance, q, inferInstance,
    ⟨AlgEquiv.ofRingEquiv (f := e.toRingEquiv) fun a => ?_⟩⟩
  rw [IsScalarTower.algebraMap_apply S P.Ring (Localization.AtPrime q)]
  show e (algebraMap P.Ring _ _) = _
  rw [AlgEquiv.commutes]
  exact ψ.commutes a

variable [CharZero k]

theorem StrictHenselisationInClosure.localIndEtale_strictHenselizationAlongValuation {hac : IsAlgClosed E} {htriv : ∀ c : k, c ≠ 0 → V.valuation (algebraMap k E c) = 1}
    {S : Subalgebra k E} {hS : ∀ s ∈ S, s ∈ V} {hSn : IsIntegrallyClosed S}
    (hdom : ∀ s ∈ S, V.valuation s = 1 → s⁻¹ ∈ S) :
    @Algebra.LocalIndEtale S (strictHenselizationAlongValuation hac htriv S hS hSn) _ _
      (Subalgebra.inclusion (le_strictHenselizationAlongValuation (hac := hac) (htriv := htriv) (hS := hS) (hSn := hSn))).toRingHom.toAlgebra := by
  haveI := hSn
  letI : Algebra S (strictHenselizationAlongValuation hac htriv S hS hSn) :=
    (Subalgebra.inclusion (le_strictHenselizationAlongValuation (hac := hac) (htriv := htriv) (hS := hS) (hSn := hSn))).toRingHom.toAlgebra
  let Rα : {η : E // Foliation.Curves.LocalToGlobal.IsIntegralWithUnitMinpolyDerivative V S η} → Subalgebra S (strictHenselizationAlongValuation hac htriv S hS hSn) := fun i =>
    { carrier := {x | (x : E) ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S i.1}
      mul_mem' := fun ha hb => (Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S i.1).mul_mem ha hb
      add_mem' := fun ha hb => (Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S i.1).add_mem ha hb
      algebraMap_mem' := fun a => Foliation.Curves.LocalToGlobal.subset_unitDenominatorSubalgebra S i.1 a.2 }
  have hmemR : ∀ i (x : strictHenselizationAlongValuation hac htriv S hS hSn), x ∈ Rα i ↔ (x : E) ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S i.1 := fun _ _ => Iff.rfl
  refine ⟨⟨fun a ha => ?_⟩, {η : E // Foliation.Curves.LocalToGlobal.IsIntegralWithUnitMinpolyDerivative V S η}, Rα, ?_, ?_, ?_⟩
  · have h1 : V.valuation (a : E) = 1 := (isUnit_strictHenselizationAlongValuation_iff _).1 ha
    refine IsUnit.of_mul_eq_one (⟨(a : E)⁻¹, hdom a a.2 h1⟩ : S) (Subtype.ext ?_)
    show (a : E) * (a : E)⁻¹ = 1
    exact mul_inv_cancel₀ (Foliation.Curves.LocalToGlobal.ne_zero_of_valuation_eq_one V h1)
  · intro i i'
    obtain ⟨η, hη, l1, l2, -⟩ := exists_isHenselRoot_merge hac htriv hS hSn i.2 i'.2
    exact ⟨⟨η, hη⟩, fun x hx => (hmemR _ x).2 (l1 ((hmemR _ x).1 hx)),
      fun x hx => (hmemR _ x).2 (l2 ((hmemR _ x).1 hx))⟩
  · intro r
    obtain ⟨η, hη, hx⟩ := r.2
    exact ⟨⟨η, hη⟩, (hmemR _ r).2 hx⟩
  · intro i
    constructor
    · refine ⟨fun x hx => ?_⟩
      have h1 : V.valuation ((x : strictHenselizationAlongValuation hac htriv S hS hSn) : E) = 1 := (isUnit_strictHenselizationAlongValuation_iff _).1 hx
      have hxm : ((x : strictHenselizationAlongValuation hac htriv S hS hSn) : E) ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S i.1 := x.2
      have hinv := Foliation.Curves.LocalToGlobal.inv_mem_unitDenominatorSubalgebra hxm h1
      refine IsUnit.of_mul_eq_one (⟨⟨_, localizedAdjoin_le_strictHenselizationAlongValuation i.2 hinv⟩, hinv⟩ : Rα i) ?_
      apply Subtype.ext; apply Subtype.ext
      show ((x : strictHenselizationAlongValuation hac htriv S hS hSn) : E) * ((x : strictHenselizationAlongValuation hac htriv S hS hSn) : E)⁻¹ = 1
      exact mul_inv_cancel₀ (Foliation.Curves.LocalToGlobal.ne_zero_of_valuation_eq_one V h1)
    · refine essentiallyEtale_localizedAdjoin S hS i.2 ((strictHenselizationAlongValuation hac htriv S hS hSn).val.toRingHom.comp (Rα i).val.toRingHom)
        ?_ (fun a => rfl) ?_
      · intro x y hxy
        exact Subtype.ext (Subtype.ext hxy)
      · intro x
        constructor
        · intro hx
          exact ⟨⟨⟨x, localizedAdjoin_le_strictHenselizationAlongValuation i.2 hx⟩, hx⟩, rfl⟩
        · rintro ⟨r, rfl⟩
          exact r.2

end Foliation.Curves.LocalToGlobal
