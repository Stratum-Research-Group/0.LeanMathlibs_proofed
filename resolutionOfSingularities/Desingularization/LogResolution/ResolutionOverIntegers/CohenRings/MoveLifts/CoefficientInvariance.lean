import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.PowerSeriesLiftRigidity

open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations

namespace ExpansionRestriction

variable {k K : Type u} [Field k] [Field K] [Algebra k K] (A : Subalgebra k K)

theorem mem_spanIn_singleton_iff_mk_eq_zero (T b : A) :
    (b : K) ∈ spanIn A {(T : K)} ↔ Ideal.Quotient.mk (Ideal.span {T}) b = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton', spanIn, SetLike.mem_coe,
    Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, Subtype.ext (by rw [← hc]; rfl)⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, by rw [← hc]; rfl⟩

theorem coeffsCongrMod_iff_map_mk_eq_C {σ : Type} (T a : A) (G : MvPowerSeries σ A) :
    CoeffsCongrMod A (T : K) (MvPowerSeries.map A.val.toRingHom G) (a : K) ↔
      MvPowerSeries.map (Ideal.Quotient.mk (Ideal.span {T})) G = C (Ideal.Quotient.mk _ a) := by
  have h1 : ∀ d, coeff d (MvPowerSeries.map A.val.toRingHom G - C (a : K)) =
      ((coeff d (G - C a) : A) : K) := by
    classical
    intro d
    rw [map_sub, map_sub, coeff_map, coeff_C, coeff_C]
    split_ifs <;> simp
  constructor
  · intro h
    ext d
    have := (mem_spanIn_singleton_iff_mk_eq_zero A T _).1 (h1 d ▸ h d)
    rw [map_sub, map_sub, sub_eq_zero, ← coeff_map, ← coeff_map, map_C] at this
    exact this
  · intro h d
    rw [h1, mem_spanIn_singleton_iff_mk_eq_zero, map_sub, map_sub, sub_eq_zero, ← coeff_map, ← coeff_map, map_C, h]

noncomputable def expansionRestrict {σ : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (hq : ∀ f ∈ A, HasCoeffsIn (A : Set K) (τ f)) (a : A) :
    MvPowerSeries σ A := fun d => ⟨coeff d (τ a), hq a a.2 d⟩

theorem map_val_expansionRestrict {σ : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (hq : ∀ f ∈ A, HasCoeffsIn (A : Set K) (τ f)) (a : A) :
    MvPowerSeries.map A.val.toRingHom (expansionRestrict A τ hq a) = τ a := by
  ext d; rw [coeff_map]; rfl

theorem eq_of_map_val_eq {σ : Type} {F G : MvPowerSeries σ A}
    (h : MvPowerSeries.map A.val.toRingHom F = MvPowerSeries.map A.val.toRingHom G) : F = G := by
  ext d
  have := congrArg (coeff d) h
  rw [coeff_map, coeff_map] at this
  exact this

noncomputable def expansionRestrictHom {σ : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (hq : ∀ f ∈ A, HasCoeffsIn (A : Set K) (τ f)) :
    A →+* MvPowerSeries σ A where
  toFun := expansionRestrict A τ hq
  map_one' := eq_of_map_val_eq A (by rw [map_val_expansionRestrict, map_one, Subalgebra.coe_one, map_one])
  map_mul' a b := eq_of_map_val_eq A (by rw [map_val_expansionRestrict, map_mul, map_val_expansionRestrict, map_val_expansionRestrict, Subalgebra.coe_mul, map_mul])
  map_zero' := eq_of_map_val_eq A (by rw [map_val_expansionRestrict, map_zero, Subalgebra.coe_zero, map_zero])
  map_add' a b := eq_of_map_val_eq A (by rw [map_val_expansionRestrict, map_add, map_val_expansionRestrict, map_val_expansionRestrict, Subalgebra.coe_add, map_add])

theorem map_val_expansionRestrictHom {σ : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (hq : ∀ f ∈ A, HasCoeffsIn (A : Set K) (τ f)) (a : A) :
    MvPowerSeries.map A.val.toRingHom (expansionRestrictHom A τ hq a) = τ a := map_val_expansionRestrict A τ hq a

end ExpansionRestriction

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.ExpansionRestriction in
theorem coeffsInvariantModTOfAdditive (k : Type u) [Field k] : CoeffsInvariantModTOfAdditive k := by
  intro K _ _ A T p q hp hq P' E' _ _ _ _ t Ψ hT hP hadd a e hae d
  let φ : A →+* MvPowerSeries (Fin q.N) (A ⧸ Ideal.span {T}) :=
    (MvPowerSeries.map (Ideal.Quotient.mk (Ideal.span {T}))).comp (expansionRestrictHom A q.τ hq)
  have hqT : expansionRestrictHom A q.τ hq T = C T :=
    eq_of_map_val_eq A (by rw [map_val_expansionRestrictHom, hT, map_C]; rfl)
  have hφT : φ T = 0 := by
    change MvPowerSeries.map (Ideal.Quotient.mk (Ideal.span {T})) (expansionRestrictHom A q.τ hq T) = 0
    rw [hqT, map_C, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self T), map_zero]
  let qb : A ⧸ Ideal.span {T} →+* MvPowerSeries (Fin q.N) (A ⧸ Ideal.span {T}) :=
    Ideal.Quotient.lift (Ideal.span {T}) φ (fun x hx => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hx
      rw [map_mul, hφT, mul_zero])
  have hqb : ∀ x, qb (Ideal.Quotient.mk _ x) = φ x := fun x => Ideal.Quotient.lift_mk _ _ _
  have crit : ∀ b : A, qb (Ideal.Quotient.mk _ b) = C (Ideal.Quotient.mk _ b) → CoeffsCongrMod A (T : K) (q.τ b) b := by
    intro b h
    rw [← map_val_expansionRestrictHom A q.τ hq b, coeffsCongrMod_iff_map_mk_eq_C]
    rw [hqb] at h
    exact h
  have rig : qb.comp t = (C (σ := Fin q.N)).comp t := by
    refine formallyUnramifiedPowerSeriesLiftUnique P' E' (A ⧸ Ideal.span {T}) _ _ (RingHom.ext fun x => ?_) (fun x => ?_)
    · obtain ⟨a', ha', hm⟩ := hP x
      change qb (t (algebraMap P' E' x)) = C (t (algebraMap P' E' x))
      rw [← ha', hqb]
      exact (coeffsCongrMod_iff_map_mk_eq_C A T a' _).1 (by rw [map_val_expansionRestrictHom]; exact hm)
    · change constantCoeff (qb (t x)) = constantCoeff (C (t x))
      generalize t x = y
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [hqb, constantCoeff_C]
      change constantCoeff (MvPowerSeries.map (Ideal.Quotient.mk (Ideal.span {T})) (expansionRestrictHom A q.τ hq b)) = _
      rw [constantCoeff_map]
      congr 1
      apply Subtype.ext
      change coeff 0 (q.τ b) = b
      rw [coeff_zero_eq_constantCoeff_apply, q.id0]
  let b : A := ⟨coeff d (p.τ a), hp a a.2 d⟩
  have hb : Ideal.Quotient.mk (Ideal.span {T}) b = t (coeff d (Ψ e)) := by
    have := congrArg (coeff d) (hadd a e hae)
    rw [coeff_map] at this
    exact this
  exact crit b (by rw [hb]; exact RingHom.congr_fun rig _)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
