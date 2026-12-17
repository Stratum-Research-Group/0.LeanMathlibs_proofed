import Foliation.AllRanks.Local.Slicing.Statements
import Foliation.CodimOne.Local.AlgebraicPowerSeriesChart

set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Curves.Local.Derivations Statement.RationalCharts Slicing Polynomial

section

section Gen

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E}

theorem completionFlow_algebraMap {C : RationalChart D} (Vh : Derivation k (ChartCompletion C) (ChartCompletion C)) (uth : ChartCompletion C) (c : k) :
    completionFlow Vh uth (algebraMap k (ChartCompletion C) c) = algebraMap k (ChartCompletion C) c := by
  have hV : ∀ j, (⇑Vh)^[j + 1] (algebraMap k (ChartCompletion C) c) = 0 := by
    intro j
    rw [Function.iterate_succ_apply, Derivation.map_algebraMap]
    exact Function.iterate_fixed (_root_.map_zero Vh) j
  refine MvPowerSeries.ext fun m => ?_
  show (∑ j ∈ Finset.range (m.sum (fun _ e => e) + 1), ((Nat.factorial j : C.κ))⁻¹ *
      MvPowerSeries.coeff m ((-uth) ^ j * (⇑Vh)^[j] (algebraMap k (ChartCompletion C) c))) = _
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [hV, mul_zero, _root_.map_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 (Nat.succ_pos _)) h

theorem completionMap_algebraMap {C : RationalChart D} {cmp : C.R →+* ChartCompletion C} (h : IsCompletionMap C cmp) (c : k) :
    cmp (algebraMap k C.R c) = algebraMap k (ChartCompletion C) c := by
  have hmem : ((algebraMap k C.κ c : C.κ) : E) ∈ C.R := by
    rw [IntermediateField.coe_algebraMap_apply]
    exact Subalgebra.algebraMap_mem _ c
  have h1 := h.1 (algebraMap k C.κ c) hmem
  have e1 : (⟨((algebraMap k C.κ c : C.κ) : E), hmem⟩ : C.R) = algebraMap k C.R c := by
    apply Subtype.ext
    rw [IntermediateField.coe_algebraMap_apply, Subalgebra.coe_algebraMap]
  rw [e1] at h1
  rw [h1, MvPowerSeries.algebraMap_apply]

end Gen

section PostS

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} {P : SliceChoices D} (Q : SliceLiftChoices P)

theorem extendedCompletionMap_algebraMap
    (hβ : ∀ z : P.chart.R, Q.βb (Q.completionFlowMap (Q.completionMap z)) = Q.completionInclusion (Q.sliceCompletionMap (Q.ψ ⟨Q.sliceMap z, Q.sliceMap.mem_range_self z⟩)))
    (hcmp : IsCompletionMap P.chart Q.completionMap) (hcmpH : IsCompletionMap Q.sliceChart Q.sliceCompletionMap) (hincl : IsSliceCompletionInclusion Q.sliceChart Q.completionInclusion) (c : k) :
    Q.βb (algebraMap k (ChartCompletion P.chart) c) = algebraMap k (SliceCompletionWithVariable Q.sliceChart) c := by
  have h1 := hβ (algebraMap k P.chart.R c)
  rw [completionMap_algebraMap hcmp, show Q.completionFlowMap = completionFlow Q.completedDerivation Q.completedSliceElement from rfl, completionFlow_algebraMap] at h1
  rw [h1]
  have e2 : (⟨Q.sliceMap (algebraMap k P.chart.R c), Q.sliceMap.mem_range_self _⟩ : P.sliceRing Q.sliceMap) = algebraMap k (P.sliceRing Q.sliceMap) c := by
    apply Subtype.ext
    show Q.sliceMap (algebraMap k P.chart.R c) = ((algebraMap k (P.sliceRing Q.sliceMap) c : P.sliceRing Q.sliceMap) : Q.sliceAmbient)
    rw [Subalgebra.coe_algebraMap, AlgHom.commutes]
  rw [e2, AlgHom.commutes, completionMap_algebraMap hcmpH, MvPowerSeries.algebraMap_apply, hincl.2.1,
    ← MvPowerSeries.algebraMap_apply]

def completionVarsEquivLiftedChartVars : Option (ChartVars Q.sliceChart) ≃ Q.LiftedChartVars where
  toFun
    | none => .inr (.inr none)
    | some (.inl i) => .inl i
    | some (.inr (.inl i)) => .inr (.inl i)
    | some (.inr (.inr p)) => .inr (.inr (some p))
  invFun
    | .inl i => some (.inl i)
    | .inr (.inl i) => some (.inr (.inl i))
    | .inr (.inr none) => none
    | .inr (.inr (some p)) => some (.inr (.inr p))
  left_inv := by intro v; rcases v with _ | (_ | _ | _) <;> rfl
  right_inv := by intro v; rcases v with _ | _ | (_ | _) <;> rfl

end PostS

section Helpers

variable {k : Type u} [Field k]

theorem finiteDimensional_adjoin_map_of_finiteDimensional {K1 M : Type u} [Field K1] [Field M] [Algebra k K1] [Algebra k M] {ι : Type*} (x : ι → K1)
    (φ : K1 →ₐ[k] M) (L : IntermediateField k M) (hL : ∀ m, m ∈ L ↔ ∃ a, φ a = m)
    (h : IntermediateField.adjoin k (Set.range (φ ∘ x)) ≤ L)
    (hf : FiniteDimensional (IntermediateField.adjoin k (Set.range x)) K1) :
    FiniteDimensional (IntermediateField.adjoin k (Set.range (φ ∘ x))) (IntermediateField.extendScalars h) := by
  have hmap : (IntermediateField.adjoin k (Set.range x)).map φ = IntermediateField.adjoin k (Set.range (φ ∘ x)) := by
    rw [IntermediateField.adjoin_map, Set.range_comp]
  let e₁ : IntermediateField.adjoin k (Set.range x) ≃+* IntermediateField.adjoin k (Set.range (φ ∘ x)) :=
    ((IntermediateField.equivMap _ φ).trans (IntermediateField.equivOfEq hmap)).toRingEquiv
  have hφinj : Function.Injective φ := φ.toRingHom.injective
  let g : K1 →+* IntermediateField.extendScalars h :=
    { toFun := fun a => ⟨φ a, (IntermediateField.mem_extendScalars h).2 ((hL _).2 ⟨a, rfl⟩)⟩
      map_one' := Subtype.ext (_root_.map_one φ)
      map_mul' := fun a b => Subtype.ext (_root_.map_mul φ a b)
      map_zero' := Subtype.ext (_root_.map_zero φ)
      map_add' := fun a b => Subtype.ext (_root_.map_add φ a b) }
  let e₂ : K1 ≃+* IntermediateField.extendScalars h :=
    RingEquiv.ofBijective g
      ⟨fun a b hab => hφinj (congrArg Subtype.val hab), fun m => by
        obtain ⟨a, ha⟩ := (hL m).1 ((IntermediateField.mem_extendScalars h).1 m.2)
        exact ⟨a, Subtype.ext ha⟩⟩
  exact Module.Finite.of_equiv_equiv e₁ e₂ (RingHom.ext fun t => Subtype.ext rfl)

theorem finiteDimensional_of_finiteDimensional_adjoin_map {K1 M : Type u} [Field K1] [Field M] [Algebra k K1] [Algebra k M] {ι : Type*} (x : ι → K1)
    (φ : K1 →ₐ[k] M) (L : IntermediateField k M) (hL : ∀ m, m ∈ L ↔ ∃ a, φ a = m)
    (h : IntermediateField.adjoin k (Set.range (φ ∘ x)) ≤ L)
    (hf : FiniteDimensional (IntermediateField.adjoin k (Set.range (φ ∘ x))) (IntermediateField.extendScalars h)) :
    FiniteDimensional (IntermediateField.adjoin k (Set.range x)) K1 := by
  have hmap : (IntermediateField.adjoin k (Set.range x)).map φ = IntermediateField.adjoin k (Set.range (φ ∘ x)) := by
    rw [IntermediateField.adjoin_map, Set.range_comp]
  let e₁ : IntermediateField.adjoin k (Set.range x) ≃+* IntermediateField.adjoin k (Set.range (φ ∘ x)) :=
    ((IntermediateField.equivMap _ φ).trans (IntermediateField.equivOfEq hmap)).toRingEquiv
  have hφinj : Function.Injective φ := φ.toRingHom.injective
  let g : K1 →+* IntermediateField.extendScalars h :=
    { toFun := fun a => ⟨φ a, (IntermediateField.mem_extendScalars h).2 ((hL _).2 ⟨a, rfl⟩)⟩
      map_one' := Subtype.ext (_root_.map_one φ)
      map_mul' := fun a b => Subtype.ext (_root_.map_mul φ a b)
      map_zero' := Subtype.ext (_root_.map_zero φ)
      map_add' := fun a b => Subtype.ext (_root_.map_add φ a b) }
  let e₂ : K1 ≃+* IntermediateField.extendScalars h :=
    RingEquiv.ofBijective g
      ⟨fun a b hab => hφinj (congrArg Subtype.val hab), fun m => by
        obtain ⟨a, ha⟩ := (hL m).1 ((IntermediateField.mem_extendScalars h).1 m.2)
        exact ⟨a, Subtype.ext ha⟩⟩
  have hc : ∀ t, algebraMap _ (IntermediateField.extendScalars h) (e₁ t) = e₂ (algebraMap _ K1 t) :=
    fun t => Subtype.ext rfl
  refine Module.Finite.of_equiv_equiv e₁.symm e₂.symm (RingHom.ext fun t => ?_)
  show algebraMap _ K1 (e₁.symm t) = e₂.symm (algebraMap _ _ t)
  rw [RingEquiv.eq_symm_apply, ← hc, RingEquiv.apply_symm_apply]

theorem isAlgebraic_adjoin_map_iff {A A' : Type*} [CommRing A] [CommRing A'] [Algebra k A] [Algebra k A'] {ι : Type*}
    {x : ι → A} (hx : AlgebraicIndependent k x) (φ : A →ₐ[k] A') (hφ : Function.Injective φ) (a : A) :
    IsAlgebraic (Algebra.adjoin k (Set.range (φ ∘ x))) (φ a) ↔ IsAlgebraic (Algebra.adjoin k (Set.range x)) a := by
  have h1 : (AlgebraicIndependent k fun o : Option ι => o.elim (φ a) (φ ∘ x)) ↔
      AlgebraicIndependent k fun o : Option ι => o.elim a x := by
    have : (fun o : Option ι => o.elim (φ a) (φ ∘ x)) = φ ∘ fun o : Option ι => o.elim a x := by
      funext o; cases o <;> rfl
    rw [this]
    exact ⟨AlgebraicIndependent.of_comp φ, fun h => h.map' hφ⟩
  rw [AlgebraicIndependent.option_iff, AlgebraicIndependent.option_iff] at h1
  have hx' : AlgebraicIndependent k (φ ∘ x) := hx.map' hφ
  simp only [hx, hx', true_and] at h1
  unfold Transcendental at h1
  exact not_iff_not.1 h1

theorem eq_algebraMap_of_isIntegral {κ R : Type*} [Field κ] [CommRing R] [IsDomain R] [Algebra κ R]
    (π : R →ₐ[κ] κ) {w : R} (hw : IsIntegral κ w) : w = algebraMap κ R (π w) := by
  by_contra hne
  have hw' : IsIntegral κ (w - algebraMap κ R (π w)) := hw.sub isIntegral_algebraMap
  have h0 : w - algebraMap κ R (π w) ≠ 0 := sub_ne_zero.2 hne
  have hc := minpoly.coeff_zero_ne_zero hw' h0
  have hπ : π (w - algebraMap κ R (π w)) = 0 := by
    rw [_root_.map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  apply hc
  have := congrArg π (minpoly.aeval κ (w - algebraMap κ R (π w)))
  rw [← Polynomial.aeval_algHom_apply, hπ, _root_.map_zero, ← Polynomial.coeff_zero_eq_aeval_zero] at this
  exact this

theorem exists_injective_extension_to_isAlgClosed {R T L : Type u} [CommRing R] [IsDomain R] [Algebra k R] [CommRing T] [IsDomain T]
    [Algebra k T] [Field L] [Algebra k L] [IsAlgClosed L] (i : R →ₐ[k] L) (hi : Function.Injective i)
    (g : R →ₐ[k] T) (hg : Function.Injective g)
    (halg : ∀ t : T, ∃ p : Polynomial R, p.map (g : R →+* T) ≠ 0 ∧ (p.map (g : R →+* T)).eval t = 0) :
    ∃ σ : T →ₐ[k] L, Function.Injective σ ∧ ∀ x, σ (g x) = i x := by
  letI : Algebra R T := (g : R →+* T).toAlgebra
  letI : Algebra R L := (i : R →+* L).toAlgebra
  haveI : FaithfulSMul R T := (faithfulSMul_iff_algebraMap_injective _ _).2 hg
  haveI : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective _ _).2 hi
  haveI halgT : Algebra.IsAlgebraic R T := ⟨fun t => by
    obtain ⟨p, hne, hev⟩ := halg t
    refine ⟨p, fun h0 => hne (by rw [h0, Polynomial.map_zero]), ?_⟩
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    exact hev⟩
  letI iFE : Algebra (FractionRing R) L := FractionRing.liftAlgebra R L
  haveI : IsScalarTower R (FractionRing R) L := FractionRing.isScalarTower_liftAlgebra R L
  haveI : FaithfulSMul R (FractionRing T) := (faithfulSMul_iff_algebraMap_injective _ _).2 (by
    rw [IsScalarTower.algebraMap_eq R T (FractionRing T)]
    exact (IsFractionRing.injective T (FractionRing T)).comp hg)
  letI iFF : Algebra (FractionRing R) (FractionRing T) := FractionRing.liftAlgebra R (FractionRing T)
  haveI : IsScalarTower R (FractionRing R) (FractionRing T) := FractionRing.isScalarTower_liftAlgebra R (FractionRing T)
  haveI : Algebra.IsAlgebraic T (FractionRing T) := IsLocalization.isAlgebraic (FractionRing T) (nonZeroDivisors T)
  haveI : Algebra.IsAlgebraic R (FractionRing T) := Algebra.IsAlgebraic.trans R T (FractionRing T)
  haveI : Algebra.IsAlgebraic (FractionRing R) (FractionRing T) :=
    Algebra.IsAlgebraic.extendScalars (R := R) (IsFractionRing.injective R (FractionRing R))
  haveI : FaithfulSMul (FractionRing R) L :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap (FractionRing R) L).injective
  haveI : FaithfulSMul (FractionRing R) (FractionRing T) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap (FractionRing R) (FractionRing T)).injective
  haveI : Module.IsTorsionFree (FractionRing R) L := FaithfulSMul.to_isTorsionFree _ _
  haveI : Module.IsTorsionFree (FractionRing R) (FractionRing T) := FaithfulSMul.to_isTorsionFree _ _
  let σ0 : FractionRing T →ₐ[FractionRing R] L := IsAlgClosed.lift (M := L) (R := FractionRing R) (S := FractionRing T)
  let σr : T →+* L := (σ0 : FractionRing T →+* L).comp (algebraMap T (FractionRing T))
  have key : ∀ x : R, σr (g x) = i x := by
    intro x
    show σ0 (algebraMap T (FractionRing T) (algebraMap R T x)) = algebraMap R L x
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R (FractionRing R) (FractionRing T),
      AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
  have hσinj : Function.Injective σr :=
    (σ0 : FractionRing T →+* L).injective.comp (IsFractionRing.injective T (FractionRing T))
  refine ⟨{ σr with
      commutes' := fun c => by
        show σr (algebraMap k T c) = _
        rw [← g.commutes, key, i.commutes] }, hσinj, key⟩

end Helpers

theorem henselianChart_transport {k E κ κt : Type u} [Field k] [Field E] [Algebra k E] [Field κ] [Algebra k κ] {V : Type} {W : Type*}
    (e : V ≃ W) (R' : Subalgebra k (MvPowerSeries V κ)) [Field κt] [Algebra k κt] [Algebra κt R']
    [IsScalarTower k κt R'] {d : ℕ} (tt : Fin d → κt) (y : V → R') (hind : AlgebraicIndependent k tt)
    (hfin : FiniteDimensional (IntermediateField.adjoin k (Set.range tt)) κt)
    (hhens : CodimOne.Local.Statement.IsHenselizationAtOrigin κt R' y) (σA : R' →ₐ[k] E) (hσinj : Function.Injective σA) :
    (∀ c ∈ (σA.comp (IsScalarTower.toAlgHom k κt R')).fieldRange, c ∈ σA.range) ∧
    (∀ w : σA.range, (w : E) ∈ (σA.comp (IsScalarTower.toAlgHom k κt R')).fieldRange ↔
      IsAlgebraic (Algebra.adjoin k (Set.range fun j => σA (algebraMap κt R' (tt j)))) (w : E)) ∧
    (∃ h : IntermediateField.adjoin k (Set.range fun j => σA (algebraMap κt R' (tt j))) ≤
        (σA.comp (IsScalarTower.toAlgHom k κt R')).fieldRange,
      FiniteDimensional (IntermediateField.adjoin k (Set.range fun j => σA (algebraMap κt R' (tt j))))
        (IntermediateField.extendScalars h)) ∧
    IsHenselizationAtOrigin (σA.comp (IsScalarTower.toAlgHom k κt R')).fieldRange σA.range
      (fun w => AlgEquiv.ofInjective σA hσinj (y (e.symm w))) := by
  classical
  let R'E : Subalgebra k E := σA.range
  let eqv : R' ≃ₐ[k] R'E := AlgEquiv.ofInjective σA hσinj
  let φκ : κt →ₐ[k] E := σA.comp (IsScalarTower.toAlgHom k κt R')
  let κ' : IntermediateField k E := φκ.fieldRange
  have hκ'R : ∀ c ∈ κ', c ∈ R'E := fun c hc => by
    obtain ⟨a, rfl⟩ := AlgHom.mem_fieldRange.1 hc
    exact ⟨IsScalarTower.toAlgHom k κt R' a, rfl⟩
  obtain ⟨hH, hym, hyspan, hUP⟩ := hhens
  haveI : HenselianLocalRing κt := Field.henselian κt
  obtain ⟨π, -, -⟩ := hUP κt (fun _ => 0) (fun _ => (maximalIdeal κt).zero_mem)
  let φ0 : κt →ₐ[k] R' := IsScalarTower.toAlgHom k κt R'
  have hφ0 : ∀ a, φ0 a = algebraMap κt R' a := fun a => IsScalarTower.toAlgHom_apply k κt R' a
  have hinjκ : Function.Injective φ0 := by
    intro a b h
    rw [hφ0, hφ0] at h
    exact (algebraMap κt R').injective h
  have hindR : AlgebraicIndependent k (φ0 ∘ tt) := hind.map' hinjκ
  have hfunt : (fun j => σA (algebraMap κt R' (tt j))) = σA ∘ (φ0 ∘ tt) := by
    funext j; simp only [Function.comp_apply, hφ0]
  refine ⟨hκ'R, ?_, ?_, ?_⟩
  · intro w
    obtain ⟨w0, rfl⟩ : ∃ w0, eqv w0 = w := ⟨eqv.symm w, eqv.apply_symm_apply w⟩
    show σA w0 ∈ κ' ↔ IsAlgebraic (Algebra.adjoin k (Set.range fun j => σA (algebraMap κt R' (tt j)))) (σA w0)
    rw [hfunt, isAlgebraic_adjoin_map_iff hindR σA hσinj]
    constructor
    · intro hm
      obtain ⟨a, ha⟩ := AlgHom.mem_fieldRange.1 hm
      have hw0 : w0 = φ0 a := hσinj ha.symm
      rw [hw0]
      have ha' : IsAlgebraic (Algebra.adjoin k (Set.range tt)) a :=
        IntermediateField.isAlgebraic_adjoin_iff.1 (IsAlgebraic.of_finite _ a)
      exact (isAlgebraic_adjoin_map_iff hind φ0 hinjκ a).2 ha'
    · intro hw
      have hint : IsIntegral κt w0 := by
        rw [← isAlgebraic_iff_isIntegral]
        obtain ⟨p, hp0, hpw⟩ := hw
        have hle : Algebra.adjoin k (Set.range (φ0 ∘ tt)) ≤ φ0.range :=
          Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact ⟨tt j, rfl⟩)
        have hlift : p.map ((Algebra.adjoin k (Set.range (φ0 ∘ tt))).val : Algebra.adjoin k (Set.range (φ0 ∘ tt)) →+* R') ∈
            Polynomial.lifts (algebraMap κt R') := by
          rw [Polynomial.lifts_iff_coeff_lifts]
          intro n
          rw [Polynomial.coeff_map]
          obtain ⟨a, ha⟩ := hle (p.coeff n).2
          exact ⟨a, by rw [← hφ0]; exact ha⟩
        obtain ⟨q, hq⟩ := (Polynomial.mem_lifts _).1 hlift
        refine ⟨q, ?_, ?_⟩
        · rintro rfl
          apply hp0
          rw [Polynomial.map_zero] at hq
          exact Polynomial.map_injective _ Subtype.val_injective (hq.symm.trans (Polynomial.map_zero _).symm)
        · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hq, Polynomial.eval_map]
          rw [Polynomial.aeval_def] at hpw
          exact hpw
      rw [eq_algebraMap_of_isIntegral π hint, ← hφ0]
      exact AlgHom.mem_fieldRange.2 ⟨π w0, rfl⟩
  · have hfunt' : (fun j => σA (algebraMap κt R' (tt j))) = φκ ∘ tt := hfunt
    rw [hfunt']
    have h9 : IntermediateField.adjoin k (Set.range (φκ ∘ tt)) ≤ κ' :=
      IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨j, rfl⟩; exact AlgHom.mem_fieldRange.2 ⟨tt j, rfl⟩)
    exact ⟨h9, finiteDimensional_adjoin_map_of_finiteDimensional tt φκ κ' (fun m => AlgHom.mem_fieldRange) h9 hfin⟩
  · haveI hHE : HenselianLocalRing R'E := CodimOne.Local.henselianLocalRing_of_ringEquiv eqv.toRingEquiv
    haveI hLR' : IsLocalRing R' := hH.toIsLocalRing
    haveI hLRE : IsLocalRing R'E := hHE.toIsLocalRing
    have hmax : ∀ w : R', w ∈ maximalIdeal R' ↔ eqv w ∈ maximalIdeal R'E := fun w => by
      rw [mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff]
      have hiu : IsUnit (eqv w) ↔ IsUnit w := MulEquiv.isUnit_map eqv.toMulEquiv
      rw [hiu]
    refine ⟨hκ'R, hHE, fun v => (hmax _).1 (hym _), ?_, ?_⟩
    · have hmapm : Ideal.map (eqv.toRingEquiv : R' →+* R'E) (maximalIdeal R') = maximalIdeal R'E := by
        ext w
        rw [Ideal.map_comap_of_equiv, Ideal.mem_comap, hmax]
        show eqv (eqv.symm w) ∈ _ ↔ _
        rw [AlgEquiv.apply_symm_apply]
      rw [← hmapm, ← hyspan, Ideal.map_span]
      congr 1
      ext w
      simp only [Set.mem_image, Set.mem_range]
      constructor
      · rintro ⟨v, rfl⟩; exact ⟨_, ⟨_, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
        refine ⟨e v, ?_⟩
        show eqv (y (e.symm (e v))) = _
        rw [Equiv.symm_apply_apply]; rfl
    · intro B _ _ _ b hb
      let e2 : κt →+* κ' := φκ.toRingHom.codRestrict κ' (fun a => AlgHom.mem_fieldRange.2 ⟨a, rfl⟩)
      letI : Algebra κt B := ((algebraMap κ' B).comp e2).toAlgebra
      obtain ⟨ψ', hψ', huniq⟩ := hUP B (fun v => b (e v)) (fun v => hb _)
      have hc : ∀ (c : κ') (h : (c : E) ∈ R'E), ∃ a, (⟨(c : E), h⟩ : R'E) = eqv (algebraMap κt R' a) ∧ e2 a = c := by
        intro c h
        obtain ⟨a, ha⟩ := AlgHom.mem_fieldRange.1 c.2
        refine ⟨a, Subtype.ext ?_, Subtype.ext ha⟩
        rw [← ha, ← hφ0]; rfl
      refine ⟨(ψ' : R' →+* B).comp (eqv.symm : R'E →+* R'), ⟨fun c h => ?_, fun v => ?_⟩, ?_⟩
      · obtain ⟨a, h1, h2⟩ := hc c h
        rw [RingHom.comp_apply, h1]
        show ψ' (eqv.symm (eqv (algebraMap κt R' a))) = _
        rw [AlgEquiv.symm_apply_apply, AlgHom.commutes, ← h2]
        rfl
      · show ψ' (eqv.symm (eqv (y (e.symm v)))) = b v
        rw [AlgEquiv.symm_apply_apply, hψ', Equiv.apply_symm_apply]
      · rintro ψ2 ⟨h1, h2⟩
        let ψ2' : R' →ₐ[κt] B :=
          { ψ2.comp (eqv : R' →+* R'E) with
            commutes' := fun a => by
              show ψ2 (eqv (algebraMap κt R' a)) = (algebraMap κ' B) (e2 a)
              rw [← h1 (e2 a) (hκ'R _ (e2 a).2)]
              exact congrArg ψ2 (Subtype.ext (by rw [← hφ0]; rfl)) }
        have h3 := huniq ψ2' (fun v => by
          show ψ2 (eqv (y v)) = b (e v)
          rw [← h2 (e v)]
          show ψ2 (eqv (y v)) = ψ2 (eqv (y (e.symm (e v))))
          rw [Equiv.symm_apply_apply])
        refine RingHom.ext fun w => ?_
        have h4' : ψ2' (eqv.symm w) = ψ' (eqv.symm w) := by rw [h3]
        rw [RingHom.comp_apply]
        refine Eq.trans ?_ h4'
        show ψ2 w = ψ2 (eqv (eqv.symm w))
        rw [AlgEquiv.apply_symm_apply]

end

end Foliation.AllRanks.Local.Slicing
