import Foliation.AllRanks.Local.Slicing.DerivationExtendCompletion
import Foliation.CodimOne.Local.DerivationExponentialFlow

universe u

set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts

section AdicAux

variable {A : Type*} [CommRing A] (I : Ideal A)

theorem factorPow_evalₐ {a b : ℕ} (h : a ≤ b) (x : AdicCompletion I A) :
    Ideal.Quotient.factorPow I h (AdicCompletion.evalₐ I b x) = AdicCompletion.evalₐ I a x := by
  obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective I A x
  rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk]
  have hs := s.property h
  rw [SModEq.sub_mem] at hs
  have e : (I ^ a • ⊤ : Submodule A A) = I ^ a := by ext x; simp
  rw [e] at hs
  rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq]
  rw [← neg_sub]
  exact (I ^ a).neg_mem hs

theorem henselianLocalRing_of_isAdicComplete {B : Type*} [CommRing B] [IsLocalRing B] [IsAdicComplete (maximalIdeal B) B] :
    HenselianLocalRing B := by
  haveI := IsAdicComplete.henselianRing B (maximalIdeal B)
  exact { toIsLocalRing := inferInstance
          is_henselian := fun f hf a₀ h1 h2 => HenselianRing.is_henselian f hf a₀ h1 (h2.map _) }

end AdicAux

variable {k E : Type u} [Field k] [CharZero k] [Field E] [Algebra k E]

section Gen

variable (κ : IntermediateField k E) (R : Subalgebra k E) {V : Type} [Fintype V] (y : V → R)

def coeffFieldToChart (hk : ∀ c ∈ κ, c ∈ R) : κ →+* R where
  toFun c := ⟨c, hk c c.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' _ _ := Subtype.ext (by simp)

def IsPowerSeriesCompletionMap (cmp : R →+* MvPowerSeries V κ) : Prop :=
  (∀ (c : κ) (h : (c : E) ∈ R), cmp ⟨c, h⟩ = MvPowerSeries.C c) ∧ ∀ v, cmp (y v) = MvPowerSeries.X v

variable {κ R y}

theorem isNoetherianRing_of_isHenselizationAtOrigin' (hH : IsHenselizationAtOrigin κ R y) : IsNoetherianRing R := by
  obtain ⟨hk, hHL, hy, hspan, hUP⟩ := hH
  let _ : Algebra κ R := (coeffFieldToChart κ R hk).toAlgebra
  have : CharZero κ := charZero_of_injective_algebraMap (algebraMap k κ).injective
  have hHA : CodimOne.Local.Statement.IsHenselizationAtOrigin κ R y := by
    refine ⟨hHL, hy, hspan, ?_⟩
    intro B _ _ _ b hb
    obtain ⟨ψ, hψ, huniq⟩ := hUP B b hb
    refine ⟨{ ψ with commutes' := fun c => hψ.1 c (hk c c.2) }, hψ.2, ?_⟩
    intro ψ' hψ'
    have : ψ'.toRingHom = ψ := huniq ψ'.toRingHom ⟨fun c h => by
      have e : (⟨(c : E), h⟩ : R) = algebraMap κ R c := Subtype.ext rfl
      rw [e]; exact ψ'.commutes c, hψ'⟩
    ext z; exact congrArg (fun g : R →+* B => g z) this
  exact CodimOne.Local.isNoetherianRing_of_isHenselizationAtOrigin y hHA

variable (y) (hk : ∀ c ∈ κ, c ∈ R)

noncomputable abbrev powerSeriesMaximalIdeal (κ : IntermediateField k E) (V : Type) : Ideal (MvPowerSeries V κ) :=
  Ideal.span (Set.range (MvPowerSeries.X : V → MvPowerSeries V κ))

noncomputable def evalChartVars : MvPolynomial V κ →+* R := MvPolynomial.eval₂Hom (coeffFieldToChart κ R hk) y

theorem evalChartVars_X (v : V) : evalChartVars y hk (MvPolynomial.X v) = y v := MvPolynomial.eval₂Hom_X' _ _ _

theorem evalChartVars_C (c : κ) : evalChartVars y hk (MvPolynomial.C c) = coeffFieldToChart κ R hk c := MvPolynomial.eval₂Hom_C _ _ _

theorem completionMap_evalChartVars {cmp : R →+* MvPowerSeries V κ} (hc : IsPowerSeriesCompletionMap κ R y cmp) (q : MvPolynomial V κ) :
    cmp (evalChartVars y hk q) = (q : MvPowerSeries V κ) := by
  induction q using MvPolynomial.induction_on with
  | C c => rw [evalChartVars_C, MvPolynomial.coe_C]; exact hc.1 c (hk c c.2)
  | add p q hp hq => rw [map_add, map_add, hp, hq, MvPolynomial.coe_add]
  | mul_X p v hp => rw [map_mul, map_mul, hp, evalChartVars_X, hc.2, MvPolynomial.coe_mul, MvPolynomial.coe_X]

variable [IsLocalRing R] (hspan : Ideal.span (Set.range y) = maximalIdeal R)

include hspan in
theorem chartVar_mem_maximalIdeal (v : V) : y v ∈ maximalIdeal R := hspan ▸ Ideal.subset_span ⟨v, rfl⟩

include hspan in
theorem map_evalChartVars_idealOfVars : Ideal.map (evalChartVars y hk) (MvPolynomial.idealOfVars V κ) = maximalIdeal R := by
  have e : (evalChartVars y hk) '' Set.range (MvPolynomial.X : V → MvPolynomial V κ) = Set.range y := by
    rw [← Set.range_comp]; exact congrArg Set.range (funext fun v => evalChartVars_X y hk v)
  rw [MvPolynomial.idealOfVars, Ideal.map_span, e, hspan]

include hspan in
theorem map_evalChartVars_idealOfVars_pow (n : ℕ) :
    Ideal.map (evalChartVars y hk) (MvPolynomial.idealOfVars V κ ^ n) = maximalIdeal R ^ n := by
  rw [Ideal.map_pow, map_evalChartVars_idealOfVars y hk hspan]

noncomputable def truncEvalChartVars (n : ℕ) : MvPowerSeries V κ →+* R ⧸ maximalIdeal R ^ n :=
  (Ideal.Quotient.lift (MvPolynomial.idealOfVars V κ ^ n) ((Ideal.Quotient.mk _).comp (evalChartVars y hk))
    (fun a ha => by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, ← map_evalChartVars_idealOfVars_pow y hk hspan]
      exact Ideal.mem_map_of_mem _ ha)).comp (MvPowerSeries.truncTotalAlgHom V κ n).toRingHom

theorem truncEvalChartVars_apply (n : ℕ) (s : MvPowerSeries V κ) :
    truncEvalChartVars y hk hspan n s = Ideal.Quotient.mk _ (evalChartVars y hk (MvPowerSeries.truncTotal n s)) := rfl

theorem truncEvalChartVars_compatible {a b : ℕ} (h : a ≤ b) :
    (Ideal.Quotient.factorPow (maximalIdeal R) h).comp (truncEvalChartVars y hk hspan b) = truncEvalChartVars y hk hspan a := by
  refine RingHom.ext fun s => ?_
  rw [RingHom.comp_apply, truncEvalChartVars_apply, truncEvalChartVars_apply, Ideal.Quotient.factor_mk, Ideal.Quotient.eq, ← map_sub,
    ← map_evalChartVars_idealOfVars_pow y hk hspan]
  exact Ideal.mem_map_of_mem _ (MvPowerSeries.truncTotal_sub_truncTotal_mem_pow_idealOfVars h le_rfl s)

theorem truncEvalChartVars_coe (n : ℕ) (q : MvPolynomial V κ) :
    truncEvalChartVars y hk hspan n (q : MvPowerSeries V κ) = Ideal.Quotient.mk _ (evalChartVars y hk q) := by
  rw [truncEvalChartVars_apply, Ideal.Quotient.eq, ← map_sub, ← map_evalChartVars_idealOfVars_pow y hk hspan]
  refine Ideal.mem_map_of_mem _ ((MvPolynomial.mem_pow_idealOfVars_iff' _ _).mpr fun x hx => ?_)
  rw [MvPolynomial.coeff_sub, sub_eq_zero, MvPowerSeries.coeff_truncTotal _ hx, MvPolynomial.coeff_coe]

theorem truncEvalChartVars_X (n : ℕ) (v : V) : truncEvalChartVars y hk hspan n (MvPowerSeries.X v) = Ideal.Quotient.mk _ (y v) := by
  rw [← MvPolynomial.coe_X, truncEvalChartVars_coe, evalChartVars_X]

theorem truncEvalChartVars_eq_zero_of_mem_pow (n : ℕ) {s : MvPowerSeries V κ} (hs : s ∈ powerSeriesMaximalIdeal κ V ^ n) : truncEvalChartVars y hk hspan n s = 0 := by
  have h1 : Ideal.map (truncEvalChartVars y hk hspan n) (powerSeriesMaximalIdeal κ V) ≤ Ideal.map (Ideal.Quotient.mk _) (maximalIdeal R) := by
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    rw [truncEvalChartVars_X]
    exact Ideal.mem_map_of_mem _ (chartVar_mem_maximalIdeal y hspan v)
  have h2 := Ideal.mem_map_of_mem (truncEvalChartVars y hk hspan n) hs
  rw [Ideal.map_pow] at h2
  have h3 := Ideal.pow_right_mono h1 n h2
  rw [← Ideal.map_pow, Ideal.map_quotient_self] at h3
  exact (Ideal.mem_bot).1 h3

noncomputable def powerSeriesToAdicCompletion : MvPowerSeries V κ →+* AdicCompletion (maximalIdeal R) R :=
  AdicCompletion.liftRingHom (maximalIdeal R) (truncEvalChartVars y hk hspan) (fun h => truncEvalChartVars_compatible y hk hspan h)

theorem evalₐ_powerSeriesToAdicCompletion (n : ℕ) (s : MvPowerSeries V κ) : AdicCompletion.evalₐ _ n (powerSeriesToAdicCompletion y hk hspan s) = truncEvalChartVars y hk hspan n s :=
  AdicCompletion.evalₐ_liftRingHom _ _ _ n s

omit [Fintype V] in
theorem evalₐ_algebraMap_adicCompletion (n : ℕ) (r : R) :
    AdicCompletion.evalₐ (maximalIdeal R) n (algebraMap R _ r) = Ideal.Quotient.mk _ r := by
  rw [AlgHom.commutes, Ideal.Quotient.algebraMap_eq]

theorem powerSeriesToAdicCompletion_coe (q : MvPolynomial V κ) :
    powerSeriesToAdicCompletion y hk hspan (q : MvPowerSeries V κ) = algebraMap R (AdicCompletion (maximalIdeal R) R) (evalChartVars y hk q) := by
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [evalₐ_powerSeriesToAdicCompletion, truncEvalChartVars_coe, evalₐ_algebraMap_adicCompletion]

theorem powerSeriesToAdicCompletion_comp_completionMap [IsNoetherianRing R] (hH : IsHenselizationAtOrigin κ R y) {cmp : R →+* MvPowerSeries V κ}
    (hc : IsPowerSeriesCompletionMap κ R y cmp) : (powerSeriesToAdicCompletion y hk hspan).comp cmp = algebraMap R (AdicCompletion (maximalIdeal R) R) := by
  obtain ⟨_, hHL, hy, _, hUP⟩ := hH
  haveI : HenselianLocalRing (AdicCompletion (maximalIdeal R) R) := henselianLocalRing_of_isAdicComplete
  letI : Algebra κ (AdicCompletion (maximalIdeal R) R) :=
    ((algebraMap R (AdicCompletion (maximalIdeal R) R)).comp (coeffFieldToChart κ R hk)).toAlgebra
  have hb : ∀ v, algebraMap R (AdicCompletion (maximalIdeal R) R) (y v) ∈
      maximalIdeal (AdicCompletion (maximalIdeal R) R) := fun v => by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact ((mem_maximalIdeal _).1 (chartVar_mem_maximalIdeal y hspan v)) (isUnit_of_map_unit _ _ hu)
  obtain ⟨ψ0, -, huniq⟩ := hUP _ (fun v => algebraMap R (AdicCompletion (maximalIdeal R) R) (y v)) hb
  have hkap : ∀ (c : κ) (h : (c : E) ∈ R), (⟨c, h⟩ : R) = coeffFieldToChart κ R hk c := fun c h => Subtype.ext rfl
  have h1 : (powerSeriesToAdicCompletion y hk hspan).comp cmp = ψ0 := by
    refine huniq _ ⟨fun c h => ?_, fun v => ?_⟩
    · rw [RingHom.comp_apply, hc.1 c h, ← MvPolynomial.coe_C, powerSeriesToAdicCompletion_coe, evalChartVars_C]
      rfl
    · rw [RingHom.comp_apply, hc.2 v, ← MvPolynomial.coe_X, powerSeriesToAdicCompletion_coe, evalChartVars_X]
  have h2 : algebraMap R (AdicCompletion (maximalIdeal R) R) = ψ0 := by
    refine huniq _ ⟨fun c h => ?_, fun v => rfl⟩
    rw [hkap c h]
    rfl
  rw [h1, h2]

include hspan in
theorem map_maximalIdeal_completionMap {cmp : R →+* MvPowerSeries V κ} (hc : IsPowerSeriesCompletionMap κ R y cmp) : Ideal.map cmp (maximalIdeal R) = powerSeriesMaximalIdeal κ V := by
  have e : cmp '' Set.range y = Set.range (MvPowerSeries.X : V → MvPowerSeries V κ) := by
    rw [← Set.range_comp]; exact congrArg Set.range (funext fun v => hc.2 v)
  rw [← hspan, Ideal.map_span, e]

noncomputable def truncCompletionMap {cmp : R →+* MvPowerSeries V κ} (hc : IsPowerSeriesCompletionMap κ R y cmp) (n : ℕ) :
    R ⧸ maximalIdeal R ^ n →+* MvPowerSeries V κ ⧸ powerSeriesMaximalIdeal κ V ^ n :=
  Ideal.quotientMap (powerSeriesMaximalIdeal κ V ^ n) cmp (by rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, map_maximalIdeal_completionMap y hspan hc])

theorem truncCompletionMap_mk {cmp : R →+* MvPowerSeries V κ} (hc : IsPowerSeriesCompletionMap κ R y cmp) (n : ℕ) (r : R) :
    truncCompletionMap y hspan hc n (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ (cmp r) := Ideal.quotientMap_mk

theorem truncCompletionMap_compatible {cmp : R →+* MvPowerSeries V κ} (hc : IsPowerSeriesCompletionMap κ R y cmp) {a b : ℕ} (h : a ≤ b) :
    (Ideal.Quotient.factorPow (powerSeriesMaximalIdeal κ V) h).comp ((truncCompletionMap y hspan hc b).comp (AdicCompletion.evalₐ _ b).toRingHom) =
      (truncCompletionMap y hspan hc a).comp (AdicCompletion.evalₐ _ a).toRingHom := by
  refine RingHom.ext fun x => ?_
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal R) b x)
  have ha : AdicCompletion.evalₐ (maximalIdeal R) a x = Ideal.Quotient.mk _ r := by
    rw [← factorPow_evalₐ _ h, ← hr, Ideal.Quotient.factor_mk]
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [← hr, ha, truncCompletionMap_mk, truncCompletionMap_mk, Ideal.Quotient.factor_mk]

noncomputable def adicCompletionToPowerSeriesOfCompletionMap {cmp : R →+* MvPowerSeries V κ} (hc : IsPowerSeriesCompletionMap κ R y cmp) :
    AdicCompletion (maximalIdeal R) R →+* MvPowerSeries V κ :=
  IsAdicComplete.liftRingHom (powerSeriesMaximalIdeal κ V) (fun n => (truncCompletionMap y hspan hc n).comp (AdicCompletion.evalₐ _ n).toRingHom)
    (fun h => truncCompletionMap_compatible y hspan hc h)

theorem mk_adicCompletionToPowerSeriesOfCompletionMap {cmp : R →+* MvPowerSeries V κ} (hc : IsPowerSeriesCompletionMap κ R y cmp) (n : ℕ) (x : AdicCompletion (maximalIdeal R) R) :
    Ideal.Quotient.mk (powerSeriesMaximalIdeal κ V ^ n) (adicCompletionToPowerSeriesOfCompletionMap y hspan hc x) = truncCompletionMap y hspan hc n (AdicCompletion.evalₐ _ n x) :=
  IsAdicComplete.mk_liftRingHom _ _ _ n x

theorem adicCompletionToPowerSeriesOfCompletionMap_powerSeriesToAdicCompletion {cmp : R →+* MvPowerSeries V κ} (hc : IsPowerSeriesCompletionMap κ R y cmp) (s : MvPowerSeries V κ) :
    adicCompletionToPowerSeriesOfCompletionMap y hspan hc (powerSeriesToAdicCompletion y hk hspan s) = s := by
  have key : (fun s => adicCompletionToPowerSeriesOfCompletionMap y hspan hc (powerSeriesToAdicCompletion y hk hspan s)) = id := IsHausdorff.funext' (powerSeriesMaximalIdeal κ V) fun n s => by
    rw [mk_adicCompletionToPowerSeriesOfCompletionMap, evalₐ_powerSeriesToAdicCompletion, truncEvalChartVars_apply, truncCompletionMap_mk, completionMap_evalChartVars y hk hc, id, Ideal.Quotient.eq]
    refine (CodimOne.Local.mem_varsIdeal_pow_iff n _).2 fun x hx => ?_
    rw [map_sub, MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal _ hx, sub_self]
  exact congrFun key s

theorem powerSeriesToAdicCompletion_adicCompletionToPowerSeriesOfCompletionMap [IsNoetherianRing R] (hH : IsHenselizationAtOrigin κ R y) {cmp : R →+* MvPowerSeries V κ} (hc : IsPowerSeriesCompletionMap κ R y cmp)
    (x : AdicCompletion (maximalIdeal R) R) : powerSeriesToAdicCompletion y hk hspan (adicCompletionToPowerSeriesOfCompletionMap y hspan hc x) = x := by
  apply AdicCompletion.ext_evalₐ
  intro n
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal R) n x)
  have h1 : adicCompletionToPowerSeriesOfCompletionMap y hspan hc x - cmp r ∈ powerSeriesMaximalIdeal κ V ^ n := by
    rw [← Ideal.Quotient.eq, mk_adicCompletionToPowerSeriesOfCompletionMap, ← hr, truncCompletionMap_mk]
  have h2 : powerSeriesToAdicCompletion y hk hspan (cmp r) = algebraMap R _ r := by
    rw [← RingHom.comp_apply, powerSeriesToAdicCompletion_comp_completionMap y hk hspan hH hc]
  rw [evalₐ_powerSeriesToAdicCompletion, ← sub_add_cancel (adicCompletionToPowerSeriesOfCompletionMap y hspan hc x) (cmp r), RingHom.map_add, truncEvalChartVars_eq_zero_of_mem_pow y hk hspan n h1, zero_add, ← evalₐ_powerSeriesToAdicCompletion, h2,
    evalₐ_algebraMap_adicCompletion, hr]

noncomputable def powerSeriesEquivAdicCompletion [IsNoetherianRing R] (hH : IsHenselizationAtOrigin κ R y) {cmp : R →+* MvPowerSeries V κ}
    (hc : IsPowerSeriesCompletionMap κ R y cmp) : MvPowerSeries V κ ≃+* AdicCompletion (maximalIdeal R) R :=
  RingEquiv.ofRingHom (powerSeriesToAdicCompletion y hk hspan) (adicCompletionToPowerSeriesOfCompletionMap y hspan hc) (RingHom.ext fun x => powerSeriesToAdicCompletion_adicCompletionToPowerSeriesOfCompletionMap y hk hspan hH hc x)
    (RingHom.ext fun s => adicCompletionToPowerSeriesOfCompletionMap_powerSeriesToAdicCompletion y hk hspan hc s)

theorem powerSeriesEquivAdicCompletion_apply [IsNoetherianRing R] (hH : IsHenselizationAtOrigin κ R y) {cmp : R →+* MvPowerSeries V κ}
    (hc : IsPowerSeriesCompletionMap κ R y cmp) (s : MvPowerSeries V κ) : powerSeriesEquivAdicCompletion y hk hspan hH hc s = powerSeriesToAdicCompletion y hk hspan s := rfl

variable {y} in
omit hk hspan [IsLocalRing R] in

theorem flat_completionMap_of_isHenselizationAtOrigin (hH : IsHenselizationAtOrigin κ R y) (cmp : R →+* MvPowerSeries V κ) (hc : IsPowerSeriesCompletionMap κ R y cmp) :
    cmp.Flat := by
  haveI hN := isNoetherianRing_of_isHenselizationAtOrigin' hH
  obtain ⟨hk, hHL, _, hspan, _⟩ := id hH
  letI := cmp.toAlgebra
  let L : MvPowerSeries V κ ≃ₗ[R] AdicCompletion (maximalIdeal R) R :=
    { (powerSeriesEquivAdicCompletion y hk hspan hH hc).toAddEquiv with
      map_smul' := fun r s => by
        simp only [RingHom.id_apply, Algebra.smul_def, RingHom.algebraMap_toAlgebra]
        change powerSeriesToAdicCompletion y hk hspan (cmp r * s) = algebraMap R _ r * powerSeriesToAdicCompletion y hk hspan s
        rw [map_mul, ← RingHom.comp_apply (powerSeriesToAdicCompletion y hk hspan) cmp, powerSeriesToAdicCompletion_comp_completionMap y hk hspan hH hc] }
  show Module.Flat R (MvPowerSeries V κ)
  exact Module.Flat.of_linearEquiv L

variable {y} in
omit hk hspan [IsLocalRing R] in

theorem faithfullyFlat_completionMap_of_isHenselizationAtOrigin (hH : IsHenselizationAtOrigin κ R y) (cmp : R →+* MvPowerSeries V κ) (hc : IsPowerSeriesCompletionMap κ R y cmp) :
    letI := cmp.toAlgebra; Module.FaithfullyFlat R (MvPowerSeries V κ) := by
  letI := cmp.toAlgebra
  haveI : Module.Flat R (MvPowerSeries V κ) := flat_completionMap_of_isHenselizationAtOrigin hH cmp hc
  obtain ⟨hk, hHL, _, hspan, _⟩ := id hH
  haveI : IsLocalRing (MvPowerSeries V κ) := inferInstance
  haveI : IsLocalHom (algebraMap R (MvPowerSeries V κ)) := by
    refine ⟨fun r hr => ?_⟩
    by_contra hnu
    have hm : r ∈ maximalIdeal R := (mem_maximalIdeal _).2 hnu
    have h1 : cmp r ∈ powerSeriesMaximalIdeal κ V := by
      rw [← map_maximalIdeal_completionMap y hspan hc]; exact Ideal.mem_map_of_mem _ hm
    have h2 : MvPowerSeries.constantCoeff (cmp r) = 0 := by
      refine Submodule.span_induction (p := fun x _ => MvPowerSeries.constantCoeff x = 0) ?_ ?_ ?_ ?_ h1
      · rintro _ ⟨v, rfl⟩; simp
      · simp
      · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
      · intro a b _ hb; rw [smul_eq_mul, map_mul, hb, mul_zero]
    have h3 := (MvPowerSeries.isUnit_iff_constantCoeff).1 hr
    rw [RingHom.algebraMap_toAlgebra, h2] at h3
    exact not_isUnit_zero h3
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom

end Gen

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] {D : UniformizationData k Ω E}

theorem chartCompletionMaxIdeal_eq_powerSeriesMaximalIdeal (C : RationalChart D) : chartCompletionMaxIdeal C = powerSeriesMaximalIdeal C.κ (ChartVars C) := rfl

theorem flat_chartCompletionMap {C : RationalChart D} (hH : IsHenselizationAtOrigin C.κ C.R C.vars) (cmp : C.R →+* ChartCompletion C) (hc : IsCompletionMap C cmp) :
    cmp.Flat :=
  flat_completionMap_of_isHenselizationAtOrigin hH cmp hc

theorem faithfullyFlat_chartCompletionMap {C : RationalChart D} (hH : IsHenselizationAtOrigin C.κ C.R C.vars) (cmp : C.R →+* ChartCompletion C)
    (hc : IsCompletionMap C cmp) : letI := cmp.toAlgebra; Module.FaithfullyFlat C.R (ChartCompletion C) :=
  faithfullyFlat_completionMap_of_isHenselizationAtOrigin hH cmp hc

noncomputable def chartCompletionEquivAdicCompletion {C : RationalChart D} (hH : IsHenselizationAtOrigin C.κ C.R C.vars) {cmp : C.R →+* ChartCompletion C}
    (hc : IsCompletionMap C cmp) :
    haveI := hH.2.1.toIsLocalRing; ChartCompletion C ≃+* AdicCompletion (maximalIdeal C.R) C.R :=
  haveI := hH.2.1.toIsLocalRing
  haveI := isNoetherianRing_of_isHenselizationAtOrigin' hH
  powerSeriesEquivAdicCompletion C.vars hH.1 hH.2.2.2.1 hH hc

end Foliation.AllRanks.Local.Slicing
