import Foliation.AllRanks.Local.Slicing.Defs
import Foliation.AllRanks.Local.Slicing.ExponentialFlowPowerSeries
import Foliation.CodimOne.Local.DerivationExponentialFlowOnCompletion
import Foliation.CodimOne.Local.HenselizationAtOriginRegular

universe u

open IsLocalRing MvPowerSeries Foliation.Statement.RationalCharts Foliation.CodimOne.Local

namespace Foliation.AllRanks.Local.Slicing

open Slicing

section Chart

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E} (C : RationalChart D)

def coefficientFieldHom (hk : ∀ c ∈ C.κ, c ∈ C.R) : C.κ →+* C.R where
  toFun c := ⟨c, hk c c.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' _ _ := Subtype.ext (by simp)

noncomputable def truncationEval (hk : ∀ c ∈ C.κ, c ∈ C.R) (N : ℕ) (f : ChartCompletion C) : C.R :=
  MvPolynomial.eval₂ (coefficientFieldHom C hk) C.vars (truncTotal N f)

def chartMaximalIdeal : Ideal C.R := Ideal.span (Set.range C.vars)

variable {C}

theorem charZero_coefficientField : CharZero C.κ := charZero_of_injective_algebraMap (algebraMap k C.κ).injective

theorem isCompletionMap_map_coefficientFieldHom {cmp : C.R →+* ChartCompletion C} (hc : IsCompletionMap C cmp) (hk : ∀ c ∈ C.κ, c ∈ C.R) (c : C.κ) :
    cmp (coefficientFieldHom C hk c) = MvPowerSeries.C c := hc.1 c (hk c c.2)

theorem isCompletionMap_map_truncationEval {cmp : C.R →+* ChartCompletion C} (hc : IsCompletionMap C cmp) (hk : ∀ c ∈ C.κ, c ∈ C.R) (N : ℕ) (f : ChartCompletion C) :
    cmp (truncationEval C hk N f) = (truncTotal N f : ChartCompletion C) := by
  unfold truncationEval
  rw [MvPolynomial.eval₂_comp_left]
  have e1 : cmp.comp (coefficientFieldHom C hk) = algebraMap C.κ (ChartCompletion C) := by
    ext c; simp only [RingHom.comp_apply]; rw [isCompletionMap_map_coefficientFieldHom hc, mvPowerSeries_algebraMap_eq_C]
  have e2 : (cmp ∘ C.vars) = fun v => (X v : ChartCompletion C) := by funext v; exact hc.2 v
  rw [e1, e2, ← mvPolynomial_coe_eq_aeval_X]; rfl

theorem isCompletionMap_map_algebraMap {cmp : C.R →+* ChartCompletion C} (hc : IsCompletionMap C cmp) (hk : ∀ c ∈ C.κ, c ∈ C.R) (c : k) :
    cmp (algebraMap k C.R c) = algebraMap k (ChartCompletion C) c := by
  have e : algebraMap k C.R c = coefficientFieldHom C hk (algebraMap k C.κ c) := Subtype.ext (by simp [coefficientFieldHom])
  rw [e, isCompletionMap_map_coefficientFieldHom hc, MvPowerSeries.algebraMap_apply]

theorem chartMaximalIdeal_pow_le_comap_isCompletionMap {cmp : C.R →+* ChartCompletion C} (hc : IsCompletionMap C cmp) (n : ℕ) :
    chartMaximalIdeal C ^ n ≤ Ideal.comap cmp (varsIdeal (ChartVars C) C.κ ^ n) := by
  have h1 : chartMaximalIdeal C ≤ Ideal.comap cmp (varsIdeal (ChartVars C) C.κ) := by
    rw [chartMaximalIdeal, Ideal.span_le]
    rintro _ ⟨v, rfl⟩
    show cmp (C.vars v) ∈ varsIdeal (ChartVars C) C.κ
    rw [hc.2]; exact X_mem_varsIdeal v
  exact le_trans (Ideal.pow_right_mono h1 n) (Ideal.le_comap_pow _ n)

theorem isCompletionMap_reflects_mem_of_isHenselizationAtOrigin {cmp : C.R →+* ChartCompletion C} (hH : IsHenselizationAtOrigin C.κ C.R C.vars) (hc : IsCompletionMap C cmp) :
    (∀ (z : C.R) (n : ℕ), cmp z ∈ varsIdeal (ChartVars C) C.κ ^ n → z ∈ chartMaximalIdeal C ^ n) ∧
    (∀ (z : C.R) (w : ChartVars C), cmp z ∈ Ideal.span {(X w : ChartCompletion C)} → z ∈ Ideal.span {C.vars w}) := by
  obtain ⟨hk, hHL, hy, hspan, hUP⟩ := hH
  let _ : Algebra C.κ C.R := (coefficientFieldHom C hk).toAlgebra
  have : CharZero C.κ := charZero_coefficientField
  have hcom : ∀ c : C.κ, cmp (algebraMap C.κ C.R c) = algebraMap C.κ (ChartCompletion C) c := fun c => by
    show cmp (coefficientFieldHom C hk c) = _
    rw [isCompletionMap_map_coefficientFieldHom hc, mvPowerSeries_algebraMap_eq_C]
  let cmpA : C.R →ₐ[C.κ] ChartCompletion C := { cmp with commutes' := hcom }
  have hcmpA : ∀ v, cmpA (C.vars v) = X v := hc.2
  obtain ⟨φ0, hφ0, -⟩ := hUP C.κ (fun _ => (0 : C.κ)) (fun _ => Ideal.zero_mem _)
  have hcomφ : ∀ c : C.κ, φ0 (algebraMap C.κ C.R c) = algebraMap C.κ C.κ c := fun c => hφ0.1 c (hk c c.2)
  let φ : C.R →ₐ[C.κ] C.κ := { φ0 with commutes' := hcomφ }
  have hHA : Statement.IsHenselizationAtOrigin C.κ C.R C.vars := by
    refine ⟨hHL, hy, hspan, ?_⟩
    intro B _ _ _ b hb
    obtain ⟨ψ, hψ, huniq⟩ := hUP B b hb
    refine ⟨{ ψ with commutes' := fun c => hψ.1 c (hk c c.2) }, hψ.2, ?_⟩
    intro ψ' hψ'
    have : ψ'.toRingHom = ψ := huniq ψ'.toRingHom ⟨fun c h => by
      have e : (⟨(c : E), h⟩ : C.R) = algebraMap C.κ C.R c := Subtype.ext rfl
      rw [e]; exact ψ'.commutes c, hψ'⟩
    ext z; exact congrArg (fun g : C.R →+* B => g z) this
  have hN : IsNoetherianRing C.R := CodimOne.Local.isNoetherianRing_of_isHenselizationAtOrigin C.vars hHA
  refine ⟨fun z n hz => ?_, fun z w hz => ?_⟩
  · rw [chartMaximalIdeal, hspan]; exact mem_maximalIdeal_pow_of_completionMap_mem_pow φ hy hspan cmpA hcmpA z n hz
  · apply mem_of_forall_mem_sup_maximalIdeal_pow _ _ z
    · intro m
      exact mem_sup_maximalIdeal_pow_of_completionMap_mem φ hy hspan cmpA hcmpA w z hz m
    · rw [Ideal.span_le, Set.singleton_subset_iff]; exact hy _

variable (C) in

noncomputable def derivationRestrictChart (V : Derivation k E E) (hV : ∀ s ∈ C.R, V s ∈ C.R) : Derivation k C.R C.R :=
  Derivation.mk'
    { toFun := fun z => ⟨V z, hV z z.2⟩
      map_add' := fun a b => Subtype.ext (by simp)
      map_smul' := fun c a => Subtype.ext (by simp) }
    (fun a b => Subtype.ext (by simp [Derivation.leibniz]))

theorem derivationRestrictChart_apply (V : Derivation k E E) (hV : ∀ s ∈ C.R, V s ∈ C.R) (z : C.R) :
    ((derivationRestrictChart C V hV z : C.R) : E) = V z := rfl

variable (C) in

noncomputable def chartCompletionDerivationFun (cmp : C.R →+* ChartCompletion C) (hk : ∀ c ∈ C.κ, c ∈ C.R) (V : Derivation k E E)
    (hV : ∀ s ∈ C.R, V s ∈ C.R) (f : ChartCompletion C) : ChartCompletion C :=
  fun n => coeff n (cmp (derivationRestrictChart C V hV (truncationEval C hk (n.degree + 2) f)))

section Ext

variable {cmp : C.R →+* ChartCompletion C} (hk : ∀ c ∈ C.κ, c ∈ C.R) (hH : IsHenselizationAtOrigin C.κ C.R C.vars) (hc : IsCompletionMap C cmp)
  {V : Derivation k E E} (hV : ∀ s ∈ C.R, V s ∈ C.R)

include hH hc in

theorem chartCompletionDerivationFun_congr_of_sub_mem_pow (z : C.R) (N : ℕ) (f : ChartCompletion C) (hz : cmp z - f ∈ varsIdeal (ChartVars C) C.κ ^ (N + 1)) :
    cmp (derivationRestrictChart C V hV z) - chartCompletionDerivationFun C cmp hk V hV f ∈ varsIdeal (ChartVars C) C.κ ^ N := by
  rw [mem_varsIdeal_pow_iff]
  intro n hn
  rw [map_sub, sub_eq_zero]
  show coeff n (cmp (derivationRestrictChart C V hV z)) = coeff n (cmp (derivationRestrictChart C V hV (truncationEval C hk (n.degree + 2) f)))
  set L := truncationEval C hk (n.degree + 2) f
  have h1 : cmp (z - L) ∈ varsIdeal (ChartVars C) C.κ ^ (n.degree + 2) := by
    have ht := CodimOne.PowerSeries.sub_truncTotal_mem_pow (n.degree + 2) f
    rw [← varsIdeal_eq_maximalIdeal] at ht
    have hz' := varsIdeal_pow_antitone (show n.degree + 2 ≤ N + 1 by omega) hz
    have e : cmp (z - L) = (cmp z - f) + (f - (truncTotal (n.degree + 2) f : ChartCompletion C)) := by
      rw [map_sub, isCompletionMap_map_truncationEval hc]; ring
    rw [e]; exact add_mem hz' ht
  have h2 := (isCompletionMap_reflects_mem_of_isHenselizationAtOrigin hH hc).1 _ _ h1
  have h3 := CodimOne.PowerSeries.derivationMapsPowSuccToPow k _ (derivationRestrictChart C V hV) _ (n.degree + 1) _ h2
  have h4 := chartMaximalIdeal_pow_le_comap_isCompletionMap hc _ h3
  have h5 := (mem_varsIdeal_pow_iff (n.degree + 1) _).mp h4 n (by omega)
  rw [map_sub, map_sub, map_sub, sub_eq_zero] at h5
  exact h5

include hc in
theorem truncationEval_sub_mem_pow (N : ℕ) (f : ChartCompletion C) : cmp (truncationEval C hk N f) - f ∈ varsIdeal (ChartVars C) C.κ ^ N := by
  have ht := CodimOne.PowerSeries.sub_truncTotal_mem_pow N f
  rw [← varsIdeal_eq_maximalIdeal] at ht
  rw [isCompletionMap_map_truncationEval hc]
  have := neg_mem ht
  rwa [neg_sub] at this

include hH hc in
theorem chartCompletionDerivationFun_add' (f g : ChartCompletion C) :
    chartCompletionDerivationFun C cmp hk V hV (f + g) = chartCompletionDerivationFun C cmp hk V hV f + chartCompletionDerivationFun C cmp hk V hV g := by
  apply eq_of_forall_sub_mem_varsIdeal_pow
  intro N
  set Lf := truncationEval C hk (N + 1) f
  set Lg := truncationEval C hk (N + 1) g
  have af := truncationEval_sub_mem_pow hk hc (N + 1) f
  have ag := truncationEval_sub_mem_pow hk hc (N + 1) g
  have hf := chartCompletionDerivationFun_congr_of_sub_mem_pow hk hH hc hV _ N f af
  have hg := chartCompletionDerivationFun_congr_of_sub_mem_pow hk hH hc hV _ N g ag
  have hfg := chartCompletionDerivationFun_congr_of_sub_mem_pow hk hH hc hV (Lf + Lg) N (f + g) (by
    have e : cmp (Lf + Lg) - (f + g) = (cmp Lf - f) + (cmp Lg - g) := by rw [map_add]; ring
    rw [e]; exact add_mem af ag)
  have := sub_mem (add_mem hf hg) hfg
  have e : chartCompletionDerivationFun C cmp hk V hV (f + g) - (chartCompletionDerivationFun C cmp hk V hV f + chartCompletionDerivationFun C cmp hk V hV g) =
      cmp (derivationRestrictChart C V hV Lf) - chartCompletionDerivationFun C cmp hk V hV f + (cmp (derivationRestrictChart C V hV Lg) - chartCompletionDerivationFun C cmp hk V hV g) -
        (cmp (derivationRestrictChart C V hV (Lf + Lg)) - chartCompletionDerivationFun C cmp hk V hV (f + g)) := by
    rw [map_add, map_add]; ring
  rw [e]; exact this

include hH hc in
theorem chartCompletionDerivationFun_smul' (c : k) (f : ChartCompletion C) :
    chartCompletionDerivationFun C cmp hk V hV (c • f) = c • chartCompletionDerivationFun C cmp hk V hV f := by
  rw [Algebra.smul_def, Algebra.smul_def]
  apply eq_of_forall_sub_mem_varsIdeal_pow
  intro N
  set a := algebraMap k (ChartCompletion C) c
  set L := truncationEval C hk (N + 1) f
  have af := truncationEval_sub_mem_pow hk hc (N + 1) f
  have hf := chartCompletionDerivationFun_congr_of_sub_mem_pow hk hH hc hV _ N f af
  have hca : cmp (algebraMap k C.R c) = a := isCompletionMap_map_algebraMap hc hk c
  have hcf := chartCompletionDerivationFun_congr_of_sub_mem_pow hk hH hc hV (algebraMap k C.R c * L) N (a * f) (by
    have e : cmp (algebraMap k C.R c * L) - a * f = a * (cmp L - f) := by
      rw [map_mul, hca]; ring
    rw [e]; exact Ideal.mul_mem_left _ _ af)
  have hd : derivationRestrictChart C V hV (algebraMap k C.R c * L) = algebraMap k C.R c * derivationRestrictChart C V hV L := by
    rw [← Algebra.smul_def, Derivation.map_smul, Algebra.smul_def]
  have := sub_mem (Ideal.mul_mem_left _ a hf) hcf
  have e : chartCompletionDerivationFun C cmp hk V hV (a * f) - a * chartCompletionDerivationFun C cmp hk V hV f =
      a * (cmp (derivationRestrictChart C V hV L) - chartCompletionDerivationFun C cmp hk V hV f) -
        (cmp (derivationRestrictChart C V hV (algebraMap k C.R c * L)) - chartCompletionDerivationFun C cmp hk V hV (a * f)) := by
    rw [hd, map_mul, hca]; ring
  rw [e]; exact this

include hH hc in
theorem chartCompletionDerivationFun_leibniz (f g : ChartCompletion C) :
    chartCompletionDerivationFun C cmp hk V hV (f * g) = f * chartCompletionDerivationFun C cmp hk V hV g + g * chartCompletionDerivationFun C cmp hk V hV f := by
  apply eq_of_forall_sub_mem_varsIdeal_pow
  intro N
  set Lf := truncationEval C hk (N + 1) f
  set Lg := truncationEval C hk (N + 1) g
  have af := truncationEval_sub_mem_pow hk hc (N + 1) f
  have ag := truncationEval_sub_mem_pow hk hc (N + 1) g
  have hf := chartCompletionDerivationFun_congr_of_sub_mem_pow hk hH hc hV _ N f af
  have hg := chartCompletionDerivationFun_congr_of_sub_mem_pow hk hH hc hV _ N g ag
  have hfg := chartCompletionDerivationFun_congr_of_sub_mem_pow hk hH hc hV (Lf * Lg) N (f * g) (by
    have e : cmp (Lf * Lg) - f * g = (cmp Lf - f) * cmp Lg + f * (cmp Lg - g) := by rw [map_mul]; ring
    rw [e]; exact add_mem (Ideal.mul_mem_right _ _ af) (Ideal.mul_mem_left _ _ ag))
  have af' := varsIdeal_pow_antitone (Nat.le_succ N) af
  have ag' := varsIdeal_pow_antitone (Nat.le_succ N) ag
  have hmem := add_mem (add_mem (Ideal.mul_mem_right (cmp (derivationRestrictChart C V hV Lg)) _ af') (Ideal.mul_mem_left _ f hg))
    (add_mem (Ideal.mul_mem_right (cmp (derivationRestrictChart C V hV Lf)) _ ag') (Ideal.mul_mem_left _ g hf))
  have := sub_mem hmem hfg
  have hd : derivationRestrictChart C V hV (Lf * Lg) = Lf * derivationRestrictChart C V hV Lg + Lg * derivationRestrictChart C V hV Lf := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have e : chartCompletionDerivationFun C cmp hk V hV (f * g) - (f * chartCompletionDerivationFun C cmp hk V hV g + g * chartCompletionDerivationFun C cmp hk V hV f) =
      ((cmp Lf - f) * cmp (derivationRestrictChart C V hV Lg) + f * (cmp (derivationRestrictChart C V hV Lg) - chartCompletionDerivationFun C cmp hk V hV g) +
        ((cmp Lg - g) * cmp (derivationRestrictChart C V hV Lf) + g * (cmp (derivationRestrictChart C V hV Lf) - chartCompletionDerivationFun C cmp hk V hV f))) -
        (cmp (derivationRestrictChart C V hV (Lf * Lg)) - chartCompletionDerivationFun C cmp hk V hV (f * g)) := by
    rw [hd, map_add, map_mul, map_mul]; ring
  rw [e]; exact this

variable (C) in

noncomputable def chartCompletionDerivation : Derivation k (ChartCompletion C) (ChartCompletion C) :=
  Derivation.mk'
    { toFun := chartCompletionDerivationFun C cmp hk V hV
      map_add' := chartCompletionDerivationFun_add' hk hH hc hV
      map_smul' := chartCompletionDerivationFun_smul' hk hH hc hV }
    (fun f g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
      exact chartCompletionDerivationFun_leibniz hk hH hc hV f g)

theorem chartCompletionDerivation_apply' (f : ChartCompletion C) : chartCompletionDerivation C hk hH hc hV f = chartCompletionDerivationFun C cmp hk V hV f := rfl

include hH hc in

theorem isCompletionDerivationExtension_chartCompletionDerivation : IsCompletionDerivationExtension C cmp V (chartCompletionDerivation C hk hH hc hV) := by
  intro z h
  apply eq_of_forall_sub_mem_varsIdeal_pow
  intro N
  have := chartCompletionDerivationFun_congr_of_sub_mem_pow hk hH hc hV z N (cmp z) (by rw [sub_self]; exact Ideal.zero_mem _)
  have e : (⟨V z, h⟩ : C.R) = derivationRestrictChart C V hV z := Subtype.ext rfl
  rw [chartCompletionDerivation_apply', e]
  have := neg_mem this
  rwa [neg_sub] at this

include hk hV hc in

theorem isCompletionDerivationExtension_unique (W₁ W₂ : Derivation k (ChartCompletion C) (ChartCompletion C)) (h₁ : IsCompletionDerivationExtension C cmp V W₁)
    (h₂ : IsCompletionDerivationExtension C cmp V W₂) : W₁ = W₂ := by
  refine Derivation.ext fun f => ?_
  apply eq_of_forall_sub_mem_varsIdeal_pow
  intro N
  set L := truncationEval C hk (N + 1) f
  have ha := truncationEval_sub_mem_pow hk hc (N + 1) f
  have e1 : W₁ (cmp L) = W₂ (cmp L) := by rw [h₁ L (hV _ L.2), h₂ L (hV _ L.2)]
  have h := CodimOne.PowerSeries.derivationMapsPowSuccToPow k _ (W₁ - W₂) _ N _ (neg_mem ha)
  have e : (W₁ - W₂) (-(cmp L - f)) = W₁ f - W₂ f := by
    rw [Derivation.coe_sub, Pi.sub_apply, map_neg, map_neg, map_sub, map_sub, e1]; ring
  rwa [e] at h

end Ext

end Chart

end Foliation.AllRanks.Local.Slicing
