import Mathlib
import Foliation.AllRanks.Local.TerminalCase.DerivationVanishingCriteria
import Foliation.CodimOne.Local.HenselizationAtOriginRegular
import Foliation.CodimOne.PowerSeries.AlgHomSubstitutionAndChainRule

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open MvPowerSeries IsLocalRing TerminalCase

set_option linter.style.haveILetI false

section Subst

variable (V : Type) [Fintype V] (d : ℕ) (K : Type*) [Field K]

theorem evalTauZero_subst_mem : ∀ s : V ⊕ Fin d,
    Sum.elim (fun v => (X v : MvPowerSeries V K)) (fun _ => 0) s ∈ CodimOne.Local.varsIdeal V K := by
  rintro (v | _)
  · exact CodimOne.Local.X_mem_varsIdeal v
  · exact Ideal.zero_mem _

noncomputable def evalTauZero : MvPowerSeries (V ⊕ Fin d) K →+* MvPowerSeries V K :=
  Slicing.powerSeriesSubstHom (MvPowerSeries.C) (evalTauZero_subst_mem V d K)

noncomputable def tauInclusion : MvPowerSeries (Fin d) K →+* MvPowerSeries (V ⊕ Fin d) K :=
  Slicing.powerSeriesSubstHom (MvPowerSeries.C) (b := fun q => (X (Sum.inr q) : MvPowerSeries (V ⊕ Fin d) K))
    (fun q => CodimOne.Local.X_mem_varsIdeal _)

variable {V d K}

theorem evalTauZero_C (a : K) : evalTauZero V d K (C a) = C a := Slicing.powerSeriesSubstHom_C _ _ a

theorem evalTauZero_X_inl (v : V) : evalTauZero V d K (X (Sum.inl v)) = X v := Slicing.powerSeriesSubstHom_X _ _ _

theorem evalTauZero_X_inr (q : Fin d) : evalTauZero V d K (X (Sum.inr q)) = 0 := Slicing.powerSeriesSubstHom_X _ _ _

theorem tauInclusion_C (a : K) : tauInclusion V d K (C a) = C a := Slicing.powerSeriesSubstHom_C _ _ a

theorem tauInclusion_X (q : Fin d) : tauInclusion V d K (X q) = X (Sum.inr q) := Slicing.powerSeriesSubstHom_X _ _ _

theorem constantCoeff_evalTauZero (f : MvPowerSeries (V ⊕ Fin d) K) : constantCoeff (evalTauZero V d K f) = constantCoeff f :=
  constantCoeff_substHom _ f

theorem constantCoeff_tauInclusion (f : MvPowerSeries (Fin d) K) : constantCoeff (tauInclusion V d K f) = constantCoeff f :=
  constantCoeff_substHom _ f

theorem evalTauZero_tauInclusion (f : MvPowerSeries (Fin d) K) : evalTauZero V d K (tauInclusion V d K f) = C (constantCoeff f) := by
  let φ : MvPowerSeries (Fin d) K →ₐ[K] MvPowerSeries V K :=
    { (evalTauZero V d K).comp (tauInclusion V d K) with
      commutes' := fun a => by
        show evalTauZero V d K (tauInclusion V d K (C a)) = C a
        rw [tauInclusion_C, evalTauZero_C] }
  let ψ : MvPowerSeries (Fin d) K →ₐ[K] MvPowerSeries V K :=
    { (MvPowerSeries.C).comp (constantCoeff) with
      commutes' := fun a => by
        show C (constantCoeff (C a : MvPowerSeries (Fin d) K)) = C a
        rw [constantCoeff_C] }
  have h := Foliation.CodimOne.PowerSeries.algHom_ext_of_eq_on_X φ ψ (fun q => by
    show evalTauZero V d K (tauInclusion V d K (X q)) = C (constantCoeff (X q : MvPowerSeries (Fin d) K))
    rw [tauInclusion_X, evalTauZero_X_inr, constantCoeff_X, map_zero])
  exact congrArg (fun g => g f) h

end Subst

section Tay

variable {k : Type u} [Field k] [CharZero k] {κ : Type u} [Field κ] [Algebra k κ]
  {R : Type u} [CommRing R] [Algebra k R] [Algebra κ R] [IsScalarTower k κ R]
  {V : Type} [Fintype V] [DecidableEq V] (y : V → R)
  {d : ℕ} (tt : Fin d → κ) {K : Type u} [Field K] [Algebra κ K]

variable (k) in

structure IsTaylorMap (Ps : R →+* MvPowerSeries (V ⊕ Fin d) K) : Prop where
  map_y : ∀ v, Ps (y v) = X (Sum.inl v)
  map_transcendence : ∀ q, Ps (algebraMap κ R (tt q)) = C (algebraMap κ K (tt q)) + X (Sum.inr q)
  map_base : ∀ c : k, Ps (algebraMap k R c) = C (algebraMap κ K (algebraMap k κ c))
  evalTauZero_map : ∀ c : κ, evalTauZero V d K (Ps (algebraMap κ R c)) = C (algebraMap κ K c)

omit [CharZero k] in
theorem taylorOnTranscendenceSubfield_algebraMap (htt : AlgebraicIndependent k tt) (c : k) :
    taylorOnTranscendenceSubfield (K := K) k tt htt (algebraMap k (transcendenceSubfield k tt) c) =
      C (algebraMap κ K (algebraMap k κ c)) := by
  have e : htt.aevalEquivField.symm (algebraMap k (transcendenceSubfield k tt) c) =
      algebraMap (MvPolynomial (Fin d) k) (FractionRing (MvPolynomial (Fin d) k)) (MvPolynomial.C c) := by
    rw [AlgEquiv.commutes, IsScalarTower.algebraMap_apply k (MvPolynomial (Fin d) k)
      (FractionRing (MvPolynomial (Fin d) k)), MvPolynomial.algebraMap_eq]
  show taylorOnFractions (K := K) k tt htt (htt.aevalEquivField.symm _) = _
  rw [e, taylorOnFractions, IsLocalization.lift_eq]
  simp [taylorOnPolynomials]

theorem exists_isTaylorMap (hH : CodimOne.Local.Statement.IsHenselizationAtOrigin κ R y) (htt : AlgebraicIndependent k tt)
    [FiniteDimensional (transcendenceSubfield k tt) κ] : ∃ Ps : R →+* MvPowerSeries (V ⊕ Fin d) K, IsTaylorMap k y tt Ps := by
  classical
  obtain ⟨T, hTF, hTc⟩ := exists_taylorMap_residueField (K := K) k tt htt
  set Tσ : κ →+* MvPowerSeries (V ⊕ Fin d) K := (tauInclusion V d K).comp T with hTσ
  obtain ⟨hHL, hy, hspan, hUP⟩ := hH
  haveI : HenselianLocalRing (MvPowerSeries (V ⊕ Fin d) K) := Curves.Local.Derivations.mvPowerSeries_henselian _ _
  letI alg : Algebra κ (MvPowerSeries (V ⊕ Fin d) K) := Tσ.toAlgebra
  obtain ⟨ψ, hψ, -⟩ := @hUP (MvPowerSeries (V ⊕ Fin d) K) _ _ alg (fun v => X (Sum.inl v))
    (fun v => (mem_maximalIdeal_iff_constantCoeff_eq_zero _).2 (constantCoeff_X _))
  have hψc : ∀ c : κ, ψ (algebraMap κ R c) = Tσ c := fun c => ψ.commutes c
  refine ⟨ψ.toRingHom, hψ, fun q => ?_, fun c => ?_, fun c => ?_⟩
  · show ψ (algebraMap κ R (tt q)) = _
    rw [hψc, hTσ, RingHom.comp_apply]
    have := hTF ⟨tt q, transcendence_mem_transcendenceSubfield k tt q⟩
    simp only at this
    rw [this, taylorOnTranscendenceSubfield_tt, map_add, tauInclusion_C, tauInclusion_X]
  · show ψ (algebraMap k R c) = _
    rw [IsScalarTower.algebraMap_apply k κ R, hψc, hTσ, RingHom.comp_apply]
    have := hTF (algebraMap k (transcendenceSubfield k tt) c)
    rw [IntermediateField.coe_algebraMap_apply] at this
    rw [this, taylorOnTranscendenceSubfield_algebraMap, tauInclusion_C]
  · show evalTauZero V d K (ψ (algebraMap κ R c)) = _
    rw [hψc, hTσ, RingHom.comp_apply, evalTauZero_tauInclusion, hTc]

variable {y tt}

noncomputable def derivationExtension (Ps : R →+* MvPowerSeries (V ⊕ Fin d) K) (X : Derivation k R R) :
    Derivation K (MvPowerSeries (V ⊕ Fin d) K) (MvPowerSeries (V ⊕ Fin d) K) :=
  ∑ s, Sum.elim (fun v => Ps (X (y v))) (fun q => Ps (X (algebraMap κ R (tt q)))) s • MvPowerSeries.pderiv (R := K) s

variable {Ps : R →+* MvPowerSeries (V ⊕ Fin d) K}

omit [CharZero k] [IsScalarTower k κ R] in
theorem derivationExtension_X (X : Derivation k R R) (s : V ⊕ Fin d) :
    derivationExtension (y := y) (tt := tt) Ps X (MvPowerSeries.X s) =
      Sum.elim (fun v => Ps (X (y v))) (fun q => Ps (X (algebraMap κ R (tt q)))) s :=
  CodimOne.PowerSeries.sum_smul_pderiv_X _ s

omit [CharZero k] in
theorem constantCoeff_taylorMap_algebraMap (hP : IsTaylorMap k y tt Ps) (c : κ) : constantCoeff (Ps (algebraMap κ R c)) = algebraMap κ K c := by
  rw [← constantCoeff_evalTauZero, hP.evalTauZero_map, constantCoeff_C]

theorem derivation_C_eq_zero (D : Derivation K (MvPowerSeries (V ⊕ Fin d) K) (MvPowerSeries (V ⊕ Fin d) K)) (a : K) :
    D (C a) = 0 := by
  have : (C a : MvPowerSeries (V ⊕ Fin d) K) = algebraMap K _ a := rfl
  rw [this, Derivation.map_algebraMap]

theorem derivationExtension_apply_taylorMap (hH : CodimOne.Local.Statement.IsHenselizationAtOrigin κ R y) [FiniteDimensional (transcendenceSubfield k tt) κ] (hP : IsTaylorMap k y tt Ps)
    (X : Derivation k R R) (z : R) : derivationExtension (y := y) (tt := tt) Ps X (Ps z) = Ps (X z) := by
  classical
  haveI := (CodimOne.PowerSeries.mvPowerSeriesIsRegularLocal K (V ⊕ Fin d)).1
  set g : R → MvPowerSeries (V ⊕ Fin d) K := fun z => derivationExtension (y := y) (tt := tt) Ps X (Ps z) - Ps (X z) with hg
  have hadd : ∀ a b, g (a + b) = g a + g b := fun a b => by
    simp only [hg, map_add]; ring
  have hmul : ∀ a b, g (a * b) = Ps a * g b + Ps b * g a := fun a b => by
    simp only [hg, map_mul, Derivation.leibniz, smul_eq_mul, map_add]
    ring
  have hy0 : ∀ v, g (y v) = 0 := fun v => by
    simp only [hg, hP.map_y, derivationExtension_X, Sum.elim_inl, sub_self]
  have hκ : ∀ c : κ, g (algebraMap κ R c) = 0 := by
    refine derivation_eq_zero_of_finite_over_transcendence (k := k) tt (Ps.comp (algebraMap κ R)) (constantCoeff) (fun x hx => ?_) ?_
      (fun c => g (algebraMap κ R c)) (fun a b => by rw [map_add]; exact hadd _ _)
      (fun a b => by rw [map_mul]; exact hmul _ _) (fun c => ?_) (fun q => ?_)
    · rw [isUnit_iff_constantCoeff]; exact isUnit_iff_ne_zero.2 hx
    · intro a b hab
      simp only [RingHom.comp_apply, constantCoeff_taylorMap_algebraMap hP] at hab
      exact (algebraMap κ K).injective hab
    · show g (algebraMap κ R (algebraMap k κ c)) = 0
      rw [← IsScalarTower.algebraMap_apply]
      simp only [hg, hP.map_base, derivation_C_eq_zero, Derivation.map_algebraMap, map_zero, sub_self]
    · show g (algebraMap κ R (tt q)) = 0
      simp only [hg, hP.map_transcendence, map_add, derivation_C_eq_zero, derivationExtension_X, Sum.elim_inr, zero_add, sub_self]
  have h0 := derivation_eq_zero_of_isHenselizationAtOrigin hH Ps (fun v => by rw [hP.map_y]; exact (mem_maximalIdeal_iff_constantCoeff_eq_zero _).2 (constantCoeff_X _)) g hadd
    hmul hκ hy0 z
  exact sub_eq_zero.1 h0

theorem derivation_ext_on_taylorMap_range (hP : IsTaylorMap k y tt Ps)
    (D E : Derivation K (MvPowerSeries (V ⊕ Fin d) K) (MvPowerSeries (V ⊕ Fin d) K))
    (h : ∀ z, D (Ps z) = E (Ps z)) : D = E := by
  have h0 := CodimOne.PowerSeries.derivation_eq_zero_of_X (D - E) (fun s => by
    rcases s with v | q
    · rw [Derivation.sub_apply, ← hP.map_y, h, sub_self]
    · have e : (X (Sum.inr q) : MvPowerSeries (V ⊕ Fin d) K) =
          Ps (algebraMap κ R (tt q)) - C (algebraMap κ K (tt q)) := by rw [hP.map_transcendence]; ring
      rw [Derivation.sub_apply, e, map_sub, map_sub, derivation_C_eq_zero, derivation_C_eq_zero, h, sub_self])
  exact sub_eq_zero.1 h0

theorem taylorMap_injective_and_faithful (hH : CodimOne.Local.Statement.IsHenselizationAtOrigin κ R y) (hP : IsTaylorMap k y tt Ps) :
    Function.Injective Ps ∧ ∀ (z : R) (w : V), Ps z ∈ Ideal.span {(X (Sum.inl w) : MvPowerSeries (V ⊕ Fin d) K)} →
      z ∈ Ideal.span {y w} := by
  classical
  have : CharZero κ := charZero_of_injective_algebraMap (algebraMap k κ).injective
  have hH' := hH
  obtain ⟨hHL, hy, hspan, hUP⟩ := hH'
  haveI : HenselianLocalRing (MvPowerSeries V κ) := Curves.Local.Derivations.mvPowerSeries_henselian _ _
  haveI : HenselianLocalRing (MvPowerSeries V K) := Curves.Local.Derivations.mvPowerSeries_henselian _ _
  obtain ⟨cmp, hcmp, -⟩ := hUP (MvPowerSeries V κ) (fun v => X v) (fun v => (mem_maximalIdeal_iff_constantCoeff_eq_zero _).2 (constantCoeff_X _))
  obtain ⟨φ, -, -⟩ := hUP κ (fun _ => (0 : κ)) (fun _ => Ideal.zero_mem _)

  let ψ1 : R →ₐ[κ] MvPowerSeries V K :=
    { (evalTauZero V d K).comp Ps with
      commutes' := fun c => by
        show evalTauZero V d K (Ps (algebraMap κ R c)) = _
        rw [hP.evalTauZero_map, MvPowerSeries.algebraMap_apply] }
  let ψ2 : R →ₐ[κ] MvPowerSeries V K :=
    { (MvPowerSeries.map (algebraMap κ K)).comp cmp.toRingHom with
      commutes' := fun c => by
        show MvPowerSeries.map (algebraMap κ K) (cmp (algebraMap κ R c)) = _
        rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply, map_C]
        rfl }
  obtain ⟨ψ0, -, huniq⟩ := hUP (MvPowerSeries V K) (fun v => X v)
    (fun v => (mem_maximalIdeal_iff_constantCoeff_eq_zero _).2 (constantCoeff_X _))
  have h1 : ψ1 = ψ0 := huniq ψ1 (fun v => by
    show evalTauZero V d K (Ps (y v)) = X v
    rw [hP.map_y, evalTauZero_X_inl])
  have h2 : ψ2 = ψ0 := huniq ψ2 (fun v => by
    show MvPowerSeries.map (algebraMap κ K) (cmp (y v)) = X v
    rw [hcmp, map_X])
  have hpi : ∀ z, evalTauZero V d K (Ps z) = MvPowerSeries.map (algebraMap κ K) (cmp z) := fun z => by
    have := congrArg (fun g : R →ₐ[κ] MvPowerSeries V K => g z) (h1.trans h2.symm)
    exact this
  have hcoeff : ∀ (f : MvPowerSeries V κ) (n : V →₀ ℕ),
      coeff n (MvPowerSeries.map (algebraMap κ K) f) = 0 → coeff n f = 0 := fun f n h => by
    rw [coeff_map] at h
    exact (map_eq_zero_iff _ (algebraMap κ K).injective).1 h
  have hcinj := CodimOne.Local.completionMap_injective_of_isHenselizationAtOrigin y hH cmp hcmp
  refine ⟨(injective_iff_map_eq_zero Ps).2 fun z hz => ?_, fun z w hz => ?_⟩
  · apply hcinj
    rw [map_zero]
    ext n
    have h0 : MvPowerSeries.map (algebraMap κ K) (cmp z) = 0 := by rw [← hpi, hz, map_zero]
    rw [map_zero]
    exact hcoeff _ n (by rw [h0, map_zero])
  · have : IsLocalRing R := inferInstance
    haveI : IsNoetherianRing R := CodimOne.Local.isNoetherianRing_of_isHenselizationAtOrigin y hH
    obtain ⟨h, hh⟩ := Ideal.mem_span_singleton'.1 hz
    have hdiv : X w ∣ MvPowerSeries.map (algebraMap κ K) (cmp z) := by
      rw [← hpi, ← hh, map_mul, evalTauZero_X_inl]
      exact Dvd.intro_left _ rfl
    have hdiv' : X w ∣ cmp z := by
      rw [X_dvd_iff] at hdiv ⊢
      exact fun m hm => hcoeff _ m (hdiv m hm)
    have hzc : cmp z ∈ Ideal.span {(X w : MvPowerSeries V κ)} := Ideal.mem_span_singleton.2 hdiv'
    apply CodimOne.Local.mem_of_forall_mem_sup_maximalIdeal_pow _ _ z
    · intro n
      exact CodimOne.Local.mem_sup_maximalIdeal_pow_of_completionMap_mem φ hy hspan cmp hcmp w z hzc n
    · rw [Ideal.span_le, Set.singleton_subset_iff]; exact hy w

end Tay

end Foliation.AllRanks.Local.TerminalCase
