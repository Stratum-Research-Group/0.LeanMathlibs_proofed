import Desingularization.MathlibCompat.PolynomialCoefficients
import Foliation.CodimOne.Local.AlgebraicClosureInPowerSeries
import Foliation.CodimOne.Local.TranscendenceDegreeInjectivity
import Foliation.CodimOne.Local.PowerSeriesCoefficientSubstitution
import Foliation.CodimOne.Local.AlgebraicPowerSeriesHenselization
import Foliation.CodimOne.Local.HenselianQuotientFieldLifts
import Foliation.CodimOne.Local.NewtonLemmaMvPowerSeries
import Foliation.CodimOne.PowerSeries.FormalInverseFunction

set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false

universe u

namespace Foliation.CodimOne.Local

open IsLocalRing

theorem isAlgebraic_of_larger_coefficient_subring {B₁ B₂ T : Type*} [CommRing B₁] [CommRing B₂] [CommRing T] [Algebra B₁ T]
    [Algebra B₂ T] (φ : B₁ →+* B₂) (hφ : Function.Injective φ)
    (hc : (algebraMap B₂ T).comp φ = algebraMap B₁ T) {x : T} (hx : IsAlgebraic B₁ x) : IsAlgebraic B₂ x := by
  obtain ⟨Q, hQ0, hQ⟩ := hx
  refine ⟨Q.map φ, (Polynomial.map_ne_zero_iff hφ).2 hQ0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hc, ← Polynomial.aeval_def, hQ]

theorem mvPowerSeries_mem_maximalIdeal_iff {V κ : Type*} [Field κ] [Finite V] (g : MvPowerSeries V κ) :
    g ∈ powerSeriesMaximalIdeal V κ ↔ MvPowerSeries.constantCoeff g = 0 := by
  haveI := Curves.Local.Derivations.mvPowerSeries_henselian V κ
  rw [show powerSeriesMaximalIdeal V κ = maximalIdeal (MvPowerSeries V κ) from Curves.Local.Derivations.mvPowerSeries_maximalIdeal_eq_span_X.symm]
  constructor
  · exact mvPowerSeries_constantCoeff_eq_zero_of_mem_maximalIdeal
  · intro h
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have := hu.map MvPowerSeries.constantCoeff
    rw [h] at this
    exact not_isUnit_zero this

theorem mvPowerSeries_C_eq_algebraMap {V κ : Type*} [Field κ] (c : κ) :
    (MvPowerSeries.C c : MvPowerSeries V κ) = algebraMap κ (MvPowerSeries V κ) c := by
  rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]

theorem isAlgebraic_range_of_polynomial_relation {k R T : Type*} [Field k] [CommRing R] [CommRing T] [Algebra k R] [Algebra k T]
    (f : R →ₐ[k] T) {x : T} (P : Polynomial R) (hP : P.map (f : R →+* T) ≠ 0)
    (hx : (P.map (f : R →+* T)).eval x = 0) : IsAlgebraic f.range x := by
  refine ⟨P.map (f.rangeRestrict : R →+* f.range), ?_, ?_⟩
  · intro h; apply hP
    have := congrArg (Polynomial.map (f.range.val : f.range →+* T)) h
    rw [Polynomial.map_map, Polynomial.map_zero] at this
    exact this
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have : (algebraMap f.range T).comp (f.rangeRestrict : R →+* f.range) = (f : R →+* T) := rfl
    rw [this, ← Polynomial.eval_map]
    exact hx

set_option maxHeartbeats 1500000 in
theorem algebraicPowerSeriesChart_of_trdeg_eq (hN : ExternalFacts.AlgebraicPowerSeriesIsHenselization.{u}) : AlgebraicClosureInPowerSeriesIsHenselization.{u} := by
  intro k κ R _ _ _ _ _ _ _ V _ d f z t htr hz hspan hind hfin hzalg htalg
  classical
  haveI hPS : HenselianLocalRing (MvPowerSeries V κ) := Curves.Local.Derivations.mvPowerSeries_henselian V κ
  have hmPS : powerSeriesMaximalIdeal V κ = maximalIdeal (MvPowerSeries V κ) := Curves.Local.Derivations.mvPowerSeries_maximalIdeal_eq_span_X.symm
  set tb : Fin d → κ := fun j => MvPowerSeries.constantCoeff (t j) with htb

  let Cκ : κ →ₐ[k] MvPowerSeries V κ := IsScalarTower.toAlgHom k κ (MvPowerSeries V κ)
  let π : κ →ₐ[k] MvPowerSeries V κ ⧸ maximalIdeal (MvPowerSeries V κ) :=
    (Ideal.Quotient.mkₐ k _).comp Cκ
  have hτ : ∀ j, Ideal.Quotient.mk (maximalIdeal (MvPowerSeries V κ)) (t j) = π (tb j) := by
    intro j
    show _ = Ideal.Quotient.mk _ (algebraMap κ (MvPowerSeries V κ) (tb j))
    rw [Ideal.Quotient.eq, ← hmPS, mvPowerSeries_mem_maximalIdeal_iff, map_sub, MvPowerSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, MvPowerSeries.constantCoeff_C, sub_self]
  obtain ⟨σ, hσt, hσπ⟩ := exists_algHom_of_finite_extension_to_henselian_quotient tb hind _ le_rfl π t hτ
  have hσcc : ∀ c, MvPowerSeries.constantCoeff (σ c) = c := by
    intro c
    have h1 := hσπ c
    have h2 : σ c - MvPowerSeries.C c ∈ powerSeriesMaximalIdeal V κ := by
      rw [hmPS, ← Ideal.Quotient.eq]; exact h1
    rw [mvPowerSeries_mem_maximalIdeal_iff, map_sub, MvPowerSeries.constantCoeff_C, sub_eq_zero] at h2
    exact h2

  have hcoord : PowerSeries.IsFormalCoordinateSystem z := by
    show Ideal.span (Set.range z) = maximalIdeal (MvPowerSeries V κ)
    rw [hspan, hmPS]
  obtain ⟨e, -, heX⟩ := PowerSeries.coordSubstIsAutomorphism κ V z hcoord
  have he_cc : ∀ g, MvPowerSeries.constantCoeff (e g) = MvPowerSeries.constantCoeff g := by
    intro g
    have hg : g - MvPowerSeries.C (MvPowerSeries.constantCoeff g) ∈ maximalIdeal (MvPowerSeries V κ) := by
      rw [← hmPS, mvPowerSeries_mem_maximalIdeal_iff]; simp
    have h1 : e (g - MvPowerSeries.C (MvPowerSeries.constantCoeff g)) ∈ maximalIdeal (MvPowerSeries V κ) := by
      rw [mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      exact (mem_maximalIdeal _).1 hg (by simpa using hu.map e.symm)
    rw [← hmPS, mvPowerSeries_mem_maximalIdeal_iff, map_sub] at h1
    have h2 : e (MvPowerSeries.C (MvPowerSeries.constantCoeff g)) = MvPowerSeries.C (MvPowerSeries.constantCoeff g) := by
      rw [mvPowerSeries_C_eq_algebraMap, AlgEquiv.commutes]
    rw [h2, map_sub, MvPowerSeries.constantCoeff_C, sub_eq_zero] at h1
    exact h1
  have hemax : ∀ g ∈ powerSeriesMaximalIdeal V κ, e g ∈ powerSeriesMaximalIdeal V κ := by
    intro g hg; rw [mvPowerSeries_mem_maximalIdeal_iff] at hg ⊢; rw [he_cc]; exact hg
  have hepow : ∀ (N : ℕ) g, g ∈ powerSeriesMaximalIdeal V κ ^ N → e g ∈ powerSeriesMaximalIdeal V κ ^ N := by
    intro N g hg
    have h1 := Ideal.mem_map_of_mem (e : MvPowerSeries V κ →+* MvPowerSeries V κ) hg
    rw [Ideal.map_pow] at h1
    exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 (fun x hx => Ideal.mem_comap.2 (hemax x hx))) N h1
  let σ' : κ →+* MvPowerSeries V κ :=
    (e.symm : MvPowerSeries V κ →+* MvPowerSeries V κ).comp (σ : κ →+* MvPowerSeries V κ)
  have hσ'cc : ∀ c, MvPowerSeries.constantCoeff (σ' c) = c := by
    intro c
    have := he_cc (e.symm (σ c))
    rw [AlgEquiv.apply_symm_apply] at this
    show MvPowerSeries.constantCoeff (e.symm (σ c)) = c
    rw [← this, hσcc]
  let Ψ : MvPowerSeries V κ ≃+* MvPowerSeries V κ :=
    (RingEquiv.ofBijective (coeffSubstHom σ') ⟨coeffSubstHom_injective σ' hσ'cc, coeffSubstHom_surjective σ' hσ'cc⟩).trans
      e.toRingEquiv
  have hΨ : ∀ g, Ψ g = e (coeffSubstHom σ' g) := fun g => rfl
  have hΨC : ∀ c, Ψ (MvPowerSeries.C c) = σ c := by
    intro c; rw [hΨ, coeffSubstHom_C]; show e (e.symm (σ c)) = σ c; simp
  have hΨX : ∀ v, Ψ (MvPowerSeries.X v) = z v := by intro v; rw [hΨ, coeffSubstHom_X, heX]
  have hΨk : ∀ a : k, Ψ (algebraMap k (MvPowerSeries V κ) a) = algebraMap k (MvPowerSeries V κ) a := by
    intro a
    conv_lhs => rw [MvPowerSeries.algebraMap_apply]
    rw [hΨC, σ.commutes]
  have hΨpoly : ∀ P : MvPolynomial V κ,
      Ψ (P : MvPowerSeries V κ) = MvPolynomial.eval₂ (σ : κ →+* MvPowerSeries V κ) z P := by
    intro P
    rw [hΨ, coeffSubstHom_coe_mvPolynomial]
    have : (e : MvPowerSeries V κ →+* MvPowerSeries V κ).comp
        (MvPolynomial.eval₂Hom σ' (fun v => MvPowerSeries.X v)) =
        MvPolynomial.eval₂Hom (σ : κ →+* MvPowerSeries V κ) z := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [σ']
      · intro v; simp [heX]
    exact congrArg (fun φ : MvPolynomial V κ →+* MvPowerSeries V κ => φ P) this
  have hΨpow : ∀ (N : ℕ) g, g ∈ powerSeriesMaximalIdeal V κ ^ N → Ψ g ∈ powerSeriesMaximalIdeal V κ ^ N := by
    intro N g hg
    rw [hΨ]
    exact hepow N _ (coeffSubstHom_mem_varsIdeal_pow σ' N hg)
  clear_value Ψ
  obtain ⟨Ψk, hΨkapp⟩ : ∃ Ψk : MvPowerSeries V κ ≃ₐ[k] MvPowerSeries V κ, ∀ g, Ψk g = Ψ g :=
    ⟨AlgEquiv.ofRingEquiv (f := Ψ) hΨk, fun g => rfl⟩

  set S : Subalgebra k (MvPowerSeries V κ) := Algebra.adjoin k (Set.range t ∪ Set.range z) with hSdef
  let A' : Subalgebra S (MvPowerSeries V κ) := Subalgebra.algebraicClosure S (MvPowerSeries V κ)
  letI : CommRing A' := A'.toCommRing
  let aSA : Algebra S A' := A'.algebra
  let aAP : Algebra A' (MvPowerSeries V κ) := A'.toAlgebra
  let aSP : Algebra S (MvPowerSeries V κ) := S.toAlgebra
  letI : Algebra S A' := aSA
  letI : Algebra A' (MvPowerSeries V κ) := aAP
  letI : @IsScalarTower S A' (MvPowerSeries V κ) aSA.toSMul aAP.toSMul aSP.toSMul :=
    @IsScalarTower.of_algebraMap_eq S A' (MvPowerSeries V κ) S.toCommSemiring A'.toCommSemiring
      inferInstance aSA aAP aSP (fun _ => rfl)
  letI : Algebra.IsAlgebraic S A' := ⟨fun a => by
    exact (isAlgebraic_algHom_iff A'.val Subtype.val_injective).1 a.2⟩
  let R' : Subalgebra k (MvPowerSeries V κ) := A'.restrictScalars k
  have hR'mem : ∀ g, g ∈ R' ↔ IsAlgebraic S g := fun g => Iff.rfl
  have hSR' : ∀ s ∈ S, s ∈ R' := fun s hs => isAlgebraic_algebraMap (⟨s, hs⟩ : S)
  have hzS : ∀ v, z v ∈ S := fun v => Algebra.subset_adjoin (Or.inr ⟨v, rfl⟩)
  have htS : ∀ j, t j ∈ S := fun j => Algebra.subset_adjoin (Or.inl ⟨j, rfl⟩)

  let G : Fin d ⊕ V → MvPowerSeries V κ := Sum.elim (fun j => MvPowerSeries.C (tb j)) MvPowerSeries.X
  have hG : AlgebraicIndependent k G := by
    rw [algebraicIndependent_iff_injective_aeval]
    let φ : MvPolynomial (Fin d ⊕ V) k →ₐ[k] MvPolynomial V κ :=
      MvPolynomial.aeval (Sum.elim (fun j => MvPolynomial.C (tb j)) MvPolynomial.X)
    have hcoe : (MvPolynomial.aeval G : MvPolynomial (Fin d ⊕ V) k →ₐ[k] MvPowerSeries V κ) =
        ((MvPolynomial.coeToMvPowerSeries.algHom κ).restrictScalars k).comp φ := by
      apply MvPolynomial.algHom_ext; rintro (j | v) <;> simp [G, φ, mvPowerSeries_C_eq_algebraMap]
    let ψ1 : MvPolynomial (Fin d ⊕ V) k ≃ₐ[k] MvPolynomial (V ⊕ Fin d) k :=
      MvPolynomial.renameEquiv k (Equiv.sumComm _ _)
    let ψ2 : MvPolynomial (V ⊕ Fin d) k ≃ₐ[k] MvPolynomial V (MvPolynomial (Fin d) k) :=
      MvPolynomial.sumAlgEquiv k V (Fin d)
    let ψ3 : MvPolynomial V (MvPolynomial (Fin d) k) →ₐ[k] MvPolynomial V κ :=
      MvPolynomial.mapAlgHom (MvPolynomial.aeval tb)
    have hφ : φ = ψ3.comp (ψ2.toAlgHom.comp ψ1.toAlgHom) := by
      apply MvPolynomial.algHom_ext; rintro (j | v) <;> simp [φ, ψ1, ψ2, ψ3]
    have hφinj : Function.Injective φ := by
      rw [hφ]
      refine (MvPolynomial.map_injective _ (algebraicIndependent_iff_injective_aeval.1 hind)).comp ?_
      exact ψ2.injective.comp ψ1.injective
    rw [hcoe]
    intro a b hab
    apply hφinj
    exact MvPolynomial.coe_injective V κ hab
  have hFeq : Sum.elim t z = Ψk ∘ G := by
    funext i
    rcases i with j | v
    · show t j = Ψk (MvPowerSeries.C (tb j)); rw [hΨkapp, hΨC, hσt]
    · show z v = Ψk (MvPowerSeries.X v); rw [hΨkapp, hΨX]
  have hFind : AlgebraicIndependent k (Sum.elim t z) := by
    rw [hFeq]
    exact hG.map' (f := (Ψk : MvPowerSeries V κ →ₐ[k] MvPowerSeries V κ)) Ψk.injective

  have halgF : ∀ i, IsAlgebraic f.range (Sum.elim t z i) := by
    rintro (j | v)
    · obtain ⟨P, hP, hPx⟩ := htalg j; exact isAlgebraic_range_of_polynomial_relation f P hP hPx
    · obtain ⟨P, hP, hPx⟩ := hzalg v; exact isAlgebraic_range_of_polynomial_relation f P hP hPx
  obtain ⟨hfinj, hfalg⟩ := injective_of_trdeg_eq htr f (ι := ULift.{u} (Fin d ⊕ V))
    (by simp [add_comm]) (Sum.elim t z ∘ ULift.down)
    (hFind.comp _ ULift.down_injective) (fun i => halgF i.down)
  have hadjF : Algebra.adjoin k (Set.range (Sum.elim t z ∘ ULift.down.{u})) = S := by
    rw [ULift.down_surjective.range_comp, Set.Sum.elim_range]
  have hfR' : ∀ x, f x ∈ R' := by
    intro x
    apply (hR'mem _).2
    exact (congrArg (fun A : Subalgebra k (MvPowerSeries V κ) => IsAlgebraic A (f x)) hadjF).mp (hfalg x)
  have htind : AlgebraicIndependent k t := hFind.comp Sum.inl Sum.inl_injective

  have hσS : ∀ c, σ c ∈ R' := by
    intro c
    haveI := hfin
    set K0 := IntermediateField.adjoin k (Set.range tb) with hK0
    have hint : IsIntegral K0 c := Algebra.IsIntegral.isIntegral c
    set p := minpoly K0 c with hp
    let ee := hind.aevalEquivField
    let p' : Polynomial (FractionRing (MvPolynomial (Fin d) k)) := p.map ee.symm.toAlgHom.toRingHom
    obtain ⟨b, hbM, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors (MvPolynomial (Fin d) k)) p'
    set q := IsLocalization.integerNormalization (nonZeroDivisors (MvPolynomial (Fin d) k)) p' with hq
    have hp'0 : p' ≠ 0 := (Polynomial.map_ne_zero_iff ee.symm.injective).2 (minpoly.ne_zero hint)
    have hq0 : q ≠ 0 := fun h => hp'0
      ((IsLocalization.integerNormalization_eq_zero_iff le_rfl p').1 h)
    have haev : ((MvPolynomial.aeval tb : MvPolynomial (Fin d) k →ₐ[k] κ) : MvPolynomial (Fin d) k →+* κ) =
        ((algebraMap K0 κ).comp ee.toAlgHom.toRingHom).comp
          (algebraMap (MvPolynomial (Fin d) k) (FractionRing (MvPolynomial (Fin d) k))) := by
      refine RingHom.ext (fun P => ?_)
      exact (hind.aevalEquivField_algebraMap_apply_coe P).symm
    have hqc : (q.map ((MvPolynomial.aeval tb : MvPolynomial (Fin d) k →ₐ[k] κ) : MvPolynomial (Fin d) k →+* κ)).eval c = 0 := by
      rw [haev, ← Polynomial.map_map, ← Polynomial.map_map, hb, Algebra.smul_def, Polynomial.map_mul,
        Polynomial.map_mul, Polynomial.eval_mul]
      have hpp : (p'.map ee.toAlgHom.toRingHom) = p := by
        show (p.map ee.symm.toAlgHom.toRingHom).map ee.toAlgHom.toRingHom = p
        rw [Polynomial.map_map]
        have h1 : ee.toAlgHom.toRingHom.comp ee.symm.toAlgHom.toRingHom = RingHom.id K0 :=
          RingHom.ext fun x => ee.apply_symm_apply x
        rw [h1, Polynomial.map_id]
      have : ((p'.map ee.toAlgHom.toRingHom).map (algebraMap K0 κ)).eval c = 0 := by
        rw [hpp, Polynomial.eval_map, ← Polynomial.aeval_def, hp, minpoly.aeval]
      rw [this, mul_zero]

    have hσa : (σ : κ →+* MvPowerSeries V κ).comp ((MvPolynomial.aeval tb : MvPolynomial (Fin d) k →ₐ[k] κ) : MvPolynomial (Fin d) k →+* κ) =
        ((MvPolynomial.aeval t : MvPolynomial (Fin d) k →ₐ[k] MvPowerSeries V κ) : MvPolynomial (Fin d) k →+* MvPowerSeries V κ) := by
      have : σ.comp (MvPolynomial.aeval tb) = MvPolynomial.aeval t := by
        apply MvPolynomial.algHom_ext; intro j; simp [hσt]
      exact congrArg AlgHom.toRingHom this
    have hmemS : ∀ P : MvPolynomial (Fin d) k, MvPolynomial.aeval t P ∈ S := by
      intro P
      have : MvPolynomial.aeval t P ∈ Algebra.adjoin k (Set.range t) := by
        rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩
      exact Algebra.adjoin_mono Set.subset_union_left this
    let ρS : MvPolynomial (Fin d) k →+* S :=
      RingHom.codRestrict ((MvPolynomial.aeval t : MvPolynomial (Fin d) k →ₐ[k] MvPowerSeries V κ) : MvPolynomial (Fin d) k →+* MvPowerSeries V κ) S hmemS
    have hρSinj : Function.Injective ρS := by
      intro a b h
      apply algebraicIndependent_iff_injective_aeval.1 htind
      exact congrArg Subtype.val h
    rw [hR'mem]
    refine ⟨q.map ρS, (Polynomial.map_ne_zero_iff hρSinj).2 hq0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hc : (algebraMap S (MvPowerSeries V κ)).comp ρS = (σ : κ →+* MvPowerSeries V κ).comp
        ((MvPolynomial.aeval tb : MvPolynomial (Fin d) k →ₐ[k] κ) : MvPolynomial (Fin d) k →+* κ) := by
      rw [hσa]; rfl
    rw [hc]
    calc Polynomial.eval₂ ((σ : κ →+* MvPowerSeries V κ).comp _) (σ c) q
        = (σ : κ →+* MvPowerSeries V κ) (Polynomial.eval₂ ((MvPolynomial.aeval tb : MvPolynomial (Fin d) k →ₐ[k] κ) : MvPolynomial (Fin d) k →+* κ) c q) :=
          (Polynomial.hom_eval₂ q _ _ c).symm
      _ = 0 := by rw [← Polynomial.eval_map, hqc, map_zero]

  have hPR' : ∀ P : MvPolynomial V κ, MvPolynomial.eval₂ (σ : κ →+* MvPowerSeries V κ) z P ∈ R' := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.eval₂_C]; exact hσS c
    | add p q hp hq => rw [MvPolynomial.eval₂_add]; exact R'.add_mem hp hq
    | mul_X p v hp => rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]; exact R'.mul_mem hp (hSR' _ (hzS v))
  have hΨksymm : ∀ g, Ψk.symm g = Ψ.symm g := fun g =>
    Ψ.injective (by rw [← hΨkapp, AlgEquiv.apply_symm_apply, RingEquiv.apply_symm_apply])
  have hA0toR' : ∀ h, h ∈ algebraicPowerSeriesSubalgebra κ V → Ψ h ∈ R' := by
    intro h hh
    obtain ⟨Q, hQ0, hQ⟩ := hh
    let ρ1 : MvPolynomial V κ →+* A' :=
      RingHom.codRestrict (MvPolynomial.eval₂Hom (σ : κ →+* MvPowerSeries V κ) z) A' hPR'
    have hρ1 : ∀ P, (ρ1 P : MvPowerSeries V κ) = Ψ (P : MvPowerSeries V κ) := fun P => (hΨpoly P).symm
    have hρ1inj : Function.Injective ρ1 := by
      intro a b hab
      have := congrArg Subtype.val hab
      rw [hρ1, hρ1] at this
      exact MvPolynomial.coe_injective V κ (Ψ.injective this)
    have halgA' : IsAlgebraic A' (Ψ h) := by
      refine ⟨Q.map ρ1, (Polynomial.map_ne_zero_iff hρ1inj).2 hQ0, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hc : (algebraMap A' (MvPowerSeries V κ)).comp ρ1 = (Ψ : MvPowerSeries V κ →+* MvPowerSeries V κ).comp
          (algebraMap (MvPolynomial V κ) (MvPowerSeries V κ)) := by
        refine RingHom.ext (fun P => ?_); exact hρ1 P
      rw [hc]
      calc Polynomial.eval₂ ((Ψ : MvPowerSeries V κ →+* MvPowerSeries V κ).comp
            (algebraMap (MvPolynomial V κ) (MvPowerSeries V κ))) (Ψ h) Q
          = (Ψ : MvPowerSeries V κ →+* MvPowerSeries V κ)
              (Polynomial.eval₂ (algebraMap (MvPolynomial V κ) (MvPowerSeries V κ)) h Q) :=
            (Polynomial.hom_eval₂ Q _ _ h).symm
        _ = 0 := by rw [← Polynomial.aeval_def, hQ, map_zero]
    exact halgA'.restrictScalars S
  have hR'toA0 : ∀ h, Ψ h ∈ R' → h ∈ algebraicPowerSeriesSubalgebra κ V := by
    intro h hh
    obtain ⟨Q, hQ0, hQ⟩ := (hR'mem _).1 hh
    let coeK : MvPolynomial V κ →ₐ[k] MvPowerSeries V κ :=
      (MvPolynomial.coeToMvPowerSeries.algHom κ).restrictScalars k
    have hcoeK : ∀ P, coeK P = (P : MvPowerSeries V κ) := fun P => rfl
    have hsub : ∀ s ∈ S, Ψk.symm s ∈ coeK.range := by
      intro s hs
      induction hs using Algebra.adjoin_induction with
      | mem x hx =>
        rcases hx with ⟨j, rfl⟩ | ⟨v, rfl⟩
        · refine ⟨MvPolynomial.C (tb j), ?_⟩
          apply Ψk.injective
          rw [AlgEquiv.apply_symm_apply, hΨkapp]
          show Ψ ((MvPolynomial.C (tb j) : MvPolynomial V κ) : MvPowerSeries V κ) = t j
          rw [MvPolynomial.coe_C, hΨC, hσt]
        · refine ⟨MvPolynomial.X v, ?_⟩
          apply Ψk.injective
          rw [AlgEquiv.apply_symm_apply, hΨkapp]
          show Ψ ((MvPolynomial.X v : MvPolynomial V κ) : MvPowerSeries V κ) = z v
          rw [MvPolynomial.coe_X, hΨX]
      | algebraMap a =>
        refine ⟨algebraMap k _ a, ?_⟩
        show coeK (algebraMap k _ a) = Ψk.symm (algebraMap k _ a)
        rw [AlgHom.commutes, AlgEquiv.commutes]
      | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
      | mul x y _ _ hx hy => rw [map_mul]; exact Subalgebra.mul_mem _ hx hy
    let eC : MvPolynomial V κ ≃ₐ[k] coeK.range := AlgEquiv.ofInjective coeK (MvPolynomial.coe_injective V κ)
    let ρ2 : S →+* MvPolynomial V κ := (eC.symm : coeK.range →+* MvPolynomial V κ).comp
      (RingHom.codRestrict ((Ψk.symm : MvPowerSeries V κ →+* MvPowerSeries V κ).comp (S.val : S →+* MvPowerSeries V κ))
        coeK.range (fun s => hsub s s.2))
    have hρ2 : ∀ s : S, ((ρ2 s : MvPolynomial V κ) : MvPowerSeries V κ) = Ψ.symm s := by
      intro s
      rw [← hΨksymm, ← hcoeK]
      have := eC.apply_symm_apply (⟨Ψk.symm s, hsub s s.2⟩ : coeK.range)
      exact congrArg Subtype.val this
    have hρ2inj : Function.Injective ρ2 := by
      intro a b hab
      have h1 := congrArg (fun P : MvPolynomial V κ => (P : MvPowerSeries V κ)) hab
      simp only [hρ2] at h1
      exact Subtype.ext (Ψ.symm.injective h1)
    refine ⟨Q.map ρ2, (Polynomial.map_ne_zero_iff hρ2inj).2 hQ0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hc : (algebraMap (MvPolynomial V κ) (MvPowerSeries V κ)).comp ρ2 =
        (Ψ.symm : MvPowerSeries V κ →+* MvPowerSeries V κ).comp (algebraMap S (MvPowerSeries V κ)) := by
      refine RingHom.ext (fun s => ?_); exact hρ2 s
    rw [hc]
    have hh' : h = Ψ.symm (Ψ h) := (RingEquiv.symm_apply_apply Ψ h).symm
    conv_lhs => rw [hh']
    calc Polynomial.eval₂ ((Ψ.symm : MvPowerSeries V κ →+* MvPowerSeries V κ).comp (algebraMap S (MvPowerSeries V κ)))
          (Ψ.symm (Ψ h)) Q
        = (Ψ.symm : MvPowerSeries V κ →+* MvPowerSeries V κ)
            (Polynomial.eval₂ (algebraMap S (MvPowerSeries V κ)) (Ψ h) Q) :=
          (Polynomial.hom_eval₂ Q _ _ (Ψ h)).symm
      _ = 0 := by rw [← Polynomial.aeval_def, hQ, map_zero]

  haveI : CharZero κ := charZero_of_injective_algebraMap (algebraMap k κ).injective
  obtain ⟨hX0, hH0⟩ := algebraicPowerSeriesSubalgebra_isHenselizationAtOrigin hN κ V
  let A0k : Subalgebra k (MvPowerSeries V κ) := (algebraicPowerSeriesSubalgebra κ V).restrictScalars k
  have hmapEq : A0k.map (Ψk : MvPowerSeries V κ →ₐ[k] MvPowerSeries V κ) = R' := by
    ext g
    rw [Subalgebra.mem_map]
    constructor
    · rintro ⟨h, hh, rfl⟩
      show Ψk h ∈ R'
      rw [hΨkapp]; exact hA0toR' h hh
    · intro hg
      refine ⟨Ψ.symm g, hR'toA0 _ (by rw [RingEquiv.apply_symm_apply]; exact hg), ?_⟩
      show Ψk (Ψ.symm g) = g
      rw [hΨkapp, RingEquiv.apply_symm_apply]
  let e1 := Subalgebra.equivMapOfInjective A0k (Ψk : MvPowerSeries V κ →ₐ[k] MvPowerSeries V κ) Ψk.injective
  let e2 := Subalgebra.equivOfEq _ _ hmapEq
  let e12 : algebraicPowerSeriesSubalgebra κ V ≃+* R' := (e1.trans e2).toRingEquiv
  have he12 : ∀ x : algebraicPowerSeriesSubalgebra κ V, ((e12 x : R') : MvPowerSeries V κ) = Ψ x := fun x => hΨkapp x
  letI algR' : Algebra κ R' := (RingHom.codRestrict (σ : κ →+* MvPowerSeries V κ) R' hσS).toAlgebra
  have halgR' : ∀ c, ((algebraMap κ R' c : R') : MvPowerSeries V κ) = σ c := fun c => rfl
  haveI towR' : IsScalarTower k κ R' := IsScalarTower.of_algebraMap_eq (fun a => by
    apply Subtype.ext
    rw [halgR', σ.commutes]; rfl)
  let e0 : algebraicPowerSeriesSubalgebra κ V ≃ₐ[κ] R' := AlgEquiv.ofRingEquiv (f := e12) (fun c => by
    apply Subtype.ext
    rw [he12, halgR']
    show Ψ (algebraMap κ (MvPowerSeries V κ) c) = σ c
    rw [← mvPowerSeries_C_eq_algebraMap, hΨC])
  have hH' := isHenselizationAtOrigin_of_algEquiv hH0 e0
  let y : V → R' := fun v => ⟨z v, hSR' _ (hzS v)⟩
  have hy : (fun v => e0 ⟨MvPowerSeries.X v, hX0 v⟩) = y := by
    funext v; apply Subtype.ext
    show ((e12 ⟨MvPowerSeries.X v, hX0 v⟩ : R') : MvPowerSeries V κ) = z v
    rw [he12]; exact hΨX v
  rw [hy] at hH'

  have hfe : (f : R →+* MvPowerSeries V κ).comp ((AlgEquiv.ofInjective f hfinj).symm : f.range →+* R) =
      algebraMap f.range (MvPowerSeries V κ) := by
    refine RingHom.ext (fun w => ?_)
    show f ((AlgEquiv.ofInjective f hfinj).symm w) = (w : MvPowerSeries V κ)
    rw [← AlgEquiv.ofInjective_apply f hfinj, AlgEquiv.apply_symm_apply]
  refine ⟨hfinj, R', fun g => Iff.rfl, hfR',
    ⟨κ, inferInstance, inferInstance, algR', towR', tb, y, fun j => (hσt j), fun v => rfl, hind, hfin, hH'⟩,
    ?_, ?_, ?_, ?_⟩
  · intro g N
    set h := Ψ.symm g with hh
    set P := MvPowerSeries.truncTotal N h with hP
    refine ⟨Ψ (P : MvPowerSeries V κ), hA0toR' _ ?_, ?_⟩
    · show IsAlgebraic (MvPolynomial V κ) (algebraMap (MvPolynomial V κ) (MvPowerSeries V κ) P)
      exact isAlgebraic_algebraMap P
    · have hdiff : h - (P : MvPowerSeries V κ) ∈ powerSeriesMaximalIdeal V κ ^ N := by
        rw [show powerSeriesMaximalIdeal V κ = varsIdeal V κ from rfl, mem_varsIdeal_pow_iff]
        intro n hn
        rw [map_sub, MvPolynomial.coeff_coe, hP, MvPowerSeries.coeff_truncTotal _ hn, sub_self]
      have := hΨpow N _ hdiff
      rw [map_sub, hh, RingEquiv.apply_symm_apply] at this
      exact this
  · intro r hr
    obtain ⟨hHR', -, hspanR', -⟩ := hH'
    have hrm : r ∈ maximalIdeal R' := hr
    rw [← hspanR'] at hrm
    have h1 := Ideal.mem_map_of_mem (R'.val : R' →+* MvPowerSeries V κ) hrm
    rw [Ideal.map_span] at h1
    refine (Ideal.span_le.2 ?_) h1
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    exact hz v
  · intro g a b ha hb hb0 hba
    rw [hR'mem]
    have hA : IsAlgebraic A' g := by
      refine ⟨Polynomial.C (⟨b, hb⟩ : A') * Polynomial.X - Polynomial.C (⟨a, ha⟩ : A'), ?_, ?_⟩
      · intro h0
        have h2 := congrArg (fun p => Polynomial.coeff p 1) h0
        simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, if_pos, Polynomial.coeff_zero] at h2
        simp at h2
        exact hb0 (congrArg Subtype.val h2)
      · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
        show b * g - a = 0
        rw [hba, sub_self]
    exact hA.restrictScalars S
  · intro r hr
    have hrS := (hR'mem r).1 hr
    let T' : Subalgebra f.range (MvPowerSeries V κ) := Subalgebra.algebraicClosure f.range (MvPowerSeries V κ)
    have hST' : ∀ s ∈ S, s ∈ T' := by
      intro s hs
      induction hs using Algebra.adjoin_induction with
      | mem x hx =>
        rcases hx with ⟨j, rfl⟩ | ⟨v, rfl⟩
        · exact halgF (Sum.inl j)
        · exact halgF (Sum.inr v)
      | algebraMap a =>
        show IsAlgebraic f.range (algebraMap f.range (MvPowerSeries V κ) (algebraMap k f.range a))
        exact isAlgebraic_algebraMap _
      | add x y _ _ hx hy => exact T'.add_mem hx hy
      | mul x y _ _ hx hy => exact T'.mul_mem hx hy
    have hrT' : IsAlgebraic T' r :=
      isAlgebraic_of_larger_coefficient_subring (RingHom.codRestrict (S.val : S →+* MvPowerSeries V κ) T' (fun s => hST' s s.2))
        (fun a b h => Subtype.ext (by have h' := congrArg Subtype.val h; exact h')) (RingHom.ext fun s => rfl) hrS
    letI : CommRing T' := T'.toCommRing
    let aFT : Algebra f.range T' := T'.algebra
    let aTP : Algebra T' (MvPowerSeries V κ) := T'.toAlgebra
    let aFP : Algebra f.range (MvPowerSeries V κ) := f.range.toAlgebra
    letI : Algebra f.range T' := aFT
    letI : Algebra T' (MvPowerSeries V κ) := aTP
    letI : @IsScalarTower f.range T' (MvPowerSeries V κ) aFT.toSMul aTP.toSMul aFP.toSMul :=
      @IsScalarTower.of_algebraMap_eq f.range T' (MvPowerSeries V κ) f.range.toCommSemiring
        T'.toCommSemiring inferInstance aFT aTP aFP (fun _ => rfl)
    letI : Algebra.IsAlgebraic f.range T' := ⟨fun a =>
      (isAlgebraic_algHom_iff T'.val Subtype.val_injective).1 a.2⟩
    have hrf : IsAlgebraic f.range r := hrT'.restrictScalars f.range
    obtain ⟨Q, hQ0, hQ⟩ := hrf
    refine ⟨Q.map ((AlgEquiv.ofInjective f hfinj).symm : f.range →+* R), ?_, ?_⟩
    · rw [Polynomial.map_map, hfe]
      exact (Polynomial.map_ne_zero_iff Subtype.val_injective).2 hQ0
    · rw [Polynomial.map_map, hfe, Polynomial.eval_map, ← Polynomial.aeval_def, hQ]

end Foliation.CodimOne.Local
