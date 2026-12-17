import Desingularization.MathlibCompat.PolynomialCoefficients
import LargeCharacteristic.Excellent.Defs
import LargeCharacteristic.Foundations.FormalFibre

noncomputable section

universe u

open IsLocalRing

namespace LargeCharacteristic

namespace Excellent

section Root

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] {s : ℕ}

theorem excFormalFibreAux_expChar {R : Type*} [CommRing R] [CharP R p] : ExpChar R p :=
  ExpChar.prime (Fact.out : p.Prime)

attribute [local instance] excFormalFibreAux_expChar

abbrev excFormalFibreAux_rel (p : ℕ) (b : Fin s → S) : Ideal (MvPolynomial (Fin s) S) :=
  Ideal.span (Set.range fun i => MvPolynomial.X i ^ p - MvPolynomial.C (b i))

def excFormalFibreAux_pres (p : ℕ) [Fact p.Prime] [CharP S p] (b : Fin s → S) : MvPolynomial (Fin s) S →+* S :=
  MvPolynomial.eval₂Hom (frobenius S p) b

theorem excFormalFibreAux_rel_le_ker [CharP S p] (b : Fin s → S) :
    excFormalFibreAux_rel p b ≤ RingHom.ker (excFormalFibreAux_pres p b) := by
  rw [Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  simp [excFormalFibreAux_pres, frobenius_def]

theorem excFormalFibreAux_nontrivial [CharP S p] [Nontrivial S] (b : Fin s → S) :
    Nontrivial (MvPolynomial (Fin s) S ⧸ excFormalFibreAux_rel p b) := by
  rw [Ideal.Quotient.nontrivial_iff]
  intro h
  have h1 : (1 : MvPolynomial (Fin s) S) ∈ RingHom.ker (excFormalFibreAux_pres p b) :=
    excFormalFibreAux_rel_le_ker b (h ▸ Submodule.mem_top)
  rw [RingHom.mem_ker, map_one] at h1
  exact one_ne_zero h1

theorem excFormalFibreAux_charP [CharP S p] [Nontrivial S] (b : Fin s → S) :
    CharP (MvPolynomial (Fin s) S ⧸ excFormalFibreAux_rel p b) p := by
  have := excFormalFibreAux_nontrivial (p := p) b
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime),
    ← map_natCast (algebraMap S (MvPolynomial (Fin s) S ⧸ excFormalFibreAux_rel p b)),
    CharP.cast_eq_zero, map_zero]

theorem excFormalFibreAux_pow [CharP S p] [Nontrivial S] (b : Fin s → S)
    (g : MvPolynomial (Fin s) S) :
    Ideal.Quotient.mk (excFormalFibreAux_rel p b) g ^ p =
      algebraMap S _ (excFormalFibreAux_pres p b g) := by
  have := excFormalFibreAux_charP (p := p) b
  have h : (frobenius _ p).comp (Ideal.Quotient.mk (excFormalFibreAux_rel p b)) =
      (algebraMap S _).comp (excFormalFibreAux_pres p b) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, frobenius_def, excFormalFibreAux_pres,
        MvPolynomial.eval₂Hom_C, ← map_pow]
      rfl
    · intro i
      simp only [RingHom.comp_apply, frobenius_def, excFormalFibreAux_pres, MvPolynomial.eval₂Hom_X']
      rw [← map_pow, (Ideal.Quotient.eq (I := excFormalFibreAux_rel p b)).mpr
        (Ideal.subset_span (Set.mem_range_self (f := fun i => MvPolynomial.X i ^ p - MvPolynomial.C (b i)) i))]
      rfl
  have := congrArg (fun φ => φ g) h
  simpa only [RingHom.comp_apply, frobenius_def] using this

theorem excFormalFibreAux_isUnit_iff [CharP S p] [Nontrivial S] (b : Fin s → S)
    (g : MvPolynomial (Fin s) S) :
    IsUnit (Ideal.Quotient.mk (excFormalFibreAux_rel p b) g) ↔
      IsUnit (excFormalFibreAux_pres p b g) := by
  constructor
  · intro h
    have := h.map (Ideal.Quotient.lift _ (excFormalFibreAux_pres p b)
      (fun a ha => excFormalFibreAux_rel_le_ker b ha))
    exact this
  · intro h
    rw [← isUnit_pow_iff (Fact.out : p.Prime).ne_zero, excFormalFibreAux_pow]
    exact h.map _

theorem excFormalFibreAux_isLocalRing [CharP S p] [IsLocalRing S] (b : Fin s → S) :
    IsLocalRing (MvPolynomial (Fin s) S ⧸ excFormalFibreAux_rel p b) := by
  have := excFormalFibreAux_nontrivial (p := p) b
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [← map_one (Ideal.Quotient.mk _), ← map_sub, excFormalFibreAux_isUnit_iff,
    excFormalFibreAux_isUnit_iff, map_sub, map_one]
  exact IsLocalRing.isUnit_or_isUnit_one_sub_self _

end Root

section RootField

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] {s : ℕ}

attribute [local instance] excFormalFibreAux_expChar

theorem excFormalFibreAux_exists_restricted [CharP S p] [Nontrivial S] (b : Fin s → S)
    (g : MvPolynomial (Fin s) S) :
    ∃ g' : MvPolynomial (Fin s) S, (∀ μ ∈ g'.support, PBasis.IsRestricted p μ) ∧
      g - g' ∈ excFormalFibreAux_rel p b := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  induction g using MvPolynomial.induction_on' with
  | monomial μ c =>
    let κ : Fin s →₀ ℕ := Finsupp.mapRange (· / p) (Nat.zero_div p) μ
    let ρ : Fin s →₀ ℕ := Finsupp.mapRange (· % p) (Nat.zero_mod p) μ
    have hμ : μ = p • κ + ρ := by
      ext i
      simp only [κ, ρ, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
        Finsupp.mapRange_apply, smul_eq_mul]
      exact (Nat.div_add_mod (μ i) p).symm
    refine ⟨MvPolynomial.monomial ρ (PBasis.monomial b κ * c), fun ν hν => ?_, ?_⟩
    · have h1 := MvPolynomial.support_monomial_subset hν
      rw [Finset.mem_singleton] at h1
      subst h1
      intro i
      simp only [ρ, Finsupp.mapRange_apply]
      exact Nat.mod_lt _ hp
    · rw [← Ideal.Quotient.eq]
      have e1 : MvPolynomial.monomial μ c =
          MvPolynomial.monomial κ (1 : S) ^ p * MvPolynomial.monomial ρ c := by
        rw [MvPolynomial.monomial_pow, one_pow, MvPolynomial.monomial_mul, one_mul, ← hμ]
      have e2 : excFormalFibreAux_pres p b (MvPolynomial.monomial κ (1 : S)) =
          PBasis.monomial b κ := by
        simp [excFormalFibreAux_pres, MvPolynomial.eval₂_monomial, PBasis.monomial]
      rw [e1, map_mul, map_pow, excFormalFibreAux_pow, e2, ← MvPolynomial.C_mul_monomial, map_mul]
      rfl
  | add f g hf hg =>
    obtain ⟨f', hf', hff⟩ := hf
    obtain ⟨g', hg', hgg⟩ := hg
    refine ⟨f' + g', fun μ hμ => ?_, ?_⟩
    · rcases Finset.mem_union.1 (MvPolynomial.support_add hμ) with h | h
      exacts [hf' μ h, hg' μ h]
    · have : f + g - (f' + g') = (f - f') + (g - g') := by ring
      rw [this]
      exact Ideal.add_mem _ hff hgg

theorem excFormalFibreAux_isField {K : Type*} [Field K] [CharP K p] (b : Fin s → K)
    (hb : IsPIndependent p b) : IsField (MvPolynomial (Fin s) K ⧸ excFormalFibreAux_rel p b) := by
  have := excFormalFibreAux_nontrivial (p := p) b
  refine ⟨exists_pair_ne _, mul_comm, fun {a} ha => ?_⟩
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hpres : excFormalFibreAux_pres p b g ≠ 0 := by
    intro h0
    apply ha
    obtain ⟨g', hg', hgg'⟩ := excFormalFibreAux_exists_restricted (p := p) b g
    have h1 : excFormalFibreAux_pres p b g' = 0 := by
      have h2 := excFormalFibreAux_rel_le_ker b hgg'
      rw [RingHom.mem_ker, map_sub, h0, zero_sub, neg_eq_zero] at h2
      exact h2
    have h3 : AddMonoidAlgebra.coeff g' = 0 := hb _ hg' h1
    have h2 : g' = 0 := by
      ext μ
      have := DFunLike.congr_fun h3 μ
      exact this
    rw [Ideal.Quotient.eq_zero_iff_mem]
    simpa [h2] using hgg'
  obtain ⟨u, hu⟩ := (excFormalFibreAux_isUnit_iff b g).mpr (Ne.isUnit hpres)
  exact ⟨↑u⁻¹, by rw [← hu]; exact u.mul_inv⟩

theorem excFormalFibreAux_finite {K : Type*} [Field K] [CharP K p] (b : Fin s → K) :
    Module.Finite K (MvPolynomial (Fin s) K ⧸ excFormalFibreAux_rel p b) := by
  have := excFormalFibreAux_nontrivial (p := p) b
  have : Algebra.IsIntegral K (MvPolynomial (Fin s) K ⧸ excFormalFibreAux_rel p b) := ⟨fun a => by
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨Polynomial.X ^ p - Polynomial.C (excFormalFibreAux_pres p b g),
      Polynomial.monic_X_pow_sub_C _ (Fact.out : p.Prime).ne_zero, ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, excFormalFibreAux_pow,
      sub_self]⟩
  exact Algebra.IsIntegral.finite

end RootField

section GSelf

variable {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]

set_option maxHeartbeats 800000 in

theorem excFormalFibreAux_gSelf (hG : IsGRing O) (P : Ideal O) [P.IsPrime]
    (L : Type u) [CommRing L] (hL : IsField L) [Algebra O L] [Algebra P.ResidueField L]
    [IsScalarTower O P.ResidueField L] [Module.Finite P.ResidueField L] :
    IsRegularRing (TensorProduct O (AdicCompletion (maximalIdeal O) O) L) := by
  classical
  letI : Field L := hL.toField
  have hunits : (maximalIdeal O).primeCompl ≤ IsUnit.submonoid O := fun x hx => by
    rw [IsUnit.mem_submonoid_iff]
    by_contra h
    exact hx ((IsLocalRing.mem_maximalIdeal x).mpr h)
  let f : O ≃+* Localization.AtPrime (maximalIdeal O) :=
    (IsLocalization.atUnits O (maximalIdeal O).primeCompl hunits).toRingEquiv
  have hf : ∀ x, f x = algebraMap O (Localization.AtPrime (maximalIdeal O)) x := fun x =>
    (IsLocalization.atUnits O (maximalIdeal O).primeCompl
      (S := Localization.AtPrime (maximalIdeal O)) hunits).commutes x
  set Om := Localization.AtPrime (maximalIdeal O) with hOm
  set D := AdicCompletion (maximalIdeal O) O with hD
  set D' := AdicCompletion (maximalIdeal Om) Om with hD'
  obtain ⟨e0, he0⟩ := completionQuotient_exists_ringEquiv (f : O →+* Om) f.surjective
    (maximalIdeal O) (maximalIdeal Om) (map_maximalIdeal_of_surjective _ f.surjective)
  have hker : (RingHom.ker (f : O →+* Om)).map (algebraMap O D) = ⊥ := by
    rw [RingHom.ker_coe_equiv, Ideal.map_bot]
  let eD : D ≃+* D' := (RingEquiv.quotientBot D).symm.trans ((Ideal.quotEquivOfEq hker.symm).trans e0)
  have heD : ∀ x, eD (algebraMap O D x) = algebraMap Om D' (f x) := fun x => he0 x
  letI : Algebra Om D := ((algebraMap O D).comp (f.symm : Om →+* O)).toAlgebra
  letI : Algebra Om L := ((algebraMap O L).comp (f.symm : Om →+* O)).toAlgebra
  have t1 : IsScalarTower O Om D := IsScalarTower.of_algebraMap_eq fun x => by
    rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, ← hf, RingEquiv.coe_toRingHom,
      RingEquiv.symm_apply_apply]
  have t2 : IsScalarTower O Om L := IsScalarTower.of_algebraMap_eq fun x => by
    rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, ← hf, RingEquiv.coe_toRingHom,
      RingEquiv.symm_apply_apply]
  let eDa : D ≃ₐ[Om] D' := AlgEquiv.ofRingEquiv (f := eD) fun z => by
    obtain ⟨x, rfl⟩ := f.surjective z
    rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, RingEquiv.coe_toRingHom,
      RingEquiv.symm_apply_apply, heD]
  set P' : Ideal Om := P.map (f : O →+* Om) with hP'def
  have hP'prime : P'.IsPrime := Ideal.map_isPrime_of_equiv f
  have hP'c : P' = P.comap (f.symm : Om →+* O) := Ideal.map_comap_of_equiv f
  have hsurj : (f.symm : Om →+* O).SurjectiveOnStalks :=
    RingHom.surjectiveOnStalks_of_surjective f.symm.surjective
  let r := Ideal.ResidueField.map P' P (f.symm : Om →+* O) hP'c
  have hr : Function.Bijective r := hsurj.residueFieldMap_bijective P' P hP'c
  letI : Algebra P'.ResidueField L := ((algebraMap P.ResidueField L).comp r).toAlgebra
  letI : Algebra P'.ResidueField P.ResidueField := r.toAlgebra
  have t3 : IsScalarTower Om P'.ResidueField L := IsScalarTower.of_algebraMap_eq fun z => by
    rw [RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra, RingHom.comp_apply,
      RingHom.comp_apply, Ideal.ResidueField.map_algebraMap, ← IsScalarTower.algebraMap_apply]
  have t4 : IsScalarTower P'.ResidueField P.ResidueField L := IsScalarTower.of_algebraMap_eq fun z => by
    rw [RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra, RingHom.comp_apply]
  have h5 : Module.Finite P'.ResidueField P.ResidueField :=
    RingHom.Finite.of_surjective r hr.2
  have h6 : Module.Finite P'.ResidueField L := Module.Finite.trans P.ResidueField L
  have hreg := hG (maximalIdeal O) P' L
  have hc : TensorProduct.CompatibleSMul O Om D L := ⟨fun r m n => by
    obtain ⟨x, rfl⟩ := f.surjective r
    rw [hf, algebraMap_smul, algebraMap_smul, TensorProduct.smul_tmul]⟩
  let e1 : TensorProduct Om D L ≃ₐ[Om] TensorProduct Om D' L :=
    Algebra.TensorProduct.congr eDa AlgEquiv.refl
  let e2 : TensorProduct Om D L ≃ₐ[O] TensorProduct O D L :=
    Algebra.TensorProduct.equivOfCompatibleSMul O Om O D L
  exact IsRegularRing.of_ringEquiv (e1.symm.toRingEquiv.trans e2.toRingEquiv)

end GSelf

section Core

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]

attribute [local instance] excFormalFibreAux_expChar

def excFormalFibreAux_rho (P : Ideal O) [P.IsPrime]
    (y : Ideal (AdicCompletion (maximalIdeal O) O)) [y.IsPrime]
    (hy : y.comap (algebraMap O (AdicCompletion (maximalIdeal O) O)) = P) :
    P.ResidueField →+* Localization.AtPrime y ⧸ P.map (algebraMap O (Localization.AtPrime y)) :=
  Ideal.Quotient.lift (maximalIdeal (Localization.AtPrime P))
    ((Ideal.Quotient.mk _).comp (Localization.localRingHom P y (algebraMap O _) hy.symm)) (by
      have h : P.map (algebraMap O (Localization.AtPrime P)) ≤ RingHom.ker
          ((Ideal.Quotient.mk (P.map (algebraMap O (Localization.AtPrime y)))).comp
            (Localization.localRingHom P y (algebraMap O _) hy.symm)) := by
        rw [Ideal.map_le_iff_le_comap]
        intro x hx
        rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, Localization.localRingHom_to_map,
          ← IsScalarTower.algebraMap_apply, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_map_of_mem _ hx
      intro z hz
      rw [← Localization.AtPrime.map_eq_maximalIdeal] at hz
      exact h hz)

theorem excFormalFibreAux_rho_residue (P : Ideal O) [P.IsPrime]
    (y : Ideal (AdicCompletion (maximalIdeal O) O)) [y.IsPrime]
    (hy : y.comap (algebraMap O (AdicCompletion (maximalIdeal O) O)) = P)
    (z : Localization.AtPrime P) :
    excFormalFibreAux_rho P y hy (residue _ z) =
      Ideal.Quotient.mk _ (Localization.localRingHom P y (algebraMap O _) hy.symm z) := rfl

theorem excFormalFibreAux_rho_algebraMap (P : Ideal O) [P.IsPrime]
    (y : Ideal (AdicCompletion (maximalIdeal O) O)) [y.IsPrime]
    (hy : y.comap (algebraMap O (AdicCompletion (maximalIdeal O) O)) = P) (x : O) :
    excFormalFibreAux_rho P y hy (algebraMap O P.ResidueField x) =
      algebraMap O (Localization.AtPrime y ⧸ P.map (algebraMap O (Localization.AtPrime y))) x := by
  rw [IsScalarTower.algebraMap_apply O (Localization.AtPrime P) P.ResidueField,
    IsLocalRing.ResidueField.algebraMap_eq, excFormalFibreAux_rho_residue,
    Localization.localRingHom_to_map, ← IsScalarTower.algebraMap_apply,
    Ideal.Quotient.mk_algebraMap]

end Core

section CoreThm

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
  [CharP O p]

attribute [local instance] excFormalFibreAux_expChar

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in

theorem excFormalFibreAux_core (P : Ideal O) [P.IsPrime]
    (y : Ideal (AdicCompletion (maximalIdeal O) O)) [y.IsPrime]
    (hy : y.comap (algebraMap O (AdicCompletion (maximalIdeal O) O)) = P)
    (hG : ∀ (L : Type u) [CommRing L] (_ : IsField L) [Algebra O L] [Algebra P.ResidueField L]
      [IsScalarTower O P.ResidueField L] [Module.Finite P.ResidueField L],
      IsRegularRing (TensorProduct O (AdicCompletion (maximalIdeal O) O) L))
    {s : ℕ} (b : Fin s → P.ResidueField) (hb : IsPIndependent p b) :
    IsRegularLocalRing (MvPolynomial (Fin s)
      (Localization.AtPrime y ⧸ P.map (algebraMap O (Localization.AtPrime y))) ⧸
      excFormalFibreAux_rel p (fun i => excFormalFibreAux_rho P y hy (b i))) := by
  classical
  set D := AdicCompletion (maximalIdeal O) O with hD
  set Dy := Localization.AtPrime y with hDy
  set a := P.map (algebraMap O Dy) with ha
  set S := Dy ⧸ a with hS
  set ρ := excFormalFibreAux_rho P y hy with hρ
  have haP : a ≤ maximalIdeal Dy := by
    rw [ha, Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, IsScalarTower.algebraMap_apply O D Dy,
      IsLocalization.AtPrime.to_map_mem_maximal_iff Dy y, ← Ideal.mem_comap, hy]
    exact hx
  have : Nontrivial S := Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top
    (IsLocalRing.maximalIdeal.isMaximal _).ne_top haP)
  have : IsLocalRing S := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  have : CharP S p := by
    rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime), ← map_natCast (algebraMap O S),
      CharP.cast_eq_zero, map_zero]
  have : CharP P.ResidueField p := by
    rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime), ← map_natCast (algebraMap O _),
      CharP.cast_eq_zero, map_zero]
  set L := MvPolynomial (Fin s) P.ResidueField ⧸ excFormalFibreAux_rel p b with hL
  have hLf : IsField L := excFormalFibreAux_isField b hb
  have : Module.Finite P.ResidueField L := excFormalFibreAux_finite b
  have hT : IsRegularRing (TensorProduct O D L) := hG L hLf
  set R := MvPolynomial (Fin s) S ⧸ excFormalFibreAux_rel p (fun i => ρ (b i)) with hR
  have : IsLocalRing R := excFormalFibreAux_isLocalRing _
  have hρO : ∀ x : O, ρ (algebraMap O P.ResidueField x) = algebraMap O S x :=
    excFormalFibreAux_rho_algebraMap P y hy

  let g₁ : D →+* R := (algebraMap S R).comp ((Ideal.Quotient.mk a).comp (algebraMap D Dy))
  have hg₁ : ∀ x : O, g₁ (algebraMap O D x) = algebraMap O R x := by
    intro x
    simp only [g₁, RingHom.comp_apply]
    rw [← IsScalarTower.algebraMap_apply, Ideal.Quotient.mk_algebraMap,
      ← IsScalarTower.algebraMap_apply]
  let f₁ : D →ₐ[O] R := { g₁ with commutes' := hg₁ }
  have hrelle : excFormalFibreAux_rel p b ≤ (excFormalFibreAux_rel p (fun i => ρ (b i))).comap
      (MvPolynomial.map ρ) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, map_sub, map_pow, MvPolynomial.map_X, MvPolynomial.map_C]
    exact Ideal.subset_span ⟨i, rfl⟩
  let g₂ : L →+* R := Ideal.quotientMap _ (MvPolynomial.map ρ) hrelle
  have hg₂ : ∀ x : O, g₂ (algebraMap O L x) = algebraMap O R x := by
    intro x
    rw [IsScalarTower.algebraMap_apply O (MvPolynomial (Fin s) P.ResidueField) L,
      Ideal.Quotient.algebraMap_eq, Ideal.quotientMap_mk, MvPolynomial.algebraMap_apply,
      MvPolynomial.map_C, hρO, IsScalarTower.algebraMap_apply O (MvPolynomial (Fin s) S) R,
      Ideal.Quotient.algebraMap_eq, MvPolynomial.algebraMap_apply]
  let f₂ : L →ₐ[O] R := { g₂ with commutes' := hg₂ }
  let φ : TensorProduct O D L →ₐ[O] R :=
    Algebra.TensorProduct.lift f₁ f₂ (fun _ _ => Commute.all _ _)
  set T := TensorProduct O D L with hTdef
  set Q : Ideal T := (maximalIdeal R).comap (φ : T →+* R) with hQ
  have : Q.IsPrime := Ideal.comap_isPrime _ _
  set TQ := Localization.AtPrime Q with hTQ
  have hunitQ : ∀ t : Q.primeCompl, IsUnit ((φ : T →+* R) t) := by
    intro t
    by_contra h
    exact t.2 ((IsLocalRing.mem_maximalIdeal _).mpr h)
  let φQ : TQ →+* R := IsLocalization.lift (M := Q.primeCompl) hunitQ
  have hφQ : ∀ t : T, φQ (algebraMap T TQ t) = φ t := fun t => IsLocalization.lift_eq hunitQ t

  have hunity : ∀ d : y.primeCompl, IsUnit (((algebraMap T TQ).comp
      (Algebra.TensorProduct.includeLeftRingHom : D →+* T)) d) := by
    intro d
    have h1 : (d : D) ⊗ₜ[O] (1 : L) ∈ Q.primeCompl := by
      show φ ((d : D) ⊗ₜ[O] (1 : L)) ∉ maximalIdeal R
      rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
      intro hm
      apply (IsLocalRing.mem_maximalIdeal _).mp hm
      exact ((IsLocalization.map_units Dy d).map (Ideal.Quotient.mk a)).map (algebraMap S R)
    exact IsLocalization.map_units TQ ⟨_, h1⟩
  let σ₀ : Dy →+* TQ := IsLocalization.lift (M := y.primeCompl) hunity
  have hσ₀ : ∀ d : D, σ₀ (algebraMap D Dy d) = algebraMap T TQ (d ⊗ₜ[O] (1 : L)) :=
    fun d => IsLocalization.lift_eq hunity d
  have haker : a ≤ RingHom.ker σ₀ := by
    rw [ha, Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker, IsScalarTower.algebraMap_apply O D Dy, hσ₀,
      ← Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply',
      IsScalarTower.algebraMap_apply O P.ResidueField L,
      (Ideal.algebraMap_residueField_eq_zero).mpr hx, map_zero, TensorProduct.tmul_zero, map_zero]
  let σ : S →+* TQ := Ideal.Quotient.lift a σ₀ haker
  have hσ : ∀ d : D, σ (Ideal.Quotient.mk a (algebraMap D Dy d)) =
      algebraMap T TQ (d ⊗ₜ[O] (1 : L)) := fun d => hσ₀ d
  have hσρ : ∀ c : P.ResidueField, σ (ρ c) =
      algebraMap T TQ ((1 : D) ⊗ₜ[O] algebraMap P.ResidueField L c) := by
    have key : (σ.comp ρ).comp (residue (Localization.AtPrime P)) =
        ((algebraMap T TQ).comp ((Algebra.TensorProduct.includeRight.toRingHom :
          L →+* T).comp (algebraMap P.ResidueField L))).comp (residue (Localization.AtPrime P)) := by
      apply IsLocalization.ringHom_ext P.primeCompl
      ext x
      simp only [RingHom.comp_apply]
      rw [← IsLocalRing.ResidueField.algebraMap_eq, ← IsScalarTower.algebraMap_apply, hρO,
        IsScalarTower.algebraMap_apply O Dy S, IsScalarTower.algebraMap_apply O D Dy,
        Ideal.Quotient.algebraMap_eq, hσ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Algebra.TensorProduct.includeRight_apply, ← IsScalarTower.algebraMap_apply,
        ← Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply']
    intro c
    obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective c
    exact congrArg (fun F => F z) key

  let ψ₀ : MvPolynomial (Fin s) S →+* TQ := MvPolynomial.eval₂Hom σ
    (fun i => algebraMap T TQ ((1 : D) ⊗ₜ[O] Ideal.Quotient.mk (excFormalFibreAux_rel p b)
      (MvPolynomial.X i)))
  have hψ₀ : excFormalFibreAux_rel p (fun i => ρ (b i)) ≤ RingHom.ker ψ₀ := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_pow, MvPolynomial.eval₂Hom_X',
      MvPolynomial.eval₂Hom_C, hσρ, ← map_pow, Algebra.TensorProduct.tmul_pow, one_pow, ← map_pow,
      (Ideal.Quotient.eq (I := excFormalFibreAux_rel p b)).mpr
        (Ideal.subset_span (Set.mem_range_self (f := fun i =>
          MvPolynomial.X i ^ p - MvPolynomial.C (b i)) i)),
      ← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq, sub_self]
  let ψ : R →+* TQ := Ideal.Quotient.lift _ ψ₀ hψ₀
  have hφ₁ : ∀ d : D, φ (d ⊗ₜ[O] (1 : L)) = g₁ d := fun d => by
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]; rfl
  have hφ₂ : ∀ l : L, φ ((1 : D) ⊗ₜ[O] l) = g₂ l := fun l => by
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]; rfl
  have hφQσ : ∀ c : S, φQ (σ c) = algebraMap S R c := by
    have key : (φQ.comp σ).comp (Ideal.Quotient.mk a) = (algebraMap S R).comp (Ideal.Quotient.mk a) := by
      apply IsLocalization.ringHom_ext y.primeCompl
      ext d
      simp only [RingHom.comp_apply]
      rw [hσ, hφQ, hφ₁]
      rfl
    intro c
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact congrArg (fun F => F z) key
  have hA : φQ.comp ψ = RingHom.id R := by
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, RingHom.id_apply]
      show φQ (ψ₀ (MvPolynomial.C c)) = _
      rw [MvPolynomial.eval₂Hom_C, hφQσ]
      rfl
    · intro i
      simp only [RingHom.comp_apply, RingHom.id_apply]
      show φQ (ψ₀ (MvPolynomial.X i)) = _
      rw [MvPolynomial.eval₂Hom_X', hφQ, hφ₂]
      show Ideal.Quotient.mk _ (MvPolynomial.map ρ (MvPolynomial.X i)) = _
      rw [MvPolynomial.map_X]
      rfl
  have hψg₂ : ∀ l : L, ψ (g₂ l) = algebraMap T TQ ((1 : D) ⊗ₜ[O] l) := by
    have key : ψ.comp g₂ = (algebraMap T TQ).comp
        (Algebra.TensorProduct.includeRight.toRingHom : L →+* T) := by
      apply Ideal.Quotient.ringHom_ext
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply]
        show ψ₀ (MvPolynomial.map ρ (MvPolynomial.C c)) = _
        rw [MvPolynomial.map_C, MvPolynomial.eval₂Hom_C, hσρ, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply,
          ← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq]
      · intro i
        simp only [RingHom.comp_apply]
        show ψ₀ (MvPolynomial.map ρ (MvPolynomial.X i)) = _
        rw [MvPolynomial.map_X, MvPolynomial.eval₂Hom_X', AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]
    intro l
    exact congrArg (fun F => F l) key
  have hψg₁ : ∀ d : D, ψ (g₁ d) = algebraMap T TQ (d ⊗ₜ[O] (1 : L)) := by
    intro d
    show ψ₀ (MvPolynomial.C (Ideal.Quotient.mk a (algebraMap D Dy d))) = _
    rw [MvPolynomial.eval₂Hom_C, hσ]
  have hkey : ∀ t : T, ψ (φ t) = algebraMap T TQ t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul d l =>
      have e : d ⊗ₜ[O] l = (d ⊗ₜ[O] (1 : L)) * ((1 : D) ⊗ₜ[O] l) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [e, map_mul, map_mul, map_mul, hφ₁, hφ₂, hψg₁, hψg₂]
    | add x z hx hz => rw [map_add, map_add, map_add, hx, hz]
  have hB : ψ.comp φQ = RingHom.id TQ := by
    apply IsLocalization.ringHom_ext Q.primeCompl
    refine RingHom.ext fun t => ?_
    simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [hφQ, hkey]
  let e : R ≃+* TQ := RingEquiv.ofRingHom ψ φQ hB hA
  exact IsRegularLocalRing.of_ringEquiv e.symm

end CoreThm

end Excellent

end LargeCharacteristic

end
