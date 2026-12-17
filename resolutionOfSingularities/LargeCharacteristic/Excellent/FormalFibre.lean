import LargeCharacteristic.Excellent.Defs
import LargeCharacteristic.Foundations.FormalFibre
import LargeCharacteristic.Excellent.FormalFibreAux3
import LargeCharacteristic.Excellent.FormalFibreRegular
import LargeCharacteristic.Excellent.FormalFibreDim

noncomputable section

universe u

open IsLocalRing

namespace LargeCharacteristic

namespace Excellent

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [IsLocalRing O] [IsDomain O] [CharP O p]

attribute [local instance] excFormalFibreAux_expChar

private lemma excFormalFibre_gAt (hO : IsExcellentRing O) (P : Ideal O) [P.IsPrime] :
    excFormalFibreAux_GAt O P := by
  have := hO.1
  exact fun L _ hL _ _ _ _ => excFormalFibreAux_gSelf hO.2.1 P L hL

private lemma excFormalFibre_nzd (hO : IsExcellentRing O) (P : Ideal O) [P.IsPrime] (a : O)
    (ha : a ∉ P) (z : AdicCompletion (maximalIdeal O) O ⧸
      P.map (algebraMap O (AdicCompletion (maximalIdeal O) O)))
    (hz : Ideal.Quotient.mk _ (algebraMap O (AdicCompletion (maximalIdeal O) O) a) * z = 0) :
    z = 0 := by
  have := hO.1
  set D := AdicCompletion (maximalIdeal O) O
  let e := Algebra.TensorProduct.quotIdealMapEquivTensorQuot D P
  let m : (O ⧸ P) →ₗ[O] (O ⧸ P) := a • LinearMap.id
  have hm : Function.Injective m := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
    have h1 : Ideal.Quotient.mk P (a * w) = 0 := by
      rw [map_mul, ← Ideal.Quotient.algebraMap_eq, ← Algebra.smul_def]
      exact hw
    rw [Ideal.Quotient.eq_zero_iff_mem] at h1 ⊢
    exact (Ideal.IsPrime.mem_or_mem inferInstance h1).resolve_left ha
  have hinj := Module.Flat.lTensor_preserves_injective_linearMap (M := D) m hm
  have hcomm : ∀ d : D, m.lTensor D (e (Ideal.Quotient.mk _ d)) =
      e (Ideal.Quotient.mk _ (algebraMap O D a * d)) := by
    intro d
    simp only [e, Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk, LinearMap.lTensor_tmul, m,
      LinearMap.smul_apply, LinearMap.id_apply]
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def]
  obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective z
  apply e.injective
  apply hinj
  rw [hcomm, map_mul, hz]
  simp

private lemma excFormalFibre_mapmap (P : Ideal O) (y : Ideal (AdicCompletion (maximalIdeal O) O))
    [y.IsPrime] :
    P.map (algebraMap O (Localization.AtPrime y)) =
      (P.map (algebraMap O (AdicCompletion (maximalIdeal O) O))).map
        (algebraMap _ (Localization.AtPrime y)) := by
  rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]

private lemma excFormalFibre_isDomain (hO : IsExcellentRing O) (P : Ideal O) [P.IsPrime]
    (y : Ideal (AdicCompletion (maximalIdeal O) O)) [y.IsPrime]
    (hy : y.comap (algebraMap O (AdicCompletion (maximalIdeal O) O)) = P) :
    IsDomain (Localization.AtPrime y ⧸ P.map (algebraMap O (Localization.AtPrime y))) := by
  have := hO.1
  have := excFormalFibreRegular_fib P y hy (excFormalFibre_gAt hO P)
  exact IsRegularLocalRing.isDomain _

private lemma excFormalFibre_exists_of_zero (P : Ideal O)
    (y : Ideal (AdicCompletion (maximalIdeal O) O)) [y.IsPrime] (t : AdicCompletion (maximalIdeal O) O)
    (ht : algebraMap _ (Localization.AtPrime y) t ∈ P.map (algebraMap O (Localization.AtPrime y))) :
    ∃ c ∉ y, c * t ∈ P.map (algebraMap O (AdicCompletion (maximalIdeal O) O)) := by
  rw [excFormalFibre_mapmap, IsLocalization.mem_map_algebraMap_iff y.primeCompl] at ht
  obtain ⟨⟨⟨w, hw⟩, ⟨u, hu⟩⟩, hwu⟩ := ht
  simp only at hwu
  rw [← map_mul, IsLocalization.eq_iff_exists y.primeCompl] at hwu
  obtain ⟨⟨c, hc⟩, hc'⟩ := hwu
  simp only at hc'
  refine ⟨c * u, fun h => (Ideal.IsPrime.mem_or_mem inferInstance h).elim hc hu, ?_⟩
  have : c * u * t = c * w := by rw [← hc']; ring
  rw [this]
  exact Ideal.mul_mem_left _ _ hw

private lemma excFormalFibre_assoc (hO : IsExcellentRing O) (P : Ideal O) [P.IsPrime]
    (y : Ideal (AdicCompletion (maximalIdeal O) O)) [y.IsPrime]
    (hy : y ∈ associatedPrimes (AdicCompletion (maximalIdeal O) O)
      (AdicCompletion (maximalIdeal O) O ⧸
        P.map (algebraMap O (AdicCompletion (maximalIdeal O) O)))) :
    y.comap (algebraMap O (AdicCompletion (maximalIdeal O) O)) = P ∧
      P.map (algebraMap O (Localization.AtPrime y)) = maximalIdeal (Localization.AtPrime y) ∧
      y ∈ (P.map (algebraMap O (AdicCompletion (maximalIdeal O) O))).minimalPrimes := by
  have := hO.1
  have : IsNoetherianRing (AdicCompletion (maximalIdeal O) O) :=
    Excellent.completionFacts_isNoetherianRing O
  set D := AdicCompletion (maximalIdeal O) O
  set I := P.map (algebraMap O D)
  obtain ⟨-, z, hz⟩ := (isAssociatedPrime_iff).mp hy
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hmem : ∀ t, t ∈ y ↔ t * z ∈ I := by
    intro t
    rw [hz, Submodule.mem_colon_singleton, Submodule.mem_bot, Algebra.smul_def,
      Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  have hz0 : z ∉ I := fun h0 => (inferInstance : y.IsPrime).ne_top
    (eq_top_iff.mpr fun t _ => (hmem t).mpr (Ideal.mul_mem_left _ _ h0))
  have hIy : I ≤ y := fun t ht => (hmem t).mpr (Ideal.mul_mem_right _ _ ht)
  have hcomap : y.comap (algebraMap O D) = P := by
    apply le_antisymm
    · intro a ha
      by_contra haP
      rw [Ideal.mem_comap, hmem] at ha
      apply hz0
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      apply excFormalFibre_nzd hO P a haP
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact ha
    · intro a ha
      exact hIy (Ideal.mem_map_of_mem _ ha)
  have hdom := excFormalFibre_isDomain hO P y hcomap
  have hmax : P.map (algebraMap O (Localization.AtPrime y)) = maximalIdeal (Localization.AtPrime y) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    apply le_antisymm
    · rw [excFormalFibre_mapmap]
      exact Ideal.map_mono hIy
    · rw [Ideal.map_le_iff_le_comap]
      intro t ht
      rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
      have h1 : Ideal.Quotient.mk (P.map (algebraMap O (Localization.AtPrime y)))
          (algebraMap D (Localization.AtPrime y) t) *
          Ideal.Quotient.mk (P.map (algebraMap O (Localization.AtPrime y)))
            (algebraMap D (Localization.AtPrime y) z) = 0 := by
        rw [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, excFormalFibre_mapmap]
        exact Ideal.mem_map_of_mem _ ((hmem t).mp ht)
      rcases mul_eq_zero.mp h1 with h | h
      · exact h
      · exfalso
        rw [Ideal.Quotient.eq_zero_iff_mem] at h
        obtain ⟨c, hc, hcz⟩ := excFormalFibre_exists_of_zero P y z h
        exact hc ((hmem c).mpr hcz)
  refine ⟨hcomap, hmax, ⟨inferInstance, hIy⟩, fun y' hy' hle => ?_⟩
  obtain ⟨hy'p, hIy'⟩ := hy'
  intro t ht
  have h1 : algebraMap D (Localization.AtPrime y) t ∈ y'.map (algebraMap D (Localization.AtPrime y)) := by
    have h2 : algebraMap D (Localization.AtPrime y) t ∈ maximalIdeal (Localization.AtPrime y) := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ ht
    rw [← hmax, excFormalFibre_mapmap] at h2
    exact Ideal.map_mono hIy' h2
  have hdisj : Disjoint (y.primeCompl : Set D) y' := by
    rw [Set.disjoint_left]
    exact fun s hs hs' => hs (hle hs')
  have h3 := IsLocalization.under_map_of_isPrime_disjoint y.primeCompl (Localization.AtPrime y) hy'p hdisj
  rw [← h3]
  exact h1

private lemma excFormalFibre_mapMax (P : Ideal O) [P.IsPrime]
    (y : Ideal (AdicCompletion (maximalIdeal O) O)) [y.IsPrime]
    (hy : y.comap (algebraMap O (AdicCompletion (maximalIdeal O) O)) = P) :
    (maximalIdeal (Localization.AtPrime P)).map
      (Localization.localRingHom P y (algebraMap O (AdicCompletion (maximalIdeal O) O)) hy.symm) =
      P.map (algebraMap O (Localization.AtPrime y)) := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map]
  congr 1
  ext x
  rw [RingHom.comp_apply, Localization.localRingHom_to_map, ← IsScalarTower.algebraMap_apply]

private lemma excFormalFibre_derivation_of {A : Type*} [CommRing A] {inst : Algebra ℤ A} (δ : A →+ A)
    (h : ∀ a c, δ (a * c) = a * δ c + c * δ a) :
    ∃ d : @Derivation ℤ A A _ _ _ inst _ (AddCommGroup.toIntModule A), ∀ x, d x = δ x := by
  obtain rfl : inst = Ring.toIntAlgebra A := Subsingleton.elim _ _
  exact ⟨Derivation.mk' δ.toIntLinearMap (fun a c => by
    show δ (a * c) = a • δ c + c • δ a
    rw [smul_eq_mul, smul_eq_mul, h]), fun x => rfl⟩

private lemma excFormalFibre_transport {Q T : Type*} [CommRing Q] [CommRing T] (e : Q ≃+* T)
    {ι : Type*} (δ : ι → T →+ T) (hl : ∀ i a c, δ i (a * c) = a * δ i c + c * δ i a) :
    ∃ δ' : ι → Q →+ Q, (∀ i a c, δ' i (a * c) = a * δ' i c + c * δ' i a) ∧
      ∀ i x, δ' i x = e.symm (δ i (e x)) := by
  refine ⟨fun i => AddMonoidHom.mk' (fun x => e.symm (δ i (e x))) (fun x x' => by
    simp only [map_add]), fun i a c => ?_, fun i x => rfl⟩
  simp only [AddMonoidHom.mk'_apply]
  rw [map_mul, hl, map_add, map_mul, map_mul, RingEquiv.symm_apply_apply,
    RingEquiv.symm_apply_apply]

private lemma excFormalFibre_isPBasis_map {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    {ι : Type*} {b : ι → R} (hb : IsPBasis p b) : IsPBasis p (e ∘ b) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  refine ⟨PBasis.isPIndependent_of_injective hp (e.symm : S →+* R) e.symm.injective ?_, fun x => ?_⟩
  · have h : (e.symm : S →+* R) ∘ (e ∘ b) = b := by
      funext i
      simp
    rw [h]
    exact hb.isPIndependent
  · obtain ⟨a, ha, hx⟩ := hb.isPGenerating (e.symm x)
    refine ⟨a.mapRange e (map_zero e), fun μ hμ => ha μ (Finsupp.support_mapRange hμ), ?_⟩
    have h := PBasis.map_combination hp (e : R →+* S) b a
    rw [hx] at h
    simpa using h.symm

theorem excFormalFibre_isRegularLocalRing (hO : IsExcellentRing O) (P : Ideal O) [P.IsPrime]
    (y : Ideal (AdicCompletion (maximalIdeal O) O)) [y.IsPrime]
    (hy : y.comap (algebraMap O (AdicCompletion (maximalIdeal O) O)) = P) :
    IsRegularLocalRing (Localization.AtPrime y ⧸ P.map (algebraMap O (Localization.AtPrime y))) := by
  have := hO.1
  exact excFormalFibreRegular_fib P y hy (excFormalFibre_gAt hO P)

theorem excFormalFibre_isReduced (hO : IsExcellentRing O) (P : Ideal O) [P.IsPrime] :
    IsReduced (AdicCompletion (maximalIdeal O) O ⧸
      P.map (algebraMap O (AdicCompletion (maximalIdeal O) O))) := by
  have := hO.1
  have : IsNoetherianRing (AdicCompletion (maximalIdeal O) O) :=
    Excellent.completionFacts_isNoetherianRing O
  refine ⟨fun z hz => ?_⟩
  by_contra hz0
  obtain ⟨y, hy, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing
    (AdicCompletion (maximalIdeal O) O) z hz0
  have : y.IsPrime := hy.isPrime
  obtain ⟨hcomap, -, -⟩ := excFormalFibre_assoc hO P y hy
  have hdom := excFormalFibre_isDomain hO P y hcomap
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hnil : IsNilpotent (Ideal.Quotient.mk (P.map (algebraMap O (Localization.AtPrime y)))
      (algebraMap _ (Localization.AtPrime y) w)) := by
    obtain ⟨n, hn⟩ := hz
    refine ⟨n, ?_⟩
    rw [← map_pow, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, excFormalFibre_mapmap]
    apply Ideal.mem_map_of_mem
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow]
    exact hn
  have h0 := hnil.eq_zero
  rw [Ideal.Quotient.eq_zero_iff_mem] at h0
  obtain ⟨c, hc, hcw⟩ := excFormalFibre_exists_of_zero P y w h0
  apply hc
  apply hle
  rw [Submodule.mem_colon_singleton, Submodule.mem_bot, Algebra.smul_def,
    Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact hcw

theorem excFormalFibre_associatedPrimes (hO : IsExcellentRing O) (P : Ideal O) [P.IsPrime]
    (y : Ideal (AdicCompletion (maximalIdeal O) O))
    (hy : y ∈ associatedPrimes (AdicCompletion (maximalIdeal O) O)
      (AdicCompletion (maximalIdeal O) O ⧸
        P.map (algebraMap O (AdicCompletion (maximalIdeal O) O)))) :
    y ∈ (P.map (algebraMap O (AdicCompletion (maximalIdeal O) O))).minimalPrimes ∧
      y.comap (algebraMap O (AdicCompletion (maximalIdeal O) O)) = P ∧
      ringKrullDim (AdicCompletion (maximalIdeal O) O ⧸ y) = ringKrullDim (O ⧸ P) := by
  have : y.IsPrime := hy.isPrime
  obtain ⟨hcomap, -, hmin⟩ := excFormalFibre_assoc hO P y hy
  exact ⟨hmin, hcomap, excFormalFibreDim_eq hO P y hmin⟩

theorem excFormalFibre_minimalPrime (hO : IsExcellentRing O) (P : Ideal O) [P.IsPrime]
    (y : Ideal (AdicCompletion (maximalIdeal O) O)) [y.IsPrime]
    (hmin : y ∈ (P.map (algebraMap O (AdicCompletion (maximalIdeal O) O))).minimalPrimes)
    (hy : y.comap (algebraMap O (AdicCompletion (maximalIdeal O) O)) = P) :
    P.map (algebraMap O (Localization.AtPrime y)) = maximalIdeal (Localization.AtPrime y) ∧
      ∃ j : FractionRing (O ⧸ P) →+* FractionRing (AdicCompletion (maximalIdeal O) O ⧸ y),
        IsPSeparable p j ∧
        j.comp (algebraMap (O ⧸ P) (FractionRing (O ⧸ P))) =
          (algebraMap (AdicCompletion (maximalIdeal O) O ⧸ y)
            (FractionRing (AdicCompletion (maximalIdeal O) O ⧸ y))).comp
            (Ideal.quotientMap y (algebraMap O (AdicCompletion (maximalIdeal O) O)) hy.ge) := by
  classical
  have := hO.1
  have : IsNoetherianRing (AdicCompletion (maximalIdeal O) O) := completion_isNoetherianRing O p
  have hass : y ∈ associatedPrimes (AdicCompletion (maximalIdeal O) O)
      (AdicCompletion (maximalIdeal O) O ⧸
        P.map (algebraMap O (AdicCompletion (maximalIdeal O) O))) := by
    apply Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes
    rwa [Ideal.annihilator_quotient]
  obtain ⟨-, hmax, -⟩ := excFormalFibre_assoc hO P y hass
  refine ⟨hmax, ?_⟩
  set D := AdicCompletion (maximalIdeal O) O with hD
  obtain ⟨h1, h2, h3, h4⟩ := excFormalFibreAux_fib_facts (p := p) P y hy
  set S := excFormalFibreAux_fib P y with hS
  set Sh := AdicCompletion (maximalIdeal S) S with hSh
  set a := P.map (algebraMap O (Localization.AtPrime y)) with ha
  have hSreg : IsRegularLocalRing S := excFormalFibreRegular_fib P y hy (excFormalFibre_gAt hO P)
  have hShreg : IsRegularLocalRing Sh := (completion_isRegularLocalRing_iff S p).mpr hSreg
  have : IsDomain Sh := IsRegularLocalRing.isDomain Sh
  have : CharP Sh p := by
    rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime), ← map_natCast (algebraMap S Sh),
      CharP.cast_eq_zero, map_zero]

  have hqm : Function.Injective (Ideal.quotientMap y (algebraMap O D) hy.ge) :=
    Ideal.quotientMap_injective' hy.le
  set g := (algebraMap (D ⧸ y) (FractionRing (D ⧸ y))).comp
    (Ideal.quotientMap y (algebraMap O D) hy.ge) with hg
  have hginj : Function.Injective g := (IsFractionRing.injective _ _).comp hqm
  have hu : ∀ x : nonZeroDivisors (O ⧸ P), IsUnit (g x) := fun x =>
    IsUnit.mk0 _ fun h => nonZeroDivisors.coe_ne_zero x (hginj (h.trans (map_zero g).symm))
  let J : FractionRing (O ⧸ P) →+* FractionRing (D ⧸ y) :=
    IsLocalization.lift (M := nonZeroDivisors (O ⧸ P)) (S := FractionRing (O ⧸ P)) hu
  have hJcomp : J.comp (algebraMap (O ⧸ P) (FractionRing (O ⧸ P))) = g :=
    IsLocalization.lift_comp hu
  refine ⟨J, ?_, hJcomp⟩

  have hya : ∀ t ∈ y, algebraMap D (Localization.AtPrime y) t ∈ a := by
    intro t ht
    rw [hmax, ← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ ht
  let g' : D ⧸ y →+* Sh := Ideal.Quotient.lift y ((algebraMap S Sh).comp
    ((Ideal.Quotient.mk a).comp (algebraMap D (Localization.AtPrime y)))) (fun t ht => by
      simp only [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr (hya t ht), map_zero])
  have hu' : ∀ x : nonZeroDivisors (D ⧸ y), IsUnit (g' x) := by
    intro x
    obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (x : D ⧸ y)
    have hty : t ∉ y := fun h => nonZeroDivisors.coe_ne_zero x
      (by rw [← ht, Ideal.Quotient.eq_zero_iff_mem]; exact h)
    rw [← ht]
    exact (((IsLocalization.map_units (Localization.AtPrime y) (⟨t, hty⟩ : y.primeCompl)).map
      (Ideal.Quotient.mk a)).map (algebraMap S Sh))
  let χ : FractionRing (D ⧸ y) →+* Sh :=
    IsLocalization.lift (M := nonZeroDivisors (D ⧸ y)) (S := FractionRing (D ⧸ y)) hu'
  have hχinj : Function.Injective χ := χ.injective
  have hχ : ∀ t : D, χ (algebraMap (D ⧸ y) (FractionRing (D ⧸ y)) (Ideal.Quotient.mk y t)) =
      algebraMap S Sh (Ideal.Quotient.mk a (algebraMap D (Localization.AtPrime y) t)) :=
    fun t => IsLocalization.lift_eq hu' _
  set ε := (FractionRing.algEquiv (O ⧸ P) P.ResidueField).symm with hε
  have key : ∀ c : P.ResidueField, χ (J (ε c)) = algebraMap S Sh (excFormalFibreAux_rho P y hy c) := by
    have hk : ((χ.comp J).comp (ε : P.ResidueField →+* FractionRing (O ⧸ P))).comp
        (residue (Localization.AtPrime P)) =
        ((algebraMap S Sh).comp (excFormalFibreAux_rho P y hy)).comp
          (residue (Localization.AtPrime P)) := by
      apply IsLocalization.ringHom_ext P.primeCompl
      refine RingHom.ext fun x => ?_
      simp only [RingHom.comp_apply]
      have hres : residue (Localization.AtPrime P) (algebraMap O (Localization.AtPrime P) x) =
          algebraMap O P.ResidueField x := by
        rw [← IsLocalRing.ResidueField.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      have eL : χ (J (ε (algebraMap O P.ResidueField x))) = algebraMap S Sh
          (Ideal.Quotient.mk a (algebraMap D (Localization.AtPrime y) (algebraMap O D x))) := by
        rw [IsScalarTower.algebraMap_apply O (O ⧸ P) P.ResidueField, hε, AlgEquiv.commutes,
          ← RingHom.comp_apply J, hJcomp, hg, RingHom.comp_apply, Ideal.Quotient.algebraMap_eq,
          Ideal.quotientMap_mk, hχ]
      have eR : algebraMap S Sh (excFormalFibreAux_rho P y hy (algebraMap O P.ResidueField x)) =
          algebraMap S Sh
            (Ideal.Quotient.mk a (algebraMap D (Localization.AtPrime y) (algebraMap O D x))) := by
        rw [excFormalFibreAux_rho_algebraMap]
        congr 1
      rw [hres]
      exact eL.trans eR.symm
    intro c
    obtain ⟨w, rfl⟩ := IsLocalRing.residue_surjective c
    exact congrArg (fun F => F w) hk
  have : CharP P.ResidueField p := by
    rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime), ← map_natCast (algebraMap O P.ResidueField),
      CharP.cast_eq_zero, map_zero]
  have : CharP (FractionRing (O ⧸ P)) p := by
    rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime),
      ← map_natCast (algebraMap O (FractionRing (O ⧸ P))), CharP.cast_eq_zero, map_zero]
  have : CharP (FractionRing (D ⧸ y)) p := by
    rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime),
      ← map_natCast (algebraMap O (FractionRing (D ⧸ y))), CharP.cast_eq_zero, map_zero]
  rw [isPSeparable_iff_exists_isPBasis]
  obtain ⟨Bk, hBk⟩ := exists_isPBasis (p := p) P.ResidueField
  obtain ⟨δ, hδl, hδ⟩ := excFormalFibreAux_derivations P y hy (excFormalFibre_gAt hO P) Bk
    hBk.isPIndependent
  have hind : IsPIndependent p (fun c : Bk => algebraMap S Sh (excFormalFibreAux_rho P y hy c)) :=
    isPIndependent_of_dualDerivations _ δ hδl hδ
  let eB : Bk ≃ (ε '' Bk) := Equiv.Set.image ε Bk ε.injective
  have heB : ∀ c : Bk, ((eB c : ε '' Bk) : FractionRing (O ⧸ P)) = ε c := fun c => rfl
  refine ⟨ε '' Bk, ?_, ?_⟩
  · have h := (excFormalFibre_isPBasis_map ε.toRingEquiv hBk).comp_equiv eB.symm
    have hf : (Subtype.val : (ε '' Bk) → FractionRing (O ⧸ P)) =
        (ε.toRingEquiv ∘ (Subtype.val : Bk → P.ResidueField)) ∘ eB.symm := by
      funext c
      rw [Function.comp_apply, Function.comp_apply,
        AlgEquiv.coe_ringEquiv, ← heB, Equiv.apply_symm_apply]
    rw [hf]
    exact h
  · apply IsPIndependent.comp_equiv eB
    apply PBasis.isPIndependent_of_injective (Fact.out : p.Prime).ne_zero χ hχinj
    convert hind using 1
    funext c
    simp only [Function.comp_apply, heB]
    exact key c

abbrev excFormalFibreMap (P : Ideal O) [P.IsPrime] (y : Ideal (AdicCompletion (maximalIdeal O) O))
    [y.IsPrime] (hy : y.comap (algebraMap O (AdicCompletion (maximalIdeal O) O)) = P) :
    Localization.AtPrime P →+*
      AdicCompletion (maximalIdeal (Localization.AtPrime y)) (Localization.AtPrime y) :=
  (algebraMap (Localization.AtPrime y)
    (AdicCompletion (maximalIdeal (Localization.AtPrime y)) (Localization.AtPrime y))).comp
    (Localization.localRingHom P y (algebraMap O (AdicCompletion (maximalIdeal O) O)) hy.symm)

set_option maxHeartbeats 800000 in
open scoped Classical in

theorem excFormalFibre_fs (hO : IsExcellentRing O) (P : Ideal O) [P.IsPrime]
    (y : Ideal (AdicCompletion (maximalIdeal O) O)) [y.IsPrime]
    (hy : y.comap (algebraMap O (AdicCompletion (maximalIdeal O) O)) = P) :
    (excFormalFibreMap P y hy).Flat ∧
    IsRegularLocalRing
      (AdicCompletion (maximalIdeal (Localization.AtPrime y)) (Localization.AtPrime y) ⧸
        (maximalIdeal (Localization.AtPrime P)).map (excFormalFibreMap P y hy)) ∧
    ∃ B : Set (Localization.AtPrime P),
      IsPBasis p (fun i : B => residue (Localization.AtPrime P) (i : Localization.AtPrime P)) ∧
      ∃ d : B → Derivation ℤ
          (AdicCompletion (maximalIdeal (Localization.AtPrime y)) (Localization.AtPrime y) ⧸
            (maximalIdeal (Localization.AtPrime P)).map (excFormalFibreMap P y hy))
          (AdicCompletion (maximalIdeal (Localization.AtPrime y)) (Localization.AtPrime y) ⧸
            (maximalIdeal (Localization.AtPrime P)).map (excFormalFibreMap P y hy)),
        ∀ i j : B, d i (Ideal.Quotient.mk _ (excFormalFibreMap P y hy (j : Localization.AtPrime P))) =
          if j = i then 1 else 0 := by
  classical
  have := hO.1
  have : IsNoetherianRing (AdicCompletion (maximalIdeal O) O) := completion_isNoetherianRing O p
  have : IsNoetherianRing (Localization.AtPrime y) :=
    IsLocalization.isNoetherianRing y.primeCompl _ inferInstance
  obtain ⟨h1, h2, h3, h4⟩ := excFormalFibreAux_fib_facts (p := p) P y hy
  set S := excFormalFibreAux_fib P y with hS
  set Sh := AdicCompletion (maximalIdeal S) S with hSh
  set a := P.map (algebraMap O (Localization.AtPrime y)) with ha
  refine ⟨?_, ?_⟩
  · have hflat : (algebraMap O (AdicCompletion (maximalIdeal O) O)).Flat :=
      RingHom.flat_algebraMap_iff.mpr inferInstance
    exact RingHom.Flat.comp (RingHom.Flat.localRingHom hflat y P hy.symm)
      (RingHom.flat_algebraMap_iff.mpr inferInstance)

  obtain ⟨e0, he0⟩ := completionQuotient_exists_ringEquiv (Ideal.Quotient.mk a)
    Ideal.Quotient.mk_surjective (maximalIdeal (Localization.AtPrime y)) (maximalIdeal S)
    (map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective)
  have hI : (maximalIdeal (Localization.AtPrime P)).map (excFormalFibreMap P y hy) =
      (RingHom.ker (Ideal.Quotient.mk a)).map (algebraMap (Localization.AtPrime y)
        (AdicCompletion (maximalIdeal (Localization.AtPrime y)) (Localization.AtPrime y))) := by
    rw [Ideal.mk_ker, excFormalFibreMap, ← Ideal.map_map, excFormalFibre_mapMax P y hy]
  let eS := (Ideal.quotEquivOfEq hI).trans e0
  have heS : ∀ t : Localization.AtPrime P,
      eS (Ideal.Quotient.mk _ (excFormalFibreMap P y hy t)) =
        algebraMap S Sh (Ideal.Quotient.mk a
          (Localization.localRingHom P y (algebraMap O _) hy.symm t)) := by
    intro t
    exact he0 _
  have hSreg : IsRegularLocalRing S := excFormalFibreRegular_fib P y hy (excFormalFibre_gAt hO P)
  have hShreg : IsRegularLocalRing Sh := (completion_isRegularLocalRing_iff S p).mpr hSreg
  refine ⟨IsRegularLocalRing.of_ringEquiv eS.symm, ?_⟩
  have : CharP P.ResidueField p := by
    rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime), ← map_natCast (algebraMap O P.ResidueField),
      CharP.cast_eq_zero, map_zero]
  obtain ⟨Bk, hBk⟩ := exists_isPBasis (p := p) P.ResidueField
  let z : Bk → Localization.AtPrime P := fun c => (IsLocalRing.residue_surjective c.1).choose
  have hz : ∀ c, residue _ (z c) = c.1 := fun c => (IsLocalRing.residue_surjective c.1).choose_spec
  have hzinj : Function.Injective z := fun c c' h => Subtype.ext (by rw [← hz c, ← hz c', h])
  let eqv : Bk ≃ Set.range z := Equiv.ofInjective z hzinj
  have heqv : ∀ i : Set.range z, (i : Localization.AtPrime P) = z (eqv.symm i) := fun i =>
    (Equiv.apply_ofInjective_symm hzinj i).symm
  refine ⟨Set.range z, ?_, ?_⟩
  · have h := hBk.comp_equiv eqv.symm
    have hf : (fun i : Set.range z => residue (Localization.AtPrime P) (i : Localization.AtPrime P)) =
        (Subtype.val : Bk → P.ResidueField) ∘ eqv.symm := by
      funext i
      rw [Function.comp_apply, heqv i, hz]
    rw [hf]
    exact h
  obtain ⟨δ, hδl, hδ⟩ := excFormalFibreAux_derivations P y hy (excFormalFibre_gAt hO P) Bk
    hBk.isPIndependent
  obtain ⟨δ', hδ'l, hδ'⟩ := excFormalFibre_transport eS (fun i : Set.range z => δ (eqv.symm i))
    (fun i => hδl (eqv.symm i))
  refine ⟨fun i => (excFormalFibre_derivation_of (δ' i) (hδ'l i)).choose, fun i j => ?_⟩
  rw [(excFormalFibre_derivation_of (δ' i) (hδ'l i)).choose_spec, hδ', heS, heqv j]
  have hr : Ideal.Quotient.mk a (Localization.localRingHom P y (algebraMap O _) hy.symm
      (z (eqv.symm j))) = excFormalFibreAux_rho P y hy (eqv.symm j) := by
    rw [← hz (eqv.symm j)]
    rfl
  rw [hr, hδ]
  by_cases hji : j = i
  · subst hji; simp
  · rw [if_neg (fun h => hji (eqv.symm.injective h)), if_neg hji, map_zero]

end Excellent

end LargeCharacteristic

end

