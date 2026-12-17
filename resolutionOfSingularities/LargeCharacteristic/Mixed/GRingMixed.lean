import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib
import LargeCharacteristic.StatementExcellent
import LargeCharacteristic.Mixed.CohenRing
import LargeCharacteristic.Excellent.GRingStable
import LargeCharacteristic.Excellent.GRingPolynomialBasics
import LargeCharacteristic.Excellent.GRingPolynomialCore
import LargeCharacteristic.Excellent.GRingPolynomialFibre
import LargeCharacteristic.Excellent.JacobianSeries
import LargeCharacteristic.Excellent.RegularityField
import LargeCharacteristic.Foundations.CompletionQuotient
import LargeCharacteristic.Foundations.FormalFibreTransfer
import LargeCharacteristic.Foundations.DerivationCompletion
import LargeCharacteristic.Foundations.PowerSeriesRing
import LargeCharacteristic.Mixed.RegularMixed
import LargeCharacteristic.Mixed.CompleteCatenary
import LargeCharacteristic.Mixed.CohenStructure
import LargeCharacteristic.Mixed.FibreCharZero
import LargeCharacteristic.Mixed.JacobianMixedAux

noncomputable section

universe u

open IsLocalRing

namespace LargeCharacteristic.Mixed

abbrev jacobianMixedRing (C : Type u) [CommRing C] (n m : ℕ) : Type u :=
  MvPolynomial (Fin m) (MvPowerSeries (Fin n) C)

theorem jacobianMixed_exists_of_not_mem {p : ℕ} [Fact p.Prime] {C : Type u} [CommRing C]
    (hC : IsCohenRing p C) (n m : ℕ) (r : Ideal (jacobianMixedRing C n m)) [r.IsPrime]
    (hr : (p : jacobianMixedRing C n m) ∉ r) :
    ∃ (h : ℕ) (g : Fin h → jacobianMixedRing C n m)
      (d : Fin h → Derivation ℤ (jacobianMixedRing C n m) (jacobianMixedRing C n m)),
      r.height = h ∧ (∀ j, g j ∈ r) ∧
      r.map (algebraMap _ (Localization.AtPrime r)) =
        Ideal.span (Set.range fun j => algebraMap _ (Localization.AtPrime r) (g j)) ∧
      (Matrix.of fun i j => d i (g j)).det ∉ r := by
  exact jacobianMixedAux_exists hC n m r hr

private theorem gRingMixed_regular_of_transfer {A T : Type u} [CommRing A] [CommRing T]
    (ψ : A →+* T) (hψ : Function.Surjective ψ) (Z : Ideal T) [Z.IsPrime] (a : Ideal A)
    (ha : RingHom.ker ψ ≤ a) (b : Ideal (Localization.AtPrime Z))
    (hb : (a.map ψ).map (algebraMap T (Localization.AtPrime Z)) = b)
    (h : IsRegularLocalRing (Localization.AtPrime Z ⧸ b)) (Y : Ideal A) [Y.IsPrime]
    (hY : Z.comap ψ = Y) (c : Ideal (Localization.AtPrime Y))
    (hc : a.map (algebraMap A (Localization.AtPrime Y)) = c) :
    IsRegularLocalRing (Localization.AtPrime Y ⧸ c) := by
  subst hc hb hY
  obtain ⟨e, -⟩ := formalFibreTransfer_equiv ψ hψ Z a ha
  exact IsRegularLocalRing.of_ringEquiv e.symm

private theorem gRingMixed_mvPowerSeries_map_surjective {σ R T : Type*} [CommRing R] [CommRing T]
    (f : R →+* T) (hf : Function.Surjective f) :
    Function.Surjective (MvPowerSeries.map (σ := σ) f) := by
  intro φ
  let ψ₀ : MvPowerSeries σ R := fun α => Function.surjInv hf (MvPowerSeries.coeff α φ)
  refine ⟨ψ₀, ?_⟩
  ext α
  rw [MvPowerSeries.coeff_map]
  exact Function.surjInv_eq hf _

private theorem gRingMixed_mem_span_of_coeff {p : ℕ} {C : Type u} [CommRing C] {n m : ℕ}
    (f : MvPolynomial (Fin m) (MvPowerSeries (Fin n) C))
    (hf : ∀ β α, MvPowerSeries.coeff α (MvPolynomial.coeff β f) ∈ Ideal.span {(p : C)}) :
    f ∈ Ideal.span {(p : MvPolynomial (Fin m) (MvPowerSeries (Fin n) C))} := by
  classical
  choose g hg using fun β α => Ideal.mem_span_singleton'.1 (hf β α)
  let G : (Fin m →₀ ℕ) → MvPowerSeries (Fin n) C := fun β α => g β α
  have hβ : ∀ β, MvPolynomial.coeff β f = MvPowerSeries.C (p : C) * G β := by
    intro β
    ext α
    rw [MvPowerSeries.coeff_C_mul, ← hg β α, mul_comm]
    rfl
  rw [f.as_sum]
  refine Ideal.sum_mem _ fun β _ => ?_
  rw [Ideal.mem_span_singleton']
  refine ⟨MvPolynomial.monomial β (G β), ?_⟩
  rw [hβ β, mul_comm, ← map_natCast (MvPolynomial.C (σ := Fin m)), MvPolynomial.C_mul_monomial,
    map_natCast]

set_option maxHeartbeats 400000 in

theorem jacobianMixed_completedFibre_of_mem {p : ℕ} [Fact p.Prime] {C : Type u} [CommRing C]
    (hC : IsCohenRing p C) (n m : ℕ) (q r : Ideal (jacobianMixedRing C n m)) [q.IsPrime]
    [r.IsPrime] (hr : (p : jacobianMixedRing C n m) ∈ r)
    (Y : Ideal (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)))
    [Y.IsPrime]
    (hY : Y.comap (algebraMap (jacobianMixedRing C n m)
      (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q))) = r) :
    IsRegularLocalRing (Localization.AtPrime Y ⧸
      r.map (algebraMap (jacobianMixedRing C n m) (Localization.AtPrime Y))) := by
  classical
  have hpr : p.Prime := Fact.out
  let := hC.isLocalRing
  have := hC.isDomain
  have : IsDiscreteValuationRing C := hC.isDiscreteValuationRing
  have hmax : maximalIdeal C = Ideal.span {(p : C)} := by
    ext c
    exact hC.mem_nonunits_iff c
  have hpmax : (p : C) ∈ maximalIdeal C := hmax ▸ Ideal.mem_span_singleton_self _
  have : CharP (ResidueField C) p := (CharP.charP_iff_prime_eq_zero hpr).2 (by
    rw [← map_natCast (residue C), residue_eq_zero_iff]
    exact hpmax)
  set ψ : jacobianMixedRing C n m →+* Excellent.jacobianSeriesRing (ResidueField C) n m :=
    MvPolynomial.map (MvPowerSeries.map (residue C)) with hψdef
  have hψ : Function.Surjective ψ :=
    MvPolynomial.map_surjective _ (gRingMixed_mvPowerSeries_map_surjective _ residue_surjective)
  have hker : RingHom.ker ψ ≤ r := by
    intro f hf
    have hmem : f ∈ Ideal.span {(p : jacobianMixedRing C n m)} :=
      gRingMixed_mem_span_of_coeff f fun β α => by
        rw [← hmax, ← residue_eq_zero_iff]
        have := congrArg (fun g => MvPowerSeries.coeff α (MvPolynomial.coeff β g))
          (RingHom.mem_ker.1 hf)
        simpa [hψdef, MvPolynomial.coeff_map, MvPowerSeries.coeff_map] using this
    exact (Ideal.span_singleton_le_iff_mem _).2 hr hmem
  have hrq : r ≤ q := by
    rw [← hY]
    intro s hs
    have h1 : algebraMap _ (AdicCompletion (maximalIdeal (Localization.AtPrime q))
        (Localization.AtPrime q)) s ∈ maximalIdeal _ :=
      le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›) hs
    rw [IsScalarTower.algebraMap_apply (jacobianMixedRing C n m) (Localization.AtPrime q)] at h1
    have h2 : algebraMap _ (Localization.AtPrime q) s ∈ maximalIdeal (Localization.AtPrime q) := by
      rw [← IsLocalRing.maximalIdeal_comap (algebraMap (Localization.AtPrime q)
        (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)))]
      exact h1
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime q) q s).1 h2
  have hkq : RingHom.ker ψ ≤ q := hker.trans hrq
  obtain ⟨Q, _, rfl⟩ : ∃ (Q : Ideal (Excellent.jacobianSeriesRing (ResidueField C) n m))
      (_ : Q.IsPrime), Q.comap ψ = q :=
    ⟨q.map ψ, Ideal.map_isPrime_of_surjective hψ hkq, by
      rw [Ideal.comap_map_of_surjective _ hψ, ← RingHom.ker_eq_comap_bot]
      exact sup_eq_left.2 hkq⟩
  obtain ⟨f, hfdef⟩ : ∃ f, f = Localization.localRingHom (Q.comap ψ) Q ψ rfl := ⟨_, rfl⟩
  have hf : Function.Surjective f := hfdef ▸ Excellent.gRingPolynomial_localRingHom_surjective ψ hψ Q
  have hfmap : ∀ s, f (algebraMap _ (Localization.AtPrime (Q.comap ψ)) s) =
      algebraMap _ (Localization.AtPrime Q) (ψ s) := by
    intro s
    rw [hfdef]
    exact Localization.localRingHom_to_map _ _ _ _ s
  have hfker := hfdef ▸ Excellent.gRingPolynomial_ker_localRingHom_le ψ hψ Q
  obtain ⟨e, he⟩ := completionQuotient_exists_ringEquiv f hf (maximalIdeal _) (maximalIdeal _)
    (map_maximalIdeal_of_surjective f hf)
  obtain ⟨ψ', hψ'def⟩ : ∃ g, g = e.toRingHom.comp (Ideal.Quotient.mk ((RingHom.ker f).map
      (algebraMap (Localization.AtPrime (Q.comap ψ)) (AdicCompletion (maximalIdeal
        (Localization.AtPrime (Q.comap ψ))) (Localization.AtPrime (Q.comap ψ)))))) := ⟨_, rfl⟩
  have hψ' : Function.Surjective ψ' := by
    rw [hψ'def]
    exact e.surjective.comp Ideal.Quotient.mk_surjective
  have hker' : RingHom.ker ψ' = (RingHom.ker f).map (algebraMap
      (Localization.AtPrime (Q.comap ψ)) (AdicCompletion (maximalIdeal (Localization.AtPrime
        (Q.comap ψ))) (Localization.AtPrime (Q.comap ψ)))) := by
    ext z
    rw [RingHom.mem_ker, hψ'def, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, map_eq_zero_iff _ e.injective, Ideal.Quotient.eq_zero_iff_mem]
  have hcomp : ∀ s : jacobianMixedRing C n m,
      ψ' (algebraMap _ (AdicCompletion (maximalIdeal (Localization.AtPrime (Q.comap ψ)))
        (Localization.AtPrime (Q.comap ψ))) s) =
      algebraMap _ (AdicCompletion (maximalIdeal (Localization.AtPrime Q))
        (Localization.AtPrime Q)) (ψ s) := by
    intro s
    have h1 := he (algebraMap (jacobianMixedRing C n m) (Localization.AtPrime (Q.comap ψ)) s)
    have h2 := hfmap s
    rw [h2] at h1
    rw [hψ'def, RingHom.comp_apply,
      IsScalarTower.algebraMap_apply (jacobianMixedRing C n m) (Localization.AtPrime (Q.comap ψ)),
      IsScalarTower.algebraMap_apply (Excellent.jacobianSeriesRing (ResidueField C) n m)
        (Localization.AtPrime Q)]
    exact h1
  have hkf : (RingHom.ker f).map (algebraMap (Localization.AtPrime (Q.comap ψ))
      (AdicCompletion (maximalIdeal (Localization.AtPrime (Q.comap ψ)))
        (Localization.AtPrime (Q.comap ψ)))) ≤ r.map (algebraMap (jacobianMixedRing C n m)
      (AdicCompletion (maximalIdeal (Localization.AtPrime (Q.comap ψ)))
        (Localization.AtPrime (Q.comap ψ)))) := by
    refine Ideal.map_le_iff_le_comap.2
      (hfker.trans ?_)
    refine Ideal.map_le_iff_le_comap.2 fun s hs => ?_
    rw [Ideal.mem_comap, Ideal.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact Ideal.mem_map_of_mem _ (hker hs)
  have hkerY : RingHom.ker ψ' ≤ Y := by
    rw [hker']
    refine hkf.trans ?_
    rw [Ideal.map_le_iff_le_comap, hY]
  obtain ⟨Z, hZdef⟩ : ∃ Z, Z = Y.map ψ' := ⟨_, rfl⟩
  have hZ : Z.IsPrime := hZdef ▸ Ideal.map_isPrime_of_surjective hψ' hkerY
  have hZY : Z.comap ψ' = Y := by
    rw [hZdef, Ideal.comap_map_of_surjective _ hψ', ← RingHom.ker_eq_comap_bot]
    exact sup_eq_left.2 hkerY
  have hrbar : (r.map ψ).IsPrime := Ideal.map_isPrime_of_surjective hψ hker
  have hrr : (r.map ψ).comap ψ = r := by
    rw [Ideal.comap_map_of_surjective _ hψ, ← RingHom.ker_eq_comap_bot]
    exact sup_eq_left.2 hker
  have hZr : Z.comap (algebraMap (Excellent.jacobianSeriesRing (ResidueField C) n m)
      (AdicCompletion (maximalIdeal (Localization.AtPrime Q)) (Localization.AtPrime Q))) =
      r.map ψ := by
    ext t
    obtain ⟨s, rfl⟩ := hψ t
    rw [Ideal.mem_comap, ← hcomp, ← Ideal.mem_comap, hZY, ← Ideal.mem_comap, hY,
      ← Ideal.mem_comap (f := ψ), hrr]
  have hreg := Excellent.jacobianSeries_completedFibre (p := p) n m Q (r.map ψ) Z hZr
  refine gRingMixed_regular_of_transfer ψ' hψ' Z (r.map (algebraMap (jacobianMixedRing C n m)
    (AdicCompletion (maximalIdeal (Localization.AtPrime (Q.comap ψ)))
      (Localization.AtPrime (Q.comap ψ))))) (by rw [hker']; exact hkf) _ ?_ hreg Y hZY _ ?_
  · rw [Ideal.map_map, Ideal.map_map, Ideal.map_map]
    congr 1
    refine RingHom.ext fun s => ?_
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, hcomp,
      ← IsScalarTower.algebraMap_apply]
  · rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]

private theorem gRingMixed_completion_isRegularRing {p : ℕ} [Fact p.Prime] {C : Type u}
    [CommRing C] (hC : IsCohenRing p C) (n m : ℕ) (q : Ideal (jacobianMixedRing C n m))
    [q.IsPrime] :
    IsRegularRing (AdicCompletion (maximalIdeal (Localization.AtPrime q))
      (Localization.AtPrime q)) := by
  have hpr : p.Prime := Fact.out
  have := hC.isLocalRing
  have := hC.isDomain
  have : IsRegularRing (MvPowerSeries (Fin n) C) := regularMixed_isRegularRing hC n
  have : IsRegularLocalRing (Localization.AtPrime q) := inferInstance
  have hmax : maximalIdeal C = Ideal.span {(p : C)} := by
    ext c
    exact hC.mem_nonunits_iff c
  have hinj : Function.Injective (algebraMap C (Localization.AtPrime q)) := by
    rw [IsScalarTower.algebraMap_eq C (jacobianMixedRing C n m)]
    refine (IsLocalization.injective (Localization.AtPrime q) q.primeCompl_le_nonZeroDivisors).comp
      ?_
    rw [IsScalarTower.algebraMap_eq C (MvPowerSeries (Fin n) C)]
    exact (MvPolynomial.C_injective _ _).comp (MvPowerSeries.C_injective)
  by_cases hq : (p : jacobianMixedRing C n m) ∈ q
  · have hpq : (p : Localization.AtPrime q) ∈ maximalIdeal (Localization.AtPrime q) := by
      rw [← map_natCast (algebraMap (jacobianMixedRing C n m) (Localization.AtPrime q))]
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime q) q _).2 hq
    have : CharP (ResidueField (Localization.AtPrime q)) p :=
      (CharP.charP_iff_prime_eq_zero hpr).2 (by
        rw [← map_natCast (residue (Localization.AtPrime q)), residue_eq_zero_iff]
        exact hpq)
    have hp0 : (p : Localization.AtPrime q) ≠ 0 := by
      rw [← map_natCast (algebraMap C (Localization.AtPrime q))]
      exact (map_ne_zero_iff _ hinj).2 hC.natCast_ne_zero
    obtain ⟨C', _, N, hC', ⟨e⟩⟩ := completeCatenary_completion_equiv_cohen (p := p)
      (Localization.AtPrime q) hp0 (completeCatenary_localization_unramified hC n m q hq)
    have : IsRegularRing (MvPowerSeries (Fin N) C') := regularMixed_isRegularRing hC' N
    exact IsRegularRing.of_ringEquiv e.symm
  · have hCp : CharP (ResidueField C) p := (CharP.charP_iff_prime_eq_zero hpr).2 (by
      rw [← map_natCast (residue C), residue_eq_zero_iff, hmax]
      exact Ideal.mem_span_singleton_self _)
    have hℓ : ∀ ℓ : ℕ, ℓ.Prime → (ℓ : ResidueField (Localization.AtPrime q)) ≠ 0 := by
      intro ℓ hℓ h0
      rw [← map_natCast (residue (Localization.AtPrime q)), residue_eq_zero_iff,
        ← map_natCast (algebraMap (jacobianMixedRing C n m) (Localization.AtPrime q)),
        IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime q) q] at h0
      by_cases hℓp : ℓ = p
      · exact hq (hℓp ▸ h0)
      · have hu : IsUnit (ℓ : C) := by
          by_contra hn
          have h1 : residue C (ℓ : C) = 0 := (residue_eq_zero_iff _).2 hn
          rw [map_natCast, CharP.cast_eq_zero_iff (ResidueField C) p] at h1
          exact hℓp ((Nat.prime_dvd_prime_iff_eq hpr hℓ).1 h1).symm
        have hu' := hu.map (algebraMap C (jacobianMixedRing C n m))
        rw [map_natCast] at hu'
        exact (Ideal.IsPrime.ne_top ‹_›) (Ideal.eq_top_of_isUnit_mem _ h0 hu')
    have hκ0 : ringChar (ResidueField (Localization.AtPrime q)) = 0 := by
      rcases CharP.char_is_prime_or_zero (ResidueField (Localization.AtPrime q))
        (ringChar (ResidueField (Localization.AtPrime q))) with h | h
      · exact absurd (CharP.cast_eq_zero _ _) (hℓ _ h)
      · exact h
    have : CharZero (ResidueField (Localization.AtPrime q)) := by
      have h := ringChar.charP (ResidueField (Localization.AtPrime q))
      rw [hκ0] at h
      exact CharP.charP_to_charZero _
    have : CharZero (Localization.AtPrime q) := by
      refine ⟨fun a b hab => ?_⟩
      have := congrArg (residue (Localization.AtPrime q)) hab
      rw [map_natCast, map_natCast] at this
      exact Nat.cast_injective this
    obtain ⟨κ', _, N, ⟨e⟩⟩ := completeCatenary_completion_equiv_field (Localization.AtPrime q)
      (by rw [ringChar.eq_zero, hκ0])
    have : IsRegularRing (MvPowerSeries (Fin N) κ') := mvPowerSeries_isRegularRing (Fin N)
    exact IsRegularRing.of_ringEquiv e.symm

theorem jacobianMixed_completedFibre_of_not_mem {p : ℕ} [Fact p.Prime] {C : Type u}
    [CommRing C] (hC : IsCohenRing p C) (n m : ℕ) (q r : Ideal (jacobianMixedRing C n m))
    [q.IsPrime] [r.IsPrime] (hr : (p : jacobianMixedRing C n m) ∉ r)
    (Y : Ideal (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)))
    [Y.IsPrime]
    (hY : Y.comap (algebraMap (jacobianMixedRing C n m)
      (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q))) = r) :
    IsRegularLocalRing (Localization.AtPrime Y ⧸
      r.map (algebraMap (jacobianMixedRing C n m) (Localization.AtPrime Y))) := by
  classical
  have := hC.isDomain
  have : IsDomain (MvPowerSeries (Fin n) C) := NoZeroDivisors.to_isDomain _
  obtain ⟨h, g, d, -, hg, hspan, hdet⟩ := jacobianMixed_exists_of_not_mem hC n m r hr
  have := gRingMixed_completion_isRegularRing hC n m q
  choose D₁ hD₁l hD₁ using fun i => derivationCompletion_exists_localization_addMonoidHom
    q.primeCompl (Localization.AtPrime q) (d i).toLinearMap.toAddMonoidHom
      (fun a b => by simp [Derivation.leibniz, smul_eq_mul])
  choose D hDl hD using fun i => derivationCompletion_exists_adicCompletion_addMonoidHom
    (maximalIdeal (Localization.AtPrime q)) (D₁ i) (hD₁l i)
  refine Excellent.jacobianSeries_fibre r g hg hspan (fun i => (d i).toLinearMap.toAddMonoidHom) D
    hDl (fun i z => ?_) (by simpa using hdet) Y hY
  rw [IsScalarTower.algebraMap_apply (jacobianMixedRing C n m) (Localization.AtPrime q),
    hD, hD₁ i z, ← IsScalarTower.algebraMap_apply]

private theorem gRingMixed_regular_finitelyGenerated {k S K : Type u} [Field k] [CommRing S]
    [Algebra k S] [IsNoetherianRing S] [Field K] [Algebra k K] [Algebra.EssFiniteType k K]
    (hS : ∀ (k' : Type u) [Field k'] [Algebra k k'] [FiniteDimensional k k'],
      IsRegularRing (TensorProduct k S k')) :
    IsRegularRing (TensorProduct k S K) := by
  rcases CharP.char_is_prime_or_zero k (ringChar k) with h | h
  · have : Fact (ringChar k).Prime := ⟨h⟩
    exact Excellent.regularityField_finitelyGenerated (p := ringChar k) hS
  · have : CharZero k := by
      have h' := ringChar.charP k
      rw [h] at h'
      exact CharP.charP_to_charZero k
    exact fibreCharZero_finitelyGenerated hS

theorem gRingMixed_completedFibre_complete {C E : Type u} [CommRing C] [IsLocalRing C]
    [IsNoetherianRing C] [IsAdicComplete (maximalIdeal C) C] [CommRing E] [Algebra C E]
    [Algebra.FiniteType C E] (Q : Ideal E) [Q.IsPrime]
    (Y : Ideal (AdicCompletion (maximalIdeal (Localization.AtPrime Q)) (Localization.AtPrime Q)))
    [Y.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime Y ⧸
      (Y.comap (algebraMap E (AdicCompletion (maximalIdeal (Localization.AtPrime Q))
        (Localization.AtPrime Q)))).map (algebraMap E (Localization.AtPrime Y))) := by
  obtain ⟨m, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1
    (inferInstance : Algebra.FiniteType C E)
  rcases CharP.char_is_prime_or_zero (ResidueField C) (ringChar (ResidueField C)) with hp | hp
  · obtain ⟨p, hpdef⟩ : ∃ p, p = ringChar (ResidueField C) := ⟨_, rfl⟩
    rw [← hpdef] at hp
    have : Fact p.Prime := ⟨hp⟩
    have : CharP (ResidueField C) p := hpdef ▸ ringChar.charP _
    obtain ⟨C', _, n, Φ, hC', hΦ, -⟩ := cohenStructure_exists_surjective p C
    have := hC'.isDomain
    have : IsDiscreteValuationRing C' := hC'.isDiscreteValuationRing
    let ψ : jacobianMixedRing C' n m →+* E :=
      (g : MvPolynomial (Fin m) C →+* E).comp (MvPolynomial.map Φ)
    have hψ : Function.Surjective ψ := hg.comp (MvPolynomial.map_surjective Φ hΦ)
    obtain ⟨Y', _, hY', ⟨e⟩⟩ := Excellent.gRingPolynomialFibre_transfer ψ hψ Q Y
    by_cases hr : (p : jacobianMixedRing C' n m) ∈ (Y.comap (algebraMap E
      (AdicCompletion (maximalIdeal (Localization.AtPrime Q)) (Localization.AtPrime Q)))).comap ψ
    · have := jacobianMixed_completedFibre_of_mem hC' n m (Q.comap ψ) _ hr Y' hY'
      exact IsRegularLocalRing.of_ringEquiv e
    · have := jacobianMixed_completedFibre_of_not_mem hC' n m (Q.comap ψ) _ hr Y' hY'
      exact IsRegularLocalRing.of_ringEquiv e
  · have : CharZero (ResidueField C) := by
      have h' := ringChar.charP (ResidueField C)
      rw [hp] at h'
      exact CharP.charP_to_charZero _
    have : CharZero C := ⟨fun a b hab => by
      have := congrArg (residue C) hab
      rw [map_natCast, map_natCast] at this
      exact Nat.cast_injective this⟩
    obtain ⟨κ, _, n, Φ, hΦ⟩ := completeCatenary_exists_surjective_field C
      (by rw [ringChar.eq_zero, hp])
    have : CharZero κ := ⟨fun a b hab => by
      have := congrArg (Φ.comp MvPowerSeries.C) hab
      rw [map_natCast, map_natCast] at this
      exact Nat.cast_injective this⟩
    let ψ : MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ) →+* E :=
      (g : MvPolynomial (Fin m) C →+* E).comp (MvPolynomial.map Φ)
    have hψ : Function.Surjective ψ := hg.comp (MvPolynomial.map_surjective Φ hΦ)
    obtain ⟨Y', _, hY', ⟨e⟩⟩ := Excellent.gRingPolynomialFibre_transfer ψ hψ Q Y
    have := fibreCharZero_completedFibre n m (Q.comap ψ) _ Y' hY'
    exact IsRegularLocalRing.of_ringEquiv e

theorem gRingMixed_polynomial {R : Type u} [CommRing R] [IsNoetherianRing R] (h : IsGRing R) :
    IsGRing (Polynomial R) := by
  have hgen : Excellent.GRingPolynomialGenericFibres R := by
    intro B _ _ _ _ x _ hx y _ hy
    exact Excellent.gRingPolynomialFibre_generic_of h x hx
      (fun k S K _ _ _ _ _ _ _ _ hS => gRingMixed_regular_finitelyGenerated hS) y hy
  have hfib : Excellent.GRingPolynomialCompletedFibres R := by
    intro x _ E _ _ _ Q _ Y _
    have := Excellent.completionFacts_isNoetherianRing (Localization.AtPrime x)
    exact gRingMixed_completedFibre_complete
      (C := AdicCompletion (maximalIdeal (Localization.AtPrime x)) (Localization.AtPrime x)) Q Y
  exact Excellent.gRingPolynomialCore_isGRing hgen hfib (Polynomial R)

theorem gRingMixed_mvPolynomial {R : Type u} [CommRing R] [IsNoetherianRing R] (h : IsGRing R)
    (n : ℕ) : IsGRing (MvPolynomial (Fin n) R) := by
  induction n with
  | zero =>
    exact Excellent.gRingStable_ringEquiv (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).toRingEquiv.symm h
  | succ n ih =>
    exact Excellent.gRingStable_ringEquiv (MvPolynomial.finSuccEquiv R n).toRingEquiv.symm
      (gRingMixed_polynomial ih)

end LargeCharacteristic.Mixed

end
