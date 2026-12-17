import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FlatLiftOfMonomialQuotient
universe w

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace FlatToricModelOfRegularQuotient
open IsLocalRing RingTheory.Sequence Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

section

set_option maxHeartbeats 800000 in
theorem mem_sup_span_monomial_of_map_eq_zero (κ : Type w) [Field κ] {O : Type w} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] {r : ℕ}
    {Q : AddSubmonoid (Fin r → ℤ)} [AddMonoid.FG Q] (χ : Multiplicative Q →* O) (α : Q) (hα0 : α ≠ 0)
    (lam : Q →+ ℕ) (hlam : ∀ q, lam q = 0 → q = 0) (hgr : IsGradedInjectiveOn χ lam Set.univ)
    (haa : nonzeroMonomialIdeal χ ≤ maximalIdeal O) (_hreg : IsRegularLocalRing (O ⧸ nonzeroMonomialIdeal χ))
    (J : Ideal O) (hJ : J = Ideal.span {χ (Multiplicative.ofAdd α)})
    (ρ : AddMonoidAlgebra κ Q →+* O ⧸ J)
    (hρof : ∀ q, ρ (AddMonoidAlgebra.of κ Q q) = Ideal.Quotient.mk J (χ q))
    (Tz : Type w) [CommRing Tz] [IsLocalRing Tz] [IsNoetherianRing Tz] [Algebra (AddMonoidAlgebra κ Q) Tz]
    (ψz : Tz →+* O ⧸ J) (hsurj : Function.Surjective ψz) (hψzK : ∀ k, ψz (algebraMap _ Tz k) = ρ k)
    {n : ℕ} (f : Fin n → Tz) (hf0 : ∀ i, ψz (f i) = 0)
    (hbarT : ∀ t, ψz t ∈ nonzeroMonomialIdeal ((Ideal.Quotient.mk J).toMonoidHom.comp χ) → ∃ s ∈ Ideal.ofList (List.ofFn f),
        t - s ∈ nonzeroMonomialIdeal ((algebraMap (AddMonoidAlgebra κ Q) Tz).toMonoidHom.comp (AddMonoidAlgebra.of κ Q)))
    (t : Tz) (ht0 : ψz t = 0) :
    t ∈ Ideal.ofList (List.ofFn f) ⊔ Ideal.span {algebraMap (AddMonoidAlgebra κ Q) Tz (AddMonoidAlgebra.single α 1)} := by
  classical
  set K := AddMonoidAlgebra κ Q
  have hJaa : J ≤ nonzeroMonomialIdeal χ := by
    rw [hJ, Ideal.span_le, Set.singleton_subset_iff]; exact monomial_mem_nonzeroMonomialIdeal χ hα0
  have hJm : J ≤ maximalIdeal O := hJaa.trans haa
  have : Nontrivial (O ⧸ J) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal O).ne_top hJm)
  have := IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  have hmk : ∀ x ∈ maximalIdeal O, Ideal.Quotient.mk J x ∈ maximalIdeal (O ⧸ J) := fun x hx => by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨u, hu⟩
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : O ⧸ J)
    have h1 : Ideal.Quotient.mk J (x * y - 1) = 0 := by
      rw [map_sub, map_mul, hy, ← hu, Units.mul_inv, map_one, sub_self]
    have h2 : x * y - 1 ∈ maximalIdeal O := hJm (Ideal.Quotient.eq_zero_iff_mem.mp h1)
    exact (maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).mpr (by
      have := Ideal.sub_mem _ (Ideal.mul_mem_right y _ hx) h2; simpa using this))
  set fl := List.ofFn f with hfl
  set Rb := Tz ⧸ Ideal.ofList fl
  have hfker : Ideal.ofList fl ≤ RingHom.ker ψz := by
    rw [Ideal.ofList, Ideal.span_le]
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact hf0 i
  let φ0 : Rb →+* O ⧸ J := Ideal.Quotient.lift _ ψz fun a ha => hfker ha
  have hφ0 : ∀ t, φ0 (Ideal.Quotient.mk _ t) = ψz t := fun t => Ideal.Quotient.lift_mk _ _ _
  have hφ0K : ∀ k, φ0 (algebraMap K Rb k) = ρ k := fun k => by
    rw [IsScalarTower.algebraMap_apply K Tz Rb, Ideal.Quotient.algebraMap_eq, hφ0, hψzK]
  set χRb : Multiplicative Q →* Rb := (algebraMap K Rb : K →* Rb).comp (AddMonoidAlgebra.of κ Q) with hχRb
  have hχRbα : χRb (Multiplicative.ofAdd α) = algebraMap K Rb (AddMonoidAlgebra.single α 1) := by
    rw [hχRb, MonoidHom.comp_apply, AddMonoidAlgebra.of_apply, toAdd_ofAdd]; rfl
  set Iα := Ideal.span {algebraMap K Rb (AddMonoidAlgebra.single α 1)} with hIα
  have hφ0α : ∀ a ∈ Iα, φ0 a = 0 := by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, hφ0K, show (AddMonoidAlgebra.single α 1 : K) = AddMonoidAlgebra.of κ Q (Multiplicative.ofAdd α) by
      rw [AddMonoidAlgebra.of_apply, toAdd_ofAdd], hρof,
      Ideal.Quotient.eq_zero_iff_mem.mpr (hJ ▸ Ideal.mem_span_singleton_self _), mul_zero]
  let φ : Rb ⧸ Iα →+* O ⧸ J := Ideal.Quotient.lift _ φ0 hφ0α
  have hφ : ∀ t, φ (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ t)) = ψz t := fun t => by
    simp only [φ, Ideal.Quotient.lift_mk]; exact hφ0 t
  have hφK : ∀ k, φ (Ideal.Quotient.mk _ (algebraMap K Rb k)) = ρ k := fun k => by
    simp only [φ, Ideal.Quotient.lift_mk]; exact hφ0K k
  have hφsurj : Function.Surjective φ := fun a => by
    obtain ⟨t, rfl⟩ := hsurj a; exact ⟨_, hφ t⟩
  have hφ0surj : Function.Surjective φ0 := fun a => by
    obtain ⟨t, rfl⟩ := hsurj a; exact ⟨_, hφ0 t⟩
  have : Nontrivial Rb := hφ0surj.nontrivial
  have : Nontrivial (Rb ⧸ Iα) := hφsurj.nontrivial
  have := IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.ofList fl)) Ideal.Quotient.mk_surjective
  have := IsLocalRing.of_surjective' (Ideal.Quotient.mk Iα) Ideal.Quotient.mk_surjective
  obtain ⟨χ', hχ'⟩ : ∃ χ' : Multiplicative Q →* Rb ⧸ Iα, χ' = (Ideal.Quotient.mk Iα).toMonoidHom.comp χRb :=
    ⟨_, rfl⟩
  have hχ'q : ∀ q, χ' q = Ideal.Quotient.mk Iα (algebraMap K Rb (AddMonoidAlgebra.of κ Q q)) := fun q => by
    rw [hχ', hχRb]; rfl
  have hα' : χ' (Multiplicative.ofAdd α) = 0 := by
    rw [hχ', MonoidHom.comp_apply, hχRbα]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hcomp : φ.toMonoidHom.comp χ' = (Ideal.Quotient.mk J).toMonoidHom.comp χ := by
    refine MonoidHom.ext fun q => ?_
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hχ'q]
    exact (hφK _).trans (hρof q)
  have haa'q : ∀ q : Q, q ≠ 0 → φ (χ' (Multiplicative.ofAdd q)) ∈ maximalIdeal (O ⧸ J) := fun q hq => by
    rw [hχ'q, hφK, hρof]; exact hmk _ (haa (monomial_mem_nonzeroMonomialIdeal χ hq))
  have hπ : ((Ideal.Quotient.mk Iα).comp (Ideal.Quotient.mk (Ideal.ofList fl))).toMonoidHom.comp
      ((algebraMap K Tz).toMonoidHom.comp (AddMonoidAlgebra.of κ Q)) = χ' := by
    refine MonoidHom.ext fun q => ?_
    rw [hχ'q, IsScalarTower.algebraMap_apply K Tz Rb, Ideal.Quotient.algebraMap_eq]; rfl
  have hbar : ∀ a, φ a ∈ nonzeroMonomialIdeal ((Ideal.Quotient.mk J).toMonoidHom.comp χ) → a ∈ nonzeroMonomialIdeal χ' := by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [hφ] at ha
    obtain ⟨s, hs', h4⟩ := hbarT t ha
    have h5 : Ideal.Quotient.mk (Ideal.ofList fl) s = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hs'
    have h6 : Ideal.Quotient.mk Iα (Ideal.Quotient.mk (Ideal.ofList fl) t) =
        ((Ideal.Quotient.mk Iα).comp (Ideal.Quotient.mk (Ideal.ofList fl))) (t - s) := by
      rw [RingHom.comp_apply, map_sub, h5, sub_zero]
    rw [h6, ← hπ, ← map_nonzeroMonomialIdeal]
    exact Ideal.mem_map_of_mem _ h4
  have hinj := injective_to_quotient_span_monomial_of_lattice χ lam hlam α hgr J hJ χ' hα' (nonzeroMonomialIdeal_le_maximalIdeal φ χ' haa'q) φ hcomp hbar
  have h0 : φ (Ideal.Quotient.mk Iα (Ideal.Quotient.mk _ t)) = φ 0 := by rw [hφ, ht0, map_zero]
  have h1 := Ideal.Quotient.eq_zero_iff_mem.mp (hinj h0)
  rw [hIα, show algebraMap K Rb (AddMonoidAlgebra.single α 1) =
      Ideal.Quotient.mk (Ideal.ofList fl) (algebraMap K Tz (AddMonoidAlgebra.single α 1)) by
    rw [IsScalarTower.algebraMap_apply K Tz Rb, Ideal.Quotient.algebraMap_eq], ← Set.image_singleton (f := Ideal.Quotient.mk (Ideal.ofList fl)),
    ← Ideal.map_span, Ideal.mem_quotient_iff_mem_sup] at h1
  rwa [sup_comm] at h1

end

section

set_option maxHeartbeats 1600000 in
theorem exists_relations_flat_localization_quotient (hbb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AssociatedGradedDimension.KrullDimAssociatedGradedEq.{w}) (hFQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AssociatedGradedDimension.FlatQuotientOfWeaklyRegularClosedFiber.{w})
    (κ : Type w) [Field κ] (O : Type w) [CommRing O] [IsLocalRing O] [IsNoetherianRing O] {r : ℕ}
    (Q : AddSubmonoid (Fin r → ℤ)) (χ : Multiplicative Q →* O) (α : Q)
    (ht : IsToric Q) (hs : IsSharp Q) (hα0 : α ≠ 0)
    (haa : nonzeroMonomialIdeal χ ≤ maximalIdeal O) (hreg : IsRegularLocalRing (O ⧸ nonzeroMonomialIdeal χ))
    (hdim : ringKrullDim O = (r : WithBot ℕ∞) + ringKrullDim (O ⧸ nonzeroMonomialIdeal χ))
    (J : Ideal O) (hJ : J = Ideal.span {χ (Multiplicative.ofAdd α)}) [IsLocalRing (O ⧸ J)]
    (ρ : AddMonoidAlgebra κ Q →+* O ⧸ J)
    (hρof : ∀ q, ρ (AddMonoidAlgebra.of κ Q q) = Ideal.Quotient.mk J (χ q))
    {n : ℕ} (ψ : MvPolynomial (Fin n) (AddMonoidAlgebra κ Q) →+* O ⧸ J)
    (hψC : ∀ k, ψ (algebraMap (AddMonoidAlgebra κ Q) _ k) = ρ k)
    (hpres : ∀ a : O ⧸ J, ∃ t u, IsUnit (ψ u) ∧ a * ψ u = ψ t)
    (ψz : Localization.AtPrime ((maximalIdeal (O ⧸ J)).comap ψ) →+* O ⧸ J)
    (hψz : ∀ t, ψz (algebraMap _ (Localization.AtPrime ((maximalIdeal (O ⧸ J)).comap ψ)) t) = ψ t) :
    ∃ (k : ℕ) (F : Fin k → MvPolynomial (Fin n) (AddMonoidAlgebra κ Q)), (∀ i, ψ (F i) = 0) ∧
      (∀ t, ψz t = 0 → t ∈ (Ideal.ofList (List.ofFn F) ⊔ Ideal.span {(algebraMap (AddMonoidAlgebra κ Q)
        (MvPolynomial (Fin n) (AddMonoidAlgebra κ Q)) (AddMonoidAlgebra.single α 1))}).map
        (algebraMap _ (Localization.AtPrime ((maximalIdeal (O ⧸ J)).comap ψ)))) ∧
      Module.Flat (AddMonoidAlgebra κ Q) (Localization.AtPrime ((maximalIdeal (O ⧸ J)).comap ψ) ⧸
        (Ideal.ofList (List.ofFn F)).map (algebraMap _ (Localization.AtPrime ((maximalIdeal (O ⧸ J)).comap ψ)))) := by
  classical
  have : AddMonoid.FG Q := (AddMonoid.fg_iff_addSubmonoid_fg Q).mpr ht.1
  obtain ⟨lam, hlam, hgr⟩ := exists_isGradedInjectiveOn_of_isRegularLocalRing_quotient hbb Q χ ht hs haa hreg hdim
  have hJaa : J ≤ nonzeroMonomialIdeal χ := by
    rw [hJ, Ideal.span_le, Set.singleton_subset_iff]; exact monomial_mem_nonzeroMonomialIdeal χ hα0
  have hJm : J ≤ maximalIdeal O := hJaa.trans haa
  have : Nontrivial (O ⧸ J) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal O).ne_top hJm)
  have hmk : ∀ x ∈ maximalIdeal O, Ideal.Quotient.mk J x ∈ maximalIdeal (O ⧸ J) := fun x hx => by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨u, hu⟩
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : O ⧸ J)
    have h1 : Ideal.Quotient.mk J (x * y - 1) = 0 := by
      rw [map_sub, map_mul, hy, ← hu, Units.mul_inv, map_one, sub_self]
    have h2 : x * y - 1 ∈ maximalIdeal O := hJm (Ideal.Quotient.eq_zero_iff_mem.mp h1)
    exact (maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).mpr (by
      have := Ideal.sub_mem _ (Ideal.mul_mem_right y _ hx) h2; simpa using this))
  set χA : Multiplicative Q →* O ⧸ J := (Ideal.Quotient.mk J).toMonoidHom.comp χ with hχA
  set K := AddMonoidAlgebra κ Q
  have hρof' : ∀ q : Multiplicative Q, ρ (AddMonoidAlgebra.of κ Q q) = χA q := hρof
  set T := MvPolynomial (Fin n) K
  set z : Ideal T := (maximalIdeal (O ⧸ J)).comap ψ with hzdef
  have hzp : z.IsPrime := Ideal.comap_isPrime ψ _
  set Tz := Localization.AtPrime z
  have hψzK : ∀ k, ψz (algebraMap K Tz k) = ρ k := fun k => by
    rw [IsScalarTower.algebraMap_apply K T Tz, hψz, hψC]
  have hsurj : Function.Surjective ψz := by
    intro a
    obtain ⟨t, u, hu, hau⟩ := hpres a
    have huz : u ∈ z.primeCompl := fun h => ((mem_maximalIdeal _).mp h) hu
    refine ⟨IsLocalization.mk' Tz t ⟨u, huz⟩, ?_⟩
    have h1 := congrArg ψz (IsLocalization.mk'_spec Tz t ⟨u, huz⟩)
    rw [map_mul, hψz, hψz] at h1
    exact hu.mul_left_injective (h1.trans hau.symm)
  set aaK := nonzeroMonomialIdeal (AddMonoidAlgebra.of κ Q) with haaKdef
  have haaK : aaK.IsMaximal := nonzeroMonomialIdeal_isMaximal κ Q hs
  have hzK : aaK = z.comap (algebraMap K T) := by
    refine haaK.eq_of_le (fun h => ?_) ?_
    · have : (1 : T) ∈ z := by simpa using (Ideal.eq_top_iff_one _).mp h
      exact (maximalIdeal.isMaximal (O ⧸ J)).ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa [z] using this))
    · rw [haaKdef, nonzeroMonomialIdeal, Ideal.span_le]
      rintro _ ⟨q, hq, rfl⟩
      show ψ (algebraMap K T _) ∈ maximalIdeal (O ⧸ J)
      rw [hψC, hρof']
      exact hmk _ (haa (monomial_mem_nonzeroMonomialIdeal χ hq))
  set Kaa := Localization.AtPrime aaK
  let lr : Kaa →+* Tz := Localization.localRingHom aaK z (algebraMap K T) hzK
  let _ : Algebra Kaa Tz := lr.toAlgebra
  have hlr : ∀ k, algebraMap Kaa Tz (algebraMap K Kaa k) = algebraMap K Tz k := fun k => by
    show lr _ = _
    rw [Localization.localRingHom_to_map, IsScalarTower.algebraMap_apply K T Tz]
  have : IsScalarTower K Kaa Tz := IsScalarTower.of_algebraMap_eq (fun k => (hlr k).symm)
  have : IsLocalHom (algebraMap Kaa Tz) := by
    show IsLocalHom lr; infer_instance
  have : IsNoetherianRing K := Algebra.FiniteType.isNoetherianRing κ K
  have : IsNoetherianRing Tz := IsLocalization.isNoetherianRing z.primeCompl Tz inferInstance
  have : IsNoetherianRing Kaa := IsLocalization.isNoetherianRing aaK.primeCompl Kaa inferInstance
  have hflatK : Module.Flat K Tz := inferInstance
  have hflat : Module.Flat Kaa Tz := (Module.flat_iff_of_isLocalization Kaa aaK.primeCompl Tz).mpr hflatK
  set χTz : Multiplicative Q →* Tz := (algebraMap K Tz).toMonoidHom.comp (AddMonoidAlgebra.of κ Q) with hχTz
  set aaTz := nonzeroMonomialIdeal χTz with haaTz
  have haaTz1 : aaTz = (aaK.map (algebraMap K T)).map (algebraMap T Tz) := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq, haaKdef, map_nonzeroMonomialIdeal]
  have hm : (maximalIdeal Kaa).map (algebraMap Kaa Tz) = aaTz := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (p := aaK) (Rₚ := Kaa), Ideal.map_map,
      ← IsScalarTower.algebraMap_eq, haaKdef, map_nonzeroMonomialIdeal]
  have : IsRegularLocalRing (Tz ⧸ aaTz) := by
    have h := isRegularLocalRing_closedFiber κ Q hs z (Ideal.map_le_iff_le_comap.mpr hzK.le)
    exact IsRegularLocalRing.of_ringEquiv (Ideal.quotEquivOfEq haaTz1.symm)
  have hχcomp : ψz.toMonoidHom.comp χTz = χA := by
    refine MonoidHom.ext fun q => ?_
    show ψz (algebraMap K Tz (AddMonoidAlgebra.of κ Q q)) = χA q
    rw [hψzK, hρof']
  have hmapaa : aaTz.map ψz = nonzeroMonomialIdeal χA := by rw [haaTz, map_nonzeroMonomialIdeal, hχcomp]
  let θ : Tz ⧸ aaTz →+* (O ⧸ J) ⧸ nonzeroMonomialIdeal χA :=
    Ideal.quotientMap (nonzeroMonomialIdeal χA) ψz (Ideal.map_le_iff_le_comap.mp hmapaa.le)
  have hθ : Function.Surjective θ := Ideal.quotientMap_surjective hsurj
  have hAb : nonzeroMonomialIdeal χA = (nonzeroMonomialIdeal χ).map (Ideal.Quotient.mk J) := by rw [hχA, map_nonzeroMonomialIdeal]
  let eAb : (O ⧸ J) ⧸ nonzeroMonomialIdeal χA ≃+* O ⧸ nonzeroMonomialIdeal χ :=
    (Ideal.quotEquivOfEq hAb).trans (DoubleQuot.quotQuotEquivQuotOfLE hJaa)
  have : IsRegularLocalRing ((O ⧸ J) ⧸ nonzeroMonomialIdeal χA) := IsRegularLocalRing.of_ringEquiv eAb.symm
  have : IsRegularLocalRing ((Tz ⧸ aaTz) ⧸ RingHom.ker θ) :=
    IsRegularLocalRing.of_ringEquiv (RingHom.quotientKerEquivOfSurjective hθ).symm
  obtain ⟨k, ab, hab, hspan, -⟩ := regularQuotientKernelPartRegularSystem (Tz ⧸ aaTz) (RingHom.ker θ) inferInstance
  have hWR : IsWeaklyRegular (Tz ⧸ aaTz) (List.ofFn ab) := isWeaklyRegular_of_isPartRegularSystemOfParameters k _ ab hab
  have hlift : ∀ i, ∃ f : Tz, ψz f = 0 ∧ Ideal.Quotient.mk aaTz f = ab i := by
    intro i
    obtain ⟨g0, hg0⟩ := Ideal.Quotient.mk_surjective (ab i)
    have hk : ab i ∈ RingHom.ker θ := hspan ▸ Ideal.subset_span ⟨i, rfl⟩
    have hg : ψz g0 ∈ nonzeroMonomialIdeal χA := by
      rw [RingHom.mem_ker, ← hg0, Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem] at hk; exact hk
    obtain ⟨h', hh', hz0⟩ := exists_mem_apply_sub_eq_zero_of_map_eq ψz hsurj aaTz (nonzeroMonomialIdeal χA) hmapaa g0 hg
    refine ⟨g0 - h', hz0, ?_⟩
    rw [(Ideal.Quotient.mk aaTz).map_sub, hg0, Ideal.Quotient.eq_zero_iff_mem.mpr hh', sub_zero]
  choose f hf0 hfab using hlift
  set fl := List.ofFn f with hfl
  have hfm : ∀ x ∈ fl, x ∈ maximalIdeal Tz := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact (mem_maximalIdeal _).mpr fun hu => not_isUnit_zero (hf0 i ▸ hu.map ψz)
  have hregseq : IsWeaklyRegular (Tz ⧸ (maximalIdeal Kaa).map (algebraMap Kaa Tz)) fl := by
    have h1 : IsWeaklyRegular (Tz ⧸ aaTz) fl := by
      rw [← isWeaklyRegular_map_algebraMap_iff (Tz ⧸ aaTz) (Tz ⧸ aaTz), hfl, List.map_ofFn]
      convert hWR using 2
      funext i; exact hfab i
    exact (Submodule.quotEquivOfEq _ _ hm.symm).isWeaklyRegular_congr fl |>.mp h1
  have hflatRb : Module.Flat Kaa (Tz ⧸ Ideal.ofList fl) := hFQ Kaa Tz fl hfm hregseq
  have hflatRbK : Module.Flat K (Tz ⧸ Ideal.ofList fl) := Module.Flat.trans K Kaa _
  have hrange : Ideal.span (Set.range ab) = (Ideal.ofList fl).map (Ideal.Quotient.mk aaTz) := by
    rw [Ideal.ofList, Ideal.map_span]
    congr 1; ext x; constructor
    · rintro ⟨i, rfl⟩; exact ⟨f i, List.mem_ofFn.mpr ⟨i, rfl⟩, hfab i⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
      exact ⟨i, (hfab i).symm⟩
  have hbarT : ∀ t, ψz t ∈ nonzeroMonomialIdeal ((Ideal.Quotient.mk J).toMonoidHom.comp χ) → ∃ s ∈ Ideal.ofList (List.ofFn f),
      t - s ∈ nonzeroMonomialIdeal ((algebraMap K Tz).toMonoidHom.comp (AddMonoidAlgebra.of κ Q)) := by
    intro t ht
    have h2 : Ideal.Quotient.mk aaTz t ∈ RingHom.ker θ := by
      rw [RingHom.mem_ker, Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem]; exact ht
    rw [← hspan, spanRange, hrange, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at h2
    obtain ⟨s, hs', hst⟩ := h2
    exact ⟨s, hs', Ideal.Quotient.eq.mp hst.symm⟩
  have hker : ∀ t, ψz t = 0 → t ∈ Ideal.ofList fl ⊔ Ideal.span {algebraMap K Tz (AddMonoidAlgebra.single α 1)} :=
    fun t ht => mem_sup_span_monomial_of_map_eq_zero κ χ α hα0 lam hlam hgr haa hreg J hJ ρ hρof Tz ψz hsurj hψzK f hf0 hbarT t ht
  choose pr hpr using fun i => IsLocalization.surj z.primeCompl (f i)
  have hF0 : ∀ i, ψ (pr i).1 = 0 := fun i => by
    rw [← hψz, ← hpr i, map_mul, hf0 i, zero_mul]
  have heq : (Ideal.ofList (List.ofFn fun i => (pr i).1)).map (algebraMap T Tz) = Ideal.ofList fl := by
    rw [Ideal.ofList, Ideal.ofList, Ideal.map_span]
    apply le_antisymm <;> rw [Ideal.span_le]
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      rw [← hpr i]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (List.mem_ofFn.mpr ⟨i, rfl⟩))
    · intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      have hu : IsUnit (algebraMap T Tz (pr i).2) := IsLocalization.map_units Tz (pr i).2
      have e1 : f i = algebraMap T Tz (pr i).1 * ↑hu.unit⁻¹ := by
        rw [← hpr i, mul_assoc, hu.mul_val_inv, mul_one]
      rw [e1]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨(pr i).1, List.mem_ofFn.mpr ⟨i, rfl⟩, rfl⟩)
  refine ⟨k, fun i => (pr i).1, hF0, fun t ht => ?_, ?_⟩
  · rw [Ideal.map_sup, heq, Ideal.map_span, Set.image_singleton, ← IsScalarTower.algebraMap_apply]
    exact hker t ht
  · rw [heq]; exact hflatRbK

end
end FlatToricModelOfRegularQuotient
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
