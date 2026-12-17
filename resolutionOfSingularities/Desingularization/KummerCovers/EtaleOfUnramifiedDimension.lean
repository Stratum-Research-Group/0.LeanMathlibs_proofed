import Desingularization.KummerCovers.RegularLocalRingDomain

open IsLocalRing

universe u

namespace Desingularization.SemistableModelConstruction.ToricModels.KummerCovers

theorem false_of_add_one_le_of_le {n : ℕ} {d : WithBot ℕ∞} (h1 : d + 1 ≤ (n : WithBot ℕ∞))
    (h2 : (n : WithBot ℕ∞) ≤ d) : False := by
  induction d using WithBot.recBotCoe with
  | bot => simp at h2
  | coe d =>
    induction d using ENat.recTopCoe with
    | top =>
      have h3 : ((n : ℕ∞) : WithBot ℕ∞) < ((⊤ : ℕ∞) : WithBot ℕ∞) := WithBot.coe_lt_coe.2 (ENat.natCast_lt_top n)
      have h4 : ((⊤ : ℕ∞) : WithBot ℕ∞) + 1 = ((⊤ : ℕ∞) : WithBot ℕ∞) := by
        rw [← WithBot.coe_one, ← WithBot.coe_add, top_add]
      rw [h4] at h1
      exact absurd (h3.trans_le h1) (lt_irrefl _)
    | coe k =>
      have a : k + 1 ≤ n := by exact_mod_cast h1
      have b : n ≤ k := by exact_mod_cast h2
      omega

theorem isEtaleAt_of_dim {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [IsNoetherianRing R]
    [Algebra.FiniteType R S] (Q : Ideal S) [Q.IsPrime] [Algebra.IsUnramifiedAt R Q] (n : ℕ) (g : Fin n → R)
    (hg : Ideal.span (Set.range g) = Q.comap (algebraMap R S))
    (hd : (n : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime Q)) : Algebra.IsEtaleAt R Q := by
  obtain ⟨f, hfQ, P, φ, hφ⟩ := Algebra.IsUnramifiedAt.exists_hasStandardEtaleSurjectionOn (R := R) Q
  let L := Localization.AtPrime Q
  have hfu : ∀ y : Submonoid.powers f, IsUnit (algebraMap S L y) := by
    rintro ⟨y, k, rfl⟩
    exact IsLocalization.map_units L (⟨f ^ k, fun h => hfQ (‹Q.IsPrime›.mem_of_pow_mem k h)⟩ : Q.primeCompl)
  let χ : Localization.Away f →+* L := IsLocalization.lift hfu
  have hχ : ∀ s : S, χ (algebraMap S _ s) = algebraMap S L s := IsLocalization.lift_eq hfu
  let ψ : P.Ring →+* L := χ.comp φ.toRingHom
  have hψR : ∀ r : R, ψ (algebraMap R P.Ring r) = algebraMap R L r := by
    intro r
    simp only [ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
    rw [IsScalarTower.algebraMap_apply R S (Localization.Away f), hχ,
      ← IsScalarTower.algebraMap_apply]
  let 𝔓 : Ideal P.Ring := (maximalIdeal L).comap ψ
  have h𝔓 : 𝔓.IsPrime := Ideal.comap_isPrime ψ (maximalIdeal L)
  let E' := Localization.AtPrime 𝔓
  have hunits : ∀ y : 𝔓.primeCompl, IsUnit (ψ y) := fun y => by
    by_contra h
    exact y.2 (show ψ y ∈ maximalIdeal L from h)
  let ψ' : E' →+* L := IsLocalization.lift hunits
  have hψ' : ∀ e, ψ' (algebraMap P.Ring E' e) = ψ e := IsLocalization.lift_eq hunits

  have hsurj : Function.Surjective ψ' := by
    intro z
    obtain ⟨⟨s, t⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl z
    obtain ⟨e1, he1⟩ := hφ (algebraMap S (Localization.Away f) s)
    obtain ⟨e2, he2⟩ := hφ (algebraMap S (Localization.Away f) t)
    have hψ2 : ψ e2 = algebraMap S L t := by simp [ψ, he2, hχ]
    have hψ1 : ψ e1 = algebraMap S L s := by simp [ψ, he1, hχ]
    have h2 : e2 ∈ 𝔓.primeCompl := fun h => by
      have : ψ e2 ∈ maximalIdeal L := h
      rw [hψ2] at this
      exact (IsLocalization.map_units L t) |> fun hu => (maximalIdeal.isMaximal L).ne_top
        (Ideal.eq_top_of_isUnit_mem _ this hu)
    refine ⟨IsLocalization.mk' E' e1 ⟨e2, h2⟩, ?_⟩
    have hu := IsLocalization.map_units L t
    apply hu.mul_right_cancel
    rw [IsLocalization.mk'_spec, ← hψ2, ← hψ', ← map_mul, IsLocalization.mk'_spec, hψ', hψ1]

  have hunder : 𝔓.comap (algebraMap R P.Ring) = Q.comap (algebraMap R S) := by
    ext r
    simp only [Ideal.mem_comap, 𝔓, hψR]
    rw [IsScalarTower.algebraMap_apply R S L]
    exact IsLocalization.AtPrime.to_map_mem_maximal_iff L Q _

  have hun : Algebra.FormallyUnramified R E' := by
    have : Algebra.FormallyUnramified P.Ring E' := Algebra.FormallyUnramified.of_isLocalization 𝔓.primeCompl
    exact Algebra.FormallyUnramified.comp R P.Ring E'
  have hlies : 𝔓.LiesOver (𝔓.under R) := ⟨rfl⟩
  let _ := Localization.AtPrime.algebraOfLiesOver (𝔓.under R) 𝔓
  have hmax := ((Algebra.isUnramifiedAt_iff_map_eq R (𝔓.under R) 𝔓).1 hun).2
  have hgen : Ideal.span (Set.range (algebraMap R E' ∘ g)) = maximalIdeal E' := by
    rw [← hmax, Ideal.under, hunder, ← hg, Ideal.map_span, Set.range_comp]
  have hdimE : ringKrullDim L ≤ ringKrullDim E' := ringKrullDim_le_of_surjective ψ' hsurj
  have hnoeth : IsNoetherianRing P.Ring := Algebra.FiniteType.isNoetherianRing R P.Ring
  have hdom : IsDomain E' := isDomain_of_gens n E' (algebraMap R E' ∘ g) hgen (hd.trans hdimE)
  have hle : ringKrullDim E' ≤ n := by
    refine (ringKrullDim_le_spanFinrank_maximalIdeal E').trans ?_
    rw [← hgen]
    have h1 := Submodule.spanFinrank_span_le_ncard_of_finite (R := E') (Set.finite_range (algebraMap R E' ∘ g))
    have h2 : (Set.range (algebraMap R E' ∘ g)).ncard ≤ n := by
      rw [← Set.image_univ]; exact (Set.ncard_image_le Set.finite_univ).trans (by simp)
    exact_mod_cast h1.trans h2
  have hinj : Function.Injective ψ' := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    have hnz : x ∈ nonZeroDivisors E' := mem_nonZeroDivisors_of_ne_zero hx0
    have h1 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hnz
    have h2 : ringKrullDim L ≤ ringKrullDim (E' ⧸ Ideal.span {x}) :=
      ringKrullDim_le_of_surjective (Ideal.Quotient.lift _ ψ' (fun a ha => by
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha; rw [map_mul, hx, mul_zero])) (by
        intro z; obtain ⟨y, rfl⟩ := hsurj z; exact ⟨Ideal.Quotient.mk _ y, rfl⟩)
    exact Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.false_of_add_one_le_of_le ((add_le_add_left h2 1).trans (h1.trans hle)) hd
  let e : E' ≃ₐ[R] L := AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective ψ' ⟨hinj, hsurj⟩) (fun r => by
    show ψ' (algebraMap R E' r) = algebraMap R L r
    rw [IsScalarTower.algebraMap_apply R P.Ring E', hψ', hψR])
  have : Algebra.FormallyEtale R E' := by
    have : Algebra.FormallyEtale P.Ring E' := Algebra.FormallyEtale.of_isLocalization 𝔓.primeCompl
    exact Algebra.FormallyEtale.comp R P.Ring E'
  exact Algebra.FormallyEtale.of_equiv e

end Desingularization.SemistableModelConstruction.ToricModels.KummerCovers
