import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.FibreDimension
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.ringKrullDim_le_of_closed_fiber (R S : Type*) [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    [IsNoetherianRing R] [IsNoetherianRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]
    (hQ : ∀ Q : Ideal S, Q.IsPrime → (maximalIdeal R).map (algebraMap R S) ≤ Q → maximalIdeal S ≤ Q) :
    ringKrullDim S ≤ ringKrullDim R := by
  have hlo : (maximalIdeal S).LiesOver (maximalIdeal R) := inferInstance
  have h := Ideal.height_le_height_add_of_liesOver (maximalIdeal R) (maximalIdeal S)
  set I := (maximalIdeal R).map (algebraMap R S)
  have hI : I ≤ maximalIdeal S := Ideal.map_le_iff_le_comap.mpr (le_of_eq hlo.over)
  have hP : ((maximalIdeal S).map (Ideal.Quotient.mk I)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hI)
  have h0 : ((maximalIdeal S).map (Ideal.Quotient.mk I)).height = 0 := by
    rw [Ideal.height_eq_zero_iff]
    refine ⟨⟨hP, bot_le⟩, fun J ⟨hJ, _⟩ hJle => ?_⟩
    have hJ' : (J.comap (Ideal.Quotient.mk I)).IsPrime := Ideal.comap_isPrime _ _
    have hIJ : I ≤ J.comap (Ideal.Quotient.mk I) := by
      intro a ha
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr ha]
      exact J.zero_mem
    have := hQ _ hJ' hIJ
    rw [Ideal.map_le_iff_le_comap]
    exact this
  rw [h0, add_zero] at h
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
  exact_mod_cast h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.stalk_ringKrullDim_le_of_isolated_in_fiber {X Y : Scheme.{u}} (f : X ⟶ Y) [IsLocallyNoetherian X] [IsLocallyNoetherian Y] (x : X)
    (h : ∀ z : X, z ⤳ x → f z = f x → z = x) :
    ringKrullDim (X.presheaf.stalk x) ≤ ringKrullDim (Y.presheaf.stalk (f x)) := by
  let _ : Algebra (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.ringKrullDim_le_of_closed_fiber _ _ (fun Q hQ hle => ?_)
  let q : Spec (X.presheaf.stalk x) := ⟨Q, hQ⟩
  have hz : X.fromSpecStalk x q ⤳ x := by
    have : X.fromSpecStalk x q ∈ Set.range (X.fromSpecStalk x) := ⟨q, rfl⟩
    rw [Scheme.range_fromSpecStalk] at this
    exact this
  have hc : Spec.map (f.stalkMap x) q = closedPoint (Y.presheaf.stalk (f x)) := by
    apply PrimeSpectrum.ext
    change Q.comap (f.stalkMap x).hom = maximalIdeal _
    have hne : Q.comap (f.stalkMap x).hom ≠ ⊤ := (Ideal.comap_isPrime _ _).ne_top
    exact ((maximalIdeal.isMaximal _).eq_of_le hne (Ideal.map_le_iff_le_comap.mp hle)).symm
  have hfz : f (X.fromSpecStalk x q) = f x := by
    have e := congrArg (fun g => g q) (Scheme.SpecMap_stalkMap_fromSpecStalk f (x := x))
    simp only [Scheme.Hom.comp_apply] at e
    rw [← e, hc, Scheme.fromSpecStalk_closedPoint]
  have hzx := h _ hz hfz
  have hq : q = closedPoint (X.presheaf.stalk x) :=
    (X.fromSpecStalk x).isEmbedding.injective (by rw [hzx, Scheme.fromSpecStalk_closedPoint])
  have : Q = maximalIdeal _ := congrArg PrimeSpectrum.asIdeal hq
  rw [this]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.stalk_ringKrullDim_le_of_locallyQuasiFinite {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyQuasiFinite f] [IsLocallyNoetherian X]
    [IsLocallyNoetherian Y] (x : X) :
    ringKrullDim (X.presheaf.stalk x) ≤ ringKrullDim (Y.presheaf.stalk (f x)) := by
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.stalk_ringKrullDim_le_of_isolated_in_fiber f x (fun z hz hfz => ?_)
  have hd := (f.isDiscrete_preimage_singleton (f x)).to_subtype
  have hzs : z ∈ f ⁻¹' {f x} := hfz
  have hxs : x ∈ f ⁻¹' {f x} := rfl
  have hsp : (⟨z, hzs⟩ : f ⁻¹' {f x}) ⤳ ⟨x, hxs⟩ := by
    rw [← Topology.IsInducing.subtypeVal.specializes_iff]
    exact hz
  exact congrArg Subtype.val (specializes_iff_eq.mp hsp)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.stalk_ringKrullDim_le_of_formallyUnramified {X Y : Scheme.{u}} (f : X ⟶ Y) [FormallyUnramified f] [LocallyOfFiniteType f]
    [IsLocallyNoetherian Y] (x : X) :
    ringKrullDim (X.presheaf.stalk x) ≤ ringKrullDim (Y.presheaf.stalk (f x)) := by
  let _ : Algebra (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  have : Algebra.EssFiniteType (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := LocallyOfFiniteType.stalkMap f x
  have : Algebra.FormallyUnramified (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    FormallyUnramified.stalkMap f x
  have : IsNoetherianRing (X.presheaf.stalk x) :=
    Algebra.EssFiniteType.isNoetherianRing (Y.presheaf.stalk (f x)) _
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.ringKrullDim_le_of_closed_fiber _ _ (fun Q hQ hle => ?_)
  rw [← Algebra.FormallyUnramified.map_maximalIdeal (R := Y.presheaf.stalk (f x)) (S := X.presheaf.stalk x)]
  exact hle

attribute [local instance] MvPolynomial.algebraMvPolynomial in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.height_le_add_card_of_liesOver {R : Type u} [CommRing R] [IsNoetherianRing R] {σ : Type} [Finite σ] (p : Ideal R)
    (Q : Ideal (MvPolynomial σ R)) [Q.IsPrime] [Q.LiesOver p] :
    Q.height ≤ p.height + Nat.card σ := by
  have : p.IsPrime := by rw [Q.over_def p]; infer_instance
  let Rp := Localization.AtPrime p
  have : IsScalarTower R (MvPolynomial σ R) (MvPolynomial σ Rp) := IsScalarTower.of_algebraMap_eq (fun r => by
    change MvPolynomial.C (algebraMap R Rp r) = MvPolynomial.map (algebraMap R Rp) (MvPolynomial.C r)
    rw [MvPolynomial.map_C])
  set p' := p.map (algebraMap R Rp)
  have hp' : p'.IsMaximal := by
    change (p.map (algebraMap R (Localization.AtPrime p))).IsMaximal
    rw [Localization.AtPrime.map_eq_maximalIdeal]; exact maximalIdeal.isMaximal _
  have disj : Disjoint (p.primeCompl.map (MvPolynomial.C (σ := σ)) : Set (MvPolynomial σ R)) Q := by
    refine Set.disjoint_left.mpr fun a ⟨b, hb⟩ ha => hb.1 ?_
    rwa [SetLike.mem_coe, Ideal.LiesOver.over (P := Q) (p := p), Ideal.mem_comap, MvPolynomial.algebraMap_eq, hb.2]
  set Q' := Q.map (algebraMap (MvPolynomial σ R) (MvPolynomial σ Rp))
  have : Q'.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _ _ Q ‹_› disj
  have : Q'.LiesOver p' := IsLocalization.liesOver_of_isPrime_of_disjoint p.primeCompl _ p disj
  have eq1 : p'.height = p.height := IsLocalization.height_map_of_disjoint p.primeCompl p
    (Disjoint.symm <| Set.disjoint_left.mpr fun _ a b => b a)
  have eq2 : Q'.height = Q.height := IsLocalization.height_map_of_disjoint (p.primeCompl.map MvPolynomial.C) Q disj
  rw [← eq1, ← eq2]
  refine (Ideal.height_le_height_add_of_liesOver p' Q').trans (add_le_add_right ?_ _)
  let _ : Field (Rp ⧸ p') := Ideal.Quotient.field p'
  set I := p'.map (algebraMap Rp (MvPolynomial σ Rp))
  have hprime : (Q'.map (Ideal.Quotient.mk I)).IsPrime := by
    refine Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective ?_
    rw [Ideal.mk_ker]
    exact Ideal.map_le_iff_le_comap.mpr (le_of_eq (Ideal.LiesOver.over (P := Q') (p := p')))
  have h1 : ((Q'.map (Ideal.Quotient.mk I)).height : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial σ Rp ⧸ I) :=
    Ideal.height_le_ringKrullDim_of_isPrime
  have h2 : ringKrullDim (MvPolynomial σ Rp ⧸ I) = ringKrullDim (MvPolynomial σ (Rp ⧸ p')) :=
    (ringKrullDim_eq_of_ringEquiv (MvPolynomial.quotientEquivQuotientMvPolynomial (σ := σ) p').toRingEquiv).symm
  letI := Fintype.ofFinite σ
  rw [h2, MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add,
    ENat.card_eq_coe_fintype_card, ← Nat.card_eq_fintype_card] at h1
  exact_mod_cast h1

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionBound.FibreDimension
