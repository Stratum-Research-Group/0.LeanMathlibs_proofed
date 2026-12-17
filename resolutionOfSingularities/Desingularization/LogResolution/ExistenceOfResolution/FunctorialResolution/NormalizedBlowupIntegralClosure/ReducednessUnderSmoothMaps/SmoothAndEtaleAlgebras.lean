import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupBaseChangeSupplement
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReducednessUnderSmoothMaps.SmoothAndEtaleAlgebras

open AlgebraicGeometry CategoryTheory TensorProduct

universe u

section

private lemma isReduced_of_flat_of_minimalPrimes {P E : Type u} [CommRing P] [CommRing E]
    [Algebra P E] [IsNoetherianRing P] [IsReduced P] [Module.Flat P E]
    (h : ∀ (p : Ideal P) [p.IsPrime], p ∈ minimalPrimes P →
      IsReduced (Localization.AtPrime p ⊗[P] E)) : IsReduced E := by
  classical
  refine ⟨fun x hx => ?_⟩
  let J : Ideal P := (Submodule.span P {x}).annihilator
  have key : ∀ p ∈ minimalPrimes P, ¬ J ≤ p := by
    intro p hp hle
    have : p.IsPrime := hp.1.1
    have hred : IsReduced (Localization.AtPrime p ⊗[P] E) := h p hp
    have hloc : IsLocalizedModule p.primeCompl
        (TensorProduct.mk P (Localization.AtPrime p) E 1) :=
      (isLocalizedModule_iff_isBaseChange (S := p.primeCompl) (A := Localization.AtPrime p)
        (f := TensorProduct.mk P (Localization.AtPrime p) E 1)).mpr
        (TensorProduct.isBaseChange (R := P) (M := E) (S := Localization.AtPrime p))
    have h1 : TensorProduct.mk P (Localization.AtPrime p) E 1 x = 0 := by
      have h2 := (hx.map (Algebra.TensorProduct.includeRight (R := P)
        (A := Localization.AtPrime p) (B := E))).eq_zero
      simpa using h2
    obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff (S := p.primeCompl)
      (f := TensorProduct.mk P (Localization.AtPrime p) E 1)).mp h1
    exact s.2 (hle ((Submodule.mem_annihilator_span_singleton _ _).mpr (by simpa [Submonoid.smul_def] using hs)))
  have hfin := minimalPrimes.finite_of_isNoetherianRing P
  obtain ⟨t, htJ, htp⟩ : ∃ t ∈ J, ∀ p ∈ minimalPrimes P, t ∉ p := by
    by_contra hcon
    push Not at hcon
    have hsub : (J : Set P) ⊆ ⋃ i ∈ (↑hfin.toFinset : Set (Ideal P)), ((id i : Ideal P) : Set P) := by
      intro t ht
      obtain ⟨p, hp, htp⟩ := hcon t ht
      exact Set.mem_biUnion (by simpa using hp) htp
    obtain ⟨p, hp, hle⟩ := (Ideal.subset_union_prime (f := id) ⊥ ⊥
      (fun i hi _ _ => (hfin.mem_toFinset.mp hi).1.1)).mp hsub
    exact key p (hfin.mem_toFinset.mp hp) hle
  have hreg : IsSMulRegular P t := by
    intro a b hab
    simp only [smul_eq_mul] at hab
    have hz : t * (a - b) = 0 := by rw [mul_sub, hab, sub_self]
    have hnil : IsNilpotent (a - b) := by
      rw [nilpotent_iff_mem_prime]
      intro q hq
      obtain ⟨p, hp, hpq⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal P)) (J := q) bot_le
      have hpp : p.IsPrime := hp.1.1
      have hmem : t * (a - b) ∈ p := by rw [hz]; exact p.zero_mem
      exact hpq ((hpp.mem_or_mem hmem).resolve_left (htp p hp))
    exact sub_eq_zero.mp hnil.eq_zero
  have htx : t • x = 0 := (Submodule.mem_annihilator_span_singleton _ _).mp htJ
  refine (IsSMulRegular.of_flat hreg : IsSMulRegular E (algebraMap P E t)).right_eq_zero_of_smul ?_
  rw [smul_eq_mul, ← Algebra.smul_def]
  exact htx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReducednessUnderSmoothMaps.isReduced_of_etale {P E : Type u} [CommRing P] [CommRing E] [Algebra P E]
    [IsNoetherianRing P] [IsReduced P] [Algebra.Etale P E] : IsReduced E := by
  refine isReduced_of_flat_of_minimalPrimes (P := P) (E := E) (fun p _ hp => ?_)
  have := Ring.KrullDimLE.of_isLocalization p hp (Localization.AtPrime p)
  let : Field (Localization.AtPrime p) :=
    (Ring.KrullDimLE.isField_of_isReduced (R := Localization.AtPrime p)).toField
  exact Algebra.FormallyUnramified.isReduced_of_field (Localization.AtPrime p) _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReducednessUnderSmoothMaps.isReduced_of_smooth_of_noetherian {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [IsNoetherianRing A] [IsReduced A] [Algebra.Smooth A B] : IsReduced B := by
  obtain ⟨s, hs, hstd⟩ := Algebra.Smooth.exists_span_eq_top_isStandardSmooth A B
  have hloc : ∀ x ∈ s, IsReduced (Localization.Away x) := by
    intro x hx
    have := hstd x hx
    obtain ⟨n, g, -, hg⟩ := RingHom.IsStandardSmooth.exists_etale_mvPolynomial
      (f := algebraMap A (Localization.Away x)) (by simpa [RingHom.isStandardSmooth_algebraMap])
    let : Algebra (MvPolynomial (Fin n) A) (Localization.Away x) := g.toAlgebra
    have : Algebra.Etale (MvPolynomial (Fin n) A) (Localization.Away x) := hg
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReducednessUnderSmoothMaps.isReduced_of_etale (P := MvPolynomial (Fin n) A)
  refine ⟨fun b hb => ?_⟩
  let I : Ideal B := (Submodule.span B {b}).annihilator
  have hsI : Ideal.span s ≤ I.radical := by
    rw [Ideal.span_le]
    intro x hx
    have := hloc x hx
    have h0 : algebraMap B (Localization.Away x) b = 0 :=
      (hb.map (algebraMap B (Localization.Away x))).eq_zero
    obtain ⟨⟨_, k, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers x) _ b).mp h0
    exact ⟨k, (Submodule.mem_annihilator_span_singleton _ _).mpr (by simpa using hm)⟩
  rw [hs] at hsI
  have hI : I = ⊤ := Ideal.radical_eq_top.mp (top_le_iff.mp hsI)
  have h1 : (1 : B) ∈ I := hI ▸ Submodule.mem_top
  simpa using (Submodule.mem_annihilator_span_singleton _ _).mp h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReducednessUnderSmoothMaps.isReduced_of_smooth {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [IsReduced A] [Algebra.Smooth A B] : IsReduced B := by
  obtain ⟨A₀, B₀, _, _, hfg, hsm, ⟨e⟩⟩ := Algebra.Smooth.exists_subalgebra_fg ℤ A B
  have hfin : Algebra.FiniteType ℤ A₀ := (Subalgebra.fg_iff_finiteType A₀).mp hfg
  have hred : IsReduced (B₀ ⊗[A₀] A) := by
    refine IsReduced.tensorProduct_of_flat_of_forall_fg (fun D hD => ?_)
    have h2 : Algebra.FiniteType A₀ D := (Subalgebra.fg_iff_finiteType D).mp hD
    have : Algebra.FiniteType ℤ D := Algebra.FiniteType.trans hfin h2
    have : IsNoetherianRing D := Algebra.FiniteType.isNoetherianRing ℤ D
    have : IsReduced D := isReduced_of_injective D.val Subtype.val_injective
    have : IsReduced (D ⊗[A₀] B₀) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReducednessUnderSmoothMaps.isReduced_of_smooth_of_noetherian (A := D) (B := D ⊗[A₀] B₀)
    exact isReduced_of_injective (Algebra.TensorProduct.comm A₀ B₀ D).toRingEquiv
      (Algebra.TensorProduct.comm A₀ B₀ D).toRingEquiv.injective
  let f : B ≃+* B₀ ⊗[A₀] A :=
    e.toRingEquiv.trans (Algebra.TensorProduct.comm A₀ A B₀).toRingEquiv
  exact isReduced_of_injective f f.injective

private lemma isReduced_of_smooth_of_isAffine {W V : Scheme.{u}} (g : W ⟶ V)
    [AlgebraicGeometry.Smooth g] [IsAffine W] [IsAffine V] [AlgebraicGeometry.IsReduced V] :
    AlgebraicGeometry.IsReduced W := by
  have hg : RingHom.Smooth g.appTop.hom :=
    (HasRingHomProperty.iff_of_isAffine (P := @AlgebraicGeometry.Smooth) (f := g)).mp ‹_›
  let : Algebra Γ(V, ⊤) Γ(W, ⊤) := g.appTop.hom.toAlgebra
  have : Algebra.Smooth Γ(V, ⊤) Γ(W, ⊤) := RingHom.Smooth.toAlgebra hg
  have : _root_.IsReduced Γ(W, ⊤) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReducednessUnderSmoothMaps.isReduced_of_smooth (A := Γ(V, ⊤))
  exact isReduced_of_isAffine_isReduced W

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReducednessUnderSmoothMaps.reduced_of_smooth_over_reduced : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.ReducedOfSmoothOverReduced.{u} := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.ReducedOfSmoothOverReduced
  intro X Y f _ _
  have hcov : ∀ i : Y.affineCover.I₀,
      AlgebraicGeometry.IsReduced (Limits.pullback f (Y.affineCover.f i)) := by
    intro i
    have : IsAffine (Y.affineCover.X i) := Scheme.isAffine_affineCover Y i
    have : AlgebraicGeometry.IsReduced (Y.affineCover.X i) :=
      isReduced_of_isOpenImmersion (Y.affineCover.f i)
    have : ∀ j, AlgebraicGeometry.IsReduced
        ((Limits.pullback f (Y.affineCover.f i)).affineCover.X j) := fun j =>
      isReduced_of_smooth_of_isAffine
        ((Limits.pullback f (Y.affineCover.f i)).affineCover.f j ≫ Limits.pullback.snd f (Y.affineCover.f i))
    exact AlgebraicGeometry.IsReduced.of_openCover (𝒰 := (Limits.pullback f (Y.affineCover.f i)).affineCover)
  have : ∀ i, AlgebraicGeometry.IsReduced ((Y.affineCover.pullback₁ f).X i) := hcov
  exact AlgebraicGeometry.IsReduced.of_openCover (𝒰 := Y.affineCover.pullback₁ f)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReducednessUnderSmoothMaps.SmoothAndEtaleAlgebras
