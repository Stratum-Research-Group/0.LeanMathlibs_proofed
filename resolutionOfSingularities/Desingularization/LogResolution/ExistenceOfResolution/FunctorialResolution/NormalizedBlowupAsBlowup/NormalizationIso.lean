import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.BlowupConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationEquivIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.NormalizationIso
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.exists_algebraMap_eq_of_isIntegral_of_local {A : Type u} [CommRing A]
    (hloc : ∀ (m : Ideal A) [m.IsPrime], m.IsMaximal →
      IsDomain (Localization.AtPrime m) ∧ IsIntegrallyClosed (Localization.AtPrime m))
    (x : FractionRing A) (hx : _root_.IsIntegral A x) : ∃ a : A, algebraMap A (FractionRing A) a = x := by
  classical
  let c : Ideal A := Submodule.comap
    ((LinearMap.mulRight A x).comp (Algebra.linearMap A (FractionRing A)))
    (LinearMap.range (Algebra.linearMap A (FractionRing A)))
  have hmemc : ∀ a : A, a ∈ c ↔ ∃ b : A, algebraMap A (FractionRing A) b = algebraMap A _ a * x := by
    intro a
    simp [c, Submodule.mem_comap, LinearMap.mem_range]
  suffices hc : c = ⊤ by
    obtain ⟨b, hb⟩ := (hmemc 1).1 (hc ▸ Submodule.mem_top)
    exact ⟨b, by rw [hb, map_one, one_mul]⟩
  by_contra hc
  obtain ⟨m, hm, hcm⟩ := Ideal.exists_le_maximal c hc
  have := hm.isPrime
  obtain ⟨hD, hIC⟩ := hloc m hm
  obtain ⟨⟨b, t⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) x
  let g : A →+* (FractionRing (Localization.AtPrime m)) :=
    (algebraMap (Localization.AtPrime m) (FractionRing (Localization.AtPrime m))).comp
      (algebraMap A (Localization.AtPrime m))
  have hg : ∀ s : nonZeroDivisors A, IsUnit (g s) := by
    intro s
    refine IsUnit.mk0 _ ?_
    intro h0
    have h1 : algebraMap A (Localization.AtPrime m) (s : A) = 0 := by
      apply IsFractionRing.injective (Localization.AtPrime m) (FractionRing (Localization.AtPrime m))
      rw [map_zero]; exact h0
    obtain ⟨u, hu⟩ := (IsLocalization.map_eq_zero_iff m.primeCompl (Localization.AtPrime m) _).1 h1
    have hu0 : (u : A) = 0 := (mem_nonZeroDivisors_iff.1 s.2).1 u (by rw [mul_comm]; exact hu)
    exact u.2 (hu0 ▸ m.zero_mem)
  let ψ : FractionRing A →+* (FractionRing (Localization.AtPrime m)) := IsLocalization.lift hg
  have hψ : ψ.comp (algebraMap A (FractionRing A)) = g := IsLocalization.lift_comp hg
  have hψx : _root_.IsIntegral (Localization.AtPrime m) (ψ (IsLocalization.mk' (FractionRing A) b t)) :=
    IsIntegral.map_of_comp_eq (algebraMap A (Localization.AtPrime m)) ψ (by rw [hψ]) hx
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hψx
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective m.primeCompl y
  have key : algebraMap A (Localization.AtPrime m) (b * s) =
      algebraMap A (Localization.AtPrime m) (a * t) := by
    apply IsFractionRing.injective (Localization.AtPrime m) (FractionRing (Localization.AtPrime m))
    have e1 : g b = g t * ψ (IsLocalization.mk' (FractionRing A) b t) :=
      (IsLocalization.lift_mk'_spec hg b _ t).1 rfl
    have e2 := IsLocalization.mk'_spec (Localization.AtPrime m) a s
    have e3 : algebraMap (Localization.AtPrime m) (FractionRing (Localization.AtPrime m))
        (IsLocalization.mk' (Localization.AtPrime m) a s) * g s = g a := by
      simp only [g, RingHom.comp_apply, ← map_mul, e2]
    calc algebraMap (Localization.AtPrime m) (FractionRing (Localization.AtPrime m))
          (algebraMap A (Localization.AtPrime m) (b * s)) = g b * g s := by simp [g]
      _ = g t * (algebraMap (Localization.AtPrime m) (FractionRing (Localization.AtPrime m))
          (IsLocalization.mk' (Localization.AtPrime m) a s) * g s) := by rw [e1, ← hy]; ring
      _ = g t * g a := by rw [e3]
      _ = algebraMap (Localization.AtPrime m) (FractionRing (Localization.AtPrime m))
          (algebraMap A (Localization.AtPrime m) (a * t)) := by simp [g]; ring
  obtain ⟨u, hu⟩ := (IsLocalization.eq_iff_exists m.primeCompl (Localization.AtPrime m)).1 key
  have hmem : (u : A) * s ∈ c := by
    rw [hmemc]
    refine ⟨u * a, ?_⟩
    have ht : IsUnit (algebraMap A (FractionRing A) t) := IsLocalization.map_units _ t
    apply ht.mul_right_cancel
    rw [mul_assoc, IsLocalization.mk'_spec, ← map_mul, ← map_mul]
    congr 1
    calc (u : A) * a * t = u * (a * t) := by ring
      _ = u * (b * s) := hu.symm
      _ = u * s * b := by ring
  have := hcm hmem
  rcases hm.isPrime.mem_or_mem this with h | h
  · exact u.2 h
  · exact s.2 h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.isReduced_of_isNormalScheme' {X : Scheme.{u}} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme X) : IsReduced X := by
  have : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := fun x => by
    have := (h x).1; infer_instance
  exact isReduced_of_isReduced_stalk X

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.nonempty_stalk_ringEquiv_localization {S : Scheme.{u}} {U : S.Opens} (hU : IsAffineOpen U) (p : PrimeSpectrum Γ(S, U)) :
    Nonempty (S.presheaf.stalk (hU.fromSpec p) ≃+* Localization.AtPrime p.asIdeal) := by
  have hp : hU.fromSpec p ∈ U := by
    have h1 : hU.fromSpec p ∈ Set.range hU.fromSpec := Set.mem_range_self (f := hU.fromSpec) p
    rw [hU.range_fromSpec] at h1
    exact h1
  let _ : Algebra Γ(S, U) (S.presheaf.stalk (hU.fromSpec p)) :=
    TopCat.Presheaf.algebra_section_stalk S.presheaf ⟨hU.fromSpec p, hp⟩
  have _ : IsLocalization.AtPrime (S.presheaf.stalk (hU.fromSpec p)) p.asIdeal :=
    hU.isLocalization_stalk' p hp
  exact ⟨(IsLocalization.algEquiv p.asIdeal.primeCompl (S.presheaf.stalk (hU.fromSpec p))
    (Localization.AtPrime p.asIdeal)).toRingEquiv⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.localization_isDomain_isIntegrallyClosed_of_normal {S : Scheme.{u}} (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme S) (U : S.affineOpens) (m : Ideal Γ(S, U.1))
    [hm : m.IsPrime] : IsDomain (Localization.AtPrime m) ∧ IsIntegrallyClosed (Localization.AtPrime m) := by
  have hUa : IsAffineOpen U.1 := U.2
  obtain ⟨e⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.nonempty_stalk_ringEquiv_localization hUa ⟨m, hm⟩
  obtain ⟨hD, hI⟩ := hS (hUa.fromSpec ⟨m, hm⟩)
  exact ⟨MulEquiv.isDomain _ e.symm.toMulEquiv, IsIntegrallyClosed.of_equiv e⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.isIso_fromNormalization_of_isNormalizedBlowup : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.NormalizationIsoOfNormalizedBlowup.{u} := by
  intro S W _ π _ _ K hS hK h
  have : IsReduced S := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.isReduced_of_isNormalScheme' hS
  have hU : ∀ U : S.affineOpens, IsIso (π.fromNormalization ∣_ U.1) := by
    intro U
    rw [isIso_morphismRestrict_iff_isIso_app _ U.2]
    obtain ⟨φ, hφ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.normalizationEquivIntegralClosure S W π K hK h U
    have hsurj : Function.Surjective
        (algebraMap Γ(S, U.1) (integralClosure Γ(S, U.1) (FractionRing Γ(S, U.1)))) := by
      rintro ⟨x, hx⟩
      obtain ⟨a, ha⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.exists_algebraMap_eq_of_isIntegral_of_local (fun m _ _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.localization_isDomain_isIntegrallyClosed_of_normal hS U m) x hx
      exact ⟨a, Subtype.ext ha⟩
    have hinj : Function.Injective
        (algebraMap Γ(S, U.1) (integralClosure Γ(S, U.1) (FractionRing Γ(S, U.1)))) := by
      intro a b hab
      apply IsFractionRing.injective Γ(S, U.1) (FractionRing Γ(S, U.1))
      exact congrArg Subtype.val hab
    have hbij : Function.Bijective (π.fromNormalization.app U.1) := by
      constructor
      · intro a b hab
        apply hinj
        rw [← hφ, ← hφ]
        exact congrArg φ hab
      · intro z
        obtain ⟨a, ha⟩ := hsurj (φ z)
        exact ⟨a, φ.injective (by rw [hφ, ha])⟩
    exact (ConcreteCategory.isIso_iff_bijective _).2 hbij
  exact IsZariskiLocalAtTarget.of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme)
    (fun U : S.affineOpens => U.1) (iSup_affineOpens_eq_top S) hU

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.NormalizationIso
