import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChangeSupplement
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedSections.ReducedOverSmooth

open AlgebraicGeometry CategoryTheory TensorProduct

universe u

section

private theorem vnFieldLoc {K : Type u} [CommRing K] (hK : ∀ x : K, ∃ y, x * x * y = x)
    (M : Ideal K) [M.IsPrime] : IsField (Localization.AtPrime M) := by
  rw [IsLocalRing.isField_iff_maximalIdeal_eq, eq_bot_iff]
  intro z hz
  obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective M.primeCompl z
  rw [IsLocalization.AtPrime.mk'_mem_maximal_iff (Localization.AtPrime M) M] at hz
  rw [Submodule.mem_bot, IsLocalization.mk'_eq_zero_iff]
  obtain ⟨y, hy⟩ := hK x
  have hm : (1 - x * y) ∉ M := by
    intro h
    have h1 : (1 - x * y) + x * y ∈ M := M.add_mem h (M.mul_mem_right y hz)
    rw [sub_add_cancel] at h1
    exact (Ideal.IsPrime.ne_top inferInstance) ((Ideal.eq_top_iff_one M).mpr h1)
  refine ⟨⟨1 - x * y, hm⟩, ?_⟩
  change (1 - x * y) * x = 0
  calc (1 - x * y) * x = x - x * x * y := by ring
    _ = 0 := by rw [hy, sub_self]

private theorem isReducedOfVn {K C : Type u} [CommRing K] [CommRing C] [Algebra K C]
    [Algebra.Etale K C] (hK : ∀ x : K, ∃ y, x * x * y = x) : IsReduced C := by
  refine ⟨fun c hc => ?_⟩
  have hloc : ∀ (M : Ideal K) [M.IsMaximal], IsLocalizedModule M.primeCompl
      (TensorProduct.mk K (Localization.AtPrime M) C 1) := fun M _ =>
    (isLocalizedModule_iff_isBaseChange M.primeCompl (Localization.AtPrime M) _).mpr
      (TensorProduct.isBaseChange K C (Localization.AtPrime M))
  refine Module.eq_of_localization_maximal (fun M _ => Localization.AtPrime M ⊗[K] C)
    (fun M _ => TensorProduct.mk K (Localization.AtPrime M) C 1) c 0 ?_
  intro M hM
  rw [map_zero]
  let : Field (Localization.AtPrime M) := (vnFieldLoc hK M).toField
  have : Algebra.Etale (Localization.AtPrime M) (Localization.AtPrime M ⊗[K] C) :=
    Algebra.Etale.baseChange K C (Localization.AtPrime M)
  have : IsReduced (Localization.AtPrime M ⊗[K] C) :=
    Algebra.FormallyUnramified.isReduced_of_field (Localization.AtPrime M) _
  have hn : IsNilpotent (Algebra.TensorProduct.includeRight c : Localization.AtPrime M ⊗[K] C) :=
    hc.map _
  exact hn.eq_zero

private def KF (P : Type u) [CommRing P] : Type u :=
  ∀ p : PrimeSpectrum P, FractionRing (P ⧸ p.asIdeal)

private noncomputable instance (P : Type u) [CommRing P] : CommRing (KF P) :=
  inferInstanceAs (CommRing (∀ p : PrimeSpectrum P, FractionRing (P ⧸ p.asIdeal)))

private noncomputable def toKF (P : Type u) [CommRing P] : P →+* KF P :=
  Pi.ringHom (f := fun p : PrimeSpectrum P => FractionRing (P ⧸ p.asIdeal)) fun p => (algebraMap (P ⧸ p.asIdeal) (FractionRing (P ⧸ p.asIdeal))).comp
    (Ideal.Quotient.mk p.asIdeal)

private theorem toKF_injective (P : Type u) [CommRing P] [IsReduced P] :
    Function.Injective (toKF P) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hmem : ∀ p : PrimeSpectrum P, x ∈ p.asIdeal := fun p => by
    have h1 : algebraMap (P ⧸ p.asIdeal) (FractionRing (P ⧸ p.asIdeal))
        (Ideal.Quotient.mk p.asIdeal x) = 0 := congrFun hx p
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact IsFractionRing.injective (P ⧸ p.asIdeal) (FractionRing (P ⧸ p.asIdeal))
      (h1.trans (map_zero _).symm)
  have hx' : IsNilpotent x := nilpotent_iff_mem_prime.mpr fun J hJ => hmem ⟨J, hJ⟩
  exact hx'.eq_zero

private theorem etaleReducedGen {P E : Type u} [CommRing P] [CommRing E] [Algebra P E]
    [IsReduced P] [Algebra.Etale P E] : IsReduced E := by
  let : Algebra P (KF P) := (toKF P).toAlgebra
  have hK : ∀ x : KF P, ∃ y, x * x * y = x := by
    intro x
    let x' : ∀ p : PrimeSpectrum P, FractionRing (P ⧸ p.asIdeal) := x
    exact ⟨(fun p => (x' p)⁻¹ : ∀ p : PrimeSpectrum P, FractionRing (P ⧸ p.asIdeal)),
      funext fun p => mul_self_mul_inv (x' p)⟩
  have : Algebra.Etale (KF P) (KF P ⊗[P] E) := Algebra.Etale.baseChange P E (KF P)
  have : IsReduced (KF P ⊗[P] E) := isReducedOfVn hK
  exact isReduced_of_injective (Algebra.TensorProduct.includeRight : E →ₐ[P] KF P ⊗[P] E)
    (Algebra.TensorProduct.includeRight_injective (toKF_injective P))

private theorem stdSmoothReduced {A S : Type u} [CommRing A] [CommRing S] [Algebra A S]
    [IsReduced A] [h : Algebra.IsStandardSmooth A S] : IsReduced S := by
  obtain ⟨ι, σ, _, _, ⟨pr⟩⟩ := h
  have := pr.isStandardSmoothOfRelativeDimension rfl
  obtain ⟨g, hg⟩ :=
    Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial pr.dimension A S
  let : Algebra (MvPolynomial (Fin pr.dimension) A) S := g.toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin pr.dimension) A) S := hg
  exact etaleReducedGen (P := MvPolynomial (Fin pr.dimension) A)

private theorem smoothReducedGen {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [IsReduced A] [Algebra.Smooth A B] : IsReduced B := by
  obtain ⟨s, hs, hloc⟩ := Algebra.Smooth.exists_span_eq_top_isStandardSmooth A B
  refine ⟨fun b hb => ?_⟩
  have key : ∀ r : s, ∃ n : ℕ, (r : B) ^ n • b ∈ (⊥ : Submodule B B) := by
    rintro ⟨r, hr⟩
    have := hloc r hr
    have : IsReduced (Localization.Away r) := stdSmoothReduced (A := A)
    have h0 : algebraMap B (Localization.Away r) b = 0 := (hb.map _).eq_zero
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers r) _ b).mp h0
    exact ⟨n, by simpa [Submodule.mem_bot, smul_eq_mul] using hn⟩
  simpa using Submodule.mem_of_span_eq_top_of_smul_pow_mem (⊥ : Submodule B B) s hs b key

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedSections.isReduced_of_etale {P E : Type u} [CommRing P] [CommRing E] [Algebra P E]
    [IsNoetherianRing P] [IsReduced P] [Algebra.Etale P E] : IsReduced E := by
  exact etaleReducedGen (P := P)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedSections.isReduced_of_smooth_noetherian {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [IsNoetherianRing A] [IsReduced A] [Algebra.Smooth A B] : IsReduced B := by
  exact smoothReducedGen (A := A)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedSections.isReduced_of_smooth {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [IsReduced A] [Algebra.Smooth A B] : IsReduced B := by
  exact smoothReducedGen (A := A)

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.reduced_of_smooth_over_reduced : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedOfSmooth.{u} := by
  intro X Y f _ _
  have hst : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := by
    intro x
    obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := f.base x) (U := ⊤) trivial
    obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := f ⁻¹ᵁ U) hxU
    have hs := (smooth_iff f).mp inferInstance hU hV hVU
    let := (Scheme.Hom.appLE f U V hVU).hom.toAlgebra
    have : Algebra.Smooth Γ(Y, U) Γ(X, V) := hs
    have : _root_.IsReduced Γ(X, V) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedSections.isReduced_of_smooth (A := Γ(Y, U))
    let _ : Algebra Γ(X, V) (X.presheaf.stalk x) :=
      TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hxV⟩
    have := hV.isLocalization_stalk ⟨x, hxV⟩
    exact isReduced_localizationPreserves (hV.primeIdealOf ⟨x, hxV⟩).asIdeal.primeCompl
      (X.presheaf.stalk x) inferInstance
  exact isReduced_of_isReduced_stalk X

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedSections.ReducedOverSmooth
