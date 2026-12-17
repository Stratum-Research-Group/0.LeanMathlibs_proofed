import Desingularization.FunctorialResolution.NormalizedBlowupIdeals.ColonMul
import Desingularization.FunctorialResolution.ConductorPowers.PulledBackIdeals
import Desingularization.FunctorialResolution.NormalizationIsNormal.NormalityOfNormalization
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.FunctorialResolution.Ingredients

def powMulIntegralClosureColonPowPreimage {A : Type u} [CommRing A] (I₀ K Lb : Ideal A) (s d : ℕ) : Set A :=
  {x | algebraMap A (integralClosure A (FractionRing A)) x ∈
    (I₀.map (algebraMap A (integralClosure A (FractionRing A)))) ^ s *
      Ideal.span (integralClosureSet (((K.map (algebraMap A (integralClosure A (FractionRing A)))).colon
        ((Lb.map (algebraMap A (integralClosure A (FractionRing A))) :
          Ideal (integralClosure A (FractionRing A))) : Set (integralClosure A (FractionRing A)))) ^ d))}

def IsPowMulIntegralClosureColonPow {S : Scheme.{u}} (a I₀ K Lb : S.IdealSheafData) (s d : ℕ) : Prop :=
  ∀ U : S.affineOpens, (a.ideal U : Set Γ(S, U.1)) = powMulIntegralClosureColonPowPreimage (I₀.ideal U) (K.ideal U) (Lb.ideal U) s d

def PowMulIntegralClosureColonPowStableUnderLocalization : Prop :=
  ∀ (k : Type u) [Field k] (j : ℕ) (R : Desingularization.FunctorialResolution.FunctorialBlowupTower k j) (W Y : Desingularization.Functorial.Variety k) (w : W.scheme) (y : Y.scheme)
    (a : Desingularization.FunctorialResolution.SmoothMorphism Y W) (ha : a.f y = w) (J I₀ K Lb : (R.localScheme W w).IdealSheafData) (s d : ℕ),
    IsPowMulIntegralClosureColonPow J I₀ K Lb s d →
    IsPowMulIntegralClosureColonPow (J.comap (R.localSchemeMapOfEq a y w ha)) (I₀.comap (R.localSchemeMapOfEq a y w ha))
      (K.comap (R.localSchemeMapOfEq a y w ha)) (Lb.comap (R.localSchemeMapOfEq a y w ha)) s d

end Desingularization.FunctorialResolution.Ingredients

namespace Desingularization.FunctorialResolution.NormalizedBlowupIdeals

open Desingularization.FunctorialResolution.Ingredients Desingularization.FunctorialResolution.IdealIntegralClosure Desingularization.FunctorialResolution.IntegralClosurePowers Desingularization.FunctorialResolution.BlowupLifting

theorem map_colon_ringEquiv {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B) (X Y : Ideal A) :
    (X.colon (Y : Set A)).map (e : A →+* B) =
      (X.map (e : A →+* B)).colon ((Y.map (e : A →+* B) : Ideal B) : Set B) := by
  ext z
  rw [Ideal.map_comap_of_equiv, Ideal.map_comap_of_equiv, Ideal.map_comap_of_equiv]
  simp only [Ideal.mem_comap, Submodule.mem_colon, SetLike.mem_coe, smul_eq_mul]
  constructor
  · intro h w hw
    rw [map_mul]
    exact h _ hw
  · intro h y hy
    have := h (e y) (by simpa using hy)
    simpa using this

private theorem span_integralClosureSet_eq_ideal {C : Type u} [CommRing C] (I : Ideal C) :
    Ideal.span (integralClosureSet I) = integralClosureIdeal I := by
  rw [← coe_integralClosureIdeal, Ideal.span_eq]

private theorem map_integralClosureIdeal_of_ringEquiv {B C : Type u} [CommRing B] [CommRing C] (e : B ≃+* C)
    (J : Ideal B) :
    (integralClosureIdeal J).map (e : B →+* C) = integralClosureIdeal (J.map (e : B →+* C)) := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    exact map_mem_integralClosure_map (e : B →+* C) J hx
  · intro y hy
    have h1 : (e.symm : C →+* B) y ∈ integralClosureIdeal J := by
      have h2 := map_mem_integralClosure_map (e.symm : C →+* B) (J.map (e : B →+* C)) hy
      have h3 : (J.map (e : B →+* C)).map (e.symm : C →+* B) = J := by
        rw [Ideal.map_map]
        have : (e.symm : C →+* B).comp (e : B →+* C) = RingHom.id B := by
          ext b
          simp
        rw [this, Ideal.map_id]
      rw [h3] at h2
      exact h2
    have h4 := Ideal.mem_map_of_mem (e : B →+* C) h1
    simpa using h4

theorem map_pow_mul_integralClosure_colon_pow {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] (g : A →+* B) (e : B ≃+* C)
    (alg : A →+* C) (I₀ K Lb : Ideal A) (KKB : Ideal B)
    (hKK : KKB = (K.map g).colon ((Lb.map g : Ideal B) : Set B)) (s d : ℕ) (halg : alg = (e : B →+* C).comp g) :
    (I₀.map g ^ s * integralClosureIdeal (KKB ^ d)).map (e : B →+* C) =
      I₀.map alg ^ s * Ideal.span (integralClosureSet (((K.map alg).colon ((Lb.map alg : Ideal C) : Set C)) ^ d)) := by
  subst hKK halg
  rw [Ideal.map_mul, Ideal.map_pow, Ideal.map_map, map_integralClosureIdeal_of_ringEquiv, Ideal.map_pow,
    map_colon_ringEquiv, Ideal.map_map, Ideal.map_map, span_integralClosureSet_eq_ideal]

theorem exists_isBlowup_pow_mul_integralClosure (hNP : NormalizedBlowupIntegralClosurePow.{u}) (hNC : NormalizationSectionsEqIntegralClosure.{u})
    {S X : Scheme.{u}} [IsNoetherian S] [IsReduced S] (π : X ⟶ S) [QuasiCompact π] [QuasiSeparated π]
    (K Lb I₀ : S.IdealSheafData) (KK : π.normalization.IdealSheafData)
    (hK : IsNowhereDense (K.support : Set S)) (hπ : IsNormalizedBlowup π K)
    (hEC : Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor (I₀.comap π))
    (hL : Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor (Lb.comap π.fromNormalization))
    (hKL : K.comap π.fromNormalization = Lb.comap π.fromNormalization * KK)
    (hnn : ∀ x : S, ¬ (IsDomain (S.presheaf.stalk x) ∧ IsIntegrallyClosed (S.presheaf.stalk x)) →
      x ∈ I₀.support)
    (hfin : ∀ U : S.affineOpens,
      Module.Finite Γ(S, U.1) (integralClosure Γ(S, U.1) (FractionRing Γ(S, U.1)))) :
    ∃ (a : S.IdealSheafData) (s d : ℕ), Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π a ∧
      (a.support : Set S) ⊆ closure (π.fromNormalization.base ''
        (π.fromNormalization.base ⁻¹' (I₀.support : Set S) ∪ (KK.support : Set π.normalization))) ∧
      IsPowMulIntegralClosureColonPow a I₀ K Lb s d := by
  classical
  have hN : IsNormalScheme π.normalization :=
    isNormal_normalization hNC Desingularization.FunctorialResolution.normalization_isNormal π K hK hπ
  obtain ⟨d₀, hd₀⟩ := hNP S X π K hK hπ
  obtain ⟨J, hJ, hJb⟩ := hd₀ (d₀ + 1) (Nat.le_succ d₀)
  have hJeq : J = (Lb.comap π.fromNormalization) ^ (d₀ + 1) * integralClosurePow KK (d₀ + 1) :=
    integralClosurePow_mul_eq hN (d₀ + 1) hL hKL hJ
  have hblow : Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π.toNormalization
      (integralClosurePow KK (d₀ + 1)) := by
    rw [hJeq] at hJb
    exact isBlowup_of_isBlowup_mul_of_isEffectiveCartier (isEffectiveCartier_pow hL (d₀ + 1)) hJb
  obtain ⟨s, hs⟩ := conductor_pow_of_normalizationEquiv hNC S X π K I₀ hK hπ hnn hfin
  
  obtain ⟨P, hP⟩ : ∃ P : π.normalization.IdealSheafData,
      P = (I₀.comap π.fromNormalization) ^ s * integralClosurePow KK (d₀ + 1) := ⟨_, rfl⟩
  have hPle : ∀ U : S.affineOpens, ∀ y ∈ P.ideal ⟨π.fromNormalization ⁻¹ᵁ U.1, U.2.preimage π.fromNormalization⟩,
      y ∈ ((I₀.comap π.fromNormalization) ^ s).ideal
        ⟨π.fromNormalization ⁻¹ᵁ U.1, U.2.preimage π.fromNormalization⟩ := by
    intro U y hy
    rw [hP, Scheme.IdealSheafData.ideal_mul, Pi.mul_apply] at hy
    exact ((Ideal.mul_le_inf (I := ((I₀.comap π.fromNormalization) ^ s).ideal
      ⟨π.fromNormalization ⁻¹ᵁ U.1, U.2.preimage π.fromNormalization⟩)
      (J := (integralClosurePow KK (d₀ + 1)).ideal
      ⟨π.fromNormalization ⁻¹ᵁ U.1, U.2.preimage π.fromNormalization⟩)).trans inf_le_left) hy
  have hmodP : ∀ U : S.affineOpens,
      ∀ y ∈ P.ideal ⟨π.fromNormalization ⁻¹ᵁ U.1, U.2.preimage π.fromNormalization⟩,
        ∃ x ∈ (P.map π.fromNormalization).ideal U, (π.fromNormalization.app U.1).hom x = y := by
    intro U y hy
    obtain ⟨x, hx⟩ := hs U y (hPle U y hy)
    refine ⟨x, ?_, hx⟩
    rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom]
    rw [Ideal.mem_comap, hx]
    exact hy
  have hcover : ⨆ U : S.affineOpens,
      ((⟨π.fromNormalization ⁻¹ᵁ U.1, U.2.preimage π.fromNormalization⟩ : π.normalization.affineOpens) :
        π.normalization.Opens) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : π.fromNormalization.base x ∈ (⨆ U : S.affineOpens, (U : S.Opens)) := by
      rw [iSup_affineOpens_eq_top S]
      trivial
    obtain ⟨U, hU⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨U, hU⟩
  have hcomap : (P.map π.fromNormalization).comap π.fromNormalization = P := by
    refine le_antisymm (Scheme.IdealSheafData.comap_map_le _ _) ?_
    refine Scheme.IdealSheafData.le_of_iSup_eq_top _ hcover ?_
    intro U y hy
    rw [comap_ideal_preimage_eq_map]
    obtain ⟨x, hx, rfl⟩ := hmodP U y hy
    exact Ideal.mem_map_of_mem _ hx
  have hmod : ∀ U : S.affineOpens, ∀ y ∈ ((P.map π.fromNormalization).comap π.fromNormalization).ideal
      ⟨π.fromNormalization ⁻¹ᵁ U.1, U.2.preimage π.fromNormalization⟩,
        ∃ x ∈ (P.map π.fromNormalization).ideal U, (π.fromNormalization.app U.1).hom x = y := by
    rw [hcomap]
    exact hmodP
  have hinj : ∀ U : S.affineOpens, Function.Injective (π.fromNormalization.app U.1).hom := by
    intro U x y hxy
    obtain ⟨φ, hφ⟩ := hNC S X π K hK hπ U
    have h1 : algebraMap Γ(S, U.1) (integralClosure Γ(S, U.1) (FractionRing Γ(S, U.1))) x =
        algebraMap Γ(S, U.1) (integralClosure Γ(S, U.1) (FractionRing Γ(S, U.1))) y := by
      rw [← hφ, ← hφ, hxy]
    have h2 := congrArg (fun z : integralClosure Γ(S, U.1) (FractionRing Γ(S, U.1)) =>
      (z : FractionRing Γ(S, U.1))) h1
    exact IsFractionRing.injective Γ(S, U.1) (FractionRing Γ(S, U.1)) h2
  have hEC' : Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor
      (I₀.comap (π.toNormalization ≫ π.fromNormalization)) := by
    simpa using hEC
  have hcomapP : (P.map π.fromNormalization).comap π.fromNormalization =
      I₀.comap π.fromNormalization ^ s * integralClosurePow KK (d₀ + 1) := hcomap.trans hP
  have hB := isBlowup_comp_of_comap_eq_pow_mul S π.normalization X π.fromNormalization π.toNormalization
    (integralClosurePow KK (d₀ + 1)) I₀ (P.map π.fromNormalization) s hinj hmod hcomapP hblow hEC'
  refine ⟨P.map π.fromNormalization, s, d₀ + 1, by simpa using hB, ?_, ?_⟩
  · 
    have hsuppP : (P.support : Set π.normalization) ⊆
        π.fromNormalization.base ⁻¹' (I₀.support : Set S) ∪ (KK.support : Set π.normalization) := by
      have hKK : (integralClosurePow KK (d₀ + 1)).support ≤ KK.support := by
        have hle : KK ^ (d₀ + 1) ≤ integralClosurePow KK (d₀ + 1) := by
          rw [Scheme.IdealSheafData.le_def]
          intro V x hx
          rw [idealSheafData_ideal_pow] at hx
          rw [integralClosurePow_ideal]
          exact mem_integralClosureSet_of_integral _ _ (IsIntegralOverIdeal.of_mem hx)
        have := Scheme.IdealSheafData.support_antitone hle
        rwa [Scheme.IdealSheafData.support_pow_succ] at this
      have hI : ((I₀.comap π.fromNormalization) ^ s).support ≤ (I₀.comap π.fromNormalization).support :=
        support_pow_le _ _
      intro x hx
      rw [hP, Scheme.IdealSheafData.support_mul] at hx
      rcases hx with hx | hx
      · left
        have := hI hx
        rw [Scheme.IdealSheafData.support_comap] at this
        exact this
      · right
        exact hKK hx
    rw [Scheme.IdealSheafData.support_map, TopologicalSpace.Closeds.coe_closure]
    exact closure_mono (Set.image_mono hsuppP)
  · 
    intro U
    obtain ⟨φ, hφ⟩ := hNC S X π K hK hπ U
    have halg : algebraMap Γ(S, U.1) (integralClosure Γ(S, U.1) (FractionRing Γ(S, U.1))) =
        (φ : _ →+* _).comp (π.fromNormalization.app U.1).hom :=
      RingHom.ext fun x => (hφ x).symm
    have hKKV : KK.ideal ⟨π.fromNormalization ⁻¹ᵁ U.1, U.2.preimage π.fromNormalization⟩ =
        ((K.ideal U).map (π.fromNormalization.app U.1).hom).colon
          (((Lb.ideal U).map (π.fromNormalization.app U.1).hom : Ideal _) : Set _) := by
      have h1 := colon_mul_eq (KK := KK) hL ⟨π.fromNormalization ⁻¹ᵁ U.1, U.2.preimage π.fromNormalization⟩
      have h2 : (Lb.comap π.fromNormalization).ideal ⟨π.fromNormalization ⁻¹ᵁ U.1, U.2.preimage π.fromNormalization⟩ *
          KK.ideal ⟨π.fromNormalization ⁻¹ᵁ U.1, U.2.preimage π.fromNormalization⟩ =
          (K.ideal U).map (π.fromNormalization.app U.1).hom := by
        rw [← comap_ideal_preimage_eq_map, hKL]
        rfl
      rw [← h1, h2, comap_ideal_preimage_eq_map]
    have hPV : P.ideal ⟨π.fromNormalization ⁻¹ᵁ U.1, U.2.preimage π.fromNormalization⟩ =
        ((I₀.ideal U).map (π.fromNormalization.app U.1).hom) ^ s *
          integralClosureIdeal (KK.ideal ⟨π.fromNormalization ⁻¹ᵁ U.1, U.2.preimage π.fromNormalization⟩ ^ (d₀ + 1)) := by
      rw [hP, Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
      rw [idealSheafData_ideal_pow, comap_ideal_preimage_eq_map, integralClosurePow_ideal]
    have key := map_pow_mul_integralClosure_colon_pow (π.fromNormalization.app U.1).hom φ
      (algebraMap Γ(S, U.1) (integralClosure Γ(S, U.1) (FractionRing Γ(S, U.1))))
      (I₀.ideal U) (K.ideal U) (Lb.ideal U) _ hKKV s (d₀ + 1) halg
    rw [← hPV] at key
    rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom]
    ext x
    simp only [powMulIntegralClosureColonPowPreimage, Set.mem_ofPred_eq, SetLike.mem_coe, Ideal.mem_comap]
    rw [← key, Ideal.map_comap_of_equiv, Ideal.mem_comap, ← hφ x, RingEquiv.symm_apply_apply]

end Desingularization.FunctorialResolution.NormalizedBlowupIdeals
