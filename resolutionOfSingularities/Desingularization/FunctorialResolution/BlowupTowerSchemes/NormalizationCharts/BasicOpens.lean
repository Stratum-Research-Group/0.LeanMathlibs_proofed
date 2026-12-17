import Desingularization.FunctorialResolution.BlowupTowerSchemes.NormalizationCharts.SectionsEquiv
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.FunctorialResolution.BlowupTowerSchemes.NormalizationCharts

variable {A : Type u} [CommRing A]

theorem mem_nonZeroDivisors_of_isUnit_map {R K' : Type u} [CommRing R] [CommRing K'] (κ : R →+* K') (hinj : Function.Injective κ)
    {y : R} (hy : IsUnit (κ y)) : y ∈ nonZeroDivisors R := by
  have key : ∀ z : R, z * y = 0 → z = 0 := by
    intro z hz
    apply hinj
    have h1 : κ z * κ y = 0 := by rw [← map_mul, hz, map_zero]
    rw [map_zero]
    exact hy.mul_left_eq_zero.mp h1
  refine mem_nonZeroDivisors_iff.mpr ⟨fun z hz => key z ?_, key⟩
  rwa [mul_comm] at hz

theorem dense_iSup_basicOpen {X : Scheme.{u}} {κ : Type u} (W : κ → X.Opens) (hW : ∀ c, IsAffineOpen (W c))
    (hcov : ⨆ c, W c = ⊤) (s : ∀ c, Γ(X, W c)) (hs : ∀ c, s c ∈ nonZeroDivisors Γ(X, W c))
    (hred : ∀ c, IsReduced Γ(X, W c)) : Dense (((⨆ c, X.basicOpen (s c) : X.Opens)) : Set X) := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨x, hxU⟩
  have hxtop : x ∈ (⊤ : X.Opens) := trivial
  rw [← hcov] at hxtop
  obtain ⟨c, hc⟩ := TopologicalSpace.Opens.mem_iSup.mp hxtop
  obtain ⟨g, hgle, hxg⟩ := (hW c).exists_basicOpen_le (V := ⟨U, hU⟩) ⟨x, hxU⟩ hc
  have hne : X.basicOpen (g * s c) ≠ ⊥ := by
    intro hbot
    have hpre : PrimeSpectrum.basicOpen (g * s c) = ⊥ := by
      rw [← (hW c).fromSpec_preimage_basicOpen, hbot]
      rfl
    have hnil : IsNilpotent (g * s c) := (PrimeSpectrum.basicOpen_eq_bot_iff _).mp hpre
    have h0 : g * s c = 0 := hnil.eq_zero
    have hg0 : g = 0 := (mul_right_mem_nonZeroDivisors_eq_zero_iff (hs c)).mp h0
    rw [hg0, Scheme.basicOpen_zero] at hxg
    exact hxg
  obtain ⟨y, hy⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty _).mp hne
  rw [Scheme.basicOpen_mul] at hy
  refine ⟨y, hgle hy.1, ?_⟩
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨c, hy.2⟩

private theorem bijective_away_map_of_mul_mem {R S Rt St : Type u} [CommRing R] [CommRing S] [CommRing Rt]
    [CommRing St] [Algebra R Rt] [Algebra S St] (φ : R →+* S) (t : R) [IsLocalization.Away t Rt]
    [IsLocalization.Away (φ t) St] (hφ : Function.Injective φ) (hmul : ∀ y : S, ∃ r : R, φ r = φ t * y) :
    Function.Bijective (IsLocalization.Away.map Rt St φ t) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨r, ⟨_, n, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers t) x
    rw [IsLocalization.Away.map, IsLocalization.map_mk', IsLocalization.mk'_eq_zero_iff] at hx
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := hx
    have hk' : φ (t ^ k * r) = 0 := by rw [map_mul, map_pow]; exact hk
    rw [IsLocalization.mk'_eq_zero_iff]
    exact ⟨⟨t ^ k, k, rfl⟩, (map_eq_zero_iff φ hφ).mp hk'⟩
  · intro y
    obtain ⟨⟨s, ⟨_, n, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (φ t)) y
    obtain ⟨r, hr⟩ := hmul s
    refine ⟨IsLocalization.mk' Rt r (⟨t ^ (n + 1), n + 1, rfl⟩ : Submonoid.powers t), ?_⟩
    rw [IsLocalization.Away.map, IsLocalization.map_mk', IsLocalization.mk'_eq_iff_eq]
    congr 1
    simp only [map_pow, hr]
    ring

theorem isIso_over_basicOpen {B : Scheme.{u}} (f : Spec (CommRingCat.of (FractionRing A)) ⟶ B) [QuasiCompact f]
    [QuasiSeparated f] (V : B.Opens) (hV : IsAffineOpen V) (h : f ⁻¹ᵁ V = ⊤) (T : Subalgebra A (FractionRing A))
    (hinj : Function.Injective (genericSection f V h)) (hrange : ∀ x, x ∈ T ↔ ∃ y, genericSection f V h y = x) (t : Γ(B, V))
    (ht : IsUnit (genericSection f V h t))
    (hcond : ∀ x : FractionRing A, IsIntegral T x → ∃ a ∈ T, a = genericSection f V h t * x) :
    IsIso (f.fromNormalization ∣_ (B.basicOpen t)) := by
  letI := (f.app V).hom.toAlgebra
  have hD : IsAffineOpen (B.basicOpen t) := hV.basicOpen t
  rw [isIso_morphismRestrict_iff_isIso_app _ hD]
  have hpre : IsAffineOpen (f.fromNormalization ⁻¹ᵁ V) := hV.preimage f.fromNormalization
  have happ : ∀ r : Γ(B, V), f.fromNormalization.app V r =
      (f.normalizationObjIso hV).inv (algebraMap Γ(B, V) (integralClosure Γ(B, V)
        Γ(Spec (CommRingCat.of (FractionRing A)), f ⁻¹ᵁ V)) r) := by
    intro r
    rw [f.fromNormalization_app hV]
    rfl
  have hinj' : Function.Injective (f.fromNormalization.app V).hom := by
    intro a b hab
    change f.fromNormalization.app V a = f.fromNormalization.app V b at hab
    rw [happ, happ] at hab
    have h1 := congrArg (fun z => ((f.normalizationObjIso hV).hom z : Γ(Spec (CommRingCat.of (FractionRing A)), f ⁻¹ᵁ V))) hab
    simp only [Iso.inv_hom_id_apply] at h1
    apply hinj
    rw [genericSection_eq, genericSection_eq]
    congr 1
  have hmul : ∀ y : Γ(f.normalization, f.fromNormalization ⁻¹ᵁ V), ∃ r : Γ(B, V),
      (f.fromNormalization.app V).hom r = (f.fromNormalization.app V).hom t * y := by
    intro y
    set z := (f.normalizationObjIso hV).hom y with hzdef
    have hz : IsIntegral Γ(B, V) (z : Γ(Spec (CommRingCat.of (FractionRing A)), f ⁻¹ᵁ V)) := z.2
    have hzT := (isIntegral_iff f V h T hinj hrange _).mp hz
    obtain ⟨a, haT, ha⟩ := hcond _ hzT
    obtain ⟨r, hr⟩ := (hrange a).mp haT
    refine ⟨r, ?_⟩
    change f.fromNormalization.app V r = f.fromNormalization.app V t * y
    have hy : (f.normalizationObjIso hV).inv z = y := by
      rw [hzdef, Iso.hom_inv_id_apply]
    rw [happ, happ, ← hy, ← map_mul]
    congr 1
    apply Subtype.ext
    apply (fractionFieldSectionsEquiv (f ⁻¹ᵁ V) h).injective
    rw [Subalgebra.coe_mul, map_mul]
    change fractionFieldSectionsEquiv (f ⁻¹ᵁ V) h (f.app V r) =
      fractionFieldSectionsEquiv (f ⁻¹ᵁ V) h (f.app V t) * _
    rw [← genericSection_eq, ← genericSection_eq, hr, ha]
  letI := hV.isLocalization_basicOpen t
  letI := hpre.isLocalization_basicOpen (f.fromNormalization.app V t)
  rw [hV.app_basicOpen_eq_away_map f.fromNormalization hpre t]
  refine @IsIso.comp_isIso _ _ _ _ _ _ _ ?_ inferInstance
  rw [ConcreteCategory.isIso_iff_bijective]
  exact bijective_away_map_of_mul_mem _ t hinj' hmul

end Desingularization.FunctorialResolution.BlowupTowerSchemes.NormalizationCharts
