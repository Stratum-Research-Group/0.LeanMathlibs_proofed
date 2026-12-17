import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.JacobianNormLowerBound
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PowerSeriesLiftAndJacobian
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallTransportProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverseChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart
universe u

section
variable {p : ℕ} {n n₀ : ℕ} {S : Type u} {S' S'' : Type u} [CommRing S] [CommRing S'] [CommRing S'']

noncomputable def mapLogChart (C : LogChart n S') (f : S' →+* S'') (he : f.FormallyEtale) (hf : f.EssFiniteType) :
    LogChart n S'' where
  xs := C.xs
  τ := f.comp C.τ
  etale := RingHom.FormallyEtale.comp C.etale he
  eft := RingHom.EssFiniteType.comp C.eft hf
  α := C.α
  α_pos := C.α_pos
  α_zero := C.α_zero
  g := f C.g

theorem mapLogChart_coord (C : LogChart n S') (f : S' →+* S'') (he : f.FormallyEtale) (hf : f.EssFiniteType) (i : Fin n) :
    (mapLogChart C f he hf).coord i = f (C.coord i) := rfl

theorem mapLogChart_equation (C : LogChart n S') (f : S' →+* S'') (he : f.FormallyEtale) (hf : f.EssFiniteType) :
    (mapLogChart C f he hf).equation p = f (C.equation p) := by
  simp only [LogChart.equation, map_sub, map_mul, map_natCast, map_prod, map_pow, mapLogChart_coord]
  rfl

noncomputable def mapLogChartHom {C₀ : LogChart n₀ S} {C₁ : LogChart n S'} {C₂ : LogChart n S''} (L : LogChartHom p C₀ C₁) (f : S' →+* S'')
    (hxs : C₂.xs = C₁.xs) (ht : ∀ i, C₂.coord i = f (C₁.coord i)) (hα : C₂.α = C₁.α) (hFF : C₂.equation p = f (C₁.equation p)) :
    LogChartHom p C₀ C₂ where
  Φ := f.comp L.Φ
  a := L.a
  a_zero := fun i l hl => L.a_zero i l (hxs ▸ hl)
  u := fun i => f (L.u i)
  u_unit := fun i => (L.u_unit i).map f
  hx := fun i hi => by
    rw [RingHom.comp_apply, L.hx i hi, map_mul, map_prod]
    simp only [map_pow, ht]
  v := f L.v
  v_unit := L.v_unit.map f
  map_relation := by rw [RingHom.comp_apply, L.map_relation, map_mul, hFF]
  wπ := f L.wπ
  wπ_unit := L.wπ_unit.map f
  hπ := by
    rw [RingHom.comp_apply, L.hπ, map_mul, map_prod, hα]
    simp only [map_pow, ht]

theorem mapLogChartHom_toRingHom {C₀ : LogChart n₀ S} {C₁ : LogChart n S'} {C₂ : LogChart n S''} (L : LogChartHom p C₀ C₁) (f : S' →+* S'')
    (hxs : C₂.xs = C₁.xs) (ht : ∀ i, C₂.coord i = f (C₁.coord i)) (hα : C₂.α = C₁.α) (hFF : C₂.equation p = f (C₁.equation p)) :
    (mapLogChartHom L f hxs ht hα hFF).Φ = f.comp L.Φ := rfl

theorem formallyEtale_algebraMap_localizationAway (h : S') : (algebraMap S' (Localization.Away h)).FormallyEtale :=
  RingHom.formallyEtale_algebraMap.2 (Algebra.FormallyEtale.of_isLocalization (Submonoid.powers h))

theorem essFiniteType_algebraMap_localizationAway (h : S') : (algebraMap S' (Localization.Away h)).EssFiniteType :=
  RingHom.essFiniteType_algebraMap.2 (Algebra.EssFiniteType.of_isLocalization _ (Submonoid.powers h))
end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {S' : Type u} [CommRing S']

theorem isUnit_inclusion_adjoinInv {A' : Subalgebra Λ K} (x : A') (h0 : (x : K) ≠ 0) :
    IsUnit (Subalgebra.inclusion (le_adjoinInv A' (x : K)) x) :=
  ⟨⟨_, ⟨(x : K)⁻¹, inv_mem_adjoinInv A' _⟩, Subtype.ext (mul_inv_cancel₀ h0), Subtype.ext (inv_mul_cancel₀ h0)⟩, rfl⟩

noncomputable def localizationAwayLift {A' : Subalgebra Λ K} (σ' : S' →+* A') (h : S') (h0 : ((σ' h : A') : K) ≠ 0) :
    Localization.Away h →+* adjoinInv A' ((σ' h : A') : K) :=
  IsLocalization.Away.lift h (g := (Subalgebra.inclusion (le_adjoinInv A' ((σ' h : A') : K))).toRingHom.comp σ')
    (isUnit_inclusion_adjoinInv (σ' h) h0)

variable {A' : Subalgebra Λ K} (σ' : S' →+* A') (h : S') (h0 : ((σ' h : A') : K) ≠ 0)

theorem localizationAwayLift_algebraMap (s : S') : ((localizationAwayLift σ' h h0 (algebraMap S' _ s) : adjoinInv A' _) : K) = ((σ' s : A') : K) := by
  rw [localizationAwayLift, IsLocalization.Away.lift_eq]; rfl

theorem localizationAwayLift_mul_pow_eq (x : Localization.Away h) (s : S') (k : ℕ) (e : x * algebraMap S' _ (h ^ k) = algebraMap S' _ s) :
    ((localizationAwayLift σ' h h0 x : adjoinInv A' _) : K) * ((σ' h : A') : K) ^ k = ((σ' s : A') : K) := by
  have e2 := congrArg (fun y => ((localizationAwayLift σ' h h0 y : adjoinInv A' _) : K)) e
  simp only [map_mul, MulMemClass.coe_mul, localizationAwayLift_algebraMap, map_pow, SubmonoidClass.coe_pow] at e2
  exact e2

theorem exists_localizationAwayLift_mul_pow_eq (x : Localization.Away h) : ∃ (s : S') (k : ℕ),
    x * algebraMap S' _ (h ^ k) = algebraMap S' _ s ∧
    ((localizationAwayLift σ' h h0 x : adjoinInv A' _) : K) * ((σ' h : A') : K) ^ k = ((σ' s : A') : K) := by
  obtain ⟨⟨s, m⟩, e⟩ := IsLocalization.surj (Submonoid.powers h) x
  obtain ⟨k, hk⟩ := m.2
  have hk' : h ^ k = (m : S') := hk
  have e' : x * algebraMap S' _ (h ^ k) = algebraMap S' _ s := by rw [hk']; exact e
  exact ⟨s, k, e', localizationAwayLift_mul_pow_eq σ' h h0 x s k e'⟩

theorem mk_pow_mul_algebraMap_pow (s : S') (k : ℕ) :
    IsLocalization.mk' (Localization.Away h) s (⟨h ^ k, k, rfl⟩ : Submonoid.powers h) * algebraMap S' _ (h ^ k) =
      algebraMap S' _ s :=
  IsLocalization.mk'_spec (Localization.Away h) s (⟨h ^ k, k, rfl⟩ : Submonoid.powers h)

theorem localizationAwayLift_surjective (hsurj : Function.Surjective σ') : Function.Surjective (localizationAwayLift σ' h h0) := by
  rintro ⟨y, hy⟩
  obtain ⟨k, hk⟩ := (mem_adjoinInv_iff (σ' h).2 h0).1 hy
  obtain ⟨s, hs⟩ := hsurj ⟨_, hk⟩
  refine ⟨IsLocalization.mk' _ s (⟨h ^ k, k, rfl⟩ : Submonoid.powers h), Subtype.ext ?_⟩
  have e2 := localizationAwayLift_mul_pow_eq σ' h h0 _ s k (mk_pow_mul_algebraMap_pow h s k)
  rw [hs] at e2
  exact mul_right_cancel₀ (pow_ne_zero k h0) (e2.trans (mul_comm _ _))

theorem ker_localizationAwayLift (F : S') (hker : RingHom.ker σ' = Ideal.span {F}) :
    RingHom.ker (localizationAwayLift σ' h h0) = Ideal.span {algebraMap S' (Localization.Away h) F} := by
  apply le_antisymm
  · intro x hx
    obtain ⟨s, k, e1, e2⟩ := exists_localizationAwayLift_mul_pow_eq σ' h h0 x
    rw [RingHom.mem_ker] at hx
    rw [hx, ZeroMemClass.coe_zero, zero_mul] at e2
    have hs : s ∈ RingHom.ker σ' := by rw [RingHom.mem_ker]; exact Subtype.ext e2.symm
    rw [hker, Ideal.mem_span_singleton'] at hs
    obtain ⟨c, rfl⟩ := hs
    obtain ⟨w, hw⟩ := IsLocalization.map_units (Localization.Away h) (⟨h ^ k, k, rfl⟩ : Submonoid.powers h)
    have hw' : (w : Localization.Away h) = algebraMap S' _ (h ^ k) := hw
    rw [Ideal.mem_span_singleton']
    refine ⟨algebraMap S' _ c * ↑w⁻¹, ?_⟩
    have : x = algebraMap S' _ (c * F) * ↑w⁻¹ := by
      rw [← e1, ← hw', mul_assoc, Units.mul_inv, mul_one]
    rw [this, map_mul]; ring
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    apply Subtype.ext
    rw [localizationAwayLift_algebraMap, ZeroMemClass.coe_zero]
    have : F ∈ RingHom.ker σ' := hker ▸ Ideal.subset_span rfl
    rw [RingHom.mem_ker.1 this, ZeroMemClass.coe_zero]
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway
