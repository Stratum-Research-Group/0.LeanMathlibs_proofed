import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalityUnderSmoothMaps.LocalizationsOfSmoothAlgebras
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupBaseChangeSupplement
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegrallyClosedSmoothAlgebras.SmoothTensorIntegralClosure
open TensorProduct IsLocalRing

section

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegrallyClosedSmoothAlgebras.isIntegrallyClosed_of_localizations {R : Type*} [CommRing R] {ι : Type*} (M : ι → Submonoid R) (L : ι → Type*)
    [∀ i, CommRing (L i)] [∀ i, Algebra R (L i)] (hL : ∀ i, IsLocalization (M i) (L i))
    (hic : ∀ i, IsIntegrallyClosed (L i)) (hcov : ∀ m : Ideal R, m.IsMaximal → ∃ i, ∀ x ∈ M i, x ∉ m) :
    IsIntegrallyClosed R := by
  rw [isIntegrallyClosed_iff (FractionRing R)]
  intro x hx
  let J : Ideal R := Submodule.comap (LinearMap.toSpanSingleton R (FractionRing R) x)
    (LinearMap.range (Algebra.linearMap R (FractionRing R)))
  by_cases hJ : J = ⊤
  · obtain ⟨y, hy⟩ := (show (1 : R) ∈ J from hJ ▸ Submodule.mem_top)
    exact ⟨y, by simpa using hy⟩
  exfalso
  obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal J hJ
  obtain ⟨i, hi⟩ := hcov m hm
  have := hL i
  have := hic i
  have hle : nonZeroDivisors R ≤ (nonZeroDivisors (L i)).comap (algebraMap R (L i)) := by
    intro s hs
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_right]
    intro z hz
    obtain ⟨⟨a, u⟩, rfl⟩ := IsLocalization.mk'_surjective (M i) z
    rw [mul_comm, IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_zero_iff] at hz
    obtain ⟨c, hc⟩ := hz
    rw [IsLocalization.mk'_eq_zero_iff]
    exact ⟨c, mem_nonZeroDivisors_iff_right.mp hs _ (by rw [← hc]; ring)⟩
  let φ : FractionRing R →+* FractionRing (L i) :=
    IsLocalization.map (FractionRing (L i)) (algebraMap R (L i)) hle
  have hφ : φ.comp (algebraMap R (FractionRing R)) =
      (algebraMap (L i) (FractionRing (L i))).comp (algebraMap R (L i)) := IsLocalization.map_comp _
  obtain ⟨p, hpm, hp⟩ := hx
  have hint : IsIntegral (L i) (φ x) := ⟨p.map (algebraMap R (L i)), hpm.map _, by
    rw [Polynomial.eval₂_map, ← hφ, ← Polynomial.hom_eval₂, hp, map_zero]⟩
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  obtain ⟨⟨a, u⟩, rfl⟩ := IsLocalization.mk'_surjective (M i) y
  set z := algebraMap R (FractionRing R) u * x - algebraMap R (FractionRing R) a
  have hz : φ z = 0 := by
    simp only [z, map_sub, map_mul, ← hy]
    rw [← RingHom.comp_apply, ← RingHom.comp_apply, hφ, RingHom.comp_apply, RingHom.comp_apply, ← map_mul,
      mul_comm, IsLocalization.mk'_spec, sub_self]
  obtain ⟨⟨c, s⟩, hcs⟩ := IsLocalization.surj (nonZeroDivisors R) z
  have h1 : algebraMap (L i) (FractionRing (L i)) (algebraMap R (L i) c) = 0 := by
    rw [← RingHom.comp_apply, ← hφ, RingHom.comp_apply, ← hcs, map_mul, hz, zero_mul]
  rw [IsFractionRing.to_map_eq_zero_iff, IsLocalization.map_eq_zero_iff (M i)] at h1
  obtain ⟨⟨v, hv⟩, hvc⟩ := h1
  have h2 : algebraMap R (FractionRing R) v * z = 0 := by
    have hu := IsLocalization.map_units (FractionRing R) s
    apply (hu.mul_left_eq_zero).mp
    rw [mul_assoc, hcs, ← map_mul, hvc, map_zero]
  have hmem : v * u ∈ J := ⟨v * a, by
    simp only [LinearMap.toSpanSingleton_apply, Algebra.linearMap_apply, Algebra.smul_def, map_mul]
    simp only [z, mul_sub] at h2
    rw [sub_eq_zero] at h2
    rw [mul_assoc, h2]⟩
  exact hi _ (mul_mem hv (u.2)) (hJm hmem)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegrallyClosedSmoothAlgebras.mem_minimalPrimes_of_subset_zeroDivisors {A : Type*} [CommRing A] [IsNoetherianRing A] [IsReduced A]
    (P : Ideal A) [P.IsPrime] (hP : ∀ x ∈ P, x ∉ nonZeroDivisors A) : P ∈ minimalPrimes A := by
  classical
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing A ⊥
  have hsub : (P : Set A) ⊆ ⋃ i ∈ (↑hfin.toFinset : Set (Ideal A)), (id i : Set A) := by
    intro x hx
    have hx' := hP x hx
    rw [mem_nonZeroDivisors_iff_right] at hx'
    push_neg at hx'
    obtain ⟨y, hy, hy0⟩ := hx'
    have : x ∈ ⋃ p ∈ (⊥ : Ideal A).minimalPrimes, (p : Set A) := by
      rw [Ideal.iUnion_minimalPrimes]
      refine ⟨y, ?_, ?_⟩
      · rintro ⟨n, hn⟩
        exact hy0 (IsNilpotent.eq_zero ⟨n, by simpa using hn⟩)
      · exact Ideal.le_radical (by rw [mul_comm, hy]; exact Submodule.zero_mem _)
    simpa using this
  obtain ⟨q, hq, hPq⟩ := (Ideal.subset_union_prime ⊥ ⊥ (fun i hi _ _ => ((hfin.mem_toFinset).mp hi).1.1)).mp hsub
  have hq' := (hfin.mem_toFinset).mp hq
  have : q ≤ P := hq'.2 ⟨inferInstance, bot_le⟩ hPq
  exact le_antisymm this hPq ▸ hq'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegrallyClosedSmoothAlgebras.isField_localization_fractionRing (A : Type*) [CommRing A] [IsNoetherianRing A] [IsReduced A]
    (p : Ideal (FractionRing A)) [p.IsPrime] : IsField (Localization.AtPrime p) := by
  have hmin : ∀ p : Ideal (FractionRing A), p.IsPrime → p ∈ minimalPrimes (FractionRing A) := by
    intro p hp
    set P := p.comap (algebraMap A (FractionRing A))
    have hPm : P ∈ minimalPrimes A := by
      refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegrallyClosedSmoothAlgebras.mem_minimalPrimes_of_subset_zeroDivisors P fun x hx hx0 => hp.ne_top ?_
      exact Ideal.eq_top_of_isUnit_mem _ hx (IsLocalization.map_units (FractionRing A) ⟨x, hx0⟩)
    have := IsLocalization.minimalPrimes_comap (nonZeroDivisors A) (FractionRing A) (⊥ : Ideal (FractionRing A))
    rw [Ideal.comap_bot_of_injective _ (IsFractionRing.injective A (FractionRing A))] at this
    change P ∈ (⊥ : Ideal A).minimalPrimes at hPm
    rw [this] at hPm
    obtain ⟨p', hp', he⟩ := hPm
    have : p' = p := by
      have e1 := IsLocalization.map_under (nonZeroDivisors A) (FractionRing A) p'
      have e2 := IsLocalization.map_under (nonZeroDivisors A) (FractionRing A) p
      rw [← e1, ← e2]
      exact congrArg _ he
    exact this ▸ hp'
  have : Ring.KrullDimLE 0 (FractionRing A) := Ring.KrullDimLE.mk₀ fun I hI => by
    obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hI.ne_top
    have := (hmin m hm.isPrime).2 ⟨hI, bot_le⟩ hIm
    exact (le_antisymm hIm this) ▸ hm
  have : IsArtinianRing (FractionRing A) :=
    isArtinianRing_iff_isNoetherianRing_krullDimLE_zero.mpr ⟨inferInstance, inferInstance⟩
  exact IsArtinianRing.isField_of_isReduced_of_isLocalRing _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegrallyClosedSmoothAlgebras.isIntegrallyClosed_of_smooth_fractionRing (A T : Type u) [CommRing A] [IsNoetherianRing A] [IsReduced A]
    [CommRing T] [Algebra (FractionRing A) T] [Algebra.Smooth (FractionRing A) T] : IsIntegrallyClosed T := by
  have hQ : ∀ (p : Ideal (FractionRing A)) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p) := by
    intro p _
    have hf := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegrallyClosedSmoothAlgebras.isField_localization_fractionRing A p
    letI := hf.toField
    exact ⟨inferInstance, inferInstance⟩
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegrallyClosedSmoothAlgebras.isIntegrallyClosed_of_localizations (fun m : {m : Ideal T // m.IsMaximal} => @Ideal.primeCompl _ _ m.1 m.2.isPrime)
    (fun m => @Localization.AtPrime _ _ m.1 m.2.isPrime) (fun m => ?_) (fun m => ?_) (fun m hm => ⟨⟨m, hm⟩, fun x hx => hx⟩)
  · have := m.2.isPrime; infer_instance
  · have := m.2.isPrime; exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalityUnderSmoothMaps.isIntegrallyClosed_localization_of_smooth hQ m.1).2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegrallyClosedSmoothAlgebras.isIntegrallyClosed_of_integralClosure_range {B S T : Type*} [CommRing B] [CommRing S] [CommRing T] [Algebra B S] [Algebra B T]
    [IsIntegrallyClosed T] (ι : S →ₐ[B] T) (hinj : Function.Injective ι)
    (hcl : ∀ t : T, IsIntegral B t → t ∈ ι.range) (hrange : ∀ s : S, IsIntegral B (ι s))
    (hnzd : nonZeroDivisors S ≤ (nonZeroDivisors T).comap (ι : S →+* T)) : IsIntegrallyClosed S := by
  have : Algebra.IsIntegral B S := ⟨fun s => (isIntegral_algHom_iff ι hinj).mp (hrange s)⟩
  rw [isIntegrallyClosed_iff (FractionRing S)]
  intro x hx
  have hxB : IsIntegral B x := isIntegral_trans x hx
  let φ : FractionRing S →+* FractionRing T := IsLocalization.map (FractionRing T) (ι : S →+* T) hnzd
  have hφ : φ.comp (algebraMap S (FractionRing S)) = (algebraMap T (FractionRing T)).comp (ι : S →+* T) :=
    IsLocalization.map_comp _
  have hφB : φ.comp (algebraMap B (FractionRing S)) =
      (algebraMap T (FractionRing T)).comp (algebraMap B T) := by
    rw [IsScalarTower.algebraMap_eq B S (FractionRing S), ← RingHom.comp_assoc, hφ, RingHom.comp_assoc]
    congr 1
    ext b
    exact ι.commutes b
  obtain ⟨p, hpm, hp⟩ := hxB
  have hev : p.eval₂ ((algebraMap T (FractionRing T)).comp (algebraMap B T)) (φ x) = 0 := by
    rw [← hφB, ← Polynomial.hom_eval₂, hp, map_zero]
  have hTi : IsIntegral T (φ x) :=
    ⟨p.map (algebraMap B T), hpm.map _, by rw [Polynomial.eval₂_map]; exact hev⟩
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp hTi
  have htB : IsIntegral B t := ⟨p, hpm, by
    apply IsFractionRing.injective T (FractionRing T)
    rw [Polynomial.hom_eval₂, ht, map_zero]
    exact hev⟩
  obtain ⟨s, rfl⟩ := (AlgHom.mem_range ι).mp (hcl t htB)
  have hφinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨⟨c, d⟩, hcd⟩ := IsLocalization.surj (nonZeroDivisors S) z
    have h1 : ((algebraMap T (FractionRing T)).comp (ι : S →+* T)) c = 0 := by
      rw [← hφ, RingHom.comp_apply, ← hcd, map_mul, hz, zero_mul]
    rw [RingHom.comp_apply, IsFractionRing.to_map_eq_zero_iff] at h1
    have hc : c = 0 := hinj (h1.trans (map_zero ι).symm)
    have hdu := IsLocalization.map_units (FractionRing S) d
    apply hdu.mul_left_eq_zero.mp
    rw [hcd]
    simp [hc]
  refine ⟨s, hφinj ?_⟩
  rw [← ht, ← RingHom.comp_apply, hφ, RingHom.comp_apply]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegrallyClosedSmoothAlgebras.integralClosure_smooth_tensor_isIntegrallyClosed : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.IntegralClosureSmoothTensorIsIntegrallyClosed := by
  intro A B _ _ _ _ _ _
  have hT' : IsIntegrallyClosed (FractionRing A ⊗[A] B) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegrallyClosedSmoothAlgebras.isIntegrallyClosed_of_smooth_fractionRing A _
  have hT : IsIntegrallyClosed (B ⊗[A] FractionRing A) :=
    IsIntegrallyClosed.of_equiv (Algebra.TensorProduct.comm A (FractionRing A) B).toRingEquiv
  have hbij := TensorProduct.toIntegralClosure_bijective_of_smooth (R := A) (S := B) (B := FractionRing A)
  let ι : B ⊗[A] integralClosure A (FractionRing A) →ₐ[B] B ⊗[A] FractionRing A :=
    (integralClosure B (B ⊗[A] FractionRing A)).val.comp (TensorProduct.toIntegralClosure A B (FractionRing A))
  have hinj : Function.Injective ι := Subtype.val_injective.comp hbij.1
  have hunit : ∀ a ∈ nonZeroDivisors A, IsUnit (algebraMap A (B ⊗[A] FractionRing A) a) := by
    intro a ha
    have := (IsLocalization.map_units (FractionRing A) ⟨a, ha⟩).map
      (Algebra.TensorProduct.includeRight : FractionRing A →ₐ[A] B ⊗[A] FractionRing A)
    rwa [AlgHom.commutes] at this
  have hr : ∀ a : A, algebraMap A (B ⊗[A] FractionRing A) a ∈ ι.range := fun a => by
    rw [IsScalarTower.algebraMap_apply A B (B ⊗[A] FractionRing A)]
    exact ι.range.algebraMap_mem _
  have hden : ∀ t : B ⊗[A] FractionRing A,
      ∃ a ∈ nonZeroDivisors A, algebraMap A (B ⊗[A] FractionRing A) a * t ∈ ι.range := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨1, one_mem _, by rw [mul_zero]; exact zero_mem _⟩
    | tmul b q =>
      obtain ⟨⟨a0, a⟩, hq⟩ := IsLocalization.surj (nonZeroDivisors A) q
      refine ⟨a, a.2, (AlgHom.mem_range ι).mpr ⟨b ⊗ₜ ⟨algebraMap A (FractionRing A) a0, isIntegral_algebraMap⟩, ?_⟩⟩
      change Algebra.TensorProduct.map (AlgHom.id B B) (integralClosure A (FractionRing A)).val _ = _
      rw [Algebra.TensorProduct.map_tmul, ← (Algebra.TensorProduct.includeRight :
        FractionRing A →ₐ[A] B ⊗[A] FractionRing A).commutes, Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_comm]
      simp only [AlgHom.id_apply, Subalgebra.coe_val]
      rw [hq]
    | add x y hx hy =>
      obtain ⟨a1, ha1, hx⟩ := hx
      obtain ⟨a2, ha2, hy⟩ := hy
      refine ⟨a1 * a2, mul_mem ha1 ha2, ?_⟩
      have : algebraMap A (B ⊗[A] FractionRing A) (a1 * a2) * (x + y) =
          algebraMap A _ a2 * (algebraMap A _ a1 * x) + algebraMap A _ a1 * (algebraMap A _ a2 * y) := by
        rw [map_mul]; ring
      rw [this]
      exact add_mem (mul_mem (hr a2) hx) (mul_mem (hr a1) hy)
  have hnzd : nonZeroDivisors (B ⊗[A] integralClosure A (FractionRing A)) ≤
      (nonZeroDivisors (B ⊗[A] FractionRing A)).comap (ι : _ →+* _) := by
    intro s hs
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_right]
    intro t ht
    obtain ⟨a, ha, hat⟩ := hden t
    obtain ⟨s', hs'⟩ := (AlgHom.mem_range ι).mp hat
    have h0 : s' * s = 0 := hinj (by
      rw [map_mul, map_zero, hs', mul_assoc]
      erw [ht]
      rw [mul_zero])
    rw [mem_nonZeroDivisors_iff_right.mp hs _ h0, map_zero] at hs'
    exact (hunit a ha).mul_right_eq_zero.mp hs'.symm
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegrallyClosedSmoothAlgebras.isIntegrallyClosed_of_integralClosure_range ι hinj
    (fun t ht => let ⟨s, hs⟩ := hbij.2 ⟨t, ht⟩; (AlgHom.mem_range ι).mpr ⟨s, congrArg Subtype.val hs⟩)
    (fun s => (TensorProduct.toIntegralClosure A B (FractionRing A) s).2) hnzd

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegrallyClosedSmoothAlgebras.SmoothTensorIntegralClosure
