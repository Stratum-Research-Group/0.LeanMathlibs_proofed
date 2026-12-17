import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.LocalEmbeddings
universe u

section

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.isMonomialRegular_of_algEquiv {A C C' : Type u} [CommRing A] [CommRing C] [IsLocalRing C] [Algebra A C]
    [CommRing C'] [IsLocalRing C'] [Algebra A C'] (e : C ≃ₐ[A] C') {r : ℕ} {𝔞 : Ideal A}
    {𝔡 : Fin r → Ideal A} {d : ℕ} (h : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsMonomialRegular (C := C) 𝔞 𝔡 d) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsMonomialRegular (C := C') 𝔞 𝔡 d := by
  have hmap : ∀ J : Ideal A, J.map (algebraMap A C') = (J.map (algebraMap A C)).map (e : C →+* C') := by
    intro J
    rw [Ideal.map_map]
    congr 1
    exact RingHom.ext fun x => (e.commutes x).symm
  have := h.1
  obtain ⟨a, l, m, z, ha, hl, hz, hdim, σ, hσ, hσl⟩ := h.2
  refine ⟨IsRegularLocalRing.of_ringEquiv e.toRingEquiv, e a, fun D => e (l D), m, fun i => e (z i),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmap, ha, Ideal.map_span, Set.image_singleton]
    rfl
  · intro D
    rw [hmap, hl D, Ideal.map_span, Set.image_singleton, map_mul, map_pow]
    rfl
  · have h2 : Ideal.map (e : C →+* C') (Ideal.span (Set.range z)) =
        Ideal.span (Set.range fun i => e (z i)) := by
      rw [Ideal.map_span, ← Set.range_comp]
      rfl
    rw [← h2, hz]
    exact IsLocalRing.map_ringEquiv_maximalIdeal e.toRingEquiv
  · rw [← hdim]
    exact (ringKrullDim_eq_of_ringEquiv e.toRingEquiv).symm
  · refine ⟨fun D => σ ⟨D.1, fun hu => D.2 (hu.map e)⟩, fun D₁ D₂ h12 =>
      Subtype.ext (Subtype.mk.inj (hσ h12)), fun D => ?_⟩
    exact (hσl ⟨D.1, fun hu => D.2 (hu.map e)⟩).map e

section

variable {A K : Type u} [CommRing A] [Field K] [Algebra A K]

def _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.IsIntegrallyClosedSubalgebra (T : Subalgebra A K) : Prop := ∀ x : K, IsIntegral T x → x ∈ T

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.isIntegral_of_le {T₁ T₂ : Subalgebra A K} (h : T₁ ≤ T₂) {x : K} (hx : IsIntegral T₁ x) :
    IsIntegral T₂ x :=
  hx.map_of_comp_eq (Subalgebra.inclusion h : T₁ →+* T₂) (RingHom.id K) (RingHom.ext fun _ => rfl)

variable {C : Type u} [CommRing C] [IsDomain C] [Algebra A C]

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.isUnit_of_primeCompl (j : C →ₐ[A] K) (hj : Function.Injective j) (𝔓 : Ideal C) [𝔓.IsPrime]
    (y : 𝔓.primeCompl) : IsUnit (j y) := by
  refine isUnit_iff_ne_zero.mpr fun h0 => (Ideal.mem_primeCompl_iff.mp y.2) ?_
  rw [(map_eq_zero_iff j hj).mp h0]
  exact 𝔓.zero_mem

noncomputable def _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding (j : C →ₐ[A] K) (hj : Function.Injective j) (𝔓 : Ideal C) [𝔓.IsPrime] :
    Localization.AtPrime 𝔓 →ₐ[A] K :=
  IsLocalization.liftAlgHom (M := 𝔓.primeCompl) (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.isUnit_of_primeCompl j hj 𝔓)

variable (j : C →ₐ[A] K) (hj : Function.Injective j) (𝔓 : Ideal C) [𝔓.IsPrime]

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding_algebraMap (c : C) : _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding j hj 𝔓 (algebraMap C _ c) = j c :=
  IsLocalization.lift_eq _ c

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding_mk'_mul (c : C) (s : 𝔓.primeCompl) :
    _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding j hj 𝔓 (IsLocalization.mk' (Localization.AtPrime 𝔓) c s) * j s = j c := by
  rw [← _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding_algebraMap j hj 𝔓 (s : C), ← map_mul, IsLocalization.mk'_spec, _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding_algebraMap]

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding_injective : Function.Injective (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding j hj 𝔓) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
  obtain ⟨⟨c, s⟩, hcs⟩ := IsLocalization.mk'_surjective 𝔓.primeCompl z
  have hcs' : IsLocalization.mk' (Localization.AtPrime 𝔓) c s = z := hcs
  subst hcs'
  have h := _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding_mk'_mul j hj 𝔓 c s
  rw [hz, zero_mul, eq_comm, map_eq_zero_iff j hj] at h
  rw [h, IsLocalization.mk'_zero]

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.isIntegrallyClosed_range_localizationEmbedding (hC : _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.IsIntegrallyClosedSubalgebra j.range) : _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.IsIntegrallyClosedSubalgebra (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding j hj 𝔓).range := by
  intro x hx
  letI : Algebra C K := (j : C →+* K).toAlgebra
  letI : Algebra (Localization.AtPrime 𝔓) K := (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding j hj 𝔓 : Localization.AtPrime 𝔓 →+* K).toAlgebra
  haveI : IsScalarTower C (Localization.AtPrime 𝔓) K :=
    IsScalarTower.of_algebraMap_eq fun c => (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding_algebraMap j hj 𝔓 c).symm
  have hx' : IsIntegral (Localization.AtPrime 𝔓) x := by
    refine hx.map_of_comp_eq ((AlgEquiv.ofInjective _ (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding_injective j hj 𝔓)).symm :
      (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding j hj 𝔓).range →+* Localization.AtPrime 𝔓) (RingHom.id K) (RingHom.ext fun y => ?_)
    show _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding j hj 𝔓 ((AlgEquiv.ofInjective _ (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding_injective j hj 𝔓)).symm y) = (y : K)
    rw [← AlgEquiv.ofInjective_apply _ (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding_injective j hj 𝔓), AlgEquiv.apply_symm_apply]
  obtain ⟨m, hm⟩ := hx'.exists_multiple_integral_of_isLocalization 𝔓.primeCompl x
  rw [Submonoid.smul_def, Algebra.smul_def] at hm
  have hm' : IsIntegral j.range (j m * x) :=
    hm.map_of_comp_eq (j.rangeRestrict : C →+* j.range) (RingHom.id K) (RingHom.ext fun _ => rfl)
  obtain ⟨c, hc⟩ := (AlgHom.mem_range j).mp (hC _ hm')
  refine (AlgHom.mem_range _).mpr ⟨IsLocalization.mk' _ c m, ?_⟩
  have h1 := _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding_mk'_mul j hj 𝔓 c m
  rw [hc] at h1
  exact mul_right_cancel₀ (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.isUnit_of_primeCompl j hj 𝔓 m).ne_zero (h1.trans (mul_comm _ _))

end

end

end Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.LocalEmbeddings
