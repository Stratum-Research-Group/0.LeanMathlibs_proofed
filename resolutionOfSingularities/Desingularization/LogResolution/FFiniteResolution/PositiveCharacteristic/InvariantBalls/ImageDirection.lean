import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.UniversalAmbientField
import Desingularization.LogResolution.ThickLocalUniformization.ChartScalarExtension
import Desingularization.LogResolution.FFiniteResolution.FrobeniusFinite.FrobeniusFiniteEquivalences
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.SubalgebraSpecPropertiesHold
open scoped NNReal
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer.ImageDirections
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω] (P : K →ₐ[k] Ω) (L : IntermediateField (PrimeField Ω) Ω) (hL : IsImageOf P L)

noncomputable def equivImage : K ≃+* L :=
  RingEquiv.ofBijective ((P : K →+* Ω).codRestrict L fun f => (hL _).2 ⟨f, rfl⟩)
    ⟨fun a b h => (P : K →+* Ω).injective (congrArg Subtype.val h),
     fun z => by obtain ⟨f, hf⟩ := (hL z).1 z.2; exact ⟨f, Subtype.ext hf⟩⟩

theorem coe_equivImage_apply (f : K) : ((equivImage P L hL f : L) : Ω) = P f := rfl

theorem equivImage_symm_apply_of_eq {f : K} {z : L} (hz : (z : Ω) = P f) : (equivImage P L hL).symm z = f := by
  rw [RingEquiv.symm_apply_eq]; exact Subtype.ext (by rw [coe_equivImage_apply, hz])

theorem apply_equivImage_symm (z : L) : P ((equivImage P L hL).symm z) = z := by
  rw [← coe_equivImage_apply P L hL, RingEquiv.apply_symm_apply]

theorem exists_mem_bot_algebraMap_eq (c : PrimeField Ω) : ∃ c0 ∈ (⊥ : Subfield k), algebraMap k Ω c0 = c := by
  have : (c : Ω) ∈ (⊥ : Subfield k).map (algebraMap k Ω) := by rw [Subfield.map_bot]; exact c.2
  exact Subfield.mem_map.1 this

noncomputable def transportRingHom (α : PowerSeriesHom k K Unit) : L →+* PowerSeries L :=
  (MvPowerSeries.map (σ := Unit) (equivImage P L hL).toRingHom).comp ((α : K →+* MvPowerSeries Unit K).comp (equivImage P L hL).symm.toRingHom)

theorem transportRingHom_apply (α : PowerSeriesHom k K Unit) (z : L) :
    transportRingHom P L hL α z = MvPowerSeries.map (σ := Unit) (equivImage P L hL).toRingHom (α ((equivImage P L hL).symm z)) := rfl

theorem coeff_transportRingHom (α : PowerSeriesHom k K Unit) (z : L) (n : ℕ) :
    PowerSeries.coeff n (transportRingHom P L hL α z) = equivImage P L hL (coeff (Finsupp.single () n) (α ((equivImage P L hL).symm z))) := rfl

noncomputable def transportAlgHom (α : PowerSeriesHom k K Unit) : L →ₐ[PrimeField Ω] PowerSeries L :=
  { transportRingHom P L hL α with
    commutes' := fun c => by
      obtain ⟨c0, h0, e⟩ := exists_mem_bot_algebraMap_eq (k := k) c
      have hs : (equivImage P L hL).symm (algebraMap (PrimeField Ω) L c) = algebraMap k K c0 :=
        equivImage_symm_apply_of_eq P L hL (by rw [P.commutes]; exact e.symm)
      have hα : α (algebraMap k K c0) = MvPowerSeries.C (algebraMap k K c0) := by
        have := α.commutes ⟨c0, h0⟩
        rw [MvPowerSeries.algebraMap_apply] at this
        exact this
      change transportRingHom P L hL α (algebraMap (PrimeField Ω) L c) = _
      rw [transportRingHom_apply, hs, hα, MvPowerSeries.map_C, MvPowerSeries.algebraMap_apply]
      congr 1
      exact Subtype.ext ((P.commutes c0).trans e) }

theorem transportAlgHom_apply (α : PowerSeriesHom k K Unit) (z : L) :
    transportAlgHom P L hL α z = MvPowerSeries.map (σ := Unit) (equivImage P L hL).toRingHom (α ((equivImage P L hL).symm z)) := rfl

theorem coeff_transportAlgHom (α : PowerSeriesHom k K Unit) (f : K) (z : L) (hz : (z : Ω) = P f) (n : ℕ) :
    ((PowerSeries.coeff n (transportAlgHom P L hL α z) : L) : Ω) = P (coeff (Finsupp.single () n) (α f)) := by
  change ((PowerSeries.coeff n (transportRingHom P L hL α z) : L) : Ω) = _
  rw [coeff_transportRingHom, coe_equivImage_apply, equivImage_symm_apply_of_eq P L hL hz]

theorem isImageDirection_transportAlgHom (α : PowerSeriesHom k K Unit) : IsImageDirection P α (transportAlgHom P L hL α) :=
  fun f z hz n => coeff_transportAlgHom P L hL α f z hz n

theorem transport_eq_C_of_eq_C (α : PowerSeriesHom k K Unit) (f : K) (z : L) (hz : (z : Ω) = P f) (hf : α f = C f) :
    transportAlgHom P L hL α z = PowerSeries.C z := by
  rw [transportAlgHom_apply, equivImage_symm_apply_of_eq P L hL hz, hf, MvPowerSeries.map_C]
  have : (equivImage P L hL) f = z := Subtype.ext (by rw [coe_equivImage_apply, hz])
  rw [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, this]
  rfl
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω] {η : SeminormPoint k K} {P : K →ₐ[k] Ω} {L : IntermediateField (PrimeField Ω) Ω}

theorem mem_imageSubalgebra {A : Subalgebra k K} {z : Ω} : z ∈ imageSubalgebra P A ↔ ∃ f ∈ A, P f = z := Subalgebra.mem_map

theorem apply_mem_imageSubalgebra {A : Subalgebra k K} {f : K} (hf : f ∈ A) : P f ∈ imageSubalgebra P A := mem_imageSubalgebra.2 ⟨f, hf, rfl⟩

theorem normValuation_lt_one_iff (z : Ω) : normValuation Ω z < 1 ↔ ‖z‖ < 1 := by
  rw [← NNReal.coe_lt_coe, NNReal.coe_one]; rfl

theorem normValuation_eq_one_iff (z : Ω) : normValuation Ω z = 1 ↔ ‖z‖ = 1 := by
  rw [← NNReal.coe_inj, NNReal.coe_one]; rfl

theorem toFun_le_one_of_mem_localRing (C : LogRegularLocalRing η) {f : K} (hf : f ∈ C.R) : η.v f ≤ 1 := (C.cen.2 f hf).1

theorem isUnitIn_localRing_iff (C : LogRegularLocalRing η) {f : K} (hf : f ∈ C.R) : IsUnitIn C.R f ↔ η.v f = 1 := by
  have h := C.cen.2 f hf
  constructor
  · intro hu
    exact le_antisymm h.1 (not_lt.1 fun hlt => h.2.1 hlt hu)
  · intro h1
    by_contra hu
    have := h.2.2 hu
    rw [h1] at this; exact lt_irrefl _ this

theorem mem_nonUnit_iff_toFun_lt_one (C : LogRegularLocalRing η) {f : K} : f ∈ nonUnitsIn C.R ↔ f ∈ C.R ∧ η.v f < 1 := by
  constructor
  · rintro ⟨hf, hu⟩
    exact ⟨hf, ((C.cen.2 f hf).2).2 hu⟩
  · rintro ⟨hf, hl⟩
    exact ⟨hf, ((C.cen.2 f hf).2).1 hl⟩

theorem logCoord_mem_nonUnitsIn (C : LogRegularLocalRing η) (i : Fin C.r) : C.x i ∈ nonUnitsIn C.R := by
  rw [C.maxl]; exact Submodule.subset_span (Or.inl ⟨i, rfl⟩)

theorem freeCoord_mem_nonUnitsIn (C : LogRegularLocalRing η) (j : Fin C.c) : C.y j ∈ nonUnitsIn C.R := by
  rw [C.maxl]; exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)

theorem groundField_frobenius_finite [Desingularization.LogResolution.FFiniteCharPos k] : ∃ _ : ExpChar (groundField k Ω) (ringExpChar Ω), (frobenius (groundField k Ω) (ringExpChar Ω)).Finite := by
  rw [Desingularization.LogResolution.ringExpChar_eq_of_algebra k Ω]
  obtain ⟨hp, hch⟩ := Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt k Desingularization.LogResolution.FFiniteCharPos.pos
  have : Fact (ringExpChar k).Prime := ⟨hp⟩
  let e : k ≃+* groundField k Ω := (algebraMap k Ω).rangeRestrictFieldEquiv
  haveI : CharP (groundField k Ω) (ringExpChar k) := charP_of_injective_ringHom (f := e.toRingHom) e.injective _
  refine ⟨inferInstance, ?_⟩
  have h : (frobenius k (ringExpChar k)).Finite := (Desingularization.LogResolution.FFiniteRings.FFiniteFrobeniusFinite.fFiniteCharPos_iff_isFFinite k (ringExpChar k)).1 inferInstance
  have e2 : frobenius (groundField k Ω) (ringExpChar k) = e.toRingHom.comp ((frobenius k (ringExpChar k)).comp e.symm.toRingHom) :=
    RingHom.ext fun x => by simp [frobenius_def]
  rw [e2]
  exact (RingHom.Finite.of_surjective _ e.surjective).comp (h.comp (RingHom.Finite.of_surjective _ e.symm.surjective))

theorem isAffineModel_imageSubalgebra [Desingularization.LogResolution.FFiniteCharPos k] (hP : IsIsometricEmbedding η P) (hL : IsImageOf P L) {A : Subalgebra k K} (hA : A.FG)
    (hle : ∀ f ∈ A, η.v f ≤ 1) (hfr : IsFractionSubalgebra A) : IsAffineModel (groundField k Ω) (normValuation Ω) L (imageSubalgebra P A) := by
  classical
  refine ⟨⟨?_, groundField_frobenius_finite, ?_⟩, ?_, fun f => ⟨fun hf => ?_, ?_⟩⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, A.algebraMap_mem x, P.commutes x⟩
  · obtain ⟨s, rfl⟩ := hA
    refine ⟨s.image P, le_antisymm ?_ (Algebra.adjoin_le ?_)⟩
    · rintro _ ⟨x, hx, rfl⟩
      induction hx using Algebra.adjoin_induction with
      | mem x hx => exact Algebra.subset_adjoin (Or.inr (Finset.mem_coe.2 (Finset.mem_image_of_mem P hx)))
      | algebraMap c => exact Algebra.subset_adjoin (Or.inl ⟨c, (P.commutes c).symm⟩)
      | add x y _ _ hx hy => rw [RingHom.map_add]; exact add_mem hx hy
      | mul x y _ _ hx hy => rw [RingHom.map_mul]; exact mul_mem hx hy
    · rintro z (⟨x, rfl⟩ | hz)
      · exact ⟨_, Subalgebra.algebraMap_mem _ x, P.commutes x⟩
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
        exact ⟨x, Algebra.subset_adjoin hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact NNReal.coe_le_one.1 ((hP.2 x).trans_le (hle x hx))
  · obtain ⟨x, rfl⟩ := (hL f).1 hf
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hfr x
    exact ⟨P a, ⟨a, ha, rfl⟩, P b, ⟨b, hb, rfl⟩, map_div₀ P a b⟩
  · rintro ⟨_, ⟨a, -, rfl⟩, _, ⟨b, -, rfl⟩, rfl⟩
    exact (hL _).2 ⟨a / b, map_div₀ P a b⟩

theorem exists_isAffineModel_imageSubalgebra_eq_centerLocalization [Desingularization.LogResolution.FFiniteCharPos k] (hP : IsIsometricEmbedding η P) (hL : IsImageOf P L) (C : LogRegularLocalRing η) :
    ∃ B : Subalgebra (PrimeField Ω) Ω, IsAffineModel (groundField k Ω) (normValuation Ω) L B ∧ (imageSubalgebra P C.R : Set Ω) = centerLocalization (normValuation Ω) B := by
  obtain ⟨A, hA, hRA⟩ := C.pt
  obtain ⟨-, hAR, hloc⟩ := (subalgebraSpec_properties k).spec_iff.1 hRA
  refine ⟨imageSubalgebra P A, isAffineModel_imageSubalgebra hP hL hA.1 (fun f hf => toFun_le_one_of_mem_localRing C (hAR hf)) hA.2.1, ?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨x, hx, rfl⟩ := mem_imageSubalgebra.1 hz
    obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hloc x hx
    refine ⟨P a, apply_mem_imageSubalgebra ha, P b, apply_mem_imageSubalgebra hb, ?_, map_div₀ P a b⟩
    rw [normValuation_eq_one_iff, hP.2]; exact (isUnitIn_localRing_iff C hbu.1).1 hbu
  · rintro ⟨g, hg, h, hh, h1, rfl⟩
    obtain ⟨a, ha, rfl⟩ := mem_imageSubalgebra.1 hg
    obtain ⟨b, hb, rfl⟩ := mem_imageSubalgebra.1 hh
    have hbu : IsUnitIn C.R b := (isUnitIn_localRing_iff C (hAR hb)).2 (by rw [← hP.2]; exact (normValuation_eq_one_iff _).1 h1)
    exact mem_imageSubalgebra.2 ⟨a * b⁻¹, mul_mem (hAR ha) hbu.2.2, by rw [map_mul, map_inv₀, div_eq_mul_inv]⟩

theorem exists_eq_sum_mul_coords_of_norm_lt_one (hP : IsIsometricEmbedding η P) (C : LogRegularLocalRing η) : ∀ f ∈ imageSubalgebra P C.R, ‖f‖ < 1 →
    ∃ a : Fin C.r ⊕ Fin C.c → Ω, (∀ i, a i ∈ imageSubalgebra P C.R) ∧
      f = ∑ i, a i * Sum.elim (fun i => P (C.x i)) (fun j => P (C.y j)) i := by
  intro f hf hlt
  obtain ⟨g, hg, rfl⟩ := mem_imageSubalgebra.1 hf
  have hg' : g ∈ nonUnitsIn C.R := (mem_nonUnit_iff_toFun_lt_one C).2 ⟨hg, by rw [← hP.2]; exact hlt⟩
  rw [C.maxl] at hg'
  change g ∈ Submodule.span C.R (Set.range C.x ∪ Set.range C.y) at hg'
  rw [Submodule.span_union, Submodule.mem_sup] at hg'
  obtain ⟨u, hu, u', hu', rfl⟩ := hg'
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hu
  obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hu'
  refine ⟨Sum.elim (fun i => P (a i)) (fun j => P (b j)), ?_, ?_⟩
  · rintro (i | j)
    exacts [apply_mem_imageSubalgebra (a i).2, apply_mem_imageSubalgebra (b j).2]
  · simp [Subalgebra.smul_def, map_add, map_sum, map_mul, Fintype.sum_sum_type]

theorem exists_norm_sub_residue_pBasis_sum_lt_one (hP : IsIsometricEmbedding η P) (C : LogRegularLocalRing η) (hq : ringExpChar K = ringExpChar Ω) : ∀ f ∈ imageSubalgebra P C.R,
    ∃ g : (Fin C.d → Fin (ringExpChar Ω)) → Ω, (∀ I, g I ∈ imageSubalgebra P C.R) ∧
      ‖f - ∑ I, (∏ l, P (C.W l) ^ (I l : ℕ)) * g I ^ ringExpChar Ω‖ < 1 := by
  intro f hf
  obtain ⟨g, hg, rfl⟩ := mem_imageSubalgebra.1 hf
  have hres := C.res.2.1
  rw [hq] at hres
  obtain ⟨c, hc, hn⟩ := hres g hg
  refine ⟨fun I => P (c I), fun I => apply_mem_imageSubalgebra (hc I), ?_⟩
  have e : P g - ∑ I, (∏ l, P (C.W l) ^ (I l : ℕ)) * P (c I) ^ ringExpChar Ω =
      P (g - ∑ I, (∏ l, C.W l ^ (I l : ℕ)) * c I ^ ringExpChar Ω) := by
    simp [map_sub, map_sum, map_mul, map_prod, map_pow]
  rw [e, hP.2]; exact ((mem_nonUnit_iff_toFun_lt_one C).1 hn).2

theorem norm_coeff_lt_one_of_norm_residue_pBasis_sum_lt_one (hP : IsIsometricEmbedding η P) (C : LogRegularLocalRing η) (hq : ringExpChar K = ringExpChar Ω) :
    ∀ g : (Fin C.d → Fin (ringExpChar Ω)) → Ω, (∀ I, g I ∈ imageSubalgebra P C.R) →
      ‖∑ I, (∏ l, P (C.W l) ^ (I l : ℕ)) * g I ^ ringExpChar Ω‖ < 1 → ∀ I, ‖g I‖ < 1 := by
  intro g hg hlt I
  choose c hc hcg using fun I => mem_imageSubalgebra.1 (hg I)
  have hres := C.res.2.2
  rw [hq] at hres
  have e : P (∑ I, (∏ l, C.W l ^ (I l : ℕ)) * c I ^ ringExpChar Ω) =
      ∑ I, (∏ l, P (C.W l) ^ (I l : ℕ)) * g I ^ ringExpChar Ω := by
    simp [map_sum, map_mul, map_prod, map_pow, hcg]
  have hsum : ∑ I, (∏ l, C.W l ^ (I l : ℕ)) * c I ^ ringExpChar Ω ∈ nonUnitsIn C.R := by
    refine (mem_nonUnit_iff_toFun_lt_one C).2 ⟨Subalgebra.sum_mem _ fun I _ =>
      mul_mem (Subalgebra.prod_mem _ fun l _ => pow_mem (C.res.1 l) _) (pow_mem (hc I) _), ?_⟩
    rw [← hP.2, e]; exact hlt
  have := (mem_nonUnit_iff_toFun_lt_one C).1 (hres c hc hsum I)
  rw [← hcg I, hP.2]; exact this.2

theorem pDegree_of_isImageOf (hL : IsImageOf P L) (hq : ringExpChar K = ringExpChar Ω) {n : ℕ} (h : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.HasPDegree (ringExpChar K) K n) :
    Desingularization.LogResolution.ThickLocalUniformization.ChartProperties.HasPDegree L n := by
  rw [hq] at h
  obtain ⟨-, t, ht⟩ := h
  refine ⟨fun i => equivImage P L hL (t i), fun f => ?_⟩
  obtain ⟨a, ha, hu⟩ := ht ((equivImage P L hL).symm f)
  refine ⟨fun I => equivImage P L hL (a I), ?_, fun b hb => ?_⟩
  · apply (equivImage P L hL).symm.injective
    rw [ha]; simp [Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial, map_sum, map_mul, map_prod, map_pow]
  · have := hu (fun I => (equivImage P L hL).symm (b I)) (by rw [hb]; simp [Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial, map_sum, map_mul, map_prod, map_pow])
    funext I; rw [← congrFun this I]; simp

theorem existsUnique_pBasis_expansion [Desingularization.LogResolution.FFiniteCharPos k] (hP : IsIsometricEmbedding η P) (hL : IsImageOf P L) (C : LogRegularLocalRing η) (hq : ringExpChar K = ringExpChar Ω) :
    ∀ f ∈ L, ∃! a : (Fin C.r ⊕ Fin C.c ⊕ Fin C.d → Fin (ringExpChar Ω)) → Ω, (∀ I, a I ∈ L) ∧
      f = ∑ I, (∏ j, (Sum.elim (fun i => P (C.x i)) (Sum.elim (fun j => P (C.y j)) (fun l => P (C.W l))) j) ^ (I j : ℕ)) *
        a I ^ ringExpChar Ω := by
  classical
  obtain ⟨hp, hch⟩ := Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt k Desingularization.LogResolution.FFiniteCharPos.pos
  have hΩ : ringExpChar Ω = ringExpChar k := Desingularization.LogResolution.ringExpChar_eq_of_algebra k Ω
  have : Fact (ringExpChar Ω).Prime := ⟨hΩ ▸ hp⟩
  have : CharP Ω (ringExpChar Ω) := by
    rw [hΩ]; exact charP_of_injective_algebraMap (algebraMap k Ω).injective _
  obtain ⟨B, hB, hR⟩ := exists_isAffineModel_imageSubalgebra_eq_centerLocalization hP hL C
  have hRc : ∀ z, z ∈ Desingularization.LogResolution.ValuationCenters.centerSubalgebra (normValuation Ω) B ↔ z ∈ imageSubalgebra P C.R := fun z => by
    rw [← SetLike.mem_coe (x := z) (p := imageSubalgebra P C.R), hR]; rfl
  have hk : ∀ c : PrimeField Ω, algebraMap (PrimeField Ω) Ω c ∈ (⊥ : Subfield Ω) := fun c => c.2
  have hx : ∀ i, P (C.x i) ∈ Desingularization.LogResolution.ValuationCenters.centerSubalgebra (normValuation Ω) B ∧ normValuation Ω (P (C.x i)) < 1 := fun i =>
    ⟨(hRc _).2 (apply_mem_imageSubalgebra (logCoord_mem_nonUnitsIn C i).1), (normValuation_lt_one_iff _).2 (by rw [hP.2]; exact ((mem_nonUnit_iff_toFun_lt_one C).1 (logCoord_mem_nonUnitsIn C i)).2)⟩
  have hy : ∀ j, P (C.y j) ∈ Desingularization.LogResolution.ValuationCenters.centerSubalgebra (normValuation Ω) B ∧ normValuation Ω (P (C.y j)) < 1 := fun j =>
    ⟨(hRc _).2 (apply_mem_imageSubalgebra (freeCoord_mem_nonUnitsIn C j).1), (normValuation_lt_one_iff _).2 (by rw [hP.2]; exact ((mem_nonUnit_iff_toFun_lt_one C).1 (freeCoord_mem_nonUnitsIn C j)).2)⟩
  have hW : ∀ l, P (C.W l) ∈ Desingularization.LogResolution.ValuationCenters.centerSubalgebra (normValuation Ω) B := fun l => (hRc _).2 (apply_mem_imageSubalgebra (C.res.1 l))
  have hmax : ∀ f ∈ Desingularization.LogResolution.ValuationCenters.centerSubalgebra (normValuation Ω) B, normValuation Ω f < 1 →
      Desingularization.LogResolution.ValuationCenters.MemIdealSpan (Desingularization.LogResolution.ValuationCenters.centerSubalgebra (normValuation Ω) B) (Sum.elim (fun i => P (C.x i)) (fun j => P (C.y j))) f := by
    intro f hf hlt
    obtain ⟨a, ha, e⟩ := exists_eq_sum_mul_coords_of_norm_lt_one hP C f ((hRc f).1 hf) ((normValuation_lt_one_iff f).1 hlt)
    exact ⟨a, fun i => (hRc _).2 (ha i), e⟩
  have hpb : ∀ f ∈ Desingularization.LogResolution.ValuationCenters.centerSubalgebra (normValuation Ω) B, ∃ g : (Fin C.d → Fin (ringExpChar Ω)) → Ω,
      (∀ I, g I ∈ Desingularization.LogResolution.ValuationCenters.centerSubalgebra (normValuation Ω) B) ∧
      normValuation Ω (f - ∑ I, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial (ringExpChar Ω) (fun l => P (C.W l)) I * g I ^ ringExpChar Ω) < 1 := by
    intro f hf
    obtain ⟨g, hg, hlt⟩ := exists_norm_sub_residue_pBasis_sum_lt_one hP C hq f ((hRc f).1 hf)
    exact ⟨g, fun I => (hRc _).2 (hg I), (normValuation_lt_one_iff _).2 hlt⟩
  have hsp := Desingularization.LogResolution.ThickLocalUniformization.ChartProperties.CenterSubalgebra.mem_closure_pow_union_range_params (w := normValuation Ω) (K := L) hk hB hx hy hW hmax hpb
  have hRK : ∀ f ∈ Desingularization.LogResolution.ValuationCenters.centerSubalgebra (normValuation Ω) B, f ∈ L := by
    intro f hf
    obtain ⟨g, -, rfl⟩ := mem_imageSubalgebra.1 ((hRc f).1 hf)
    exact (hL _).2 ⟨g, rfl⟩
  have hfr : ∀ f ∈ L, ∃ g ∈ Desingularization.LogResolution.ValuationCenters.centerSubalgebra (normValuation Ω) B, ∃ h ∈ Desingularization.LogResolution.ValuationCenters.centerSubalgebra (normValuation Ω) B, f = g / h := by
    intro f hf
    obtain ⟨g, hg, h, hh, e⟩ := (hB.2.2 f).1 hf
    exact ⟨g, ⟨g, hg, 1, one_mem _, by simp, by simp⟩, h, ⟨h, hh, 1, one_mem _, by simp, by simp⟩, e⟩
  have ht : ∀ i, Sum.elim (fun i => P (C.x i)) (Sum.elim (fun j => P (C.y j)) (fun l => P (C.W l))) i ∈
      Desingularization.LogResolution.ValuationCenters.centerSubalgebra (normValuation Ω) B := by
    rintro (i | j | l)
    exacts [(hx i).1, (hy j).1, hW l]
  have hD : Desingularization.LogResolution.ThickLocalUniformization.ChartProperties.HasPDegree L (Fintype.card (Fin C.r ⊕ Fin C.c ⊕ Fin C.d)) := by
    rw [show Fintype.card (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) = C.r + C.c + C.d by simp [add_assoc]]
    exact pDegree_of_isImageOf hL hq C.dim
  exact Desingularization.LogResolution.ThickLocalUniformization.ChartProperties.CenterSubalgebra.existsUnique_sum_pMonomial_of_closure (R := Desingularization.LogResolution.ValuationCenters.centerSubalgebra (normValuation Ω) B) hRK hfr ht hsp hD

noncomputable def imageRegularChart [Desingularization.LogResolution.FFiniteCharPos k] (hP : IsIsometricEmbedding η P) (hL : IsImageOf P L) (C : LogRegularLocalRing η) : Desingularization.LogResolution.StableCharts.RegularLogCoordinates L where
  r := C.r
  c := C.c
  s := C.d
  x := fun i => P (C.x i)
  y := fun j => P (C.y j)
  W := fun l => P (C.W l)
  R := imageSubalgebra P C.R
  aff := by
    obtain ⟨B, hB, hR⟩ := exists_isAffineModel_imageSubalgebra_eq_centerLocalization hP hL C
    exact ⟨groundField k Ω, B, hB, hR⟩
  x_mem := fun i => ⟨apply_mem_imageSubalgebra (logCoord_mem_nonUnitsIn C i).1,
    fun h => C.x_ne i ((P : K →+* Ω).injective (by rw [map_zero]; exact h)),
    by rw [hP.2]; exact ((mem_nonUnit_iff_toFun_lt_one C).1 (logCoord_mem_nonUnitsIn C i)).2⟩
  y_mem := fun j => ⟨apply_mem_imageSubalgebra (freeCoord_mem_nonUnitsIn C j).1, by rw [hP.2]; exact ((mem_nonUnit_iff_toFun_lt_one C).1 (freeCoord_mem_nonUnitsIn C j)).2⟩
  W_mem := fun l => apply_mem_imageSubalgebra (C.res.1 l)
  max_eq := fun f hf hlt => exists_eq_sum_mul_coords_of_norm_lt_one hP C f hf hlt
  res_pb := exists_norm_sub_residue_pBasis_sum_lt_one hP C ((Desingularization.LogResolution.ringExpChar_eq_of_algebra k K).trans (Desingularization.LogResolution.ringExpChar_eq_of_algebra k Ω).symm)
  res_pind := norm_coeff_lt_one_of_norm_residue_pBasis_sum_lt_one hP C ((Desingularization.LogResolution.ringExpChar_eq_of_algebra k K).trans (Desingularization.LogResolution.ringExpChar_eq_of_algebra k Ω).symm)
  pb := existsUnique_pBasis_expansion hP hL C ((Desingularization.LogResolution.ringExpChar_eq_of_algebra k K).trans (Desingularization.LogResolution.ringExpChar_eq_of_algebra k Ω).symm)

theorem imageRegularChart_coordinate [Desingularization.LogResolution.FFiniteCharPos k] (hP : IsIsometricEmbedding η P) (hL : IsImageOf P L) (C : LogRegularLocalRing η) (i : C.CoordinateIndex) :
    (imageRegularChart hP hL C).coordinate i = P (C.coord i) := by
  rcases i with i | i | i <;> rfl

theorem transportAlgHom_coord_of_isCoordinateTranslation (hL : IsImageOf P L) (C : LogRegularLocalRing η) (l : C.CoordinateIndex) (α : PowerSeriesHom k K Unit) (hax : C.IsCoordinateTranslation l α) (i : C.CoordinateIndex)
    (f n : L) (hf2 : (f : Ω) = P (C.coord i)) (hn : (n : Ω) = Sum.elim (fun i => P (C.x i)) (fun _ => 1) i) :
    transportAlgHom P L hL α f = PowerSeries.C f + (if i = l then PowerSeries.C n * PowerSeries.X else 0) := by
  have hf' : (equivImage P L hL).symm f = C.coord i := equivImage_symm_apply_of_eq P L hL hf2
  have hfe : f = equivImage P L hL (C.coord i) := by rw [← hf', RingEquiv.apply_symm_apply]
  rw [transportAlgHom_apply, hf', hax.2 i]
  by_cases h : i = l
  · rw [if_pos h, if_pos h]
    rcases i with i | i | i
    · rw [if_pos (show C.isLogCoord (Sum.inl i) = true from rfl)]
      have hne : n = f := by
        apply Subtype.ext; rw [hn, hf2]; rfl
      rw [hne, map_mul, map_add, map_one, MvPowerSeries.map_C, MvPowerSeries.map_X, mul_add, mul_one, hfe]
      rfl
    · rw [if_neg (show ¬ (C.isLogCoord (Sum.inr (Sum.inl i)) = true) from Bool.false_ne_true)]
      have hne : n = 1 := by
        apply Subtype.ext; rw [hn]; rfl
      rw [hne, map_add, MvPowerSeries.map_C, MvPowerSeries.map_X, hfe, map_one, one_mul]
      rfl
    · rw [if_neg (show ¬ (C.isLogCoord (Sum.inr (Sum.inr i)) = true) from Bool.false_ne_true)]
      have hne : n = 1 := by
        apply Subtype.ext; rw [hn]; rfl
      rw [hne, map_add, MvPowerSeries.map_C, MvPowerSeries.map_X, hfe, map_one, one_mul]
      rfl
  · rw [if_neg h, if_neg h, add_zero, MvPowerSeries.map_C, hfe]
    rfl

noncomputable def imageDirection [Desingularization.LogResolution.FFiniteCharPos k] (hP : IsIsometricEmbedding η P) (hL : IsImageOf P L) (C : LogRegularLocalRing η) (l : C.CoordinateIndex)
    (α : PowerSeriesHom k K Unit) (hax : C.IsCoordinateTranslation l α) (cap : ℝ) (h0 : 0 < cap) (h1 : cap < 1) : Desingularization.LogResolution.StableCharts.CoordinateTranslation L where
  σ := imageRegularChart hP hL C
  l := l
  τ := transportAlgHom P L hL α
  id0 := fun f => by
    apply Subtype.ext
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      coeff_transportAlgHom P L hL α ((equivImage P L hL).symm f) f (apply_equivImage_symm P L hL f).symm 0, Finsupp.single_zero,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hax.1, apply_equivImage_symm]
  translation_coordinate := fun i f n hf hn => transportAlgHom_coord_of_isCoordinateTranslation hL C l α hax i f n (hf.trans (imageRegularChart_coordinate hP hL C i)) hn
  cap := cap
  cap_pos := h0
  cap_lt := h1

theorem apply_const_unit_eq_pow (t : ℝ) (d : Unit →₀ ℕ) : radiusPow (fun _ => t) d = t ^ d () := by
  rw [radiusPow, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp

theorem single_unit_apply (d : Unit →₀ ℕ) : Finsupp.single () (d ()) = d := by
  ext; simp

theorem isNormNonincreasingOnDisc_imageDirection_iff [Desingularization.LogResolution.FFiniteCharPos k] (hP : IsIsometricEmbedding η P) (hL : IsImageOf P L) (C : LogRegularLocalRing η) (l : C.CoordinateIndex)
    (α : PowerSeriesHom k K Unit) (hax : C.IsCoordinateTranslation l α) (cap : ℝ) (h0 : 0 < cap) (h1 : cap < 1) (t : ℝ) :
    (imageDirection hP hL C l α hax cap h0 h1).IsNormNonincreasingOnDisc t ↔ IsInvariantUnderPolydisc η (fun _ => t) α := by
  have hn : ∀ (z : L) (a : ℕ), ‖((PowerSeries.coeff a (transportAlgHom P L hL α z) : L) : Ω)‖ =
      η.v (coeff (Finsupp.single () a) (α ((equivImage P L hL).symm z))) := by
    intro z a; rw [coeff_transportAlgHom P L hL α _ z (apply_equivImage_symm P L hL z).symm a, hP.2]
  have hz : ∀ z : L, ‖(z : Ω)‖ = η.v ((equivImage P L hL).symm z) := by
    intro z; rw [← hP.2, apply_equivImage_symm]
  constructor
  · intro hF f _
    refine ⟨fun d => by rw [hP.1]; exact Algebra.mem_top, fun d => ?_⟩
    have := hF (equivImage P L hL f) (d ())
    change ‖((PowerSeries.coeff (d ()) (transportAlgHom P L hL α (equivImage P L hL f)) : L) : Ω)‖ * t ^ d () ≤ _ at this
    rw [hn, hz, RingEquiv.symm_apply_apply, single_unit_apply] at this
    rw [apply_const_unit_eq_pow]; exact this
  · intro hR z a
    change ‖((PowerSeries.coeff a (transportAlgHom P L hL α z) : L) : Ω)‖ * t ^ a ≤ _
    rw [hn, hz]
    have := (hR ((equivImage P L hL).symm z) (by rw [hP.1]; exact Algebra.mem_top)).2 (Finsupp.single () a)
    rw [apply_const_unit_eq_pow, Finsupp.single_eq_same] at this
    exact this
end

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem directionExtendsAlongGaussExtension : DirectionExtendsAlongGaussExtension k := by
  intro K K' _ _ _ _ Ω _ _ _ s i v P P' L L' h u α α' Ax hL hL' hPi hPv hAx hE
  refine ⟨transportAlgHom P' L' hL' α', ⟨fun f a => ?_, fun b f hf => ?_⟩, isImageDirection_transportAlgHom P' L' hL' α'⟩
  · obtain ⟨g, hg⟩ := (hL f).1 f.2
    have hz : ((IntermediateField.inclusion h f : L') : Ω) = P' (i g) := by
      rw [hPi]; exact hg.symm
    rw [coeff_transportAlgHom P' L' hL' α' (i g) _ hz a, hE.1, hPi]
    exact (hAx g f hg.symm a).symm
  · exact transport_eq_C_of_eq_C P' L' hL' α' (v b) f (by rw [hf, hPv]) (hE.2 b)

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer.ImageDirections
