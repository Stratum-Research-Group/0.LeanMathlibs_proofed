import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.IdealNormUnderTiltCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltPointSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.UntiltPointOfLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SeparatedModels
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
universe u
namespace LiftedIdealNormBounds

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
theorem isUnitIn_iff_isUnit {R : Subalgebra k K} (x : R) : IsUnitIn R (x : K) ↔ IsUnit x := by
  constructor
  · intro h
    exact IsUnit.of_mul_eq_one ⟨_, h.2.2⟩ (Subtype.ext (mul_inv_cancel₀ h.2.1))
  · rintro ⟨u, rfl⟩
    have e : ((u : R) : K) * ((u⁻¹ : Rˣ) : R) = 1 := by
      rw [← Subalgebra.coe_mul, Units.mul_inv]; rfl
    have hne : ((u : R) : K) ≠ 0 := left_ne_zero_of_mul_eq_one e
    refine ⟨(u : R).2, hne, ?_⟩
    rw [← eq_inv_of_mul_eq_one_right e]; exact ((u⁻¹ : Rˣ) : R).2

theorem isUnitIn_mono {R S : Subalgebra k K} (hRS : R ≤ S) {x : K} (h : IsUnitIn R x) : IsUnitIn S x :=
  ⟨hRS h.1, h.2.1, hRS h.2.2⟩
end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {t : Fin mt → k}

theorem seminorm_mul (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K t) {x y : K} (hx : x ∈ P.R) (hy : y ∈ P.R) :
    P.seminorm (x * y) = P.seminorm x * P.seminorm y := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.UntiltPointLocalSeminorm.toLocalSeminorm hC P).mul x hx y hy
theorem seminorm_add_le (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K t) {x y : K} (hx : x ∈ P.R) (hy : y ∈ P.R) :
    P.seminorm (x + y) ≤ max (P.seminorm x) (P.seminorm y) := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.UntiltPointLocalSeminorm.toLocalSeminorm hC P).add x hx y hy
theorem seminorm_one (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K t) : P.seminorm 1 = 1 := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.UntiltPointLocalSeminorm.toLocalSeminorm hC P).one
theorem seminorm_nonneg (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K t) (x : K) : 0 ≤ P.seminorm x := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.UntiltPointLocalSeminorm.toLocalSeminorm hC P).nonneg x
theorem seminorm_eq_zero_iff (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K t) {x : K} (hx : x ∈ P.R) : P.seminorm x = 0 ↔ ¬ IsUnitIn P.R x :=
  (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.UntiltPointLocalSeminorm.toLocalSeminorm hC P).supp x hx
theorem seminorm_zero (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K t) : P.seminorm 0 = 0 :=
  (seminorm_eq_zero_iff hC P (zero_mem _)).2 fun h => h.2.1 rfl
theorem seminorm_neg (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K t) {x : K} (hx : x ∈ P.R) : P.seminorm (-x) = P.seminorm x := by
  have hm : (-1 : K) ∈ P.R := neg_mem (one_mem _)
  have h1 : P.seminorm (-1) = 1 := by
    have e := seminorm_mul hC P hm hm
    rw [neg_one_mul, neg_neg, seminorm_one hC P] at e
    nlinarith [seminorm_nonneg hC P (-1)]
  rw [neg_eq_neg_one_mul, seminorm_mul hC P hm hx, h1, one_mul]
theorem seminorm_inv_mul_seminorm (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K t) {x : K} (hx : IsUnitIn P.R x) : P.seminorm x⁻¹ * P.seminorm x = 1 := by
  rw [← seminorm_mul hC P hx.2.2 hx.1, inv_mul_cancel₀ hx.2.1, seminorm_one hC P]
theorem isUnitIn_support_of_seminorm_ne_zero (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K t) {x : K} (hx : x ∈ P.R) (h : P.seminorm x ≠ 0) : IsUnitIn P.R x := by
  by_contra h'; exact h ((seminorm_eq_zero_iff hC P hx).2 h')

def unitBallSubalgebra (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K t) : Subalgebra k K where
  carrier := {x | x ∈ P.R ∧ P.seminorm x ≤ 1}
  mul_mem' := by
    rintro a b ⟨ha, ha1⟩ ⟨hb, hb1⟩
    refine ⟨mul_mem ha hb, ?_⟩
    rw [seminorm_mul hC P ha hb]
    nlinarith [seminorm_nonneg hC P a, seminorm_nonneg hC P b]
  add_mem' := by
    rintro a b ⟨ha, ha1⟩ ⟨hb, hb1⟩
    exact ⟨add_mem ha hb, (seminorm_add_le hC P ha hb).trans (max_le ha1 hb1)⟩
  algebraMap_mem' c := ⟨P.R.algebraMap_mem c, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.UntiltPointLocalSeminorm.toLocalSeminorm hC P).triv c⟩

theorem isUnitIn_unitBallSubalgebra (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K t) {x : K} (hx : x ∈ P.R) (h1 : P.seminorm x = 1) :
    IsUnitIn (unitBallSubalgebra hC P) x := by
  have hu := isUnitIn_support_of_seminorm_ne_zero hC P hx (by rw [h1]; exact one_ne_zero)
  have := seminorm_inv_mul_seminorm hC P hu
  rw [h1, mul_one] at this
  exact ⟨⟨hx, h1.le⟩, hu.2.1, ⟨hu.2.2, this.le⟩⟩

theorem isLocalRing_unitBallSubalgebra (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K t) : IsLocalRing (unitBallSubalgebra hC P) := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  obtain ⟨hx, hx1⟩ := a.2
  rcases hx1.lt_or_eq with h | h
  · right
    have hm : (1 : K) - a ∈ P.R := sub_mem (one_mem _) hx
    have e1 : P.seminorm (1 - a) ≤ 1 := by
      have := seminorm_add_le hC P (one_mem _) (neg_mem hx)
      rw [← sub_eq_add_neg, seminorm_one hC P, seminorm_neg hC P hx] at this
      exact this.trans (max_le le_rfl hx1)
    have e2 : 1 ≤ P.seminorm (1 - a) := by
      have := seminorm_add_le hC P hm hx
      rw [sub_add_cancel, seminorm_one hC P] at this
      rcases le_max_iff.1 this with h' | h'
      · exact h'
      · linarith
    exact (isUnitIn_iff_isUnit (1 - a)).1 (by push_cast; exact isUnitIn_unitBallSubalgebra hC P hm (le_antisymm e1 e2))
  · left
    exact (isUnitIn_iff_isUnit a).1 (isUnitIn_unitBallSubalgebra hC P hx h)

theorem exists_mem_spec_isCenter_inv_mem (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K t) (A : Subalgebra k K) (hA : ∀ a ∈ A, a ∈ P.R ∧ P.seminorm a ≤ 1) :
    ∃ R ∈ spec A, IsCenter P R ∧ ∀ b ∈ A, P.seminorm b = 1 → b⁻¹ ∈ R := by
  have hAP : ∀ a ∈ A, a ∈ P.R := fun a ha => (hA a ha).1
  have hAball : A ≤ unitBallSubalgebra hC P := fun a ha => hA a ha
  have := isLocalRing_unitBallSubalgebra hC P
  let q' : Ideal A := Ideal.comap (Subalgebra.inclusion hAball).toRingHom
    (IsLocalRing.maximalIdeal (unitBallSubalgebra hC P))
  have hq' : q'.IsPrime := Ideal.IsPrime.comap _
  have hU1 : ∀ a : K, a ∈ P.R → P.seminorm a ≤ 1 → (IsUnitIn (unitBallSubalgebra hC P) a ↔ P.seminorm a = 1) := by
    intro a haP ha1
    constructor
    · intro hu
      have hb : a⁻¹ ∈ P.R ∧ P.seminorm a⁻¹ ≤ 1 := hu.2.2
      have hi := seminorm_inv_mul_seminorm hC P ⟨haP, hu.2.1, hb.1⟩
      have := hb.2
      nlinarith [seminorm_nonneg hC P a, seminorm_nonneg hC P a⁻¹]
    · exact isUnitIn_unitBallSubalgebra hC P haP
  have hmem : ∀ a : A, a ∈ q' ↔ P.seminorm a < 1 := by
    intro a
    show (Subalgebra.inclusion hAball a) ∈ IsLocalRing.maximalIdeal _ ↔ _
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← isUnitIn_iff_isUnit]
    change ¬ IsUnitIn _ (a : K) ↔ _
    rw [hU1 a (hA a a.2).1 (hA a a.2).2]
    exact ⟨fun h => lt_of_le_of_ne (hA a a.2).2 h, fun h h' => h.ne h'⟩
  let R : Subalgebra k K := localizationAt A q'
  have hRsp : R ∈ spec A := ⟨q', hq', rfl⟩
  have hb1 : ∀ b : A, b ∉ q' → P.seminorm b = 1 := fun b hb =>
    le_antisymm (hA b b.2).2 (not_lt.1 fun h => hb ((hmem b).2 h))
  have hRP : R ≤ P.R := by
    show localizationAt A q' ≤ P.R
    unfold localizationAt; rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact hAP x hx
    · exact (isUnitIn_support_of_seminorm_ne_zero hC P (hAP b b.2) (by rw [hb1 b hb]; exact one_ne_zero)).2.2
  have hle1 : ∀ f ∈ R, P.seminorm f ≤ 1 ∧ (P.seminorm f = 1 → IsUnitIn R f) := by
    intro f hf
    obtain ⟨a, b, hb, e⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.exists_mul_eq_of_mem_localizationAt A q' hq' f hf
    have hfa : P.seminorm f = P.seminorm a := by
      have := seminorm_mul hC P (hRP hf) (hAP b b.2)
      rw [e, hb1 b hb, mul_one] at this
      exact this.symm
    refine ⟨hfa ▸ (hA a a.2).2, fun hf1 => ?_⟩
    have ha : a ∉ q' := fun h => by have := (hmem a).1 h; rw [← hfa, hf1] at this; exact lt_irrefl _ this
    have hf0 : f ≠ 0 := fun h => by rw [h, seminorm_zero hC P] at hf1; exact zero_ne_one hf1
    have hb0 : (b : K) ≠ 0 := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.coe_ne_zero_of_notMem hb
    refine ⟨hf, hf0, ?_⟩
    have ex : f⁻¹ = (b : K) * (a : K)⁻¹ := by
      rw [← e, mul_inv, mul_comm f⁻¹, ← mul_assoc, mul_inv_cancel₀ hb0, one_mul]
    rw [ex]
    exact mul_mem (Algebra.subset_adjoin (Or.inl b.2)) (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.inv_mem_localizationAt A q' ha)
  have hcR : IsCenter P R := by
    refine ⟨hRP, fun f hf => ⟨(hle1 f hf).1, fun hlt hU => ?_, fun hnU => ?_⟩⟩
    · have hi := seminorm_inv_mul_seminorm hC P (isUnitIn_mono hRP hU)
      have h2 := (hle1 _ hU.2.2).1
      nlinarith [seminorm_nonneg hC P f, seminorm_nonneg hC P f⁻¹]
    · by_contra h
      exact hnU ((hle1 f hf).2 (le_antisymm (hle1 f hf).1 (not_lt.1 h)))
  refine ⟨R, hRsp, hcR, fun b hb hv => ?_⟩
  have hq : (⟨b, hb⟩ : A) ∉ q' := fun h => by have := (hmem _).1 h; rw [hv] at this; exact lt_irrefl _ this
  exact Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.inv_mem_localizationAt A q' hq
end

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ}

theorem untiltFieldNorm_cast {ξ ξ' : WittVector p O} (h : ξ = ξ') (z : UntiltField Vp ξ') :
    untiltFieldNorm Vp ξ (cast (congrArg (UntiltField Vp) h.symm) z) = untiltFieldNorm Vp ξ' z := by
  subst h; rfl

theorem seminorm_eq_of_isRestriction {ι : K →ₐ[Λ] K'} {P' : UntiltPoint Vp Λ K' t} {P : UntiltPoint Vp Λ K t} (h : UntiltPointRestriction.IsRestriction ι P' P) (f : K) :
    P.seminorm f = P'.seminorm (ι f) := by
  obtain ⟨hξ, hR, hη⟩ := h
  unfold UntiltPoint.seminorm
  by_cases hf : f ∈ P.R
  · have hf' : ι f ∈ P'.R := by rw [hR] at hf; exact hf
    rw [dif_pos hf, dif_pos hf', hη f hf hf', untiltFieldNorm_cast hξ]
  · have hf' : ι f ∉ P'.R := fun h' => hf (by rw [hR]; exact h')
    rw [dif_neg hf, dif_neg hf']

theorem isCenter_of_dominates {P : UntiltPoint Vp Λ K t} {R₀ R₁ : Subalgebra Λ K} (h : IsCenter P R₀) (hd : Dominates R₀ R₁) :
    IsCenter P R₁ := by
  refine ⟨hd.1.trans h.1, fun f hf => ⟨(h.2 f (hd.1 hf)).1, fun hlt hu => ?_, fun hnu => ?_⟩⟩
  · exact (h.2 f (hd.1 hf)).2.1 hlt ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
  · exact (h.2 f (hd.1 hf)).2.2 (hd.2 ⟨hf, hnu⟩).2

theorem isCenter_of_isRestriction {ι : K →ₐ[Λ] K'} {P' : UntiltPoint Vp Λ K' t} {P : UntiltPoint Vp Λ K t} (h : UntiltPointRestriction.IsRestriction ι P' P)
    {R' : Subalgebra Λ K'} {R₀ : Subalgebra Λ K} (hc : IsCenter P' R') (h1 : ∀ x ∈ R₀, ι x ∈ R')
    (h2 : ∀ x ∈ nonUnitsIn R₀, ι x ∈ nonUnitsIn R') : IsCenter P R₀ := by
  have hR := h.2.1
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · rw [hR]; exact hc.1 (h1 f hf)
  · rw [seminorm_eq_of_isRestriction h]
    refine ⟨(hc.2 _ (h1 f hf)).1, fun hlt hu => ?_, fun hnu => ?_⟩
    · refine (hc.2 _ (h1 f hf)).2.1 hlt ⟨h1 f hf, ?_, ?_⟩
      · exact (map_ne_zero ι).2 hu.2.1
      · rw [← map_inv₀]; exact h1 _ hu.2.2
    · exact (hc.2 _ (h1 f hf)).2.2 (h2 f ⟨hf, hnu⟩).2
end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {m : ℕ} {t : Fin m → Λ}
  {KV : Type u} [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j}
  {V : PointSpace Λ KV} {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om : UntiltPointRel Vp Λ KV t}

theorem untiltIdealNorm_liftIdeal_eq (hB : ChartAxioms Λ) (hVar : VarietyProperties Λ) (hIΛ : IdealSheafProperties Λ) (hC : UntiltFieldIsValued Vp) (yy : TiltFrame Vp Λ kb red F V Tv r₀ om)
    (J : IdealSheaf Λ KV) (hI : IsCoherentIdeal V J) (P' : UntiltPoint Vp Λ yy.tiltData.Kh t) (P : UntiltPoint Vp Λ KV t) (hr : UntiltPointRestriction.IsRestriction yy.tiltData.ι P' P)
    (hcen : ∃ R' ∈ yy.tiltData.T.F.X, IsCenter P' R') :
    untiltIdealNorm yy.tiltData.T.F.X (liftIdeal yy J) P' = untiltIdealNorm V J P := by
  classical
  obtain ⟨-, -, -, hdom, -⟩ := yy.tiltData.clauses
  have hVvar : IsNormalVariety V := yy.FV_X ▸ yy.FV.var
  have hXvar : IsNormalVariety yy.tiltData.T.F.X := yy.tiltData.T.F.var
  obtain ⟨R', hR'X, hc'⟩ := hcen
  have huniq' : ∀ R'' ∈ yy.tiltData.T.F.X, IsCenter P' R'' → R'' = R' := fun R'' hR'' hc'' =>
    MoveInvariantSeminorm.center_unique hC hXvar.2 P' hR'' hR'X hc'' hc'
  obtain ⟨R₀, hR₀, hsub, hnon⟩ := hdom R' hR'X
  rw [yy.FV_X] at hR₀
  have hd := dominates_comap yy.tiltData.ι hsub hnon
  have hcomap : IsCenter P (R'.comap yy.tiltData.ι) := by
    refine isCenter_of_isRestriction hr hc' (fun x hx => hx) ?_
    rintro x ⟨hx, hnu⟩
    refine ⟨hx, fun hU => hnu ⟨hx, fun h0 => hU.2.1 (by rw [h0, map_zero]), ?_⟩⟩
    change yy.tiltData.ι x⁻¹ ∈ R'
    rw [map_inv₀]; exact hU.2.2
  have hc₀ : IsCenter P R₀ := isCenter_of_dominates hcomap hd
  have huniq : ∀ R'' ∈ V, IsCenter P R'' → R'' = R₀ := fun R'' hR'' hc'' =>
    MoveInvariantSeminorm.center_unique hC hVvar.2 P hR'' hR₀ hc'' hc₀
  obtain ⟨A₀, hA₀c, hR₀A, hA₀V⟩ := hVar.pt hVvar hR₀
  obtain ⟨S₀, -, hS₀A, -, hJS⟩ := hI A₀ hA₀c hA₀V
  have hJ₀ := hJS R₀ hR₀A
  have hA₀R₀ : A₀ ≤ R₀ := (hB.spec_iff.1 hR₀A).2.1
  have hS₀R₀ : S₀ ⊆ R₀ := fun s hs => hA₀R₀ (hS₀A hs)
  have hR'l : IsLocalSubalgebra R' := by
    obtain ⟨A', hA'c, hR'A', -⟩ := hVar.pt hXvar hR'X
    exact (hB.spec_iff.1 hR'A').1
  have hloc' : IsLocalSubalgebra (R'.comap yy.tiltData.ι) := isLocalSubalgebra_comap yy.tiltData.ι hR'l
  have hpull := hIΛ.pull_at (J := J) hVvar hR₀ hloc' hd
  have hJ' : liftIdeal yy J R' = spanIn R' (yy.tiltData.ι '' S₀) := by
    change spanIn R' (yy.tiltData.ι '' pullback V J (R'.comap yy.tiltData.ι) : Set yy.tiltData.Kh) = _
    rw [hpull, hJ₀, spanIn_spanIn_of_le hd.1]
    apply le_antisymm
    · change Submodule.span R' (yy.tiltData.ι '' spanIn (R'.comap yy.tiltData.ι) S₀) ≤ Submodule.span R' (yy.tiltData.ι '' S₀)
      rw [Submodule.span_le]
      exact image_spanIn_subset_spanIn_image yy.tiltData.ι (fun x hx => hx) S₀
    · change Submodule.span R' (yy.tiltData.ι '' S₀) ≤ Submodule.span R' (yy.tiltData.ι '' spanIn (R'.comap yy.tiltData.ι) S₀)
      apply Submodule.span_mono
      exact Set.image_mono (fun x hx => Submodule.subset_span hx)
  have hSR' : yy.tiltData.ι '' S₀ ⊆ R' := by
    rintro _ ⟨s, hs, rfl⟩; exact hsub s (hS₀R₀ hs)
  have h0V : 0 ≤ untiltIdealNorm V J P := by
    have := MoveInvariantSeminorm.valuation_le_untiltIdealNorm_of_mem hC P hR₀ hc₀ huniq hS₀R₀ hJ₀ (f := 0) (by rw [hJ₀]; exact (Submodule.span R₀ S₀).zero_mem)
    rwa [MoveInvariantSeminorm.seminorm_zero hC] at this
  have h0X : 0 ≤ untiltIdealNorm yy.tiltData.T.F.X (liftIdeal yy J) P' := by
    have := MoveInvariantSeminorm.valuation_le_untiltIdealNorm_of_mem hC P' hR'X hc' huniq' hSR' hJ' (f := 0)
      (by rw [hJ']; exact (Submodule.span R' _).zero_mem)
    rwa [MoveInvariantSeminorm.seminorm_zero hC] at this
  apply le_antisymm
  · refine MoveInvariantSeminorm.untiltIdealNorm_le_of_valuation_le_generators hC P' hR'X hc' huniq' hSR' hJ' _ h0V ?_
    rintro _ ⟨s, hs, rfl⟩
    rw [← seminorm_eq_of_isRestriction hr]
    exact MoveInvariantSeminorm.valuation_le_untiltIdealNorm_of_mem hC P hR₀ hc₀ huniq hS₀R₀ hJ₀ (by rw [hJ₀]; exact Submodule.subset_span hs)
  · refine MoveInvariantSeminorm.untiltIdealNorm_le_of_valuation_le_generators hC P hR₀ hc₀ huniq hS₀R₀ hJ₀ _ h0X ?_
    intro s hs
    rw [seminorm_eq_of_isRestriction hr]
    exact MoveInvariantSeminorm.valuation_le_untiltIdealNorm_of_mem hC P' hR'X hc' huniq' hSR' hJ' (by rw [hJ']; exact Submodule.subset_span ⟨s, hs, rfl⟩)
end
end LiftedIdealNormBounds

namespace LiftedIdealNormBounds
theorem extendedIdealNormEqRestriction_of_chartAxioms (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb]
    (hB : ChartAxioms Λ) (hVar : VarietyProperties Λ) (hIΛ : IdealSheafProperties Λ) : ExtendedIdealNormEqRestriction p Λ kb := by
  intro O _ _ _ Vp red m t KV _ _ _ j F eqv V Tv r₀ om omD hstd yy J hJ P' P τ _hP hr hcorr
  have hC : UntiltFieldIsValued Vp := hstd.2.2.1.1
  refine untiltIdealNorm_liftIdeal_eq hB hVar hIΛ hC yy J hJ.1 P' P hr ?_
  obtain ⟨D, hD, jl, -, hlift, -, -⟩ := hcorr
  obtain ⟨hmem, -, -, -, hη⟩ := hlift
  have hbound : ∀ a ∈ D.R, a ∈ P'.R ∧ P'.seminorm a ≤ 1 := by
    intro a ha
    refine ⟨hmem ⟨a, ha⟩, ?_⟩
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ι ⟨a, ha⟩)
    unfold UntiltPoint.seminorm
    rw [dif_pos (hmem ⟨a, ha⟩)]
    have e := hη ⟨a, ha⟩ s hs
    simp only at e
    rw [e]
    exact_mod_cast ((hC P'.ξ P'.dist).2.2.2.2.2.2 _).2 ⟨_, rfl⟩
  obtain ⟨R', hR'D, hc', -⟩ := exists_mem_spec_isCenter_inv_mem hC P' D.R hbound
  exact ⟨R', (yy.tiltData.T.chR D hD).2.1 hR'D, hc'⟩
end LiftedIdealNormBounds
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
