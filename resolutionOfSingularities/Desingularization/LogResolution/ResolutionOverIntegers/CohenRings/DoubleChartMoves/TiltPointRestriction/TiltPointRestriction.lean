import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TiltPointRestriction.DoubleChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartLiftOfTiltPoint
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.DictionaryWithoutBase.RestrictionToZariskiChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished UntiltRing UntiltField untiltRingNorm untiltFieldNorm untiltNorm)
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ}
  {KV : Type u} [Field KV] [Algebra Λ KV] {jj : ℕ} {FV : EquivariantBoundaryVariety Λ KV jj}
  {TD : TiltProductData Vp Λ kb red KV t jj FV} {ek : IsSurjectiveReductionWithKernel p red t} (CD : TiltChart TD ek)

theorem exists_point_of_lift_doubleChart {P : UntiltPoint Vp Λ KV t} {jz : CD.zc.S →+* WittVector p O} {τ₀ : Fin CD.zc.n → O}
    (hL : IsChartLift CD.zc (AlgHom.id Λ KV) P jz τ₀) {j : CD.D.S →+* WittVector p O} {τ₁ : Fin CD.D.n → O}
    (hj : IsLift Vp CD.D.C j τ₁) (hd : IsDistinguished Vp (j (CD.D.C.definingEquation p)))
    (hc : ∀ s, j (CD.P.Φ s) - jz s ∈ Ideal.span {j (CD.D.C.definingEquation p)}) :
    ∃ P' : UntiltPoint Vp Λ TD.Kh t, UntiltPointRestriction.IsRestriction TD.ι P' P ∧ CD.D.IsChartLift Vp P' j := by
  haveI := (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp _ P.dist).2.1
  have hdz := liftEquationIsDistinguished Vp _ _ _ jz τ₀ hL.2.1
  have h1 : jz (CD.zc.C.definingEquation p) ∈ Ideal.span {P.ξ} := by
    obtain ⟨h, e⟩ := hL.2.2 0 (CD.zc.C.definingEquation p) (by
      rw [map_zero]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _))
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    refine IsFractionRing.injective _ (UntiltField Vp P.ξ) (e.trans ?_)
    rw [map_zero]; exact map_zero P.η
  have h2 : jz (CD.zc.C.definingEquation p) ∈ Ideal.span {j (CD.D.C.definingEquation p)} := by
    have e := CD.P.hΦ 0 0 (CD.zc.C.definingEquation p) (by simp) (by
      rw [map_zero]; exact (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)).symm)
    rw [map_zero] at e
    obtain ⟨c, hc'⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 e.symm)
    have := sub_mem (show j (CD.P.Φ (CD.zc.C.definingEquation p)) ∈ Ideal.span {j (CD.D.C.definingEquation p)} by
      rw [← hc', map_mul]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)) (hc (CD.zc.C.definingEquation p))
    rwa [sub_sub_cancel] at this
  have sp : ∀ ξ, IsDistinguished Vp ξ → jz (CD.zc.C.definingEquation p) ∈ Ideal.span {ξ} →
      Ideal.span {jz (CD.zc.C.definingEquation p)} = Ideal.span {ξ} := fun ξ hξ h => by
    obtain ⟨c, e⟩ := Ideal.mem_span_singleton.1 h
    rw [e, Ideal.span_singleton_mul_right_unit (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isUnitOfDistinguishedDvd Vp ξ _ c hξ hdz e)]
  have hsp : Ideal.span {j (CD.D.C.definingEquation p)} = Ideal.span {P.ξ} := (sp _ hd h2).symm.trans (sp _ P.dist h1)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : CD.D.R →+* UntiltField Vp P.ξ, ∀ x s, Ideal.Quotient.mk _ s = CD.D.ι x →
      ψ x = algebraMap (UntiltRing Vp P.ξ) _ (Ideal.Quotient.mk _ (j s)) :=
    ⟨(algebraMap (UntiltRing Vp P.ξ) _).comp ((Ideal.Quotient.factor hsp.le).comp (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsUntiltPointOfLift.residueMap Vp CD.D j)),
      fun x s h => by
        rw [RingHom.comp_apply, RingHom.comp_apply, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsUntiltPointOfLift.residueMap, RingHom.comp_apply, ← h,
          Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsUntiltPointOfLift.inducedQuotientMap_mk, Ideal.Quotient.factor_mk]⟩
  have hXR : ∀ k, ((CD.D.XR (coordIndex CD k) : CD.D.R) : TD.Kh) = TD.coord k := fun k =>
    (CD.P.hσX _ k (CD.P.σ.apply_symm_apply _)).1
  obtain ⟨R', η', hker, hcom, hη, hv⟩ := exists_pointExtension_of_algebraicIndependent TD.ι P.R P.η P.ker _ CD.P.indep
    (Sum.elim (fun i => ψ (CD.P.lam i.1)) (Sum.elim (fun i => ψ (CD.D.XR (coordIndex CD i.1))) fun k => ψ (CD.P.phi k)))
  have hι : ∀ a : CD.zc.A, ∃ (h : TD.ι (a : KV) ∈ CD.D.R) (h' : TD.ι (a : KV) ∈ R'), η' ⟨_, h'⟩ = ψ ⟨_, h⟩ := fun a => by
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (CD.zc.fch.ι a)
    obtain ⟨ha, e⟩ := hL.2.2 a s hs
    have ha' : TD.ι (a : KV) ∈ R' := by have := ha; rw [hcom] at this; exact this
    refine ⟨(chartRingHom CD a).2, ha', ((hη _ ha ha').symm.trans e.symm).trans ?_⟩
    exact (congrArg (algebraMap (UntiltRing Vp P.ξ) _) (Ideal.Quotient.eq.2 (hsp ▸ hc s))).symm.trans
      (hψ (chartRingHom CD a) _ (CD.P.hΦ a (chartRingHom CD a) s rfl hs.symm).symm).symm
  let G : Subalgebra Λ TD.Kh :=
    { carrier := {y | ∃ (h : y ∈ CD.D.R) (h' : y ∈ R'), η' ⟨y, h'⟩ = ψ ⟨y, h⟩}
      mul_mem' := fun ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ => ⟨mul_mem a1 b1, mul_mem a2 b2,
        (map_mul η' ⟨_, a2⟩ ⟨_, b2⟩).trans (by rw [a3, b3]; exact (map_mul ψ ⟨_, a1⟩ ⟨_, b1⟩).symm)⟩
      add_mem' := fun ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ => ⟨add_mem a1 b1, add_mem a2 b2,
        (map_add η' ⟨_, a2⟩ ⟨_, b2⟩).trans (by rw [a3, b3]; exact (map_add ψ ⟨_, a1⟩ ⟨_, b1⟩).symm)⟩
      algebraMap_mem' := fun c => by
        have := hι (algebraMap Λ _ c)
        rw [show TD.ι ((algebraMap Λ CD.zc.A c : CD.zc.A) : KV) = algebraMap Λ TD.Kh c from TD.ι.commutes c] at this
        exact this }
  have inv : ∀ y ∈ G, y ≠ 0 → y⁻¹ ∈ CD.D.R → y⁻¹ ∈ G := by
    rintro y ⟨a1, a2, a3⟩ h0 hi
    have e : ψ ⟨y, a1⟩ * ψ ⟨y⁻¹, hi⟩ = 1 := by
      rw [← map_mul, show (⟨y, a1⟩ * ⟨y⁻¹, hi⟩ : CD.D.R) = 1 from Subtype.ext (mul_inv_cancel₀ h0), map_one]
    have hne : η' ⟨y, a2⟩ ≠ 0 := by rw [a3]; exact left_ne_zero_of_mul_eq_one e
    have hU : IsUnitIn R' y := by by_contra hn; exact hne ((hker ⟨y, a2⟩).2 hn)
    refine ⟨hi, hU.2.2, mul_left_cancel₀ hne ?_⟩
    rw [← map_mul, show (⟨y, a2⟩ * ⟨y⁻¹, hU.2.2⟩ : R') = 1 from Subtype.ext (mul_inv_cancel₀ h0), map_one, a3, e]
  have unit : ∀ x : CD.D.R, IsUnit x → (x : TD.Kh) ∈ G → (x : TD.Kh)⁻¹ ∈ G := fun x hx hG => by
    obtain ⟨z, hz⟩ := hx.exists_right_inv
    refine inv _ hG (ChartCoordinates.coe_ne_zero_of_isUnit hx) ?_
    rw [inv_eq_of_mul_eq_one_right (show (x : TD.Kh) * z = 1 from congrArg Subtype.val hz)]; exact z.2
  have hB : CD.P.B₀ ≤ G := by
    rw [CD.P.hB₀]
    refine Algebra.adjoin_le ?_
    have gl : ∀ i ∈ CD.P.I, ((CD.P.lam i : CD.D.R) : TD.Kh) ∈ G := fun i hi =>
      (hv (Sum.inl ⟨i, hi⟩)).elim fun h e => ⟨(CD.P.lam i).2, h, e⟩
    have gX : ∀ i ∉ CD.P.I, TD.coord i ∈ G := fun i hi => (hv (Sum.inr (Sum.inl ⟨i, hi⟩))).elim fun h e =>
      ⟨hXR i ▸ (CD.D.XR (coordIndex CD i)).2, h, e.trans (congrArg ψ (Subtype.ext (hXR i)))⟩
    rintro y (((⟨a, -, rfl⟩ | ⟨i, hi, rfl | rfl⟩) | ⟨i, hi, rfl | rfl⟩) | ⟨k, rfl⟩)
    · exact hι a
    · exact gl i hi
    · exact unit _ (CD.P.hlam i hi).1 (gl i hi)
    · exact gX i hi
    · obtain ⟨x, hx, hu⟩ := CD.P.unitX i hi
      exact hx ▸ unit x hu (hx ▸ gX i hi)
    · exact (hv (Sum.inr (Sum.inr k))).elim fun h e => ⟨(CD.P.phi k).2, h, e⟩
  have hG : CD.D.R ≤ G := CD.P.hR.le.trans (Algebra.adjoin_le (by
    rintro y (hy | rfl)
    · exact hB hy
    · exact inv _ (hB CD.P.h₀B) CD.P.h₀ne (CD.P.hR.ge (Algebra.subset_adjoin (Or.inr rfl)))))
  have hΛ : ∀ c : Λ, η' (algebraMap Λ R' c) = P.η (algebraMap Λ P.R c) := fun c =>
    ((hη _ (P.R.algebraMap_mem c) (by rw [TD.ι.commutes]; exact R'.algebraMap_mem c)).trans
      (congrArg η' (Subtype.ext (TD.ι.commutes c)))).symm
  refine ⟨⟨P.ξ, P.dist, R', η', hker, fun i => by rw [hΛ]; exact P.adm i, fun c => by rw [hΛ]; exact P.bdd c⟩,
    ⟨rfl, hcom, hη⟩, fun x => (hG x.2).2.1, ⟨_, hj⟩, hd, hsp, fun x s hs => ?_⟩
  obtain ⟨a1, a2, a3⟩ := hG x.2
  exact a3.trans (hψ x s hs)

noncomputable def codRestrictToRing {R : Type u} [CommRing R] (f : R →+* FractionRing O)
    (hf : ∀ x, ∃ c : O, f x = algebraMap O (FractionRing O) c) : R →+* O where
  toFun x := Classical.choose (hf x)
  map_one' := by
    apply IsLocalization.injective (FractionRing O) (le_refl (nonZeroDivisors O))
    rw [← Classical.choose_spec (hf 1), map_one, map_one]
  map_mul' x y := by
    apply IsLocalization.injective (FractionRing O) (le_refl (nonZeroDivisors O))
    rw [← Classical.choose_spec (hf _), map_mul, map_mul, ← Classical.choose_spec (hf x), ← Classical.choose_spec (hf y)]
  map_zero' := by
    apply IsLocalization.injective (FractionRing O) (le_refl (nonZeroDivisors O))
    rw [← Classical.choose_spec (hf 0), map_zero, map_zero]
  map_add' x y := by
    apply IsLocalization.injective (FractionRing O) (le_refl (nonZeroDivisors O))
    rw [← Classical.choose_spec (hf _), map_add, map_add, ← Classical.choose_spec (hf x), ← Classical.choose_spec (hf y)]

theorem algebraMap_restrictCodomain_eq {R : Type u} [CommRing R] (f : R →+* FractionRing O)
    (hf : ∀ x, ∃ c : O, f x = algebraMap O (FractionRing O) c) (x : R) :
    algebraMap O (FractionRing O) (codRestrictToRing f hf x) = f x :=
  (Classical.choose_spec (hf x)).symm

section
variable {V : PerfectCompleteValuation p O} {Kb K : Type u} [Field Kb] [Algebra kb Kb] [Field K] [Algebra kb K]

noncomputable def restrictResidueMap (ib : Kb →ₐ[kb] K) (ζ : TiltPoint V kb K) : (ζ.R.comap ib) →+* FractionRing O where
  toFun x := ζ.η ⟨ib x, x.2⟩
  map_one' := by
    have : (⟨ib ((1 : ζ.R.comap ib) : Kb), (1 : ζ.R.comap ib).2⟩ : ζ.R) = 1 := Subtype.ext (by simp)
    rw [this, map_one]
  map_mul' x y := by
    have : (⟨ib ((x * y : ζ.R.comap ib) : Kb), (x * y).2⟩ : ζ.R) = ⟨ib x, x.2⟩ * ⟨ib y, y.2⟩ :=
      Subtype.ext (by simp)
    rw [this, map_mul]
  map_zero' := by
    have : (⟨ib ((0 : ζ.R.comap ib) : Kb), (0 : ζ.R.comap ib).2⟩ : ζ.R) = 0 := Subtype.ext (by simp)
    rw [this, map_zero]
  map_add' x y := by
    have : (⟨ib ((x + y : ζ.R.comap ib) : Kb), (x + y).2⟩ : ζ.R) = ⟨ib x, x.2⟩ + ⟨ib y, y.2⟩ :=
      Subtype.ext (by simp)
    rw [this, map_add]

theorem isUnitIn_comap_iff (ib : Kb →ₐ[kb] K) (R : Subalgebra kb K) (x : Kb) : IsUnitIn (R.comap ib) x ↔ IsUnitIn R (ib x) := by
  unfold IsUnitIn
  have h0 : ib x = 0 ↔ x = 0 := map_eq_zero_iff ib ib.toRingHom.injective
  simp only [Subalgebra.mem_comap, map_inv₀, ne_eq, h0]

noncomputable def restrictTiltPoint (ib : Kb →ₐ[kb] K) (ζ : TiltPoint V kb K) : TiltPoint V kb Kb where
  R := ζ.R.comap ib
  η := restrictResidueMap ib ζ
  ker x := by
    rw [isUnitIn_comap_iff]
    exact ζ.ker ⟨ib x, x.2⟩

theorem restrictTiltPoint_isRestriction (ib : Kb →ₐ[kb] K) (ζ : TiltPoint V kb K) : TiltPointRestriction.IsRestriction ib ζ (restrictTiltPoint ib ζ) :=
  ⟨rfl, fun _ _ _ => rfl⟩
end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.DictionaryWithoutBase.RestrictionToZariskiChart

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.DictionaryWithoutBase
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.DictionaryWithoutBase.RestrictionToZariskiChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation)

theorem liesOver_of_reductionLink {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
    (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p] : LiesOverOfReductionLink Vp Λ kb := by
  intro red mt t KV _ _ _ jj F FV V TD ek CD K _ _ E hp _ ζ P hζ _ ⟨jz, τ₀, ξ, ξe, ρ, hL, h1, _, hA, hX, hE, hρ⟩
  have hib : ∀ x : CD.D.Rb, E.ib (x : TD.Kb) ∈ E.A := fun x => by
    rw [E.A_eq]; exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨_, x.2, rfl⟩))
  have hAR : E.A ≤ ζ.R := by
    obtain ⟨⟨q, -, hq⟩, -⟩ := hζ
    rw [hq]; exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hR : ∀ x : CD.D.Rb, (x : TD.Kb) ∈ (restrictTiltPoint E.ib ζ).R := fun x => hAR (hib x)
  have inj : Function.Injective (algebraMap O (FractionRing O)) :=
    IsLocalization.injective (FractionRing O) (le_refl (nonZeroDivisors O))
  obtain ⟨φ, hφ⟩ : ∃ φ : CD.D.Rb →+* O, ∀ x, algebraMap O (FractionRing O) (φ x) = ζ.η ⟨_, hAR (hib x)⟩ :=
    ⟨codRestrictToRing ((restrictTiltPoint E.ib ζ).η.comp (Subalgebra.inclusion fun x hx => hR ⟨x, hx⟩).toRingHom) fun x =>
      (hζ.2.1 ⟨_, hib x⟩).imp fun c h => h.2, fun x => algebraMap_restrictCodomain_eq _ _ x⟩
  have hv : ∀ x : CD.D.Rb, (restrictTiltPoint E.ib ζ).seminorm x = Vp.v (φ x) := fun x => by
    rw [TiltPoint.seminorm, dif_pos (hR x), ← ExistsChartFormOfTiltPoint.norm_algebraMap, hφ]; rfl
  have val : ∀ (x : CD.D.Rb) (y : K) c, y = E.ib x → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ y c → φ x = c := by
    rintro x _ c rfl ⟨h, e⟩
    exact inj ((hφ x).trans e)
  obtain ⟨c, hc, hc0, hc1⟩ := hζ.2.2
  have hπ := val _ _ c E.hπA hc
  obtain ⟨τ, hτ⟩ := existsChartFormOfTiltPoint Vp Λ TD.Kh kb TD.Kb TD.T.red CD.D (restrictTiltPoint E.ib ζ) (TD.T.compat _ CD.mem) hR
    (fun x => by rw [hv]; exact_mod_cast Vp.le_one _)
    (by rw [hv, hπ]; exact_mod_cast pos_iff_ne_zero.2 fun h => hc0 (Vp.eq_zero _ h)) (by rw [hv, hπ]; exact_mod_cast hc1)
  obtain ⟨h0, hT, hτ'⟩ := id hτ
  have hτφ : ∀ x s, Ideal.Quotient.mk _ s = CD.D.ιb x → τ s = φ x := fun x s h =>
    inj ((hτ' x s h).symm.trans (hφ x).symm)
  obtain ⟨j, hj, hd, hC, hc⟩ := exists_lift_doubleChart_of_isTiltPoint CD hτφ hT hL.2.1 hA h1 (fun k hk => by
      rw [hτφ _ _ (CD.hxbD _).symm,
        val _ _ _ (congrArg E.ib ((tiltChartCoordinatesCompatible Vp Λ kb red t FV TD ek CD).1 k).symm) (hX k)]
      simp [ProductDoubleChartOverData.componentLabel, Equiv.sumCompl_symm_apply_of_pos (p := (· ∈ CD.P.I)) hk]) hE
    fun e x h => hρ e ⟨_, hib x⟩ _ (E.hsπ e x _ h).symm ⟨_, (hφ x).symm⟩
  obtain ⟨P', hP, hP'⟩ := exists_point_of_lift_doubleChart CD hL hj hd hc
  exact ⟨P', _, hP, restrictTiltPoint_isRestriction E.ib ζ, CD.D, CD.mem, j, τ, hP', hτ, hC⟩
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.DictionaryWithoutBase
