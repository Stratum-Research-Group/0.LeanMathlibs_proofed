import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TiltPointRestriction.PointExtensionWittLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.LiesOverAndReductionLink
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltChartCoordinateCompatibility
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.UntiltPointOfLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.IntegralChartsAndProductExtensions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.UniformizerUnitsInChart
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.DictionaryWithoutBase.RestrictionToZariskiChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished UntiltRing UntiltField untiltRingNorm untiltFieldNorm untiltNorm)
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ}
  {KV : Type u} [Field KV] [Algebra Λ KV] {jj : ℕ} {FV : EquivariantBoundaryVariety Λ KV jj}
  {TD : TiltProductData Vp Λ kb red KV t jj FV} {ek : IsSurjectiveReductionWithKernel p red t} (CD : TiltChart TD ek)

theorem modUniformizerMap_eq_of_correspondModUniformizer {x : CD.D.R} {xb : CD.D.Rb} (hc : CorrespondModUniformizer TD CD.g CD.hb (x : TD.Kh) (xb : TD.Kb)) :
    CD.D.e1 x = Ideal.Quotient.mk _ xb := by
  obtain ⟨-, -, -, -, he1, -⟩ := ChartCoordinates.tie_of_mem_charts CD.mem
  obtain ⟨m, a, b, hxa, hxb, hab⟩ := hc
  let gR : CD.D.R := ⟨CD.g, by rw [CD.hR]; exact ChartCoordinates.le_adjoinInverse _ _ CD.g.2⟩
  let hR : CD.D.Rb := ⟨CD.hb, by rw [CD.hRb]; exact ChartCoordinates.le_adjoinInverse _ _ CD.hb.2⟩
  have hu : IsUnit hR := isUnit_iff_exists_inv.2
    ⟨⟨(CD.hb : TD.Kb)⁻¹, by rw [CD.hRb]; exact ChartCoordinates.inv_mem_adjoinInverse _ _⟩, Subtype.ext (mul_inv_cancel₀ CD.hb_ne)⟩
  have e1g : CD.D.e1 gR = Ideal.Quotient.mk _ hR := he1 CD.g CD.hb gR hR CD.hκ rfl rfl
  have e1x : CD.D.e1 (x * gR ^ m) = Ideal.Quotient.mk _ (xb * hR ^ m) :=
    he1 a b _ _ hab (by push_cast; exact hxa) (by push_cast; exact hxb)
  rw [map_mul, map_pow, e1g, map_mul, map_pow] at e1x
  exact ((hu.map (Ideal.Quotient.mk _)).pow m).mul_right_cancel e1x

theorem monomialValue_eq_apply {n : ℕ} {S : Type u} [CommRing S] (C : StrictLogChart p n S) (τ : S →+* O) : boundaryMonomialAt C τ = τ C.monomial := by
  simp [boundaryMonomialAt, StrictLogChart.monomial]

theorem lift_sub_mem_span_of_correspondModUniformizer {φ : CD.D.Rb →+* O} {τ : CD.D.S →+* O}
    (hτ : ∀ x s, Ideal.Quotient.mk _ s = CD.D.ιb x → τ s = φ x) {x : CD.D.R} {xb : CD.D.Rb} {s : CD.D.S}
    (hc : CorrespondModUniformizer TD CD.g CD.hb (x : TD.Kh) (xb : TD.Kb)) (hs : Ideal.Quotient.mk _ s = CD.D.ι x) :
    φ xb - τ s ∈ Ideal.span {boundaryMonomialAt CD.D.C τ} := by
  obtain ⟨sb, hsb⟩ := Ideal.Quotient.mk_surjective (CD.D.ιb xb)
  obtain ⟨u, w, huw⟩ := Ideal.mem_span_pair.1 (CD.D.same1 x xb s sb hs hsb (modUniformizerMap_eq_of_correspondModUniformizer CD hc))
  have h := congrArg τ huw
  rw [map_add, map_mul, map_mul, map_natCast, CharP.cast_eq_zero, mul_zero, zero_add, map_sub, hτ xb sb hsb] at h
  exact Ideal.mem_span_singleton'.2 ⟨-τ w, by rw [monomialValue_eq_apply]; linear_combination -h⟩

theorem baseAlgebra_le_affineRing : CD.P.B₀ ≤ CD.D.R := fun x hx => by rw [CD.P.hR]; exact Algebra.subset_adjoin (Or.inl hx)

noncomputable def chartRingHom : CD.zc.A →+* CD.D.R :=
  (TD.ι.toRingHom.comp CD.zc.A.val.toRingHom).codRestrict CD.D.R fun a => baseAlgebra_le_affineRing CD (by
    rw [CD.P.hB₀]; exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨a, trivial, rfl⟩))))

theorem coe_mapAffineRing (a : CD.zc.A) : (chartRingHom CD a : TD.Kh) = TD.ι (a : KV) := rfl

theorem prod_coord_pow_locally_associated_uniformizer (q : Ideal CD.D.R) (hq : q.IsPrime) :
    (∃ b ∉ q, ∃ r, b * chartRingHom CD (∏ i, CD.zc.xA i ^ CD.zc.C.α i) = r * CD.D.πR) ∧
      ∃ b ∉ q, ∃ r, b * CD.D.πR = r * chartRingHom CD (∏ i, CD.zc.xA i ^ CD.zc.C.α i) := by
  have hq0 : (q.comap (chartRingHom CD)).IsPrime := Ideal.comap_isPrime _ _
  have hsp : localizationAt CD.zc.A (q.comap (chartRingHom CD)) ∈ spec CD.zc.A := ⟨_, hq0, rfl⟩
  have h1 : ∀ f ∈ localizationAt CD.zc.A (q.comap (chartRingHom CD)), TD.ι f ∈ localizationAt CD.D.R q := fun f hf => by
    refine (Algebra.adjoin_le (S := (localizationAt CD.D.R q).comap TD.ι) ?_) hf
    rintro z (hz | ⟨b, hb, rfl⟩)
    · exact le_localizationAt _ _ (chartRingHom CD ⟨z, hz⟩).2
    · show TD.ι ((b : KV)⁻¹) ∈ localizationAt CD.D.R q
      rw [map_inv₀]; exact inv_mem_localizationAt _ q (b := chartRingHom CD b) hb
  have h2 : ∀ f ∈ nonUnitsIn (localizationAt CD.zc.A (q.comap (chartRingHom CD))), TD.ι f ∈ nonUnitsIn (localizationAt CD.D.R q) := by
    rintro f ⟨hf, hn⟩
    refine ⟨h1 f hf, fun hU => hn ?_⟩
    obtain ⟨a, b, hb, e⟩ := exists_mul_eq_of_mem_localizationAt _ _ hq0 f hf
    obtain ⟨d, c, hc, e'⟩ := exists_mul_eq_of_mem_localizationAt _ _ hq _ hU.2.2
    have ha : a ∉ q.comap (chartRingHom CD) := fun ha => by
      have : c * chartRingHom CD b = d * chartRingHom CD a := Subtype.ext (by
        push_cast; rw [coe_mapAffineRing, coe_mapAffineRing, ← e, ← e', map_mul]; field_simp [hU.2.1])
      exact hq.mul_notMem hc hb (this ▸ q.mul_mem_left _ ha)
    have hx : f = a / b := by rw [eq_div_iff (coe_ne_zero_of_notMem hb), e]
    refine ⟨hf, by rw [hx]; exact div_ne_zero (coe_ne_zero_of_notMem ha) (coe_ne_zero_of_notMem hb), ?_⟩
    rw [hx, inv_div, div_eq_mul_inv]
    exact Subalgebra.mul_mem _ (le_localizationAt _ _ b.2) (inv_mem_localizationAt _ _ ha)
  obtain ⟨-, -, -, -, -, -, -, -, h9, -⟩ := TD.clauses
  obtain ⟨-, hsub, hπ⟩ := TD.T.chR CD.D CD.mem
  have hR : localizationAt CD.D.R q ∈ spec CD.D.R := ⟨q, hq, rfl⟩
  have heq := (hπ _ hR).symm.trans (h9 _ (hsub hR) _ (CD.zc.sub hsp) h1 h2)
  rw [CD.zc.pi _ hsp] at heq
  have fin : ∀ x y : CD.D.R, (x : TD.Kh) ∈ Submodule.span (localizationAt CD.D.R q) {(y : TD.Kh)} → ∃ b ∉ q, ∃ r, b * x = r * y := by
    intro x y h
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h
    obtain ⟨a, b, hb, e⟩ := exists_mul_eq_of_mem_localizationAt _ _ hq _ r.2
    refine ⟨b, hb, a, Subtype.ext ?_⟩
    push_cast; rw [← e, ← hr, Subalgebra.smul_def, smul_eq_mul]; ring
  refine ⟨fin _ _ ?_, fin _ _ ?_⟩
  · exact heq.ge (Submodule.subset_span ⟨_, Submodule.subset_span rfl, rfl⟩)
  · refine (Submodule.span_le.2 ?_) (heq.le (Submodule.subset_span rfl))
    rintro z ⟨w, hw, rfl⟩
    obtain ⟨r₀, rfl⟩ := Submodule.mem_span_singleton.1 hw
    exact Submodule.mem_span_singleton.2 ⟨⟨TD.ι r₀, h1 _ r₀.2⟩, (map_mul TD.ι _ _).symm⟩

theorem norm_prod_coord_pow_eq_norm_uniformizer (N : CD.D.R →* ℝ≥0) (h0 : N 0 < 1) (hle : ∀ x, N x ≤ 1) (hadd : ∀ x y, N (x + y) ≤ max (N x) (N y)) :
    N (chartRingHom CD (∏ i, CD.zc.xA i ^ CD.zc.C.α i)) = N CD.D.πR := by
  let q : Ideal CD.D.R := ⟨⟨⟨{x | N x < 1}, fun {x y} hx hy => (hadd x y).trans_lt (max_lt hx hy)⟩, h0⟩, fun c x hx =>
    show N (c * x) < 1 by rw [map_mul]; exact (mul_le_of_le_one_left' (hle c)).trans_lt hx⟩
  have one : ∀ b ∉ q, N b = 1 := fun b hb => le_antisymm (hle b) (not_lt.1 hb)
  have hq : q.IsPrime := ⟨(Ideal.ne_top_iff_one _).2 fun h => (show N 1 < 1 from h).ne (map_one N), fun {x y} h => by
    by_contra hn
    rw [not_or] at hn
    exact (show N (x * y) < 1 from h).ne (by rw [map_mul, one x hn.1, one y hn.2, one_mul])⟩
  obtain ⟨⟨b, hb, r, e⟩, b', hb', r', e'⟩ := prod_coord_pow_locally_associated_uniformizer CD q hq
  have k := congrArg N e; have k' := congrArg N e'
  rw [map_mul, map_mul, one _ ‹_›, one_mul] at k k'
  exact le_antisymm (k.le.trans (mul_le_of_le_one_left' (hle _))) (k'.le.trans (mul_le_of_le_one_left' (hle _)))

theorem exists_norm_affineRing_of_isDistinguished (V : PerfectCompleteValuation p O) {K Kb : Type u} [Field K] [Algebra Λ K] [Field Kb] [Algebra kb Kb]
    (D : DoubleChart p Λ K kb Kb) (j : D.S →+* WittVector p O) (hd : IsDistinguished V (j (D.C.definingEquation p))) :
    ∃ N : D.R →* ℝ≥0, N 0 < 1 ∧ (∀ x, N x ≤ 1) ∧ (∀ x y, N (x + y) ≤ max (N x) (N y)) ∧
      ∀ x s, Ideal.Quotient.mk _ s = D.ι x → N x = untiltNorm V (j (D.C.definingEquation p)) (j s) := by
  obtain ⟨c1, hdom, c2, c3, c4, c5, c6⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V _ hd
  obtain ⟨ψ, hψ⟩ : ∃ ψ : D.R →+* UntiltField V (j (D.C.definingEquation p)), ∀ x s, Ideal.Quotient.mk _ s = D.ι x →
      ψ x = algebraMap (UntiltRing V (j (D.C.definingEquation p))) _ (Ideal.Quotient.mk _ (j s)) :=
    ⟨(algebraMap _ _).comp (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsUntiltPointOfLift.residueMap V D j), fun x s h => by
      rw [RingHom.comp_apply, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsUntiltPointOfLift.residueMap, RingHom.comp_apply, ← h,
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsUntiltPointOfLift.inducedQuotientMap_mk]⟩
  have h1 : untiltFieldNorm V _ (ψ 1) = 1 := by
    rw [hψ 1 1 (by rw [map_one, map_one]), c5, c1, map_one]
    exact (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hd).2.2.2.2.2.2.2.2.2.1 1 isUnit_one
  refine ⟨⟨⟨fun x => untiltFieldNorm V _ (ψ x), h1⟩, fun x y => by simp only [map_mul, c2]⟩, ?_, fun x => ?_, fun x y => ?_,
    fun x s h => ?_⟩ <;> simp only [MonoidHom.coe_mk, OneHom.coe_mk]
  · rw [map_zero, (c4 0).2 rfl]; exact one_pos
  · obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ι x)
    exact (c6 _).2 ⟨_, (hψ x s hs).symm⟩
  · rw [map_add]; exact c3 _ _
  · rw [hψ x s h, c5, c1]

abbrev coordIndex (k : Fin TD.r) : Fin CD.D.n := CD.P.σ.symm (Sum.inl k)

theorem zariskiCoord_mul_eq_coord (k : Fin TD.r) (hk : k ∈ CD.P.I) :
    chartRingHom CD (CD.zc.xA (CD.P.μ ⟨k, hk⟩).1) * CD.P.lam k = CD.D.XR (coordIndex CD k) := Subtype.ext (by
  push_cast
  rw [coe_mapAffineRing, (CD.P.hlam k hk).2.1, (CD.P.hσX _ k (CD.P.σ.apply_symm_apply _)).1,
    div_mul_cancel₀ _ (ChartCoordinates.coe_ne_zero_of_isUnit (CD.P.hlam k hk).1)])

theorem valuation_uniformizer_eq_valuation_monomial {τ : CD.D.S →+* O} (hT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsTiltPoint Vp CD.D.C τ) (ξ : Fin CD.zc.n → O) (h1 : ∀ l ∉ CD.P.J, ξ l = 1)
    (hJ : ∀ k hk, ξ (CD.P.μ ⟨k, hk⟩).1 = τ (CD.D.C.coord (coordIndex CD k))) :
    Vp.v (admissibleMonomial CD.zc.C ξ) = Vp.v (boundaryMonomialAt CD.D.C τ) := by
  obtain ⟨j, hjt, -⟩ := exists_wittLift_of_coord_congr Vp CD.D.C τ hT.1 hT.2 (fun l => WittVector.teichmuller p (τ (CD.D.C.coord l))) fun l => by
    rw [Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.constantCoeff_teichmuller, sub_self]; exact zero_mem _
  have hd : IsDistinguished Vp (j (CD.D.C.definingEquation p)) :=
    liftEquationIsDistinguished Vp _ _ CD.D.C j (fun l => τ (CD.D.C.coord l)) ⟨fun l _ => ⟨1, isUnit_one, by rw [hjt, mul_one]⟩, hT.1, hT.2⟩
  have hU := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hd
  obtain ⟨N, hN0, hle, hadd, hψ⟩ := exists_norm_affineRing_of_isDistinguished Vp CD.D j hd
  have hun : ∀ x, IsUnit x → N x = 1 := fun x hx => by
    obtain ⟨y, hy⟩ := hx.exists_right_inv
    refine le_antisymm (hle x) ?_
    rw [← map_one N, ← hy, map_mul]; exact mul_le_of_le_one_right' (hle y)
  have h := norm_prod_coord_pow_eq_norm_uniformizer CD N hN0 hle hadd
  have hπ : N CD.D.πR = Vp.v (boundaryMonomialAt CD.D.C τ) := by
    rw [← hU.1]
    refine (hψ _ _ CD.D.hπ.symm).trans (congrArg _ ?_)
    simp [StrictLogChart.monomial, boundaryMonomialAt, hjt]
  rw [← hπ, ← h, admissibleMonomial, map_prod, map_prod, map_prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [map_pow, map_pow, map_pow]
  by_cases hl : l ∈ CD.zc.C.xs
  · congr 1
    by_cases hlJ : l ∈ CD.P.J
    · obtain ⟨⟨k, hk⟩, hkl⟩ := CD.P.μ.surjective ⟨l, hlJ⟩
      obtain rfl : (CD.P.μ ⟨k, hk⟩).1 = l := congrArg Subtype.val hkl
      have e := congrArg N (zariskiCoord_mul_eq_coord CD k hk)
      rw [map_mul, hun _ (CD.P.hlam k hk).1, mul_one] at e
      rw [e, hJ, ← hU.1, ← hjt]
      exact (hψ _ _ (CD.D.hX _ (CD.P.hσX _ k (CD.P.σ.apply_symm_apply _)).2).symm).symm
    · obtain ⟨u, hu, e⟩ := CD.P.unitJ l hl hlJ
      rw [h1 l hlJ, map_one, show chartRingHom CD (CD.zc.xA l) = u from Subtype.ext e.symm, hun u hu]
  · rw [CD.zc.C.α_zero l hl, pow_zero, pow_zero]
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.DictionaryWithoutBase.RestrictionToZariskiChart
