import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.CoordinateNotInDefiningIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.ChartAndTiltExponents
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace DefiningEquationCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.MonomialPullback

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem exists_isUnitIn_prod_eq_mul {R : Subalgebra k K} {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → K) (i0 : ι)
    (h : ∀ i, i ≠ i0 → IsUnitIn R (f i)) : ∃ W, IsUnitIn R W ∧ ∏ i, f i = f i0 * W := by
  refine ⟨∏ i ∈ Finset.univ.erase i0, f i, ?_, ?_⟩
  · exact isUnitIn_prod _ _ (fun i hi => h i (Finset.ne_of_mem_erase hi))
  · exact (Finset.mul_prod_erase _ _ (Finset.mem_univ _)).symm

theorem spanIn_image_subset_spanIn_singleton {K₀ : Type u} [Field K₀] [Algebra k K₀] (ι : K₀ →ₐ[k] K) {R₀ : Subalgebra k K₀}
    {R : Subalgebra k K} (hdom : ∀ x ∈ R₀, ι x ∈ R) (y : K₀) :
    spanIn R (ι '' spanIn R₀ {y}) ⊆ spanIn R {ι y} := by
  unfold spanIn
  intro z hz
  refine (Submodule.span_le.2 ?_) hz
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (show w ∈ Submodule.span R₀ {y} from hw)
  refine Submodule.mem_span_singleton.2 ⟨⟨ι c, hdom _ c.2⟩, ?_⟩
  show ι (c : K₀) * ι y = ι ((c : K₀) * y)
  rw [map_mul]

end DefiningEquationCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousOutside Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousPrincipalNeighborhoods Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.MonomialPullback
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.DefiningEquationCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation)
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart (isUnitIn_localizationAt_iff)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (adjoinInverse)

theorem chartExponentEqTiltExponentOfVanishing {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] :
    ChartExponentEqTiltExponentOfVanishing Vp Λ kb := by
  intro red mt t KV _ _ j FV TD ek CD hprime l hl hnon
  classical
  obtain ⟨-, -, -, -, -, hα1, hpiX, -, hpiPull, -, -, hAA, -, hTX, -⟩ := TD.clauses
  have hXmem : ∀ i, TD.coord i ∈ TD.AA ∧ TD.tiltCoord i ∈ TD.AAb := fun i => ⟨(TD.XA i).2, (TD.XbA i).2⟩
  set i1 := CD.P.μ.symm ⟨l, hl⟩ with hi1
  have hlab : CD.P.componentLabel.symm (Sum.inl ⟨l, hl⟩) = i1.1 := by
    simp [ProductDoubleChartOverData.componentLabel, hi1]
  rw [hlab]
  have hμ : CD.P.μ ⟨i1.1, i1.2⟩ = ⟨l, hl⟩ := by simp [hi1]
  set i0 := i1.1 with hi0
  have hi : i0 ∈ CD.P.I := i1.2
  obtain ⟨R, hRD, hdom, hnonu⟩ := CD.overR
  have hDR : CD.D.R ≤ R := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousPrincipalNeighborhoods.le_of_mem_spec hRD
  have hgA : (CD.g : TD.Kh) ∈ TD.AA := CD.g.2
  have hAD : TD.AA ≤ CD.D.R := by rw [CD.hR]; exact le_adjoinInverse _ _
  have hRs := mem_spec_and_isUnitIn_of_mem_spec_adjoinInverse hgA CD.g_ne
    (show R ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse TD.AA (CD.g : TD.Kh)) by rw [CD.hR] at hRD; exact hRD)
  obtain ⟨hlamU, hlamEq, -⟩ := CD.P.hlam i0 hi
  rw [hμ] at hlamEq
  have hlamR : IsUnitIn R ((CD.P.lam i0 : CD.D.R) : TD.Kh) := isUnitIn_mono hDR (isUnitIn_of_isUnit hlamU)
  have hιl : TD.ι ((CD.zc.xA l : CD.zc.A)) ∈ nonUnitsIn R := hnonu _ hnon
  have hXnon : TD.coord i0 ∈ nonUnitsIn R := by
    refine ⟨hDR (hAD (hXmem i0).1), fun hU => hιl.2 ?_⟩
    rw [hlamEq, div_eq_mul_inv]
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.MonomialPullback.isUnitIn_mul hU (isUnitIn_inv hlamR)
  obtain ⟨⟨P', hP', hRP⟩, -⟩ := hRs
  have hRX : R ∈ TD.T.F.X := by rw [hTX, hRP]; exact ⟨P', hP', rfl⟩
  have hq : (Ideal.span {(⟨TD.coord i0, (hXmem i0).1⟩ : TD.AA)}).IsPrime :=
    (hprime i0 ⟨_, (hXmem i0).1⟩ ⟨_, (hXmem i0).2⟩ rfl rfl).1
  set Re := localizationAt TD.AA (Ideal.span {(⟨TD.coord i0, (hXmem i0).1⟩ : TD.AA)}) with hRe
  have hXP : (⟨TD.coord i0, (hXmem i0).1⟩ : TD.AA) ∈ P' := by
    by_contra h
    exact hXnon.2 (hRP ▸ Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.isUnitIn_localizationAt_of_not_mem h)
  have hRRe : R ≤ Re := by
    rw [hRP]
    exact localizationAt_anti ((Ideal.span_le).2 (Set.singleton_subset_iff.2 hXP))
  have hXnonRe : TD.coord i0 ∈ nonUnitsIn Re :=
    ⟨Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousOutside.le_localizationAt _ _ (hXmem i0).1,
      fun h => ((isUnitIn_localizationAt_iff hq _).1 h) (Ideal.subset_span rfl)⟩
  have hXα0 : (∏ i, TD.coord i ^ TD.α i) ≠ 0 := by
    intro h0
    have hsub : spec TD.AA ⊆ TD.T.F.X := by rw [hTX]
    obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hS⟩ := TD.T.F.idl TD.AA hAA hsub
    have hR1' : R ∈ spec TD.AA := by rw [← hTX]; exact hRX
    have hfπ : f ∈ TD.T.F.π R := by rw [hS R hR1']; exact Submodule.subset_span hfS
    have hfp : f ∈ pullback TD.T.F.X TD.T.F.π R :=
      Submodule.subset_span ⟨R, hRX, ⟨le_rfl, le_rfl⟩, hfπ⟩
    rw [hpiX R hRX, h0] at hfp
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hfp
    exact hf0 (by rw [← ha, smul_zero])
  have hX0 : ∀ i, TD.coord i ≠ 0 := fun i h =>
    hXα0 (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h]; exact zero_pow (by have := hα1 i; omega)))
  have hXk : ∀ k, k ≠ i0 → IsUnitIn Re (TD.coord k) := by
    intro k hk
    refine Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.isUnitIn_localizationAt_of_not_mem (A := TD.AA) (b := ⟨TD.coord k, (hXmem k).1⟩) ?_
    intro hmem
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 hmem
    obtain ⟨-, ⟨e, hxs, hXe⟩, hπR, -⟩ := ChartCoordinates.tie_of_mem_charts CD.mem
    let x := CD.D.XR
    have hxt : ∀ i, CD.D.ι (x (e i)) = Ideal.Quotient.mk _ (CD.D.C.coord (e i)) := fun i =>
      CD.D.hX _ (by rw [hxs]; exact Finset.mem_map_of_mem _ (Finset.mem_univ i))
    have hrel : x (e k) = ⟨d, hAD d.2⟩ * x (e i0) := Subtype.ext (by
      have := congrArg Subtype.val hd
      push_cast at this ⊢
      rw [(hXe k).1, (hXe i0).1]; exact this.symm)
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (CD.D.ι ⟨d, hAD d.2⟩)
    have h2 : Ideal.Quotient.mk (Ideal.span {CD.D.C.definingEquation p})
        (CD.D.C.coord (e k) - s * CD.D.C.coord (e i0)) = 0 := by
      rw [map_sub, map_mul, hs, ← hxt, ← hxt, ← map_mul, ← hrel, sub_self]
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 h2)
    have hnu : ¬ IsUnit (Ideal.Quotient.mk (Ideal.span {CD.D.C.definingEquation p}) (CD.D.C.coord (e i0))) := by
      intro hu
      have hu' : IsUnit (x (e i0)) := by
        obtain ⟨v, hv⟩ := hu.exists_right_inv
        obtain ⟨s', rfl⟩ := Ideal.Quotient.mk_surjective v
        obtain ⟨r', y', hr⟩ := (CD.D.modπ 1).1 s'
        obtain ⟨z, hz⟩ := (CD.D.modπ 1).2 (1 - x (e i0) * r') ⟨CD.D.C.coord (e i0) * y', by
          rw [map_sub, map_one, map_mul, hxt, ← hv, ← mul_sub, hr, ← map_mul]; congr 1; ring⟩
        obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero (show TD.α i0 ≠ 0 by have := hα1 i0; omega)
        have hw : TD.coord i0 ^ n' * ∏ i ∈ Finset.univ.erase i0, TD.coord i ^ TD.α i ∈ CD.D.R :=
          mul_mem (pow_mem (hAD (hXmem i0).1) _) (prod_mem fun i _ => pow_mem (hAD (hXmem i).1) _)
        have hπ : CD.D.πR = x (e i0) * ⟨_, hw⟩ := Subtype.ext (by
          rw [hπR, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i0), hn', pow_succ',
            MulMemClass.coe_mul, (hXe i0).1, mul_assoc])
        rw [pow_one, hπ] at hz
        exact IsUnit.of_mul_eq_one (r' + ⟨_, hw⟩ * z) (by linear_combination -hz)
      have := isUnitIn_mono hDR (isUnitIn_of_isUnit hu')
      rw [(hXe i0).1] at this
      exact hXnon.2 this
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ (Ideal.span_singleton_ne_top hnu)
    let _ := Ideal.Quotient.field M
    let φ0 := (Ideal.Quotient.mk M).comp (Ideal.Quotient.mk (Ideal.span {CD.D.C.definingEquation p}))
    have hF : φ0 (CD.D.C.definingEquation p) = 0 := by
      show Ideal.Quotient.mk M (Ideal.Quotient.mk _ (CD.D.C.definingEquation p)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero]
    have htb : φ0 (CD.D.C.coord (e i0)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.subset_span rfl))
    have hαb : 1 ≤ CD.D.C.α (e i0) := by rw [(hXe i0).2.2]; exact hα1 i0
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.DefiningEquationCoordinates.coord_ne_mul_add_definingEquation_mul Fact.out CD.D.C φ0 hF (e.injective.ne hk) htb hαb s y (by linear_combination -hy)
  have hlamRe : ∀ i, IsUnit (CD.P.lam i) → IsUnitIn Re ((CD.P.lam i : CD.D.R) : TD.Kh) := fun i h =>
    isUnitIn_mono (hDR.trans hRRe) (isUnitIn_of_isUnit h)
  set y0 : KV := ((∏ i, CD.zc.xA i ^ CD.zc.C.α i : CD.zc.A) : KV) with hy0
  have hR0 : CD.R0 ∈ FV.X := CD.zc.sub CD.R0_mem
  have e1 : spanIn R {∏ i, TD.coord i ^ TD.α i} = spanIn R (TD.ι '' spanIn CD.R0 {y0}) := by
    rw [← hpiX R hRX, hpiPull R hRX CD.R0 hR0 hdom hnonu, CD.zc.pi CD.R0 CD.R0_mem]
  have hm1 : ∏ i, TD.coord i ^ TD.α i ∈ spanIn R {TD.ι y0} := by
    apply Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.DefiningEquationCoordinates.spanIn_image_subset_spanIn_singleton TD.ι hdom y0
    rw [← e1]; exact Submodule.subset_span rfl
  have hm2 : TD.ι y0 ∈ spanIn R {∏ i, TD.coord i ^ TD.α i} := by
    rw [e1]; exact Submodule.subset_span ⟨y0, Submodule.subset_span rfl, rfl⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (show _ ∈ Submodule.span R _ from hm1)
  obtain ⟨c', hc'⟩ := Submodule.mem_span_singleton.1 (show _ ∈ Submodule.span R _ from hm2)
  rw [Subalgebra.smul_def, smul_eq_mul] at hc hc'
  have hcc : (c : TD.Kh) * c' = 1 := by
    apply mul_right_cancel₀ hXα0
    rw [one_mul, mul_assoc, hc', hc]
  have hcU : IsUnitIn Re (c : TD.Kh) :=
    isUnitIn_mono hRRe ⟨c.2, left_ne_zero_of_mul_eq_one hcc, by rw [inv_eq_of_mul_eq_one_right hcc]; exact c'.2⟩
  have hy0e : TD.ι y0 = ∏ m, TD.ι ((CD.zc.xA m : CD.zc.A)) ^ CD.zc.C.α m := by
    rw [hy0]
    push_cast
    rw [map_prod]
    simp only [map_pow]
  have hfm : ∀ m, m ≠ l → IsUnitIn Re (TD.ι ((CD.zc.xA m : CD.zc.A)) ^ CD.zc.C.α m) := by
    intro m hm
    by_cases hmJ : m ∈ CD.P.J
    · set i2 := CD.P.μ.symm ⟨m, hmJ⟩ with hi2
      obtain ⟨hU2, hE2, -⟩ := CD.P.hlam i2.1 i2.2
      have hμ2 : CD.P.μ ⟨i2.1, i2.2⟩ = ⟨m, hmJ⟩ := by simp [hi2]
      rw [hμ2] at hE2
      have hne : i2.1 ≠ i0 := by
        intro h
        have h' : i2 = i1 := Subtype.ext h
        exact hm (congrArg Subtype.val (CD.P.μ.symm.injective h'))
      have hE2' : TD.ι ((CD.zc.xA m : CD.zc.A)) =
          TD.coord i2.1 / ((CD.P.lam i2.1 : CD.D.R) : TD.Kh) := hE2
      rw [hE2', div_eq_mul_inv]
      exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.MonomialPullback.isUnitIn_pow (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.MonomialPullback.isUnitIn_mul (hXk _ hne) (isUnitIn_inv (hlamRe _ hU2))) _
    · by_cases hxs : m ∈ CD.zc.C.xs
      · obtain ⟨u, hu, hue⟩ := CD.P.unitJ m hxs hmJ
        rw [← hue]
        exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.MonomialPullback.isUnitIn_pow (isUnitIn_mono (hDR.trans hRRe) (isUnitIn_of_isUnit hu)) _
      · rw [CD.zc.C.α_zero m hxs, pow_zero]
        exact isUnitIn_one _
  obtain ⟨W, hW, hWe⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.DefiningEquationCoordinates.exists_isUnitIn_prod_eq_mul (R := Re) (fun m => TD.ι ((CD.zc.xA m : CD.zc.A)) ^ CD.zc.C.α m) l hfm
  obtain ⟨W', hW', hW'e⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.DefiningEquationCoordinates.exists_isUnitIn_prod_eq_mul (R := Re) (fun i => TD.coord i ^ TD.α i) i0
    (fun k hk => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.MonomialPullback.isUnitIn_pow (hXk k hk) _)
  have hιl' : TD.ι ((CD.zc.xA l : CD.zc.A)) = TD.coord i0 * ((CD.P.lam i0 : CD.D.R) : TD.Kh)⁻¹ := by
    rw [← div_eq_mul_inv]; exact hlamEq
  have heq : TD.coord i0 ^ CD.zc.C.α l *
      ((c : TD.Kh) * (((CD.P.lam i0 : CD.D.R) : TD.Kh)⁻¹) ^ CD.zc.C.α l * W) =
      TD.coord i0 ^ TD.α i0 * W' := by
    rw [← hW'e, ← hc, hy0e, hWe, hιl', mul_pow]
    ring
  exact eq_of_pow_mul_eq_pow_mul hXnonRe (hX0 i0)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.MonomialPullback.isUnitIn_mul (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.MonomialPullback.isUnitIn_mul hcU (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.MonomialPullback.isUnitIn_pow (isUnitIn_inv (hlamRe _ hlamU)) _)) hW) hW' heq

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
