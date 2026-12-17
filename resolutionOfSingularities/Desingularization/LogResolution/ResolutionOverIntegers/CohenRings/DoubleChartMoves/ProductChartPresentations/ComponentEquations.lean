import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.ProductChartPresentations.CoordinateHyperplaneLocalization
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure.CoordinateHyperplane

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace CoordinateHyperplane
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV]
  [IsScalarTower Λ K₀ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l}
  {TD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltProductData Vp Λ kb red KV t l FV} {ek : IsSurjectiveReductionWithKernel p red t} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV}

theorem dominates_localizationAt_span_chartCoordinate (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) (hP : BoundaryComponentsPrime TD) (k : Fin TD.r) (hk : k ∈ L.doubleChart.P.I)
    (m : Fin L.doubleChart.zc.n) (hmk : (L.doubleChart.P.μ ⟨k, hk⟩).1 = m) :
    Dominates (comapBase (K := KV) (localizationAtCoordHyperplane TD k)) (localizationAt L.doubleChart.zc.A (Ideal.span {(⟨chartCoordinate L m, chartCoordinate_mem_subalgebra L m⟩ : L.doubleChart.zc.A)})) := by
  subst hmk; exact localizationAtCoordHyperplane_dominates L hP k hk

theorem isUnitIn_chartCoordinate_div_of_not_isUnitIn [FaithfulSMul Λ KV] (hP : BoundaryComponentsPrime TD) (hΛ : ExistsWittBase p red t)
    (L L' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) (z : Subalgebra Λ KV) (hz : z ∈ spec L.doubleChart.zc.A) (hz' : z ∈ spec L'.doubleChart.zc.A)
    (k : Fin TD.r) (hk : k ∈ L.doubleChart.P.I) (hnu : ¬ IsUnitIn z (chartCoordinate L (L.doubleChart.P.μ ⟨k, hk⟩).1)) :
    ∃ hk' : k ∈ L'.doubleChart.P.I, IsUnitIn z (chartCoordinate L' (L'.doubleChart.P.μ ⟨k, hk'⟩).1 / chartCoordinate L (L.doubleChart.P.μ ⟨k, hk⟩).1) := by
  have halg := (algebraMap_eq_embedding_and_space_eq_spec TD).1
  set i := (L.doubleChart.P.μ ⟨k, hk⟩).1 with hi_def
  have hi : i ∈ L.doubleChart.zc.C.xs := matching_mem_logCoords L k hk
  set xA : L.doubleChart.zc.A := ⟨chartCoordinate L i, chartCoordinate_mem_subalgebra L i⟩ with hxA
  have hxpr := isPrime_span_chartCoordinate L i hi
  have hx0 := chartCoordinate_ne_zero L hΛ i hi
  obtain ⟨pz, hpz, rfl⟩ := hz
  obtain ⟨pz', hpz', e'⟩ := hz'
  have hxp : xA ∈ pz := by by_contra h; exact hnu (isUnitIn_localizationAt_of_not_mem h)
  have hA'z : ∀ y ∈ L'.doubleChart.zc.A, y ∈ localizationAt L.doubleChart.zc.A pz := fun y hy => by rw [e']; exact le_localizationAt _ _ hy
  have hAz : ∀ y ∈ L.doubleChart.zc.A, y ∈ localizationAt L.doubleChart.zc.A pz := fun y hy => le_localizationAt _ _ hy
  have hpi := L.doubleChart.zc.pi _ ⟨pz, hpz, rfl⟩
  have hpi' := L'.doubleChart.zc.pi _ ⟨pz', hpz', e'⟩
  have hm' : ((∏ j, L'.doubleChart.zc.xA j ^ L'.doubleChart.zc.C.α j : L'.doubleChart.zc.A) : KV) ∈
      spanIn (localizationAt L.doubleChart.zc.A pz) {((∏ j, L.doubleChart.zc.xA j ^ L.doubleChart.zc.C.α j : L.doubleChart.zc.A) : KV)} := by
    rw [← hpi, hpi']; exact Submodule.subset_span rfl
  obtain ⟨c0, hc0⟩ := Submodule.mem_span_singleton.1 hm'
  obtain ⟨w, hw⟩ : L.doubleChart.zc.xA i ∣ ∏ j, L.doubleChart.zc.xA j ^ L.doubleChart.zc.C.α j :=
    (dvd_pow_self _ (by have := L.doubleChart.zc.C.α_pos i hi; omega)).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  have hdvm' : DvdIn (localizationAt L.doubleChart.zc.A pz) (chartCoordinate L i) (∏ j, chartCoordinate L' j ^ L'.doubleChart.zc.C.α j) := by
    refine ⟨(w : KV) * c0, mul_mem (hAz _ w.2) c0.2, ?_⟩
    have e1 : ((∏ j, L'.doubleChart.zc.xA j ^ L'.doubleChart.zc.C.α j : L'.doubleChart.zc.A) : KV) = ∏ j, chartCoordinate L' j ^ L'.doubleChart.zc.C.α j := by simp [chartCoordinate]
    rw [← e1, ← hc0, Subalgebra.smul_def, smul_eq_mul, hw]
    push_cast; ring
  obtain ⟨j, -, hj⟩ := exists_dvdIn_of_dvdIn_prod hpz hxpr hxp Finset.univ _ (fun j => pow_mem (hA'z _ (chartCoordinate_mem_subalgebra L' j)) _) hdvm'
  have hα : L'.doubleChart.zc.C.α j ≠ 0 := by
    intro h; rw [h, pow_zero] at hj; exact not_dvdIn_one hpz hxp hj
  have hj' : j ∈ L'.doubleChart.zc.C.xs := by
    by_contra h; exact hα (L'.doubleChart.zc.C.α_zero j h)
  obtain ⟨c, hcz, hc⟩ := dvdIn_of_dvdIn_pow hpz hxpr hxp (hA'z _ (chartCoordinate_mem_subalgebra L' j)) _ hj
  replace hc : chartCoordinate L' j = chartCoordinate L i * c := hc
  set xjA : L'.doubleChart.zc.A := ⟨chartCoordinate L' j, chartCoordinate_mem_subalgebra L' j⟩ with hxjA
  have hxjpr := isPrime_span_chartCoordinate L' j hj'
  have hxj0 := chartCoordinate_ne_zero L' hΛ j hj'
  have hxjp : xjA ∈ pz' := by
    by_contra h
    have h1 := isUnitIn_localizationAt_of_not_mem (A := L'.doubleChart.zc.A) h
    rw [← e'] at h1
    have h2 : chartCoordinate L' j ∈ nonUnitsIn (localizationAt L.doubleChart.zc.A pz) := hc ▸ mul_mem_nonUnits (coe_mem_nonUnits_localizationAt hpz hxp) hcz
    exact h2.2 h1
  have hcz' : c ∈ localizationAt L'.doubleChart.zc.A pz' := e' ▸ hcz
  have hxz' : chartCoordinate L i ∈ localizationAt L'.doubleChart.zc.A pz' := e' ▸ hAz _ (chartCoordinate_mem_subalgebra L i)
  obtain ⟨e, hez, he⟩ : DvdIn (localizationAt L'.doubleChart.zc.A pz') (chartCoordinate L' j) (chartCoordinate L i) := by
    rcases dvdIn_or_of_dvdIn_mul hpz' hxjpr hxjp hxz' hcz' ⟨1, one_mem _, by rw [← hc, mul_one]⟩ with h | h
    · exact h
    · exfalso
      obtain ⟨d, hd, hd'⟩ := h
      apply not_dvdIn_one hpz hxp
      refine ⟨d, e' ▸ hd, ?_⟩
      have : chartCoordinate L' j * 1 = chartCoordinate L' j * (chartCoordinate L i * d) := by rw [mul_one]; nth_rewrite 1 [hc]; rw [hd']; ring
      exact mul_left_cancel₀ hxj0 this
  rw [← e'] at hez
  have hce : c * e = 1 := by
    have : chartCoordinate L' j * 1 = chartCoordinate L' j * (c * e) := by rw [mul_one]; nth_rewrite 1 [hc]; rw [he]; ring
    exact (mul_left_cancel₀ hxj0 this).symm
  have hcU : IsUnitIn (localizationAt L.doubleChart.zc.A pz) c :=
    ⟨hcz, left_ne_zero_of_mul_eq_one hce, by rw [inv_eq_of_mul_eq_one_right hce]; exact hez⟩
  have hjJ : j ∈ L'.doubleChart.P.J := L'.hJ ▸ hj'
  set k'' := L'.doubleChart.P.μ.symm ⟨j, hjJ⟩ with hk''
  have hμ : (L'.doubleChart.P.μ ⟨k''.1, k''.2⟩).1 = j := by
    rw [show (⟨k''.1, k''.2⟩ : {i // i ∈ L'.doubleChart.P.I}) = k'' from rfl, hk'', Equiv.apply_symm_apply]
  have hzW' : localizationAt L'.doubleChart.zc.A pz' ≤ localizationAt L'.doubleChart.zc.A (Ideal.span {xjA}) :=
    localizationAt_anti (Ideal.span_le.2 (Set.singleton_subset_iff.2 hxjp))
  have hbU : ∀ b : L.doubleChart.zc.A, b ∉ Ideal.span {xA} → IsUnitIn (localizationAt L'.doubleChart.zc.A (Ideal.span {xjA})) (b : KV) := by
    intro b hb
    by_contra hn
    obtain ⟨a2, b2, hb2, eb⟩ := (mem_localizationAt_iff hpz').1 (e' ▸ hAz _ b.2)
    have hb2' : b2 ∉ Ideal.span {xjA} := fun h => hb2 ((Ideal.span_le.2 (Set.singleton_subset_iff.2 hxjp)) h)
    have ha2 : a2 ∈ Ideal.span {xjA} := by
      by_contra ha2
      exact hn (eb ▸ isUnitIn_div (isUnitIn_localizationAt_of_not_mem ha2) (isUnitIn_localizationAt_of_not_mem hb2'))
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 ha2
    apply hb
    refine mem_span_singleton_of_dvdIn hpz hxpr hxp ⟨c * (d : KV) * (b2 : KV)⁻¹, ?_, ?_⟩
    · refine mul_mem (mul_mem hcz (hA'z _ d.2)) ?_
      rw [e']; exact (isUnitIn_localizationAt_of_not_mem hb2).2.2
    · rw [eb]; push_cast; rw [hxjA]; simp only; rw [hc]; ring
  have hWW' : Dominates (localizationAt L'.doubleChart.zc.A (Ideal.span {xjA})) (localizationAt L.doubleChart.zc.A (Ideal.span {xA})) := by
    constructor
    · intro w hw
      obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff hxpr).1 hw
      rw [div_eq_mul_inv]
      exact mul_mem (hzW' (e' ▸ hAz _ a.2)) (hbU b hb).2.2
    · intro w hw
      obtain ⟨a, b, ha, hb, rfl⟩ := (mem_nonUnits_localizationAt_iff hxpr).1 hw
      obtain ⟨c1, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      have : (((c1 * xA : L.doubleChart.zc.A) : KV) / (b : KV)) = chartCoordinate L' j * (e * (c1 : KV) * (b : KV)⁻¹) := by
        push_cast; rw [hxA]; simp only; rw [he]; ring
      rw [this]
      refine mul_mem_nonUnits (coe_mem_nonUnits_localizationAt hxjpr (Ideal.mem_span_singleton_self _)) (mul_mem (mul_mem ?_ ?_) (hbU b hb).2.2)
      · exact hzW' (e' ▸ hez)
      · exact hzW' (e' ▸ hAz _ c1.2)
  have dom1 := localizationAtCoordHyperplane_dominates L hP k hk
  have dom2' := dominates_localizationAt_span_chartCoordinate L' hP k''.1 k''.2 j hμ
  have dom2 : Dominates (comapBase (K := KV) (localizationAtCoordHyperplane TD k''.1)) (localizationAt L.doubleChart.zc.A (Ideal.span {xA})) :=
    ⟨hWW'.1.trans dom2'.1, hWW'.2.trans dom2'.2⟩
  have hWX : localizationAt L.doubleChart.zc.A (Ideal.span {xA}) ∈ FV.X := L.doubleChart.zc.sub ⟨_, hxpr, rfl⟩
  obtain ⟨η, hη, hηW, hmax⟩ := (algebraMap_eq_embedding_and_space_eq_spec TD).2.2.2 _ hWX
  have hk1 : localizationAtCoordHyperplane TD k ≤ η := hmax _ (localizationAtCoordHyperplane_mem_space hP k) dom1
  have hk2 : localizationAtCoordHyperplane TD k''.1 ≤ η := hmax _ (localizationAtCoordHyperplane_mem_space hP k''.1) dom2
  rw [(algebraMap_eq_embedding_and_space_eq_spec TD).2.1] at hη
  obtain ⟨Qη, hQη, rfl⟩ := hη
  have hxη : TD.ι (chartCoordinate L i) ∈ nonUnitsIn (localizationAt TD.AA Qη) := by
    have := algebraMap_mem_nonUnits_of_mem_comapBase (hηW.2 (coe_mem_nonUnits_localizationAt hxpr (Ideal.mem_span_singleton_self _)))
    rwa [halg] at this
  have hzW : localizationAt L.doubleChart.zc.A pz ≤ localizationAt L.doubleChart.zc.A (Ideal.span {xA}) :=
    localizationAt_anti (Ideal.span_le.2 (Set.singleton_subset_iff.2 hxp))
  have hcη : IsUnitIn (localizationAt TD.AA Qη) (TD.ι c) := by
    have := (isUnitIn_comapBase_iff (R' := localizationAt TD.AA Qη)).1 (isUnitIn_of_le hηW.1 (isUnitIn_of_le hzW hcU))
    rwa [halg] at this
  have hl1 := isUnitIn_unitFactor L k hk
  have hl2 := isUnitIn_unitFactor L' k''.1 k''.2
  have hl1η := isUnitIn_of_le ((affineRing_le_localizationAtCoordHyperplane L hP k hk).trans hk1) hl1
  have hl2η := isUnitIn_of_le ((affineRing_le_localizationAtCoordHyperplane L' hP k''.1 k''.2).trans hk2) hl2
  have hX1 := coord_eq_chartCoordinate_mul_unitFactor L k hk
  rw [← hi_def] at hX1
  have hX2 := coord_eq_chartCoordinate_mul_unitFactor L' k''.1 k''.2
  rw [hμ] at hX2
  have hX2' : TD.coord k''.1 = TD.coord k * (TD.ι c * ((L'.doubleChart.P.lam k''.1 : L'.doubleChart.D.R) : TD.Kh) *
      ((L.doubleChart.P.lam k : L.doubleChart.D.R) : TD.Kh)⁻¹) := by
    rw [hX2, hX1, hc, map_mul]; field_simp [hl1.2.1]
  have hX1' : TD.coord k = TD.coord k''.1 * (TD.ι c * ((L'.doubleChart.P.lam k''.1 : L'.doubleChart.D.R) : TD.Kh) *
      ((L.doubleChart.P.lam k : L.doubleChart.D.R) : TD.Kh)⁻¹)⁻¹ := by
    rw [hX2']; field_simp [hl1.2.1, hl2.2.1, hcη.2.1]
  have hu : IsUnitIn (localizationAt TD.AA Qη) (TD.ι c * ((L'.doubleChart.P.lam k''.1 : L'.doubleChart.D.R) : TD.Kh) *
      ((L.doubleChart.P.lam k : L.doubleChart.D.R) : TD.Kh)⁻¹) :=
    (isUnitIn_mul_iff (mul_mem hcη.1 hl2η.1) hl1η.2.2).2 ⟨(isUnitIn_mul_iff hcη.1 hl2η.1).2 ⟨hcη, hl2η⟩, isUnitIn_inv hl1η⟩
  have hXkη : TD.coord k ∈ nonUnitsIn (localizationAt TD.AA Qη) := hX1 ▸ mul_mem_nonUnits hxη hl1η.1
  have hXk'η : TD.coord k''.1 ∈ nonUnitsIn (localizationAt TD.AA Qη) := by
    rw [hX2']; exact mul_mem_nonUnits hXkη hu.1
  have haQ : coordElement TD k ∈ Qη := by
    by_contra h; exact hXkη.2 (isUnitIn_localizationAt_of_not_mem h)
  have haQ' : coordElement TD k''.1 ∈ Qη := by
    by_contra h; exact hXk'η.2 (isUnitIn_localizationAt_of_not_mem h)
  obtain ⟨c1, hc1⟩ := Ideal.mem_span_singleton'.1 (mem_span_singleton_of_eq_mul_isUnitIn (a2 := coordElement TD k''.1) hQη (isPrime_span_coordElement hP k) haQ hu hX2')
  obtain ⟨c2, hc2⟩ := Ideal.mem_span_singleton'.1 (mem_span_singleton_of_eq_mul_isUnitIn (a2 := coordElement TD k) hQη (isPrime_span_coordElement hP k''.1) haQ' (isUnitIn_inv hu) hX1')
  replace hc1 : TD.coord k''.1 = (c1 : TD.Kh) * TD.coord k := (congrArg Subtype.val hc1).symm
  replace hc2 : TD.coord k = (c2 : TD.Kh) * TD.coord k''.1 := (congrArg Subtype.val hc2).symm
  have hXk0 : TD.coord k ≠ 0 := by
    rw [hX1]; exact mul_ne_zero ((map_ne_zero TD.ι).2 hx0) hl1.2.1
  have hc20 : (c2 : TD.Kh) ≠ 0 := by intro h0; rw [h0, zero_mul] at hc2; exact hXk0 hc2
  have hXk'0 : TD.coord k''.1 ≠ 0 := by intro h0; rw [h0, mul_zero] at hc2; exact hXk0 hc2
  have hAA : ∀ a : TD.AA, (a : TD.Kh) ∈ L'.doubleChart.D.R := fun a => by
    rw [L'.doubleChart.hR]; exact Algebra.subset_adjoin (Or.inl a.2)
  have hk'I : k ∈ L'.doubleChart.P.I := by
    by_contra hn
    obtain ⟨xu, hxu, hU⟩ := L'.doubleChart.P.unitX k hn
    have hXU : IsUnitIn L'.doubleChart.D.R (TD.coord k) := hxu ▸ isUnitIn_of_isUnit hU
    have hXU' : IsUnitIn L'.doubleChart.D.R (TD.coord k''.1) := by
      refine ⟨hc1 ▸ mul_mem (hAA c1) hXU.1, hXk'0, ?_⟩
      have : (TD.coord k''.1)⁻¹ = (c2 : TD.Kh) * (TD.coord k)⁻¹ := by
        rw [hc2, mul_inv, ← mul_assoc, mul_inv_cancel₀ hc20, one_mul]
      rw [this]; exact mul_mem (hAA c2) hXU.2.2
    apply not_isUnitIn_embedding_chartCoordinate L' j hj'
    have : TD.ι (chartCoordinate L' j) = TD.coord k''.1 * ((L'.doubleChart.P.lam k''.1 : L'.doubleChart.D.R) : TD.Kh)⁻¹ := by
      rw [hX2]; field_simp [hl2.2.1]
    rw [this]; exact (isUnitIn_mul_iff hXU'.1 hl2.2.2).2 ⟨hXU', isUnitIn_inv hl2⟩
  set j2 := (L'.doubleChart.P.μ ⟨k, hk'I⟩).1 with hj2_def
  have hj2 : j2 ∈ L'.doubleChart.zc.C.xs := matching_mem_logCoords L' k hk'I
  have hX3 := coord_eq_chartCoordinate_mul_unitFactor L' k hk'I
  rw [← hj2_def] at hX3
  have hl3 := isUnitIn_unitFactor L' k hk'I
  have e1 : TD.ι (chartCoordinate L' j2) = TD.ι (chartCoordinate L' j) * (((L'.doubleChart.P.lam k''.1 : L'.doubleChart.D.R) : TD.Kh) * (c2 : TD.Kh) *
      ((L'.doubleChart.P.lam k : L'.doubleChart.D.R) : TD.Kh)⁻¹) := by
    have : TD.ι (chartCoordinate L' j2) = TD.coord k * ((L'.doubleChart.P.lam k : L'.doubleChart.D.R) : TD.Kh)⁻¹ := by
      rw [hX3]; field_simp [hl3.2.1]
    rw [this, hc2, hX2]; ring
  obtain ⟨f, hf, ef⟩ := dvdIn_chartCoordinate_of_eq_mul L' j hj' (chartCoordinate_mem_subalgebra L' j2) (mul_mem (mul_mem hl2.1 (hAA c2)) hl3.2.2) e1
  have e2 : TD.ι (chartCoordinate L' j) = TD.ι (chartCoordinate L' j2) * (((L'.doubleChart.P.lam k : L'.doubleChart.D.R) : TD.Kh) * (c1 : TD.Kh) *
      ((L'.doubleChart.P.lam k''.1 : L'.doubleChart.D.R) : TD.Kh)⁻¹) := by
    have : TD.ι (chartCoordinate L' j) = TD.coord k''.1 * ((L'.doubleChart.P.lam k''.1 : L'.doubleChart.D.R) : TD.Kh)⁻¹ := by
      rw [hX2]; field_simp [hl2.2.1]
    rw [this, hc1, hX3]; ring
  obtain ⟨f', hf', ef'⟩ := dvdIn_chartCoordinate_of_eq_mul L' j2 hj2 (chartCoordinate_mem_subalgebra L' j) (mul_mem (mul_mem hl3.1 (hAA c1)) hl2.2.2) e2
  have hff : f * f' = 1 := by
    have : chartCoordinate L' j * 1 = chartCoordinate L' j * (f * f') := by
      rw [mul_one]; nth_rewrite 1 [ef']; rw [ef]; ring
    exact (mul_left_cancel₀ hxj0 this).symm
  have hfU : IsUnitIn (localizationAt L.doubleChart.zc.A pz) f :=
    ⟨hA'z _ hf, left_ne_zero_of_mul_eq_one hff, by rw [inv_eq_of_mul_eq_one_right hff]; exact hA'z _ hf'⟩
  refine ⟨hk'I, ?_⟩
  have : chartCoordinate L' j2 / chartCoordinate L i = c * f := by rw [ef, hc]; field_simp [hx0]
  rw [this]; exact (isUnitIn_mul_iff hcU.1 hfU.1).2 ⟨hcU, hfU⟩

theorem componentEquation_eq_chartCoordinate_of_mem (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) (k : Fin TD.r) (hk : k ∈ L.doubleChart.P.I) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.componentEquation L.doubleChart.zc L.doubleChart.P.J L.doubleChart.P.componentLabel k = chartCoordinate L (L.doubleChart.P.μ ⟨k, hk⟩).1 := by
  have h : L.doubleChart.P.componentLabel k = Sum.inl (L.doubleChart.P.μ ⟨k, hk⟩) := by simp [ProductDoubleChartOverData.componentLabel, hk]
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.componentEquation; rw [h]

theorem componentEquation_eq_one_of_not_mem (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) (k : Fin TD.r) (hk : k ∉ L.doubleChart.P.I) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.componentEquation L.doubleChart.zc L.doubleChart.P.J L.doubleChart.P.componentLabel k = 1 := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.componentEquation
  split
  · next i h => simp [ProductDoubleChartOverData.componentLabel, hk] at h
  · rfl

end CoordinateHyperplane

theorem allComponentEquationsCompatible (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.AllComponentEquationsCompatible Vp Λ kb := by
  intro red mt t K₀ KV _ _ _ _ _ _ _ l FV TD ek F₀ N X' V hP hFV hΛ _ L L' z hz hz' _ k
  by_cases hk : k ∈ L.doubleChart.P.I <;> by_cases hk' : k ∈ L'.doubleChart.P.I
  · rw [componentEquation_eq_chartCoordinate_of_mem L k hk, componentEquation_eq_chartCoordinate_of_mem L' k hk']
    by_cases hu : IsUnitIn z (chartCoordinate L (L.doubleChart.P.μ ⟨k, hk⟩).1)
    · by_cases hu' : IsUnitIn z (chartCoordinate L' (L'.doubleChart.P.μ ⟨k, hk'⟩).1)
      · exact isUnitIn_div hu' hu
      · obtain ⟨_, h⟩ := isUnitIn_chartCoordinate_div_of_not_isUnitIn hP hΛ L' L z hz' hz k hk' hu'
        have := isUnitIn_inv h
        rwa [inv_div] at this
    · obtain ⟨_, h⟩ := isUnitIn_chartCoordinate_div_of_not_isUnitIn hP hΛ L L' z hz hz' k hk hu
      exact h
  · rw [componentEquation_eq_chartCoordinate_of_mem L k hk, componentEquation_eq_one_of_not_mem L' k hk']
    by_cases hu : IsUnitIn z (chartCoordinate L (L.doubleChart.P.μ ⟨k, hk⟩).1)
    · rw [one_div]; exact isUnitIn_inv hu
    · exact absurd (isUnitIn_chartCoordinate_div_of_not_isUnitIn hP hΛ L L' z hz hz' k hk hu).1 hk'
  · rw [componentEquation_eq_one_of_not_mem L k hk, componentEquation_eq_chartCoordinate_of_mem L' k hk']
    by_cases hu' : IsUnitIn z (chartCoordinate L' (L'.doubleChart.P.μ ⟨k, hk'⟩).1)
    · rw [div_one]; exact hu'
    · exact absurd (isUnitIn_chartCoordinate_div_of_not_isUnitIn hP hΛ L' L z hz' hz k hk' hu').1 hk
  · rw [componentEquation_eq_one_of_not_mem L k hk, componentEquation_eq_one_of_not_mem L' k hk', div_one]
    exact ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure
