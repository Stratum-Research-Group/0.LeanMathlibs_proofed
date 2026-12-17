import Foliation.AllRanks.Local.TerminalCase.SaturationAlongBoundaryInputs
import Foliation.AllRanks.Local.TerminalCase.Saturation

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open MvPowerSeries IsLocalRing Curves.Local.Derivations Curves.LocalToGlobal StrictHenselianSetting GoodLocus Statement GradedData RuleLists TowerCharts Foliation.Statement RationalCharts
open CodimOne.PowerSeries CodimOne.ClosedForms TerminalCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

section

theorem exists_isUnit_minor {F : Type*} [Field F] {ρ : ℕ} {Y : Type*} (f : Fin ρ → Y → F)
    (hind : ∀ e : Fin ρ → F, (∀ y, ∑ j, e j * f j y = 0) → e = 0) :
    ∃ y : Fin ρ → Y, IsUnit (Matrix.of fun l j => f j (y l)) := by
  classical
  let v : Y → (Fin ρ → F) := fun y j => f j y
  have hsum : ∀ x : Fin ρ → F, x = ∑ j, x j • Pi.single j 1 := fun x => by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  have htop : Submodule.span F (Set.range v) = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne) inferInstance
    apply hφ
    have he := hind (fun j => φ (Pi.single j 1)) (fun y => ?_)
    · refine LinearMap.ext fun x => ?_
      have he' : ∀ j, φ (Pi.single j 1) = 0 := fun j => congrFun he j
      rw [hsum x, map_sum]
      simp [he']
    · have h1 : φ (v y) = 0 := by
        have : φ (v y) ∈ (Submodule.span F (Set.range v)).map φ :=
          ⟨v y, Submodule.subset_span ⟨y, rfl⟩, rfl⟩
        rw [hmap] at this; exact this
      rw [← h1, hsum (v y), map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent F (Set.range v)
  rw [htop] at hbspan
  let bas : Module.Basis b F (Fin ρ → F) := Module.Basis.mk hbli (by rw [Subtype.range_coe, hbspan])
  let e : b ≃ Fin ρ := bas.indexEquiv (Pi.basisFun F (Fin ρ))
  have hy : ∀ l : Fin ρ, ∃ y, v y = (e.symm l : Fin ρ → F) := fun l => hbsub (e.symm l).2
  choose y hy using hy
  refine ⟨y, ?_⟩
  rw [← Matrix.linearIndependent_rows_iff_isUnit]
  have h2 : (Matrix.of fun l j => f j (y l)).row = Subtype.val ∘ e.symm := by
    funext l; exact hy l
  rw [h2]
  exact hbli.comp _ e.symm.injective

theorem exists_common_denominator' (R : Subalgebra k E) {ρ : ℕ} (dE : Fin ρ → Derivation k E E)
    (hR : ∀ j, ∀ y ∈ R, dE j y ∈ R)
    (hind : ∀ e : Fin ρ → E, (∀ y ∈ R, ∑ j, e j * dE j y = 0) → e = 0)
    (c : Fin ρ → E) (hc : ∀ y ∈ R, ∑ j, c j * dE j y ∈ R) :
    ∃ D ∈ R, D ≠ 0 ∧ ∀ j, c j * D ∈ R := by
  classical
  obtain ⟨y, hy⟩ := exists_isUnit_minor (fun j (y : R) => dE j y) (fun e he => hind e (fun y hy => he ⟨y, hy⟩))
  set A : Matrix (Fin ρ) (Fin ρ) E := Matrix.of fun l j => dE j (y l) with hAdef
  let f : R →+* E := R.val.toRingHom
  let A' : Matrix (Fin ρ) (Fin ρ) R := Matrix.of fun l j => ⟨dE j (y l), hR j _ (y l).2⟩
  have hA : f.mapMatrix A' = A := by ext l j; rfl
  let w : Fin ρ → R := fun l => ⟨∑ j, c j * dE j (y l), hc _ (y l).2⟩
  have hAc : A.mulVec c = fun l => f (w l) := by
    ext l; simp only [Matrix.mulVec, dotProduct, hAdef, Matrix.of_apply]
    show ∑ j, dE j (y l) * c j = ∑ j, c j * dE j (y l)
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hdet : A.det ≠ 0 := by
    have := (Matrix.isUnit_iff_isUnit_det A).1 hy
    exact this.ne_zero
  have key : A.det • c = A.adjugate.mulVec (fun l => f (w l)) := by
    rw [← hAc, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  refine ⟨A.det, ?_, hdet, fun j => ?_⟩
  · rw [← hA, ← RingHom.map_det]; exact (A'.det).2
  · have := congrFun key j
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [mul_comm, this, ← hA, ← RingHom.map_adjugate]
    have e : (f.mapMatrix A'.adjugate).mulVec (fun l => f (w l)) = fun l => f ((A'.adjugate).mulVec w l) := by
      ext l; simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
    rw [e]
    exact ((A'.adjugate).mulVec w j).2

theorem exists_eq_pow_mul_not_mem_span {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsLocalRing A]
    (x : A) (hx : x ∈ maximalIdeal A) (D : A) (hD : D ≠ 0) :
    ∃ (b : ℕ) (s : A), D = x ^ b * s ∧ s ∉ Ideal.span {x} := by
  classical
  have hfin : ∃ n, ¬ x ^ n ∣ D := by
    by_contra h
    push Not at h
    apply hD
    have : D ∈ ⨅ n : ℕ, (maximalIdeal A) ^ n := Ideal.mem_iInf.2 fun n => by
      obtain ⟨t, ht⟩ := h n
      rw [ht]; exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hx n)
    rwa [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal A).ne_top, Ideal.mem_bot] at this
  set n := Nat.find hfin with hndef
  have hn : ¬ x ^ n ∣ D := Nat.find_spec hfin
  have hn0 : n ≠ 0 := fun h => hn (by rw [h, pow_zero]; exact one_dvd _)
  have hprev : x ^ (n - 1) ∣ D := by
    have := Nat.find_min hfin (show n - 1 < n by omega)
    exact not_not.1 this
  obtain ⟨s, hs⟩ := hprev
  refine ⟨n - 1, s, hs, fun hmem => hn ?_⟩
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 hmem
  refine ⟨t, ?_⟩
  rw [hs, ← ht]
  calc x ^ (n - 1) * (t * x) = x ^ (n - 1 + 1) * t := by ring
    _ = x ^ n * t := by rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn0)]

end

set_option linter.style.haveILetI false in
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in

theorem saturationAlongBoundary_of_inputs (hL9 : FrameSpanFree (k := k) (Ω := Ω) (E := E)) (hFE : FoliationSpannedByFrame (k := k) (Ω := Ω) (E := E))
    (hTay : TaylorTransferAtBoundary (k := k) (Ω := Ω) (E := E)) : SaturationAlongBoundary (k := k) (Ω := Ω) (E := E) := by
  classical
  intro S Ξ _ _ TS hTS CS hCS i V hV
  have hS : S.IsStandardRings := hTS.isStdG.toIsStandardRings
  have hP : HasSettingValuationFacts S := hasSettingValuationFacts_of_toIsStandardRings hS
  have hm := hCS.meetsRules.1
  have hc : CS.chart.IsTowerChart := hm.1
  have hMG : ∀ i, TS.chartExponents CS.completionExponent i ∈ divisibleValueGroup S.residueField := Mv_mem_divisibleValueGroup hTS hCS.completionExponent_mem_divisibleValueGroup
  have hM := mem_divisibleValueGroup_and_Lat_of_meetsTowerChartRules hm hMG
  obtain ⟨hreg, hspan, -⟩ := isRegularLocalRing_span_chartParam hS hP hc hM
  haveI : IsRegularLocalRing CS.finalChart := hreg
  have hspan' : Ideal.span (Set.range fun q => (⟨chartParam S CS.chart (TS.chartExponents CS.completionExponent) q,
      chartParam_mem hS hP hc (TS.chartExponents CS.completionExponent) q⟩ : CS.finalChart)) = maximalIdeal CS.finalChart := hspan
  have hAR : S.affineRing ≤ CS.finalChart := A_le_towerRing hS hP hCS.ruleList_spec.1 hMG hm
  obtain ⟨hindE, hmemj, -⟩ := hL9 S Ξ TS hTS CS hCS
  have hLam : ∀ j, TS.frameDeriv j ∈ S.chartLogDerivations CS.chart (TS.chartExponents CS.completionExponent) := fun j => (hmemj j).2
  haveI : CharZero k := hS.charZero
  haveI : Algebra.IsAlgebraic S.functionField E := hS.isAlgebraic
  have hvan : ∀ c : Fin TS.ρ → E, (∀ s ∈ CS.finalChart, ∑ j, c j * TS.frameDeriv j s = 0) → c = 0 := by
    intro c hc0
    have h0 : (∑ j, c j • TS.frameDeriv j) = 0 :=
      Slicing.derivation_eq_zero_of_vanish_on_subalgebra S.functionField S.affineRing hS.affineRing_fraction _ fun s hs => by
        rw [derivation_sum_smul_apply_field]; exact hc0 s (hAR hs)
    exact funext ((Fintype.linearIndependent_iff.1 hindE) c h0)
  set D : Fin TS.ρ → Derivation k CS.finalChart CS.finalChart := fun j => restrictDerivationSubalgebra CS.finalChart (TS.frameDeriv j) (hLam j).1 with hDdef
  have hTT : CS.frameSpan = Submodule.span CS.finalChart (Set.range D) := by
    unfold TerminalChartData.frameSpan
    congr 1
    ext W
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j, Derivation.ext fun s => Subtype.ext (hj s).symm⟩
    · rintro ⟨j, rfl⟩
      exact ⟨j, fun s => rfl⟩

  have hxmem : S.chartMonomialCoord CS.chart i ∈ CS.finalChart := CodimOne.CurvesInputs.chartMonomialCoord_mem_R hP.b2L1 hS hP.c1L7 hc (TS.chartExponents CS.completionExponent) i
  set x : CS.finalChart := toSubalgebraOrZero CS.finalChart (S.chartMonomialCoord CS.chart i) with hxdef
  have hxv : (x : E) = S.chartMonomialCoord CS.chart i := by rw [hxdef, toSubalgebraOrZero_of_mem (H := CS.finalChart) hxmem]
  have hxm : x ∈ maximalIdeal CS.finalChart := by
    rw [← hspan']
    refine Ideal.subset_span ⟨.inl i, Subtype.ext ?_⟩
    rw [hxv]; rfl
  have hx0 : (x : E) ≠ 0 := by
    rw [hxv]; exact RuleLists.X_ne_zero_of_mem_divisibleValueGroup hS hP.b2L1 (hc.isBaseChart.exponent_mem i)
  have hbx : Statement.chartBoundary S CS.chart (TS.chartExponents CS.completionExponent) (.inl i) = x := rfl

  have hVlog : V ∈ CodimOne.PowerSeries.logDerivations k CS.finalChart (Statement.chartBoundary S CS.chart (TS.chartExponents CS.completionExponent)) := (Submodule.mem_inf.1 hV).1
  obtain ⟨θ, hθ, hθV⟩ := (Submodule.mem_inf.1 hV).2
  obtain ⟨c, hcθ⟩ := hFE S Ξ TS hTS θ hθ
  have hVc : ∀ y : CS.finalChart, ((V y : CS.finalChart) : E) = ∑ j, c j * TS.frameDeriv j y := fun y => by
    rw [← hθV, hcθ, derivation_sum_smul_apply_field]
  obtain ⟨Dn, hDnR, hDn0, hcD⟩ := exists_common_denominator' CS.finalChart TS.frameDeriv (fun j => (hLam j).1)
    (fun e he => hvan e he) c (fun y hy => by rw [← hVc ⟨y, hy⟩]; exact (V _).2)
  have hDn0' : (⟨Dn, hDnR⟩ : CS.finalChart) ≠ 0 := fun h => hDn0 (congrArg Subtype.val h)
  obtain ⟨b, s, hDs, hs⟩ := exists_eq_pow_mul_not_mem_span x hxm ⟨Dn, hDnR⟩ hDn0'
  have hDs' : Dn = (x : E) ^ b * s := congrArg Subtype.val hDs

  have hdesc : ∀ (b : ℕ) (a : Fin TS.ρ → CS.finalChart),
      (∀ y : CS.finalChart, ∃ z : CS.finalChart, ∑ j, (a j : E) * TS.frameDeriv j y = (x : E) ^ b * z) →
      (∀ q, ∃ g : CS.finalChart, ∑ j, (a j : E) * TS.frameDeriv j (Statement.chartBoundary S CS.chart (TS.chartExponents CS.completionExponent) q) =
        (x : E) ^ b * (Statement.chartBoundary S CS.chart (TS.chartExponents CS.completionExponent) q : E) * g) →
      ∀ j, ∃ a' : CS.finalChart, (a j : E) = (x : E) ^ b * a' := by
    intro b
    induction b with
    | zero => intro a _ _ j; exact ⟨a j, by simp⟩
    | succ b ih =>
      intro a hA hAb
      obtain ⟨K, _, _, _, σ, _, _, B, Ps, bv, δh, hbv, hi0B, hBv, hvar, hδh, hfree, hbasis, hSG, hfaith⟩ :=
        hTay S Ξ TS hTS CS hCS i
      have hPsx : Ps x = X (bv (.inl i)) := hbv (.inl i)
      set Y := ∑ j, Ps (a j) • δh j with hYdef
      have hYPs : ∀ y : CS.finalChart, ∀ z : CS.finalChart, ∑ j, (a j : E) * TS.frameDeriv j y = (x : E) ^ (b + 1) * z →
          Y (Ps y) = (X (bv (.inl i)) : MvPowerSeries σ K) ^ (b + 1) * Ps z := by
        intro y z hz
        rw [hYdef, CodimOne.PowerSeries.derivation_sum_apply]
        have e1 : ∀ j, (Ps (a j) • δh j) (Ps y) = Ps (a j * ⟨TS.frameDeriv j y, (hLam j).1 _ y.2⟩) := by
          intro j
          rw [Derivation.smul_apply, smul_eq_mul, hδh j y ⟨TS.frameDeriv j y, (hLam j).1 _ y.2⟩ rfl, map_mul]
        rw [Finset.sum_congr rfl fun j _ => e1 j, ← map_sum, ← hPsx, ← map_pow, ← map_mul]
        congr 1
        apply Subtype.ext
        simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SubmonoidClass.coe_pow]
        exact hz
      have hY : ∀ f, Y f ∈ Ideal.span {(X (bv (.inl i)) : MvPowerSeries σ K) ^ (b + 1)} := by
        intro f
        rw [derivation_eq_sum_pderiv Y f]
        refine Ideal.sum_mem _ fun v _ => Ideal.mul_mem_right _ _ ?_
        obtain ⟨y, a0, hya⟩ := hvar v
        obtain ⟨z, hz⟩ := hA y
        have hC : Y (C a0) = 0 := by
          rw [show (C a0 : MvPowerSeries σ K) = algebraMap K (MvPowerSeries σ K) a0 from rfl]
          exact Y.map_algebraMap a0
        rw [hya, map_add, hYPs y z hz, hC, add_zero]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
      have hYB : ∀ v ∈ B, Y (X v) ∈
          Ideal.span {(X (bv (.inl i)) : MvPowerSeries σ K) ^ (b + 1) * X v} := by
        intro v hv
        obtain ⟨q, rfl⟩ := hBv v hv
        obtain ⟨g, hg⟩ := hAb q
        have hbg : (Statement.chartBoundary S CS.chart (TS.chartExponents CS.completionExponent) q : E) * g ∈ CS.finalChart := mul_mem (Statement.chartBoundary S CS.chart (TS.chartExponents CS.completionExponent) q).2 g.2
        have h := hYPs (Statement.chartBoundary S CS.chart (TS.chartExponents CS.completionExponent) q) ⟨(Statement.chartBoundary S CS.chart (TS.chartExponents CS.completionExponent) q : E) * g, hbg⟩ (by
          rw [hg]
          show _ = (x : E) ^ (b + 1) * ((Statement.chartBoundary S CS.chart (TS.chartExponents CS.completionExponent) q : E) * g)
          ring)
        have e : Ps ⟨(Statement.chartBoundary S CS.chart (TS.chartExponents CS.completionExponent) q : E) * g, hbg⟩ = Ps (Statement.chartBoundary S CS.chart (TS.chartExponents CS.completionExponent) q) * Ps g := by
          exact map_mul Ps (⟨(Statement.chartBoundary S CS.chart (TS.chartExponents CS.completionExponent) q : E), (Statement.chartBoundary S CS.chart (TS.chartExponents CS.completionExponent) q).2⟩ : CS.finalChart) g
        rw [← hbv q, h, e]
        exact Ideal.mem_span_singleton'.2 ⟨Ps g, by ring⟩
      have hcore := saturation_powerSeries B _ TS.ρ hfree hSG δh hbasis (bv (.inl i)) hi0B (b + 1) (by omega)
        (fun j => Ps (a j)) hY hYB
      have hdiv : ∀ j, ∃ t : CS.finalChart, t * x = a j := fun j => Ideal.mem_span_singleton'.1 (hfaith _ (hcore j))
      choose t ht using hdiv
      have ht' : ∀ j, (a j : E) = (t j : E) * x := fun j => by rw [← ht j]; rfl
      have hA' : ∀ y : CS.finalChart, ∃ z : CS.finalChart, ∑ j, (t j : E) * TS.frameDeriv j y = (x : E) ^ b * z := by
        intro y
        obtain ⟨z, hz⟩ := hA y
        refine ⟨z, mul_right_cancel₀ hx0 ?_⟩
        have e : ∑ j, (t j : E) * TS.frameDeriv j y * x = ∑ j, (a j : E) * TS.frameDeriv j y :=
          Finset.sum_congr rfl fun j _ => by rw [ht' j]; ring
        rw [Finset.sum_mul, e, hz]; ring
      have hAb' : ∀ q, ∃ g : CS.finalChart, ∑ j, (t j : E) * TS.frameDeriv j (Statement.chartBoundary S CS.chart (TS.chartExponents CS.completionExponent) q) =
          (x : E) ^ b * (Statement.chartBoundary S CS.chart (TS.chartExponents CS.completionExponent) q : E) * g := by
        intro q
        obtain ⟨g, hg⟩ := hAb q
        refine ⟨g, mul_right_cancel₀ hx0 ?_⟩
        have e : ∑ j, (t j : E) * TS.frameDeriv j (Statement.chartBoundary S CS.chart (TS.chartExponents CS.completionExponent) q) * x =
            ∑ j, (a j : E) * TS.frameDeriv j (Statement.chartBoundary S CS.chart (TS.chartExponents CS.completionExponent) q) :=
          Finset.sum_congr rfl fun j _ => by rw [ht' j]; ring
        rw [Finset.sum_mul, e, hg]; ring
      intro j
      obtain ⟨a', ha'⟩ := ih t hA' hAb' j
      exact ⟨a', by rw [ht' j, ha']; ring⟩

  have hA0 : ∀ y : CS.finalChart, ∃ z : CS.finalChart,
      ∑ j, ((⟨c j * Dn, hcD j⟩ : CS.finalChart) : E) * TS.frameDeriv j y = (x : E) ^ b * z := by
    intro y
    refine ⟨s * V y, ?_⟩
    have e : ∑ j, (c j * Dn) * TS.frameDeriv j y = Dn * ((V y : CS.finalChart) : E) := by
      rw [hVc y, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    show ∑ j, (c j * Dn) * TS.frameDeriv j y = _
    rw [e, hDs']; simp only [MulMemClass.coe_mul]; ring
  have hAb0 : ∀ q, ∃ g : CS.finalChart, ∑ j, ((⟨c j * Dn, hcD j⟩ : CS.finalChart) : E) *
      TS.frameDeriv j (Statement.chartBoundary S CS.chart (TS.chartExponents CS.completionExponent) q) = (x : E) ^ b * (Statement.chartBoundary S CS.chart (TS.chartExponents CS.completionExponent) q : E) * g := by
    intro q
    obtain ⟨g', hg'⟩ := Ideal.mem_span_singleton'.1 (hVlog q)
    refine ⟨s * g', ?_⟩
    have h1 := hVc (Statement.chartBoundary S CS.chart (TS.chartExponents CS.completionExponent) q)
    have h2 : ((V (Statement.chartBoundary S CS.chart (TS.chartExponents CS.completionExponent) q) : CS.finalChart) : E) =
        (g' : E) * (Statement.chartBoundary S CS.chart (TS.chartExponents CS.completionExponent) q : E) := by rw [← hg']; rfl
    have e : ∑ j, (c j * Dn) * TS.frameDeriv j (Statement.chartBoundary S CS.chart (TS.chartExponents CS.completionExponent) q) =
        Dn * ∑ j, c j * TS.frameDeriv j (Statement.chartBoundary S CS.chart (TS.chartExponents CS.completionExponent) q) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    show ∑ j, (c j * Dn) * TS.frameDeriv j (Statement.chartBoundary S CS.chart (TS.chartExponents CS.completionExponent) q) = _
    rw [e, ← h1, h2, hDs']; simp only [MulMemClass.coe_mul]; ring
  have hfin := hdesc b _ hA0 hAb0
  choose a' ha' using hfin
  have hcs : ∀ j, c j * s = a' j := by
    intro j
    have h := ha' j
    change c j * Dn = _ at h
    rw [hDs'] at h
    exact mul_left_cancel₀ (pow_ne_zero b hx0) (by rw [← h]; ring)
  refine ⟨s, hs, ?_⟩
  rw [hTT]
  have hsV : s • V = ∑ j, a' j • D j := by
    refine Derivation.ext fun y => Subtype.ext ?_
    rw [derivation_sum_smul_apply_ring, Derivation.smul_apply, smul_eq_mul]
    simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul]
    rw [hVc y, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [← hcs j, show ((D j y : CS.finalChart) : E) = TS.frameDeriv j y from rfl]; ring
  rw [hsV]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

end Foliation.AllRanks.Local.TerminalCase
