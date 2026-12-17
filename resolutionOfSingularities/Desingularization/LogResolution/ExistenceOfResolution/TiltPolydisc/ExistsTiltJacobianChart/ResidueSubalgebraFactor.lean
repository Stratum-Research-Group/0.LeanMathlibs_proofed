import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryChartPresentations
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.MonomialFactorization
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.UnitMonomials
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltValueLeLifts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.CosupportedIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.UnitMulMonomialOfNormBoundSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.MonomialExponents
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointOfChartTilt
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.ResidueSubalgebraFactor
section
open IsLocalRing Classical
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
  [FaithfulSMul kb Kb] [Algebra kb O]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.residueSubalgebra_factor (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (hF1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V) (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties kb) (hVT : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativeCriterion (k := kb))
    (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (Tb : Finset Kb) (Rb : Subalgebra kb Kb)
    {S' : Type u} [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C')
    (Lb : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C')) (A' : Subalgebra kb Kb) (σ' : S' →+* A') (z : Ideal S')
    (δ : Fin D.n → ℕ) (f₀ : Kb) (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltChartPresentationAtBoundary D Tb Rb C' L Lb A' σ' z δ f₀) (Del : S')
    (r₀ : ℕ) (γ : Fin D.n → ℕ) (I : Finset (Fin D.n)) (hr₀ : 2 * I.card + 1 ≤ r₀) (hα : ∀ i, D.C.α i = r₀ * γ i)
    (hb : ∀ τ' : S' →+* O, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C' τ' → V.v (τ' (Lb.Φ (∏ l, D.C.coord l ^ γ l))) ^ I.card ≤ V.v (τ' Del)) :
    ∃ (μ : Fin D.n → ℕ) (h0 u0 : S'), h0 ∉ z ∧ u0 ∉ z ∧
      Del * h0 - (∏ l, C'.coord l ^ μ l) * u0 ∈ Ideal.span {(p : S')} ∧ (∀ l, l ∉ C'.xs → μ l = 0) ∧
      (∀ l, 2 * μ l ≤ C'.α l) ∧ (∀ l ∈ C'.xs, 2 * μ l + 1 ≤ C'.α l) := by
  obtain ⟨⟨hΦ, hA'c, hRb, -, hsurj, hker, -, -, hzP, -, -, -, hN, -, -, -, -, -, -, ⟨hAR, hloc, hreg, hpart⟩, -⟩,
    hxα⟩ := hP
  have := hloc
  have := hreg
  set e := C'.xs.orderIsoOfFin rfl with he
  set emb := C'.xs.orderEmbOfFin rfl with hemb
  have hemb_e : ∀ k, emb k = ((e k : C'.xs) : Fin D.n) := fun k => (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.orderIsoOfFin_coe_eq_orderEmbOfFin C'.xs k).symm
  have hemb_l : ∀ l (hl : l ∈ C'.xs), emb (e.symm ⟨l, hl⟩) = l := fun l hl => by
    rw [hemb_e, OrderIso.apply_symm_apply]
  let ρ : S' →+* Rb := (Subalgebra.inclusion hAR).toRingHom.comp σ'
  have hρc : ∀ s, ((ρ s : Rb) : Kb) = ((σ' s : A') : Kb) := fun _ => rfl
  set x : Fin C'.xs.card → Rb := fun i => ⟨((σ' (C'.coord (C'.xs.orderEmbOfFin rfl i)) : A') : Kb),
      hAR (σ' (C'.coord (C'.xs.orderEmbOfFin rfl i))).2⟩ with hx
  have hρx : ∀ k, ρ (C'.coord (emb k)) = x k := fun _ => rfl
  have hρprod : ∀ g : Fin D.n → ℕ, (∀ l, l ∉ C'.xs → g l = 0) →
      ρ (∏ l, C'.coord l ^ g l) = ∏ k, x k ^ g (emb k) := by
    intro g hg
    rw [map_prod]
    simp only [map_pow]
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.prod_orderIsoOfFin_eq_prod C'.xs (fun l => ρ (C'.coord l) ^ g l)
      (fun l hl => by rw [hg l hl, pow_zero])]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← hemb_e, hρx]
  have hr1 : 1 ≤ r₀ := le_trans (by omega) hr₀
  have hγ0 : ∀ i, i ∉ D.C.xs → γ i = 0 := fun i hi => by
    have h := D.C.α_zero i hi
    rw [hα i] at h
    rcases Nat.mul_eq_zero.1 h with h | h
    · omega
    · exact h
  set γ' : Fin D.n → ℕ := fun l => ∑ i, γ i * L.a i l with hγ'
  have hγ'0 : ∀ l, l ∉ C'.xs → γ' l = 0 := fun l hl =>
    Finset.sum_eq_zero fun i _ => by rw [L.a_zero i l hl, mul_zero]
  set U := ∏ i, L.u i ^ γ i with hUdef
  have hU : IsUnit U := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.isUnit_prod_unitFactor_pow D.C C' L γ
  have hxg : L.Φ (∏ i, D.C.coord i ^ γ i) = (∏ l, C'.coord l ^ γ' l) * U := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.logChartHom_monomial D.C C' L γ hγ0
  obtain ⟨q, hq, hRbq⟩ := hRb
  have hxs : ∀ i ∈ C'.xs, ((σ' (C'.coord i) : A') : Kb) ≠ 0 := by
    intro i hi h0
    obtain ⟨hm, hli⟩ := hpart
    have := hli.ne_zero (e.symm ⟨i, hi⟩)
    apply this
    have hx0 : x (e.symm ⟨i, hi⟩) = 0 := by
      apply Subtype.ext
      change ((σ' (C'.coord (emb (e.symm ⟨i, hi⟩))) : A') : Kb) = 0
      rw [hemb_l i hi, h0]
    have : (⟨x (e.symm ⟨i, hi⟩), hm _⟩ : maximalIdeal Rb) = 0 := Subtype.ext hx0
    rw [this, map_zero]
  have hNU : ((σ' (∏ l, C'.coord l ^ C'.α l) : A') : Kb) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn Rb := (hN _).2 ⟨_, hxα, rfl⟩
  have hP' : ∀ τ' : S' →+* O, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C' τ' →
      V.v (τ' (Lb.Φ (∏ l, D.C.coord l ^ γ l) ^ I.card)) ≤ V.v (τ' Del) := fun τ' ht => by
    rw [map_pow, map_pow]; exact hb τ' ht
  have hUR : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn Rb ((σ' U : A') : Kb) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.isUnitIn_mono hAR (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.isUnitIn_of_isUnit (σ' U) (hU.map σ'))
  set μ₀ : Fin C'.xs.card → ℕ := fun k => I.card * γ' (emb k) with hμ₀
  have hwle : ∀ w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm kb Kb, w.R = ⊤ → w.IsCentredAt Rb →
      w.v ((∏ k, x k ^ μ₀ k : Rb) : Kb) ≤ w.v ((⟨((σ' Del : A') : Kb), hAR (σ' Del).2⟩ : Rb) : Kb) := by
    intro w hw hc
    have hv := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tilt_value_le_lifts_given_eval_seminorm V kb hF1 hAC Kb D.n S' C' A' σ' Rb (Lb.Φ (∏ l, D.C.coord l ^ γ l) ^ I.card) Del hsurj hker
      ⟨q, hq, hRbq⟩ hxs hNU hP' w hw hc
    have top : ∀ y : Kb, y ∈ w.R := fun y => by rw [hw]; exact Algebra.mem_top
    have e1 : ((∏ k, x k ^ μ₀ k : Rb) : Kb) = ((σ' (∏ l, C'.coord l ^ (I.card * γ' l)) : A') : Kb) := by
      rw [← hρc, hρprod (fun l => I.card * γ' l) (fun l hl => by rw [hγ'0 l hl, mul_zero])]
    have e2 : ((σ' (Lb.Φ (∏ l, D.C.coord l ^ γ l) ^ I.card) : A') : Kb) =
        ((σ' (∏ l, C'.coord l ^ (I.card * γ' l)) : A') : Kb) * ((σ' U : A') : Kb) ^ I.card := by
      rw [← hΦ, hxg, mul_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.prod_pow_pow, map_mul, map_pow, Subalgebra.coe_mul, Subalgebra.coe_pow]
    rw [e1]
    rw [e2, w.mul _ (top _) _ (top _), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.toFun_pow_of_mem w (top _), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.v_eq_one_of_isUnitIn hc hUR, one_pow, mul_one] at hv
    exact hv
  obtain ⟨μk, uR, huR, hDelR, hμk⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.isUnitMulMonomialOfNormGe_of_valuativeCriterion kb hVT Kb (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A') Rb (hV.spec_var hA'c) ⟨q, hq, hRbq⟩
    hloc hreg C'.xs.card x μ₀ ⟨((σ' Del : A') : Kb), hAR (σ' Del).2⟩ hpart hwle
  set μ : Fin D.n → ℕ := fun l => if hl : l ∈ C'.xs then μk (e.symm ⟨l, hl⟩) else 0 with hμdef
  have hμ0 : ∀ l, l ∉ C'.xs → μ l = 0 := fun l hl => by simp only [hμdef, dif_neg hl]
  have hμe : ∀ k, μ (emb k) = μk k := fun k => by
    have hk : emb k ∈ C'.xs := by rw [hemb_e]; exact (e k).2
    simp only [hμdef, dif_pos hk]
    congr 1
    apply e.injective
    rw [OrderIso.apply_symm_apply]
    exact Subtype.ext (hemb_e k)
  have hDelK : ((σ' Del : A') : Kb) = (uR : Kb) * ((σ' (∏ l, C'.coord l ^ μ l) : A') : Kb) := by
    have h1 := congrArg (fun y : Rb => (y : Kb)) hDelR
    simp only at h1
    rw [h1, ← hρc, hρprod μ hμ0, Subalgebra.coe_mul]
    congr 2
    exact Finset.prod_congr rfl fun k _ => by rw [hμe]
  have hqP : q.IsPrime := hq
  obtain ⟨a, bb, hbq, hab⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt.mem_localizationAt_iff hqP).1 (hRbq ▸ uR.2 : (uR : Kb) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A' q)
  have hb0 : (bb : Kb) ≠ 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt.coe_ne_zero_of_not_mem hbq
  have hbU : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn Rb (bb : Kb) := ⟨hAR bb.2, hb0, hRbq ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt.inv_mem_localizationAt hbq⟩
  have huU : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn Rb (uR : Kb) := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.isUnitIn_of_isUnit uR huR
  have haK : (a : Kb) = (uR : Kb) * (bb : Kb) := by rw [hab, div_mul_cancel₀ _ hb0]
  have haU : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn Rb (a : Kb) := by
    refine ⟨hAR a.2, by rw [haK]; exact mul_ne_zero huU.2.1 hb0, ?_⟩
    rw [haK, mul_inv]
    exact Rb.mul_mem huU.2.2 hbU.2.2
  obtain ⟨h0, hh0⟩ := hsurj bb
  obtain ⟨u0, hu0⟩ := hsurj a
  have notz : ∀ (s : S') (c : A'), σ' s = c → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn Rb (c : Kb) → s ∉ z := fun s c hs hc hz =>
    ((hN c).2 ⟨s, hz, hs⟩).2 hc
  refine ⟨μ, h0, u0, notz h0 bb hh0 hbU, notz u0 a hu0 haU, ?_, hμ0, ?_⟩
  · rw [← hker]
    refine RingHom.mem_ker.2 (Subtype.ext ?_)
    rw [map_sub, map_mul, map_mul, Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_mul, hh0, hu0, hDelK,
      haK, ZeroMemClass.coe_zero]
    ring
  obtain ⟨wi, hwi⟩ := L.wπ_unit.exists_right_inv
  have hwiU : IsUnit wi := IsUnit.of_mul_eq_one_right _ hwi
  have hxa : ∏ i, D.C.coord i ^ D.C.α i = (∏ i, D.C.coord i ^ γ i) ^ r₀ := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.prod_pow_pow]; exact Finset.prod_congr rfl fun i _ => by rw [hα i]
  have hS' : ∏ l, C'.coord l ^ C'.α l = (∏ l, C'.coord l ^ (r₀ * γ' l)) * (U ^ r₀ * wi) := by
    have h1 := L.hπ
    rw [hxa, map_pow, hxg, mul_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.prod_pow_pow] at h1
    calc ∏ l, C'.coord l ^ C'.α l = (∏ l, C'.coord l ^ C'.α l) * L.wπ * wi := by rw [mul_assoc, hwi, mul_one]
      _ = _ := by rw [← h1]; ring
  have hRb' := congrArg ρ hS'
  rw [map_mul, hρprod C'.α (fun l hl => C'.α_zero l hl),
    hρprod (fun l => r₀ * γ' l) (fun l hl => by rw [hγ'0 l hl, mul_zero]), mul_comm] at hRb'
  obtain ⟨hpr, hnd⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial.prime_and_not_dvd_of_isPartOfRegularSystemOfParameters x hpart
  have hC8 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial.exponents_eq_of_prod_pow_eq_unit_mul x hpr hnd _ (fun k => C'.α (emb k)) (fun k => r₀ * γ' (emb k)) rfl
    (ρ (U ^ r₀ * wi)) ((hU.pow r₀).mul hwiU |>.map ρ) hRb'
  have hC8' : ∀ k, C'.α (emb k) = r₀ * γ' (emb k) := fun k => congrFun hC8 k
  have key : ∀ l ∈ C'.xs, μ l ≤ I.card * γ' l ∧ C'.α l = r₀ * γ' l := by
    intro l hl
    have hk := hemb_l l hl
    refine ⟨?_, ?_⟩
    · have := hμk (e.symm ⟨l, hl⟩)
      rw [← hμe, hk] at this
      simpa [hμ₀, hk] using this
    · rw [← hk]; exact hC8' _
  have hr2 : ∀ g : ℕ, (2 * I.card + 1) * g ≤ r₀ * g := fun g => Nat.mul_le_mul_right g hr₀
  refine ⟨fun l => ?_, fun l hl => ?_⟩
  · by_cases hl : l ∈ C'.xs
    · obtain ⟨h1, h2⟩ := key l hl
      have h3 := hr2 (γ' l)
      rw [h2]
      generalize γ' l = g at h1 h3
      generalize μ l = m at h1
      nlinarith
    · rw [hμ0 l hl]; omega
  · obtain ⟨h1, h2⟩ := key l hl
    have h3 := hr2 (γ' l)
    have h4 := C'.α_pos l hl
    rw [h2] at h4 ⊢
    generalize γ' l = g at h1 h3 h4
    generalize μ l = m at h1
    rcases Nat.eq_zero_or_pos g with hg | hg
    · subst hg; simp at h1; subst h1; omega
    · nlinarith

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.ResidueSubalgebraFactor
