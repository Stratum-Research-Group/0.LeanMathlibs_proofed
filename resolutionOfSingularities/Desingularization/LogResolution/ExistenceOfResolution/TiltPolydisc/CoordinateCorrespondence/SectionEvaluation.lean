import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.UntiltNormMultiplicative
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.UltrametricNorms
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.ExistsPartnerLifts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.SectionEvaluation
section
open NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)

section
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
  [Algebra Λ (WittVector p O)] [Algebra kb O]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.sectionEval (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (A' : Subalgebra Λ K) (hA : A' ≤ X.R) {S' : Type u} [CommRing S']
    (σ' : S' →+* A') : S' →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V X.ξ :=
  (X.η.comp (Subalgebra.inclusion hA)).toRingHom.comp σ'

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.liftEval (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) {S' : Type u} [CommRing S'] (j' : S' →+* WittVector p O) :
    S' →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V X.ξ :=
  (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V X.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V X.ξ)).comp ((Ideal.Quotient.mk (Ideal.span {X.ξ})).comp j')

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.sectionEval_apply (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (A' : Subalgebra Λ K) (hA : A' ≤ X.R) {S' : Type u} [CommRing S']
    (σ' : S' →+* A') (s : S') : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.sectionEval V X A' hA σ' s = X.η ⟨((σ' s : A') : K), hA (σ' s).2⟩ := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.sectionEval_eq_of_eq (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (A' : Subalgebra Λ K) (hA : A' ≤ X.R) {S' : Type u} [CommRing S']
    (σ' : S' →+* A') {s₁ s₂ : S'} (h : ((σ' s₁ : A') : K) = ((σ' s₂ : A') : K)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.sectionEval V X A' hA σ' s₁ = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.sectionEval V X A' hA σ' s₂ := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.sectionEval_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.sectionEval_apply]; congr 1; exact Subtype.ext h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.sectionEval_eq_liftEval (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) {S' : Type u} [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C')
    (T : Finset K) (A' : Subalgebra Λ K) (σ' : S' →+* A') (δ : Fin D.n → ℕ) (f₀ : K)
    (hιs : Function.Surjective D.ι) (hσs : Function.Surjective σ')
    (hker : RingHom.ker σ' = Ideal.span {C'.equation p})
    (hΦ : ∀ (s : D.S) (x : D.R), D.ι x = Ideal.Quotient.mk _ s → ((σ' (L.Φ s) : A') : K) = (x : K))
    (hδ : ∀ l, l ∉ C'.xs → δ l = 0)
    (hsp : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A' {f₀} = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A' {((σ' (∏ l, C'.coord l ^ δ l) : A') : K)})
    (hform : ∀ s' : S', ∃ (m : ℕ) (u a a₁ : K), _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn A' u ∧ a ∈ D.R ∧ a₁ ∈ D.R ∧
      a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure D.R ((Submodule.span D.R (T : Set K) ^ m : Submodule D.R K) : Set K) ∧
      a₁ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure D.R ((Submodule.span D.R (T : Set K) ^ m : Submodule D.R K) : Set K) ∧
      f₀ ^ m * u = a₁ ∧ f₀ ^ m * u * ((σ' s' : A') : K) = a)
    (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (hA : A' ≤ X.R) (j' : S' →+* WittVector p O) (τ₀' : Fin D.n → O) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' j' τ₀')
    (hL : D.IsChartLiftOf V X (j'.comp L.Φ)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.sectionEval V X A' hA σ' = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.liftEval V X j' := by
  classical
  obtain ⟨hRX, -, -, -, hspan, hval⟩ := hL
  have : IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V X.ξ) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V X.ξ X.dist).2.1
  have hinj : Function.Injective (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V X.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V X.ξ)) := IsFractionRing.injective _ _
  have hFF : j' (C'.equation p) ∈ Ideal.span {X.ξ} := by
    rw [← hspan, Ideal.mem_span_singleton, RingHom.comp_apply, L.map_relation, map_mul]
    exact (L.v_unit.map j').mul_left_dvd.2 dvd_rfl
  have hkerJ : ∀ y, σ' y = 0 → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.liftEval V X j' y = 0 := by
    intro y hy
    have : y ∈ Ideal.span {C'.equation p} := by rw [← hker]; exact hy
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 this
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.liftEval, RingHom.comp_apply, map_mul]
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hFF, map_zero, zero_mul]
  have hkerE : ∀ y, σ' y = 0 → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.sectionEval V X A' hA σ' y = 0 := by
    intro y hy; simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.sectionEval, RingHom.comp_apply, hy, map_zero]
  have hsame : ∀ {y₁ y₂ : S'}, σ' y₁ = σ' y₂ → (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.sectionEval V X A' hA σ' y₁ = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.sectionEval V X A' hA σ' y₂ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.liftEval V X j' y₁ = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.liftEval V X j' y₂) := by
    intro y₁ y₂ h
    have h0 : σ' (y₁ - y₂) = 0 := by rw [map_sub, h, sub_self]
    exact ⟨sub_eq_zero.1 (by rw [← map_sub]; exact hkerE _ h0), sub_eq_zero.1 (by rw [← map_sub]; exact hkerJ _ h0)⟩
  have hPhi : ∀ s : D.S, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.sectionEval V X A' hA σ' (L.Φ s) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.liftEval V X j' (L.Φ s) := by
    intro s
    obtain ⟨x, hx⟩ := hιs (Ideal.Quotient.mk _ s)
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.sectionEval_apply]
    have e1 : X.η ⟨((σ' (L.Φ s) : A') : K), hA (σ' (L.Φ s)).2⟩ = X.η ⟨(x : K), hRX x⟩ := by
      congr 1; exact Subtype.ext (hΦ s x hx)
    rw [e1, hval x s hx.symm]; rfl
  have hRv : ∀ x ∈ D.R, ∃ s : D.S, ((σ' (L.Φ s) : A') : K) = x := by
    intro x hx
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ι ⟨x, hx⟩)
    exact ⟨s, hΦ s ⟨x, hx⟩ hs.symm⟩
  have hjal : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.liftEval V X j' (∏ l, C'.coord l ^ C'.α l) ≠ 0 := by
    intro h0
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.liftEval, RingHom.comp_apply] at h0
    have h1 := hinj (h0.trans (map_zero _).symm)
    rw [Ideal.Quotient.eq_zero_iff_mem] at h1
    have h2 := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) X.ξ X.dist).2.2.2.2.1 _ |>.2 h1
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_monomial_ne_zero_of_isLift V hj X.dist h2
  have hwπ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.liftEval V X j' L.wπ ≠ 0 := fun h0 => by
    have := (L.wπ_unit.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.liftEval V X j')).ne_zero; exact this h0
  have heal : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.sectionEval V X A' hA σ' (∏ l, C'.coord l ^ C'.α l) ≠ 0 := by
    intro h0
    have e := hPhi (∏ i, D.C.coord i ^ D.C.α i)
    rw [L.hπ, map_mul, map_mul, h0, zero_mul] at e
    exact mul_ne_zero hjal hwπ e.symm
  have het : ∀ l ∈ C'.xs, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.sectionEval V X A' hA σ' (C'.coord l) ≠ 0 := by
    intro l hl h0
    apply heal
    rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ l)
    rw [map_pow, h0]; exact zero_pow (by have := C'.α_pos l hl; omega)
  have hed : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.sectionEval V X A' hA σ' (∏ l, C'.coord l ^ δ l) ≠ 0 := by
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.2 fun l _ => ?_
    by_cases hl : l ∈ C'.xs
    · rw [map_pow]; exact pow_ne_zero _ (het l hl)
    · rw [hδ l hl, pow_zero, map_one]; exact one_ne_zero
  refine RingHom.ext fun s' => ?_
  obtain ⟨m, u, a, a₁, hu, ha, ha₁, -, -, hfa₁, hfa⟩ := hform s'
  obtain ⟨s1, hs1⟩ := hRv a₁ ha₁
  obtain ⟨sa, hsa⟩ := hRv a ha
  have e1 : σ' (s' * L.Φ s1) = σ' (L.Φ sa) := by
    apply Subtype.ext
    rw [map_mul, Subalgebra.coe_mul, hs1, hsa, ← hfa, ← hfa₁]; ring
  obtain ⟨eE, eJ⟩ := hsame e1
  rw [map_mul, hPhi, hPhi] at eE
  rw [map_mul] at eJ
  have hZ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.liftEval V X j' (L.Φ s1) ≠ 0 := by
    rw [← hPhi]
    have hf0 : f₀ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A' {((σ' (∏ l, C'.coord l ^ δ l) : A') : K)} := by
      rw [← hsp]; exact Submodule.subset_span rfl
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hf0
    have hxd : ((σ' (∏ l, C'.coord l ^ δ l) : A') : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A' {f₀} := by
      rw [hsp]; exact Submodule.subset_span rfl
    obtain ⟨c', hc'⟩ := Submodule.mem_span_singleton.1 hxd
    simp only [Subalgebra.smul_def, smul_eq_mul] at hc hc'
    obtain ⟨sf, hsf⟩ := hσs (c * σ' (∏ l, C'.coord l ^ δ l))
    obtain ⟨sc, hsc⟩ := hσs c'
    have hfK : ((σ' sf : A') : K) = f₀ := by rw [hsf, Subalgebra.coe_mul, hc]
    have e2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.sectionEval V X A' hA σ' (sc * sf) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.sectionEval V X A' hA σ' (∏ l, C'.coord l ^ δ l) :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.sectionEval_eq_of_eq V X A' hA σ' (by rw [map_mul, Subalgebra.coe_mul, hsc, hfK, hc'])
    have hef : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.sectionEval V X A' hA σ' sf ≠ 0 := by
      intro h0; rw [map_mul, h0, mul_zero] at e2; exact hed e2.symm
    obtain ⟨su, hsu⟩ := hσs ⟨u, hu.1⟩
    obtain ⟨sv, hsv⟩ := hσs ⟨u⁻¹, hu.2.2⟩
    have e3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.sectionEval V X A' hA σ' (su * sv) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.sectionEval V X A' hA σ' 1 :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.sectionEval_eq_of_eq V X A' hA σ' (by rw [map_mul, Subalgebra.coe_mul, hsu, hsv, map_one, Subalgebra.coe_one]; exact mul_inv_cancel₀ hu.2.1)
    have heu : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.sectionEval V X A' hA σ' su ≠ 0 := by
      intro h0; rw [map_mul, h0, zero_mul, map_one] at e3; exact zero_ne_one e3
    have e4 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.sectionEval V X A' hA σ' (sf ^ m * su) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.sectionEval V X A' hA σ' (L.Φ s1) :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.sectionEval_eq_of_eq V X A' hA σ' (by rw [map_mul, map_pow, Subalgebra.coe_mul, Subalgebra.coe_pow, hfK, hsu, hs1]; exact hfa₁)
    rw [← e4, map_mul, map_pow]
    exact mul_ne_zero (pow_ne_zero _ hef) heu
  exact mul_right_cancel₀ hZ (eE.trans eJ.symm)
end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.SectionEvaluation
