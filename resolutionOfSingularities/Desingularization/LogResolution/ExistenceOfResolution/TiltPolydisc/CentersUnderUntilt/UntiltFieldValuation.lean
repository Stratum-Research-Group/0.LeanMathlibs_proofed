import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.UntiltFieldMap
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistLiftIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.UntiltFieldValuation
section
section
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb]
  [Algebra kb Kb] [Algebra Λ (WittVector p O)] (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (P' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K)
variable {S' : Type u} [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S')
variable (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C')
variable (A' : Subalgebra Λ K) (σ' : S' →+* A')
variable (j' : S' →+* WittVector p O)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.toUntiltField_coord_ne_zero (hx : ∀ l ∈ C'.xs, j' (C'.coord l) ∉ Ideal.span {P'.ξ}) {l : Fin D.n} (hl : l ∈ C'.xs) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.toUntiltField V P' j' (C'.coord l) ≠ 0 := by
  intro h0
  apply hx l hl
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  apply IsFractionRing.injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P'.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P'.ξ)
  rw [map_zero]
  exact h0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.untiltField_identification (hL : D.IsChartLiftOf V P' (j'.comp L.Φ)) (hA'P : ∀ a : A', (a : K) ∈ P'.R)
    (hker : RingHom.ker σ' = Ideal.span {C'.equation p}) (hsurj : Function.Surjective σ')
    (hσΦ : ∀ (s : D.S) (x : D.R), D.ι x = Ideal.Quotient.mk _ s → ((σ' (L.Φ s) : A') : K) = (x : K))
    (f₀ : K) (δ : Fin D.n → ℕ) (hδ : ∀ l, l ∉ C'.xs → δ l = 0)
    (hsp : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A' {f₀} = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A' {((σ' (∏ l, C'.coord l ^ δ l) : A') : K)})
    (hform : ∀ s' : S', ∃ (m : ℕ) (u a a₁ : K), _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn A' u ∧ a ∈ D.R ∧ a₁ ∈ D.R ∧
      f₀ ^ m * u = a₁ ∧ f₀ ^ m * u * ((σ' s' : A') : K) = a)
    (hx : ∀ l ∈ C'.xs, j' (C'.coord l) ∉ Ideal.span {P'.ξ}) (s' : S') :
    P'.η ⟨((σ' s' : A') : K), hA'P _⟩ = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.toUntiltField V P' j' s' := by
  have : IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P'.ξ) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V P'.ξ P'.dist).2.1
  have hc : ∀ {s₁ s₂ : S'}, σ' s₁ = σ' s₂ → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.toUntiltField V P' j' s₁ = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.toUntiltField V P' j' s₂ :=
    fun h => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.toUntiltField_congr V D P' C' L A' σ' j' hL hker h
  obtain ⟨hRP, -, -, -, -, hη⟩ := hL
  obtain ⟨m, u, a, a₁, hu, ha, ha₁, h1, h2⟩ := hform s'
  obtain ⟨sa, hsa⟩ := Ideal.Quotient.mk_surjective (D.ι ⟨a, ha⟩)
  obtain ⟨s1, hs1⟩ := Ideal.Quotient.mk_surjective (D.ι ⟨a₁, ha₁⟩)
  have ea : ((σ' (L.Φ sa) : A') : K) = a := hσΦ sa ⟨a, ha⟩ hsa.symm
  have e1 : ((σ' (L.Φ s1) : A') : K) = a₁ := hσΦ s1 ⟨a₁, ha₁⟩ hs1.symm
  have ηa : P'.η ⟨a, hRP ⟨a, ha⟩⟩ = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.toUntiltField V P' j' (L.Φ sa) := by rw [hη ⟨a, ha⟩ sa hsa]; rfl
  have η1 : P'.η ⟨a₁, hRP ⟨a₁, ha₁⟩⟩ = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.toUntiltField V P' j' (L.Φ s1) := by rw [hη ⟨a₁, ha₁⟩ s1 hs1]; rfl
  have h2' : a₁ * ((σ' s' : A') : K) = a := by rw [h1] at h2; exact h2
  have hrelA : σ' (L.Φ s1 * s') = σ' (L.Φ sa) := by
    apply Subtype.ext
    rw [map_mul, Subalgebra.coe_mul, e1, ea, h2']
  have hk1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.toUntiltField V P' j' (L.Φ s1) * _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.toUntiltField V P' j' s' = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.toUntiltField V P' j' (L.Φ sa) := by
    rw [← map_mul]; exact hc hrelA
  have hη1 : P'.η ⟨a₁, hRP ⟨a₁, ha₁⟩⟩ * P'.η ⟨((σ' s' : A') : K), hA'P _⟩ = P'.η ⟨a, hRP ⟨a, ha⟩⟩ := by
    rw [← map_mul]
    congr 1
    exact Subtype.ext h2'
  have hX : ((σ' (∏ l, C'.coord l ^ δ l) : A') : K) ∈ Submodule.span A' {f₀} := by
    have : ((σ' (∏ l, C'.coord l ^ δ l) : A') : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A' {f₀} := by
      rw [hsp]; exact Submodule.subset_span rfl
    exact this
  obtain ⟨c', hc'⟩ := Submodule.mem_span_singleton.1 hX
  obtain ⟨sc, hsc⟩ := hsurj c'
  obtain ⟨su, hsu⟩ := hsurj ⟨u, hu.1⟩
  obtain ⟨sv, hsv⟩ := hsurj ⟨u⁻¹, hu.2.2⟩
  have ec : ((σ' sc : A') : K) = c' := by rw [hsc]
  have eu : ((σ' su : A') : K) = u := by simp [hsu]
  have ev : ((σ' sv : A') : K) = u⁻¹ := by simp [hsv]
  have eX : ((σ' (∏ l, C'.coord l ^ δ l) : A') : K) = (c' : K) * f₀ := by
    rw [← hc', Subalgebra.smul_def, smul_eq_mul]
  have hrel2 : σ' (L.Φ s1 * sc ^ m) = σ' ((∏ l, C'.coord l ^ δ l) ^ m * su) := by
    apply Subtype.ext
    simp only [map_mul, map_pow, Subalgebra.coe_mul, Subalgebra.coe_pow, e1, ec, eu, eX]
    rw [← h1]; ring
  have hk2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.toUntiltField V P' j' (L.Φ s1) * _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.toUntiltField V P' j' sc ^ m =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.toUntiltField V P' j' (∏ l, C'.coord l ^ δ l) ^ m * _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.toUntiltField V P' j' su := by
    rw [← map_pow, ← map_mul, ← map_pow, ← map_mul]; exact hc hrel2
  have hkX : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.toUntiltField V P' j' (∏ l, C'.coord l ^ δ l) ≠ 0 := by
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.2 fun l _ => ?_
    rw [map_pow]
    by_cases hl : l ∈ C'.xs
    · exact pow_ne_zero _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.toUntiltField_coord_ne_zero V D P' C' j' hx hl)
    · rw [hδ l hl, pow_zero]; exact one_ne_zero
  have hku : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.toUntiltField V P' j' su ≠ 0 := by
    have hrel3 : σ' (su * sv) = σ' 1 := by
      apply Subtype.ext
      rw [map_mul, Subalgebra.coe_mul, eu, ev, map_one, Subalgebra.coe_one, mul_inv_cancel₀ hu.2.1]
    have h3 := hc hrel3
    rw [map_mul, map_one] at h3
    exact left_ne_zero_of_mul_eq_one h3
  have hne : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.toUntiltField V P' j' (L.Φ s1) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hk2
    exact mul_ne_zero (pow_ne_zero _ hkX) hku hk2.symm
  apply mul_left_cancel₀ hne
  calc _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.toUntiltField V P' j' (L.Φ s1) * P'.η ⟨((σ' s' : A') : K), hA'P _⟩
      = P'.η ⟨a₁, hRP ⟨a₁, ha₁⟩⟩ * P'.η ⟨((σ' s' : A') : K), hA'P _⟩ := by rw [η1]
    _ = P'.η ⟨a, hRP ⟨a, ha⟩⟩ := hη1
    _ = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.toUntiltField V P' j' (L.Φ sa) := ηa
    _ = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.toUntiltField V P' j' (L.Φ s1) * _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.toUntiltField V P' j' s' := hk1.symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.untiltField_valuation_eq (hL : D.IsChartLiftOf V P' (j'.comp L.Φ)) (hA'P : ∀ a : A', (a : K) ∈ P'.R)
    (hker : RingHom.ker σ' = Ideal.span {C'.equation p}) (hsurj : Function.Surjective σ')
    (hσΦ : ∀ (s : D.S) (x : D.R), D.ι x = Ideal.Quotient.mk _ s → ((σ' (L.Φ s) : A') : K) = (x : K))
    (f₀ : K) (δ : Fin D.n → ℕ) (hδ : ∀ l, l ∉ C'.xs → δ l = 0)
    (hsp : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A' {f₀} = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A' {((σ' (∏ l, C'.coord l ^ δ l) : A') : K)})
    (hform : ∀ s' : S', ∃ (m : ℕ) (u a a₁ : K), _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn A' u ∧ a ∈ D.R ∧ a₁ ∈ D.R ∧
      f₀ ^ m * u = a₁ ∧ f₀ ^ m * u * ((σ' s' : A') : K) = a)
    (hx : ∀ l ∈ C'.xs, j' (C'.coord l) ∉ Ideal.span {P'.ξ}) (s' : S') :
    P'.seminorm ((σ' s' : A') : K) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' s') := by
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.untiltField_identification V D P' C' L A' σ' j' hL hA'P hker hsurj hσΦ f₀ δ hδ hsp hform hx s'
  have hC := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V P'.ξ P'.dist
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm, dif_pos (hA'P (σ' s')), h1, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.toUntiltField, RingHom.comp_apply]
  rw [hC.2.2.2.2.2.1, hC.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogCoordinateNorm.untiltNorm_eq_of_span_eq V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.span_lift_eq_span_distinguished V D P' C' L j' hL).symm]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.lift_coord_not_mem_span (hL : D.IsChartLiftOf V P' (j'.comp L.Φ)) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j' (C'.equation p)))
    (h : ∀ l ∈ C'.xs, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' (C'.coord l)) ≠ 0) :
    ∀ l ∈ C'.xs, j' (C'.coord l) ∉ Ideal.span {P'.ξ} := by
  intro l hl hm
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.span_lift_eq_span_distinguished V D P' C' L j' hL] at hm
  exact h l hl (((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) _ hD).2.2.2.2.1 _ |>.2 hm)

end
end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.UntiltFieldValuation
