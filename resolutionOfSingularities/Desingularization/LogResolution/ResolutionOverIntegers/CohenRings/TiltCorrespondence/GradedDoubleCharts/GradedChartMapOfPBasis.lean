import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.GradingOfTiltDoubleChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.GradedChartAwayOfDvdLogCoords
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
universe u

variable {p : ℕ} [hp : Fact p.Prime]
variable {Λ K κ Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field κ] [Field Kb] [Algebra κ Kb] {j : ℕ}

theorem IsDoubleChartLocalization.exists_isGradedChartMap {D D' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K κ Kb} {θ : D.S →+* D'.S} {h : D.S} {g : D.R} {gb : D.Rb}
    (L : IsDoubleChartLocalization D D' θ h g gb) (G : TorusGrading Λ K j) (𝒢 : GradedChart (p := p) D.C j)
    (hσ : IsGradedChartMap 𝒢 G D.R (D.C.definingEquation p) D.ι) {d : Fin j → ℤ} (hh : h ∈ 𝒢.𝒜 d) (hf : (g : K) ∈ G.pc d)
    (h0 : (g : K) ≠ 0) (hn : D.n = D'.n) (ht : ∀ i, D'.C.coord (Fin.cast hn i) = θ (D.C.coord i)) (hx : D'.C.monomial = θ D.C.monomial) :
    ∃ 𝒢' : GradedChart (p := p) D'.C j, (∀ i, 𝒢'.wt i = 𝒢.wt (Fin.cast hn.symm i)) ∧
      IsGradedChartMap 𝒢' G D'.R (D'.C.definingEquation p) D'.ι := by
  obtain ⟨v, hv⟩ := L.loc.unit.exists_right_inv
  obtain ⟨𝒢₁, hin, hout⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedAwayLocalization.exists_gradedModPowers_away (gradedMod D 𝒢) θ hh hv L.loc.dense L.loc.ker
  have hθ : ∀ l s, s ∈ 𝒢.𝒜 l → θ s ∈ 𝒢₁.𝒜 l := fun l s hs' => by
    simpa using hin l s 0 (by rw [zero_nsmul, add_zero]; exact hs')
  let 𝒢' : GradedChart (p := p) D'.C j :=
    { 𝒜 := (𝒢₁.castIdeal L.cc.symm).𝒜, graded := fun M => (𝒢₁.castIdeal L.cc.symm).graded M
      closed := (𝒢₁.castIdeal L.cc.symm).closed, wt := fun i => 𝒢.wt (Fin.cast hn.symm i)
      ht := fun i => by
        have := hθ _ _ (𝒢.ht (Fin.cast hn.symm i))
        rw [← ht] at this
        exact this
      equation_mem_zero := by rw [L.chartEquation_eq_map]; exact hθ _ _ 𝒢.equation_mem_zero }
  let inc : D.R →+* D'.R := (Subalgebra.inclusion L.affineRing_le).toRingHom
  have hE : ∀ (a : D.R) (s : D.S), Ideal.Quotient.mk _ s = D.ι a → Ideal.Quotient.mk _ (θ s) = D'.ι (inc a) :=
    fun a s hs => (L.ι a _ s rfl hs).symm
  let fi : D'.R := ⟨(g : K)⁻¹, by rw [L.hR]; exact TiltIntegrality.inv_mem_adjoinInverse _ _⟩
  have hfi : inc g * fi = 1 := Subtype.ext (mul_inv_cancel₀ h0)
  have hEv : D'.ι fi = Ideal.Quotient.mk _ v := by
    have e1 : Ideal.Quotient.mk (Ideal.span {D'.C.definingEquation p}) (θ h) * D'.ι fi = 1 := by
      rw [hE g h L.lift, ← map_mul, hfi, map_one]
    calc D'.ι fi = Ideal.Quotient.mk _ (θ h * v) * D'.ι fi := by rw [hv, map_one, one_mul]
      _ = Ideal.Quotient.mk _ v * (Ideal.Quotient.mk _ (θ h) * D'.ι fi) := by rw [map_mul]; ring
      _ = _ := by rw [e1, mul_one]
  refine ⟨𝒢', fun _ => rfl, ?_, ?_⟩
  · intro l a' ha'
    have hm : (a' : K) ∈ Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv D.R (g : K) := L.hR.le a'.2
    obtain ⟨n, hn'⟩ := (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.mem_adjoinInv_iff g.2 h0).1 hm
    have hw' : (g : K) ^ n * a' ∈ G.pc (l + n • d) := by
      rw [add_comm]; exact G.mul _ _ _ _ (pow_mem_piece_nsmul G hf n) ha'
    obtain ⟨s, hs', e⟩ := hσ.1 _ ⟨_, hn'⟩ hw'
    refine ⟨θ s * v ^ n, hin l s n hs', ?_⟩
    have e2 : a' = inc ⟨_, hn'⟩ * fi ^ n := Subtype.ext (by
      show (a' : K) = (g : K) ^ n * a' * ((g : K)⁻¹) ^ n
      rw [mul_right_comm, ← mul_pow, mul_inv_cancel₀ h0, one_pow, one_mul])
    rw [map_mul, map_pow, hE _ _ e, ← hEv, ← map_pow, ← map_mul, ← e2]
  · intro l z hz M
    obtain ⟨s, n, hs', e⟩ := hout l z hz M
    obtain ⟨a, ha, y, e1⟩ := hσ.2 _ s hs' M
    refine ⟨inc a * fi ^ n, ?_, ?_⟩
    · have := G.mul _ _ _ _ ha (pow_mem_piece_nsmul G (G.inv _ _ hf) n)
      rwa [smul_neg, add_neg_cancel_right] at this
    · obtain ⟨sa, hsa⟩ := Ideal.Quotient.mk_surjective (D.ι a)
      rw [← hsa, ← map_sub, Ideal.Quotient.eq, Ideal.mem_span_singleton'] at e1
      obtain ⟨r, hr⟩ := e1
      rw [← L.cc, completionIdeal_eq_span_definingEquation_monomial] at e
      obtain ⟨r1, r2, e3⟩ := exists_eq_mul_add_pow_mul_of_mem_span_pair_pow M e
      refine ⟨r2 + θ y * v ^ n, ?_⟩
      rw [map_mul, map_pow, hEv, ← hE a sa hsa, ← map_pow, ← map_mul, ← map_sub, Ideal.Quotient.eq,
        Ideal.mem_span_singleton']
      have e4 : θ s = θ sa + D'.C.monomial ^ M * θ y + θ r * D'.C.definingEquation p := by
        rw [hx, L.chartEquation_eq_map, ← map_pow, ← map_mul, ← map_mul, ← map_add, ← map_add, hr]; congr 1; ring
      exact ⟨r1 + θ r * v ^ n, by linear_combination -e3 - v ^ n * e4⟩

theorem IsDoubleChartLocalization.monomial_eq {D D' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K κ Kb} {θ : D.S →+* D'.S} {h : D.S} {g : D.R} {gb : D.Rb}
    (L : IsDoubleChartLocalization D D' θ h g gb) : D'.C.monomial = θ D.C.monomial := by
  obtain ⟨hn, -, hco⟩ := L.co
  rw [StrictLogChart.monomial, StrictLogChart.monomial, map_prod, ← (finCongr hn).prod_comp]
  exact Finset.prod_congr rfl fun i _ => by rw [map_pow, ← (hco i).1, ← (hco i).2.1]; rfl

theorem isUnitIn_one_add_mul {k L : Type u} [CommRing k] [Field L] [Algebra k L] {A R : Subalgebra k L} (hR : R ∈ spec A)
    (π e : A) (h1 : (1 : L) ∉ spanIn R {(π : L)}) : IsUnitIn R ((1 + π * e : A) : L) := by
  obtain ⟨q, hq, rfl⟩ := hR
  have hle : A ≤ localizationAt A q := fun _ hx => Algebra.subset_adjoin (Or.inl hx)
  have hπ : π ∈ q := by
    by_contra hn
    have h0 : (π : L) ≠ 0 := fun h => hn (by rw [show π = 0 from Subtype.ext h]; exact zero_mem _)
    exact h1 (Submodule.mem_span_singleton.2 ⟨⟨(π : L)⁻¹, Algebra.subset_adjoin (Or.inr ⟨π, hn, rfl⟩)⟩,
      inv_mul_cancel₀ h0⟩)
  have hf : 1 + π * e ∉ q := fun hm => hq.ne_top ((Ideal.eq_top_iff_one q).2 (by
    simpa using q.sub_mem hm (q.mul_mem_right e hπ)))
  exact ⟨hle (1 + π * e).2, fun h => hf (by rw [show 1 + π * e = 0 from Subtype.ext h]; exact zero_mem _),
    Algebra.subset_adjoin (Or.inr ⟨_, hf, rfl⟩)⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
