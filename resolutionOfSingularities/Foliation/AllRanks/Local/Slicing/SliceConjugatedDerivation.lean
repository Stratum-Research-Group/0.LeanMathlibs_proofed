import Foliation.AllRanks.Local.Slicing.TangentMapsIndEtale
import Foliation.AllRanks.Local.Slicing.TwistedDerivations

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {D : UniformizationData k Ω E} (P : SliceChoices D) {EH : Type u} [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH)

theorem mem_scaledBoundaryNormalization_of_mem_o1 {z : E} (hz : z ∈ chartIntersectBase P.chart) : z ∈ scaledBoundaryNormalization P.chart P.boundaryScale := by
  unfold scaledBoundaryNormalization
  rw [Algebra.mem_inf]
  refine ⟨?_, ?_⟩
  · show IsIntegral (chartIntersectBase P.chart) z
    exact isIntegral_algebraMap (x := (⟨z, hz⟩ : chartIntersectBase P.chart))
  · rw [IntermediateField.mem_toSubalgebra]
    show z ∈ (IntermediateField.adjoin D.K (Set.range (scaledBoundary P.chart P.boundaryScale)))
    have hK : z ∈ D.K := by unfold chartIntersectBase at hz; rw [Algebra.mem_inf, IntermediateField.mem_toSubalgebra] at hz; exact hz.2
    exact (IntermediateField.adjoin D.K _).algebraMap_mem ⟨z, hK⟩

theorem sliceLocalRing_le_sliceStrictLocalRing : P.sliceBaseRing jH ≤ P.sliceScaledNormalization jH := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.mp hx
  exact Subalgebra.mem_map.mpr ⟨y, mem_scaledBoundaryNormalization_of_mem_o1 P hy, rfl⟩

theorem exists_den_of_mem_sliceField {c : EH} (hc : c ∈ P.sliceField jH) : ∃ r ∈ P.sliceBaseRing jH, ∃ s ∈ P.sliceBaseRing jH, s ≠ 0 ∧ c * s = r := by
  unfold SliceChoices.sliceField at hc
  obtain ⟨r, hr, s, hs, e⟩ := IntermediateField.mem_adjoin_iff_div.mp hc
  rw [Algebra.adjoin_eq] at hr hs
  by_cases h0 : s = 0
  · refine ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, one_ne_zero, ?_⟩
    rw [e, h0, div_zero, zero_mul]
  · exact ⟨r, hr, s, hs, h0, by rw [e, div_mul_cancel₀ _ h0]⟩

theorem exists_den_polynomial_sliceField (p : Polynomial (P.sliceField jH)) : ∃ d ∈ P.sliceBaseRing jH, d ≠ 0 ∧ ∀ i, d * (p.coeff i : EH) ∈ P.sliceBaseRing jH := by
  classical
  choose rr hrr ss hss hs0 hrs using fun i => exists_den_of_mem_sliceField P jH (p.coeff i).2
  refine ⟨∏ i ∈ Finset.range (p.natDegree + 1), ss i, Subalgebra.prod_mem _ (fun i _ => hss i),
    Finset.prod_ne_zero_iff.mpr (fun i _ => hs0 i), fun i => ?_⟩
  by_cases hi : i ∈ Finset.range (p.natDegree + 1)
  · rw [← Finset.mul_prod_erase _ _ hi, mul_comm (ss i), mul_assoc, mul_comm (ss i) (p.coeff i : EH), hrs i]
    exact Subalgebra.mul_mem _ (Subalgebra.prod_mem _ (fun j _ => hss j)) (hrr i)
  · have : p.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at hi; omega)
    rw [this, ZeroMemClass.coe_zero, mul_zero]; exact Subalgebra.zero_mem _

section Ident

variable {n ρ : ℕ} (hP : P.IsAdmissible n ρ) (hSl : P.IsSliceMap jH) {R' : Subalgebra k EH}
  (g : EH ≃ₐ[P.sliceField jH] EH) (ψ : P.sliceRing jH →ₐ[k] R')
  (hψg : ∀ w : P.sliceRing jH, (w : EH) ∈ P.sliceScaledNormalization jH → (ψ w : EH) = g w) (hψi : Function.Injective ψ)

noncomputable def sliceConjRingHom : P.chart.R →+* EH where
  toFun z := g.symm (ψ ⟨jH z, jH.mem_range_self z⟩)
  map_one' := by
    have e : (⟨jH 1, jH.mem_range_self 1⟩ : P.sliceRing jH) = 1 := Subtype.ext (map_one jH)
    show g.symm (ψ ⟨jH 1, jH.mem_range_self 1⟩ : EH) = 1
    rw [e, map_one, OneMemClass.coe_one, map_one]
  map_mul' x y := by
    have e : (⟨jH (x * y), jH.mem_range_self _⟩ : P.sliceRing jH) = ⟨jH x, jH.mem_range_self _⟩ * ⟨jH y, jH.mem_range_self _⟩ :=
      Subtype.ext (map_mul jH x y)
    show g.symm (ψ ⟨jH (x * y), jH.mem_range_self _⟩ : EH) = g.symm (ψ ⟨jH x, jH.mem_range_self _⟩ : EH) * g.symm (ψ ⟨jH y, jH.mem_range_self _⟩ : EH)
    rw [e, map_mul, MulMemClass.coe_mul, map_mul]
  map_zero' := by
    have e : (⟨jH 0, jH.mem_range_self 0⟩ : P.sliceRing jH) = 0 := Subtype.ext (map_zero jH)
    show g.symm (ψ ⟨jH 0, jH.mem_range_self 0⟩ : EH) = 0
    rw [e, map_zero, ZeroMemClass.coe_zero, map_zero]
  map_add' x y := by
    have e : (⟨jH (x + y), jH.mem_range_self _⟩ : P.sliceRing jH) = ⟨jH x, jH.mem_range_self _⟩ + ⟨jH y, jH.mem_range_self _⟩ :=
      Subtype.ext (map_add jH x y)
    show g.symm (ψ ⟨jH (x + y), jH.mem_range_self _⟩ : EH) = g.symm (ψ ⟨jH x, jH.mem_range_self _⟩ : EH) + g.symm (ψ ⟨jH y, jH.mem_range_self _⟩ : EH)
    rw [e, map_add, AddMemClass.coe_add, map_add]

theorem sliceConjRingHom_apply (z : P.chart.R) : sliceConjRingHom P jH g ψ z = g.symm (ψ ⟨jH z, jH.mem_range_self z⟩) := rfl

include hψg in
theorem sliceConjRingHom_of_mem_scaledBoundaryNormalization (z : P.chart.R) (hz : (z : E) ∈ scaledBoundaryNormalization P.chart P.boundaryScale) : sliceConjRingHom P jH g ψ z = jH z := by
  rw [sliceConjRingHom_apply]
  have hm : jH z ∈ P.sliceScaledNormalization jH := Subalgebra.mem_map.mpr ⟨z, hz, rfl⟩
  rw [hψg _ hm]
  exact g.symm_apply_apply _

include hψi in
theorem sliceConjRingHom_eq_zero_iff (z : P.chart.R) : sliceConjRingHom P jH g ψ z = 0 ↔ jH z = 0 := by
  rw [sliceConjRingHom_apply]
  constructor
  · intro h
    have h1 : (ψ ⟨jH z, jH.mem_range_self z⟩ : EH) = 0 := by
      have := congrArg g h; rwa [g.apply_symm_apply, map_zero] at this
    have h2 : ψ ⟨jH z, jH.mem_range_self z⟩ = 0 := Subtype.ext h1
    have h3 : (⟨jH z, jH.mem_range_self z⟩ : P.sliceRing jH) = 0 := hψi (by rw [h2, map_zero])
    exact congrArg Subtype.val h3
  · intro h
    have h3 : (⟨jH z, jH.mem_range_self z⟩ : P.sliceRing jH) = 0 := Subtype.ext h
    rw [h3, map_zero, ZeroMemClass.coe_zero, map_zero]

include hP hSl hψg hψi in

theorem conj_restrictedDerivation_slicePsi (θ : Derivation k E E) (hθ : θ ∈ P.sliceTangentDerivations) (δ : Derivation k EH EH) (hδ : P.RestrictsToSlice jH θ δ)
    (z : P.chart.R) (hθz : θ z ∈ P.chart.R) :
    g (δ (g.symm (ψ ⟨jH z, jH.mem_range_self z⟩))) = ψ ⟨jH ⟨θ z, hθz⟩, jH.mem_range_self _⟩ := by
  classical
  have hR : ∀ s ∈ P.chart.R, θ s ∈ P.chart.R := (foliationLogDerivations_subset_chartFoliationLogDerivations P hP hθ.1).2.1
  have hOsh : ∀ s ∈ scaledBoundaryNormalization P.chart P.boundaryScale, θ s ∈ scaledBoundaryNormalization P.chart P.boundaryScale := hθ.1.2.1
  have hutR : P.sliceElement ∈ P.chart.R := scaledBoundaryNormalization_le_R P hP (ut_mem_scaledBoundaryNormalization P hP)
  set φ := sliceConjRingHom P jH g ψ with hφ
  let D₁ : P.chart.R → EH := fun x => δ (φ x)
  let D₂ : P.chart.R → EH := fun x => φ ⟨θ x, hR x x.2⟩
  have h₁ : IsTwistedDerivation φ D₁ := ⟨fun x y => by simp only [D₁, map_add],
    fun x y => by simp only [D₁, map_mul, Derivation.leibniz, smul_eq_mul]⟩
  have h₂ : IsTwistedDerivation φ D₂ := by
    refine ⟨fun x y => ?_, fun x y => ?_⟩
    · simp only [D₂]
      rw [← map_add]; congr 1; apply Subtype.ext; simp
    · simp only [D₂]
      rw [← map_mul, ← map_mul, ← map_add]; congr 1; apply Subtype.ext
      simp [Derivation.leibniz, smul_eq_mul]

  have hagree : ∀ o : P.chart.R, (o : E) ∈ scaledBoundaryNormalization P.chart P.boundaryScale → D₁ o = D₂ o := by
    intro o ho
    simp only [D₁, D₂]
    rw [sliceConjRingHom_of_mem_scaledBoundaryNormalization P jH g ψ hψg o ho, sliceConjRingHom_of_mem_scaledBoundaryNormalization P jH g ψ hψg _ (hOsh _ ho)]
    have := hδ o ho o.2 (hR o o.2)
    rw [sliceMapExtendByZero_coe P jH o] at this
    rw [this, sliceMapExtendByZero_apply_of_mem_R P jH (hR o o.2)]

  have hchar : CharZero EH := charZero_of_injective_algebraMap (algebraMap k EH).injective
  have hcharK : CharZero (P.sliceField jH) := charZero_of_injective_algebraMap (algebraMap k (P.sliceField jH)).injective
  set w := jH z with hw
  have hint : IsIntegral (P.sliceField jH) w := (hSl.2.2.isAlgebraic w).isIntegral
  set p := minpoly (P.sliceField jH) w with hp
  have hpw : Polynomial.aeval w p = 0 := minpoly.aeval _ _
  have hsep : p.Separable := (minpoly.irreducible hint).separable
  have hpd : Polynomial.aeval w (Polynomial.derivative p) ≠ 0 := hsep.aeval_derivative_ne_zero hpw
  obtain ⟨d, hdO, hd0, hdc⟩ := exists_den_polynomial_sliceField P jH p
  have hlift : ∀ i, ∃ o : P.chart.R, (o : E) ∈ scaledBoundaryNormalization P.chart P.boundaryScale ∧ jH o = d * (p.coeff i : EH) := by
    intro i
    obtain ⟨o, ho, he⟩ := Subalgebra.mem_map.mp (sliceLocalRing_le_sliceStrictLocalRing P jH (hdc i))
    exact ⟨o, ho, he⟩
  choose o ho hjo using hlift
  set N := p.natDegree
  set q : Polynomial P.chart.R := ∑ i ∈ Finset.range (N + 1), Polynomial.monomial i (o i) with hq
  have hqc : ∀ i, q.coeff i = if i ∈ Finset.range (N + 1) then o i else 0 := by
    intro i
    rw [hq, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial_apply]
    rw [Finset.sum_ite_eq']
  have hmap : q.map (jH : P.chart.R →+* EH) = Polynomial.C d * p.map (algebraMap (P.sliceField jH) EH) := by
    ext i
    rw [Polynomial.coeff_map, hqc, Polynomial.coeff_C_mul, Polynomial.coeff_map]
    split_ifs with hi
    · exact hjo i
    · have : p.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at hi; omega)
      rw [this, map_zero, map_zero, mul_zero]
  have hjq : jH (q.eval z) = 0 := by
    have e1 : jH (q.eval z) = (q.map (jH : P.chart.R →+* EH)).eval w := by
      rw [Polynomial.eval_map, hw]; exact (Polynomial.eval₂_hom _ _).symm
    rw [e1, hmap, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map, ← Polynomial.aeval_def, hpw, mul_zero]
  have hjq' : jH (q.derivative.eval z) ≠ 0 := by
    have e1 : jH (q.derivative.eval z) = (q.derivative.map (jH : P.chart.R →+* EH)).eval w := by
      rw [Polynomial.eval_map, hw]; exact (Polynomial.eval₂_hom _ _).symm
    rw [e1, ← Polynomial.derivative_map, hmap, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact mul_ne_zero hd0 hpd

  obtain ⟨w0, hw0R, hw0⟩ := (hSl.2.1 (q.eval z)).mp hjq
  have hjut : jH ⟨P.sliceElement, hutR⟩ = 0 := (hSl.2.1 _).mpr ⟨1, P.chart.R.one_mem, by simp⟩
  have key : D₁ z = D₂ z := by
    refine twistedDerivation_eq_of_eval h₁ h₂ q z ?_ ?_ ?_
    · intro i
      rw [hqc]
      split_ifs
      · exact hagree _ (ho i)
      · simp only [D₁, D₂, map_zero]
        have : (⟨θ ((0 : P.chart.R) : E), hR _ (0 : P.chart.R).2⟩ : P.chart.R) = 0 := Subtype.ext (by simp)
        rw [this, map_zero]
    · simp only [D₁, D₂]
      rw [(sliceConjRingHom_eq_zero_iff P jH g ψ hψi _).mpr hjq, map_zero]
      have e : (⟨θ ((q.eval z : P.chart.R) : E), hR _ (q.eval z).2⟩ : P.chart.R) = ⟨P.sliceElement, hutR⟩ * ⟨θ w0, hR w0 hw0R⟩ := by
        apply Subtype.ext
        simp only [MulMemClass.coe_mul]
        rw [hw0, Derivation.leibniz, hθ.2, smul_zero, add_zero, smul_eq_mul]
      rw [e, map_mul, (sliceConjRingHom_eq_zero_iff P jH g ψ hψi _).mpr hjut, zero_mul]
    · intro h0
      exact hjq' ((sliceConjRingHom_eq_zero_iff P jH g ψ hψi _).mp h0)
  have key2 : δ (g.symm (ψ ⟨jH z, jH.mem_range_self z⟩ : EH)) =
      g.symm (ψ ⟨jH ⟨θ z, hθz⟩, jH.mem_range_self _⟩ : EH) := key
  rw [key2, g.apply_symm_apply]

end Ident

end Foliation.AllRanks.Local.Slicing
