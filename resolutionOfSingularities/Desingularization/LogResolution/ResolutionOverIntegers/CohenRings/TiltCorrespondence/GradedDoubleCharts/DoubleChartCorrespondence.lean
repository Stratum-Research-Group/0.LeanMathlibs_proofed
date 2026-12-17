import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.ChartLiftChartForm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.ChartLiftComposition
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartEquationNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K κ Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field κ] [Field Kb] [Algebra κ Kb]
  {m : ℕ} {t : Fin m → Λ} {V : PerfectCompleteValuation p O}

theorem untiltNorm_congr (V : PerfectCompleteValuation p O) {ξ ξ' x y : WittVector p O} (h : Ideal.span {ξ} = Ideal.span {ξ'})
    (hxy : x - y ∈ Ideal.span {ξ}) : untiltNorm V ξ x = untiltNorm V ξ' y := by
  unfold untiltNorm
  congr 2
  ext c
  simp only [Set.mem_setOf_eq, Ideal.span_insert, ← h]
  have h1 : x - y ∈ Ideal.span {WittVector.teichmuller p c} ⊔ Ideal.span {ξ} := Ideal.mem_sup_right hxy
  constructor
  · intro hx
    simpa using Ideal.sub_mem _ hx h1
  · intro hy
    simpa using Ideal.add_mem _ h1 hy

theorem sub_mem_span_untiltGenerator_of_isChartLift {D D' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K κ Kb} {P : UntiltPoint V Λ K t} {j : D.S →+* WittVector p O}
    {j' : D'.S →+* WittVector p O} (hj : D.IsChartLift V P j) (hj' : D'.IsChartLift V P j') (x : D.R) (x' : D'.R)
    (hx : (x : K) = x') (s : D.S) (s' : D'.S) (hs : Ideal.Quotient.mk _ s = D.ι x)
    (hs' : Ideal.Quotient.mk _ s' = D'.ι x') : j' s' - j s ∈ Ideal.span {P.ξ} := by
  obtain ⟨h, -, -, -, H⟩ := hj
  obtain ⟨h', -, -, -, H'⟩ := hj'
  have e1 := H x s hs
  have e2 := H' x' s' hs'
  have e3 : (⟨(x : K), h x⟩ : P.R) = ⟨(x' : K), h' x'⟩ := Subtype.ext hx
  rw [e3, e2] at e1
  exact Ideal.Quotient.eq.1 (IsFractionRing.injective (UntiltRing V P.ξ) (UntiltField V P.ξ) e1)

theorem eq_of_isChartForm {D D' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K κ Kb} {τP : TiltPoint V κ Kb} {τ : D.S →+* O} {τ' : D'.S →+* O}
    (hτ : D.IsChartForm V τP τ) (hτ' : D'.IsChartForm V τP τ') (x : D.Rb) (x' : D'.Rb)
    (hx : (x : Kb) = x') (s : D.S) (s' : D'.S) (hs : Ideal.Quotient.mk _ s = D.ιb x)
    (hs' : Ideal.Quotient.mk _ s' = D'.ιb x') : τ' s' = τ s := by
  obtain ⟨h, -, H⟩ := hτ
  obtain ⟨h', -, H'⟩ := hτ'
  have e1 := H x s hs
  have e2 := H' x' s' hs'
  have e3 : (⟨(x : Kb), h x⟩ : τP.R) = ⟨(x' : Kb), h' x'⟩ := Subtype.ext hx
  rw [e3, e2] at e1
  exact IsFractionRing.injective O (FractionRing O) e1

noncomputable def teichmullerMod {S : Type u} [CommRing S] (τ : S →+* O) (I : Ideal (WittVector p O))
    (hp : (p : WittVector p O) ∈ I) : S →+* WittVector p O ⧸ I where
  toFun s := Ideal.Quotient.mk I (WittVector.teichmuller p (τ s))
  map_one' := by simp
  map_mul' a b := by simp
  map_zero' := by simp
  map_add' a b := by
    rw [← map_add (Ideal.Quotient.mk I), Ideal.Quotient.eq]
    refine (Ideal.span_singleton_le_iff_mem I).2 hp ?_
    rw [← WittVector.ker_constantCoeff, RingHom.mem_ker]
    simp only [map_sub, map_add, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
    exact sub_self _

theorem ringHom_ext_adjoinInverse {Q : Type u} [CommRing Q] (AA : Subalgebra Λ K) (g : AA) (hg : (g : K) ≠ 0) (R : Subalgebra Λ K)
    (hR : R = adjoinInverse AA (g : K)) (f f' : R →+* Q) (h : ∀ x : R, (x : K) ∈ AA → f x = f' x) : f = f' := by
  subst hR
  ext ⟨x, hx⟩
  have mg : (g : K) ∈ adjoinInverse AA (g : K) := TiltIntegrality.mem_adjoinInverse_of_mem _ _ g.2
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with hy | hy
    · exact h _ hy
    · obtain rfl : y = (g : K)⁻¹ := hy
      have e : (⟨(g : K), mg⟩ : adjoinInverse AA (g : K)) * ⟨(g : K)⁻¹, Algebra.subset_adjoin (Or.inr rfl)⟩ = 1 :=
        Subtype.ext (mul_inv_cancel₀ hg)
      have e1 := congrArg f e
      have e2 := congrArg f' e
      rw [map_mul, map_one] at e1 e2
      rw [← h ⟨(g : K), mg⟩ g.2] at e2
      exact (IsUnit.of_mul_eq_one _ e1).mul_left_cancel (e1.trans e2.symm)
  | algebraMap c => exact h _ (AA.algebraMap_mem c)
  | add a b ha hb iha ihb =>
    have : (⟨a + b, add_mem ha hb⟩ : adjoinInverse AA (g : K)) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
    rw [this, map_add, map_add, iha, ihb]
  | mul a b ha hb iha ihb =>
    have : (⟨a * b, mul_mem ha hb⟩ : adjoinInverse AA (g : K)) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
    rw [this, map_mul, map_mul, iha, ihb]

variable {r : ℕ} (AA : Subalgebra Λ K) (AAb : Subalgebra κ Kb) (α : Fin r → ℕ) (X : Fin r → AA) (Xb : Fin r → AAb)
  (eκ : AA ⧸ Ideal.span {∏ i, X i ^ α i} ≃+* AAb ⧸ Ideal.span {∏ i, Xb i ^ α i})

theorem corresponds_chart_of_isDoubleChartOfTilt {D D' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K κ Kb} (hT : IsDoubleChartOfTilt AA AAb α X Xb eκ D)
    (hT' : IsDoubleChartOfTilt AA AAb α X Xb eκ D') {P : UntiltPoint V Λ K t} {τP : TiltPoint V κ Kb} {j : D.S →+* WittVector p O}
    {τ : D.S →+* O} (hj : D.IsChartLift V P j) (hτ : D.IsChartForm V τP τ) (hc : Corresponds V D.C j τ)
    {j' : D'.S →+* WittVector p O} {τ' : D'.S →+* O} (hj' : D'.IsChartLift V P j') (hτ' : D'.IsChartForm V τP τ') :
    Corresponds V D'.C j' τ' := by
  obtain ⟨⟨g, hb, -, -, hR, hRb, -⟩, ⟨e, hxs, he⟩, hπ, hπb, he1, -⟩ := hT
  obtain ⟨⟨g', hb', hg', -, hR', hRb', -⟩, ⟨e', hxs', he'⟩, hπ', hπb', he1', -⟩ := hT'
  have hξ : Ideal.span {j (D.C.definingEquation p)} = Ideal.span {P.ξ} := hj.2.2.2.1
  have hξ' : Ideal.span {j' (D'.C.definingEquation p)} = Ideal.span {P.ξ} := hj'.2.2.2.1
  have hϖ : boundaryMonomialAt D'.C τ' = boundaryMonomialAt D.C τ := by
    rw [← DoubleChartLocalization.map_monomial_eq_boundaryMonomialAt, ← DoubleChartLocalization.map_monomial_eq_boundaryMonomialAt]
    exact eq_of_isChartForm hτ hτ' D.πRb D'.πRb (hπb.trans hπb'.symm) _ _ D.hπb.symm D'.hπb.symm
  refine ⟨hτ'.2.1, fun i hi => ?_, ?_⟩
  · have hi0 := hi
    rw [hxs'] at hi0
    obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hi0
    have hk : e k ∈ D.C.xs := by
      rw [hxs]
      exact Finset.mem_map_of_mem _ (Finset.mem_univ k)
    have a1 := sub_mem_span_untiltGenerator_of_isChartLift hj hj' (D.XR (e k)) (D'.XR (e' k)) ((he k).1.trans (he' k).1.symm) _ _
      (D.hX _ hk).symm (D'.hX _ hi).symm
    have a2 := eq_of_isChartForm hτ hτ' (D.XRb (e k)) (D'.XRb (e' k)) ((he k).2.1.trans (he' k).2.1.symm) _ _
      (D.hXb _ hk).symm (D'.hXb _ hi).symm
    rw [hϖ, a2, untiltNorm_congr V (hξ'.trans hξ.symm) (y := j (D.C.coord (e k)) - WittVector.teichmuller p (τ (D.C.coord (e k))))
      (by rw [hξ']; simpa using a1)]
    exact hc.2.1 _ hk
  · set I := Ideal.span ({WittVector.teichmuller p (boundaryMonomialAt D.C τ), j (D.C.definingEquation p)} : Set (WittVector p O)) with hI
    have hII : Ideal.span ({WittVector.teichmuller p (boundaryMonomialAt D'.C τ'), j' (D'.C.definingEquation p)} : Set (WittVector p O)) = I := by
      rw [hI, hϖ, Ideal.span_insert, Ideal.span_insert, hξ, hξ']
    rw [hII]
    have hξI : Ideal.span {P.ξ} ≤ I := by
      rw [← hξ]
      exact Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert_of_mem _ rfl))
    have hϖI : WittVector.teichmuller p (boundaryMonomialAt D.C τ) ∈ I := Ideal.subset_span (Set.mem_insert _ _)
    have hxI : j D.C.monomial ∈ I := by
      have h1 := hc.2.2 D.C.monomial
      rw [DoubleChartLocalization.map_monomial_eq_boundaryMonomialAt D.C τ] at h1
      simpa using Ideal.add_mem _ h1 hϖI
    have hpI : (p : WittVector p O) ∈ I := by
      have hF : j (D.C.definingEquation p) ∈ I := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
      have e1 : (p : WittVector p O) = j (D.C.definingEquation p) + j D.C.monomial * j D.C.g := by
        rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.definingEquation, map_sub, map_mul, map_natCast]
        ring
      rw [e1]
      exact Ideal.add_mem _ hF (Ideal.mul_mem_right _ _ hxI)
    have hxI' : j' D'.C.monomial ∈ I := by
      have := hξI (sub_mem_span_untiltGenerator_of_isChartLift hj hj' D.πR D'.πR (hπ.trans hπ'.symm) _ _ D.hπ.symm D'.hπ.symm)
      simpa using Ideal.add_mem _ this hxI
    let φ : D'.S →+* WittVector p O ⧸ I := (Ideal.Quotient.mk I).comp j'
    let ψ : D'.S →+* WittVector p O ⧸ I := teichmullerMod τ' I hpI
    let ψ₀ : D.S →+* WittVector p O ⧸ I := teichmullerMod τ I hpI
    have hp0 : ((p : ℕ) : WittVector p O ⧸ I) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem]
      exact hpI
    have kill : ∀ {S : Type u} [CommRing S] {n : ℕ} (C : StrictLogChart p n S) (f : S →+* WittVector p O ⧸ I), f C.monomial = 0 →
        ∀ c ∈ C.completionIdeal, f c = 0 := by
      intro S _ n C f hf c hc
      obtain ⟨c₁, c₂, rfl⟩ := Ideal.mem_span_pair.1 hc
      rw [map_add, map_mul, map_mul, map_natCast, hp0, hf]
      ring
    have φx : φ D'.C.monomial = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hxI'
    have ψx : ψ D'.C.monomial = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (by rw [DoubleChartLocalization.map_monomial_eq_boundaryMonomialAt, hϖ]; exact hϖI)
    have ψ₀x : ψ₀ D.C.monomial = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (by rw [DoubleChartLocalization.map_monomial_eq_boundaryMonomialAt]; exact hϖI)
    have hFF : D'.C.definingEquation p ∈ D'.C.completionIdeal := Ideal.sub_mem _ (Ideal.subset_span (Set.mem_insert _ _))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
    have hle : Ideal.span {D'.C.definingEquation p} ≤ D'.C.completionIdeal := (Ideal.span_singleton_le_iff_mem _).2 hFF
    let φ' := Ideal.Quotient.lift (Ideal.span {D'.C.definingEquation p}) φ fun a ha => kill _ φ φx a (hle ha)
    let ψ' := Ideal.Quotient.lift (Ideal.span {D'.C.definingEquation p}) ψ fun a ha => kill _ ψ ψx a (hle ha)
    have key : φ'.comp D'.ι = ψ'.comp D'.ι := by
      refine ringHom_ext_adjoinInverse AA g' hg' D'.R hR' _ _ fun x hx => ?_
      obtain ⟨b, hbb⟩ := Ideal.Quotient.mk_surjective (eκ (Ideal.Quotient.mk _ (⟨x, hx⟩ : AA)))
      have m1 : (x : K) ∈ D.R := by
        rw [hR]
        exact TiltIntegrality.mem_adjoinInverse_of_mem _ _ hx
      have m2 : (b : Kb) ∈ D.Rb := by
        rw [hRb]
        exact TiltIntegrality.mem_adjoinInverse_of_mem _ _ b.2
      have m3 : (b : Kb) ∈ D'.Rb := by
        rw [hRb']
        exact TiltIntegrality.mem_adjoinInverse_of_mem _ _ b.2
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ι ⟨x, m1⟩)
      obtain ⟨sb, hsb⟩ := Ideal.Quotient.mk_surjective (D.ιb ⟨b, m2⟩)
      obtain ⟨s', hs'⟩ := Ideal.Quotient.mk_surjective (D'.ι x)
      obtain ⟨sb', hsb'⟩ := Ideal.Quotient.mk_surjective (D'.ιb ⟨b, m3⟩)
      have c1 := D.same1 _ _ s sb hs hsb (he1 ⟨x, hx⟩ b ⟨x, m1⟩ ⟨b, m2⟩ hbb.symm rfl rfl)
      have c2 := D'.same1 _ _ s' sb' hs' hsb' (he1' ⟨x, hx⟩ b x ⟨b, m3⟩ hbb.symm rfl rfl)
      have d1 := kill _ ψ₀ ψ₀x _ c1
      have d2 := kill _ ψ ψx _ c2
      rw [map_sub, sub_eq_zero] at d1 d2
      have d3 : ψ sb' = ψ₀ sb := by
        show Ideal.Quotient.mk I _ = Ideal.Quotient.mk I _
        rw [eq_of_isChartForm hτ hτ' ⟨b, m2⟩ ⟨b, m3⟩ rfl sb sb' hsb hsb']
      have d4 : φ s' = Ideal.Quotient.mk I (j s) :=
        Ideal.Quotient.eq.2 (hξI (sub_mem_span_untiltGenerator_of_isChartLift hj hj' ⟨x, m1⟩ x rfl s s' hs hs'))
      have d5 : Ideal.Quotient.mk I (j s) = ψ₀ s := Ideal.Quotient.eq.2 (hc.2.2 s)
      simp only [RingHom.comp_apply, ← hs']
      show φ s' = ψ s'
      rw [d4, d5, d1, d2, d3]
    intro s'
    obtain ⟨x, y, hxy⟩ := (D'.modπ 1).1 s'
    have e1 : Ideal.Quotient.mk _ s' = D'.ι x + Ideal.Quotient.mk _ (D'.C.monomial ^ 1 * y) := by
      rw [← hxy]
      ring
    have f1 := congrArg φ' e1
    have f2 := congrArg ψ' e1
    have k1 := RingHom.congr_fun key x
    simp only [RingHom.comp_apply] at k1
    rw [map_add] at f1 f2
    have g1 : φ' (Ideal.Quotient.mk _ (D'.C.monomial ^ 1 * y)) = 0 := by
      show φ _ = 0
      rw [pow_one, map_mul, φx, zero_mul]
    have g2 : ψ' (Ideal.Quotient.mk _ (D'.C.monomial ^ 1 * y)) = 0 := by
      show ψ _ = 0
      rw [pow_one, map_mul, ψx, zero_mul]
    rw [g1, k1] at f1
    rw [g2, ← f1] at f2
    exact Ideal.Quotient.eq.1 f2.symm

theorem corresponds_of_isDoubleChartOfTilt {D D' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K κ Kb} (hT : IsDoubleChartOfTilt AA AAb α X Xb eκ D)
    (hT' : IsDoubleChartOfTilt AA AAb α X Xb eκ D') (P : UntiltPoint V Λ K t) (τP : TiltPoint V κ Kb) (hc : D.Corresponds V P τP)
    (h1 : ∃ j, D'.IsChartLift V P j) (h2 : ∃ τ, D'.IsChartForm V τP τ) : D'.Corresponds V P τP := by
  obtain ⟨j, τ, hj, hτ, hc⟩ := hc
  obtain ⟨j', hj'⟩ := h1
  obtain ⟨τ', hτ'⟩ := h2
  exact ⟨j', τ', hj', hτ', corresponds_chart_of_isDoubleChartOfTilt AA AAb α X Xb eκ hT hT' hj hτ hc hj' hτ'⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
