import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LaurentMonomials
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LaurentMonomialCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']

theorem prod_pow_exponent_mem_pullToExtension {p : ℕ} (F₀ : EquivariantBoundaryVariety k K 0) (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p F₀.π F₀.X) {l : ℕ} {v : Fin l → K'}
    (hind : AlgebraicIndependent K v) (p₀ : Ideal c.A) [p₀.IsPrime] :
    algebraMap K K' (((∏ i, c.xA i ^ c.C.α i : c.A)) : K) ∈
      pullToExtension F₀.X F₀.π (localizationAt (polynomialChart c.A v) (adjoinPrime c.A hind p₀)) := by
  have hR₀ : localizationAt c.A p₀ ∈ spec c.A := ⟨p₀, inferInstance, rfl⟩
  apply subset_spanIn
  refine ⟨_, ⟨localizationAt c.A p₀, c.sub hR₀, comapBase_localizationAt_adjoinPrime_dominates c.A hind p₀, ?_⟩, rfl⟩
  rw [c.pi _ hR₀]
  exact subset_spanIn rfl

theorem exists_laurentMonomials_span_eq_localizationAt [IsNoetherianRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hP1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.LaurentMonomialUnits.DivisorOfMonomialEqUnitMulMonomial k) {p : ℕ}
    [Fact p.Prime] (F₀ : EquivariantBoundaryVariety k K 0) (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p F₀.π F₀.X) {l : ℕ} {v : Fin l → K'}
    (hind : AlgebraicIndependent K v) (hBc : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (polynomialChart c.A v)) (I : IdealSheaf k K')
    (hmono : ∀ R' ∈ prodAffineSpace F₀.X v, IsMonomialIdealAt (productBoundaryIdeal F₀.X F₀.π v) I R') (p₀ : Ideal c.A) [p₀.IsPrime]
    (hx0 : algebraMap K K' (((∏ i, c.xA i ^ c.C.α i : c.A)) : K) ≠ 0)
    (hxp : (∏ i, c.xA i ^ c.C.α i : c.A) ∈ p₀) :
    ∃ Γ : Finset K', (∀ γ ∈ Γ, γ ≠ 0 ∧ γ ∈ polynomialChart c.A v ∧ ∃ z, IsSupportedOnLogCoords c z ∧ γ = laurentMonomial c v z) ∧
      I (localizationAt (polynomialChart c.A v) (adjoinPrime c.A hind p₀)) = spanIn (localizationAt (polynomialChart c.A v) (adjoinPrime c.A hind p₀)) (Γ : Set K') := by
  classical
  set Rq := localizationAt (polynomialChart c.A v) (adjoinPrime c.A hind p₀) with hRqdef
  have hRq : Rq ∈ spec (polynomialChart c.A v) := localizationAt_adjoinPrime_mem_spec c.A hind p₀
  have hRqW : Rq ∈ prodAffineSpace F₀.X v := ⟨c.A, c.chart, c.sub, hRq⟩
  have hBR : polynomialChart c.A v ≤ Rq := le_of_mem_spec hB hRq
  have hnoeth : IsNoetherianRing Rq := (hB.pt ⟨_, hBc, hRq⟩).2.2.2.1
  have hM := hmono Rq hRqW
  obtain ⟨T, hTS, hTf, hTspan⟩ := hB.fin_span hnoeth (S := I Rq ∩ boundaryMonoid (productBoundaryIdeal F₀.X F₀.π v) Rq)
    (fun m hm => hm.2.1)
  have hxN : algebraMap K K' (((∏ i, c.xA i ^ c.C.α i : c.A)) : K) ∈ nonUnitsIn Rq :=
    ⟨hBR (algebraMap_mem_polynomialChart c.A v _), fun h => ((isUnitIn_localizationAt_adjoinPrime_algebraMap_iff c.A hind p₀ _).1 h) hxp⟩
  have hel : algebraMap K K' (((∏ i, c.xA i ^ c.C.α i : c.A)) : K) * ∏ j, v j ∈ productBoundaryIdeal F₀.X F₀.π v Rq :=
    subset_spanIn ⟨_, prod_pow_exponent_mem_pullToExtension F₀ c hind p₀, rfl⟩
  have hex : ∀ m ∈ hTf.toFinset, ∃ (a : Fin c.n → ℕ) (b : Fin l → ℕ) (u : K'), (∀ i, i ∉ c.C.xs → a i = 0) ∧
      IsUnitIn Rq u ∧ m = u * ((∏ i, (logCoordinate (K' := K') c i) ^ a i) * ∏ j, v j ^ b j) := by
    intro m hm
    rw [Set.Finite.mem_toFinset] at hm
    obtain ⟨-, hmR, hm0, hrad⟩ := hTS hm
    obtain ⟨hxR, N, hN⟩ := hrad hel
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hN
    have hdiv : (algebraMap K K' (((∏ i, c.xA i ^ c.C.α i : c.A)) : K) * ∏ j, v j) ^ N / m ∈ Rq := by
      rw [← hr, Subalgebra.smul_def, smul_eq_mul, mul_div_cancel_right₀ _ hm0]
      exact r.2
    obtain ⟨a, b, u, ha, hu, e⟩ := hP1 K K' p F₀.π F₀.X c l v hind hx0 Rq hRq hxN m hmR hm0 ⟨N, hdiv⟩
    exact ⟨a, b, u, ha, hu, by rw [e, mul_assoc]; rfl⟩
  choose! a b u ha hu he using hex
  let χ : K' → K' := fun m => (∏ i, (logCoordinate (K' := K') c i) ^ a m i) * ∏ j, v j ^ b m j
  refine ⟨hTf.toFinset.image χ, ?_, ?_⟩
  · intro γ hγ
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hγ
    have hm' := hm
    rw [Set.Finite.mem_toFinset] at hm'
    refine ⟨fun h0 => (hTS hm').2.2.1 (by rw [he m hm]; simp only [χ] at h0; rw [h0, mul_zero]),
      prod_pow_mul_prod_pow_mem_polynomialChart c v _ _, ⟨(fun i => (a m i : ℤ), fun j => (b m j : ℤ)), fun i hi => ?_, prod_pow_mul_prod_pow_eq_laurentMonomial c v _ _⟩⟩
    show ((a m i : ℕ) : ℤ) = 0
    rw [ha m hm i hi]
    rfl
  · rw [hM, ← hTspan]
    have := spanIn_eq_spanIn_image_of_eq_unit_mul (R := Rq) (T := T) χ (fun m => if m ∈ T then u m else 1)
      (fun m _ => hBR (prod_pow_mul_prod_pow_mem_polynomialChart c v _ _))
      (fun m hm => by
        have hm' : m ∈ hTf.toFinset := (Set.Finite.mem_toFinset hTf).2 hm
        rw [if_pos hm]
        exact ⟨hu m hm', he m hm'⟩)
    rw [this, Finset.coe_image, Set.Finite.coe_toFinset]

theorem isUnitIn_of_isUnitIn_prod (A : Subalgebra k K) {R : Subalgebra k K'}
    (hR : ∀ a : A, algebraMap K K' (a : K) ∈ R) {ι : Type*} [DecidableEq ι] (s : Finset ι) (g : ι → A)
    {i : ι} (hi : i ∈ s) (h : IsUnitIn R (algebraMap K K' (((∏ x ∈ s, g x : A)) : K))) :
    IsUnitIn R (algebraMap K K' ((g i : A) : K)) := by
  rw [← Finset.mul_prod_erase s g hi, MulMemClass.coe_mul, map_mul] at h
  exact isUnitIn_left_of_isUnitIn_mul (hR _) (hR _) h

theorem exists_laurentMonomials_span_eq_on_away [IsNoetherianRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hG : GradingProperties k) (hP1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.LaurentMonomialUnits.DivisorOfMonomialEqUnitMulMonomial k)
    {p : ℕ} [Fact p.Prime] (F₀ : EquivariantBoundaryVariety k K 0) (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p F₀.π F₀.X) {l : ℕ} {v : Fin l → K'}
    (hind : AlgebraicIndependent K v)
    (hBc : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (polynomialChart c.A v)) (G : TorusGrading k K' l) (hK : ∀ f : K, algebraMap K K' f ∈ G.pc 0)
    (hv : ∀ i, v i ∈ G.pc (Pi.single i 1)) (I : IdealSheaf k K') (hIinv : G.IsHomogeneousIdeal (prodAffineSpace F₀.X v) I)
    (hmono : ∀ R' ∈ prodAffineSpace F₀.X v, IsMonomialIdealAt (productBoundaryIdeal F₀.X F₀.π v) I R') (p₀ : Ideal c.A) [p₀.IsPrime]
    (hx0 : algebraMap K K' (((∏ i, c.xA i ^ c.C.α i : c.A)) : K) ≠ 0)
    (hxp : (∏ i, c.xA i ^ c.C.α i : c.A) ∈ p₀) :
    ∃ (Γ : Finset K') (f : c.A), f ∉ p₀ ∧ (∀ γ ∈ Γ, γ ≠ 0 ∧ γ ∈ polynomialChart c.A v ∧ ∃ z, IsSupportedOnLogCoords c z ∧ γ = laurentMonomial c v z) ∧
      ∀ R ∈ spec (polynomialChart c.A v), IsUnitIn R (algebraMap K K' (f : K)) → I R = spanIn R (Γ : Set K') := by
  classical
  obtain ⟨Γ, hΓ, hQ⟩ := exists_laurentMonomials_span_eq_localizationAt hB hP1 F₀ c hind hBc I hmono p₀ hx0 hxp
  set Rq := localizationAt (polynomialChart c.A v) (adjoinPrime c.A hind p₀) with hRqdef
  have hRq : Rq ∈ spec (polynomialChart c.A v) := localizationAt_adjoinPrime_mem_spec c.A hind p₀
  have hBinv := polynomialChart_isHomogeneous hG c.A v G hK hv
  obtain ⟨S, hSB, hShom, hSI⟩ := hIinv (polynomialChart c.A v) hBc hBinv (fun R hR => ⟨c.A, c.chart, c.sub, hR⟩)
  obtain ⟨S', hS'S, hS'f, hS'span⟩ := hB.fin_span (hB.chart hBc).1 hSB
  have hIS' : ∀ R ∈ spec (polynomialChart c.A v), I R = spanIn R S' := fun R hR => by
    rw [hSI R hR]
    exact spanIn_eq_of_le_of_spanIn_eq (le_of_mem_spec hB hR) hS'span.symm
  have hHomΓ : ∀ γ ∈ (Γ : Set K'), IsHomogeneous G γ := fun γ hγ => by
    obtain ⟨-, -, z, -, rfl⟩ := hΓ γ hγ
    exact isHomogeneous_laurentMonomial c v G hK hv z
  have hHomS : ∀ s ∈ S', IsHomogeneous G s := fun s hs => hShom s (hS'S hs)
  have hden : ∀ {T T' : Set K'}, (∀ f ∈ T, IsHomogeneous G f) → ∀ x, IsHomogeneous G x → x ∈ spanIn Rq T →
      ∃ a : c.A, a ∉ p₀ ∧ algebraMap K K' (a : K) * x ∈ spanIn (polynomialChart c.A v) T := by
    intro T _ hT x hx hmem
    obtain ⟨h, hhB, hhom, hhU, hh⟩ := hG.denom hBinv hRq hT hx hmem
    obtain ⟨d, hd⟩ := hhom
    obtain ⟨a, ha, hap⟩ := exists_eq_algebraMap_of_mem_piece_of_notMem_adjoinPrime c.A hind p₀ hG G hK hv ⟨h, hhB⟩ hd ((isUnitIn_localizationAt_adjoinPrime_iff c.A hind p₀ ⟨h, hhB⟩).1 hhU)
    exact ⟨a, hap, by rw [← ha]; exact hh⟩
  have hdγ : ∀ γ ∈ Γ, ∃ a : c.A, a ∉ p₀ ∧ algebraMap K K' (a : K) * γ ∈ spanIn (polynomialChart c.A v) S' := by
    intro γ hγ
    have hmem : γ ∈ spanIn Rq S' := by
      rw [← hIS' Rq hRq, hQ]
      exact subset_spanIn hγ
    exact hden (T' := ∅) hHomS γ (hHomΓ γ hγ) hmem
  have hds : ∀ s ∈ hS'f.toFinset, ∃ a : c.A, a ∉ p₀ ∧ algebraMap K K' (a : K) * s ∈ spanIn (polynomialChart c.A v) Γ := by
    intro s hs
    rw [Set.Finite.mem_toFinset] at hs
    have hmem : s ∈ spanIn Rq (Γ : Set K') := by
      rw [← hQ, hIS' Rq hRq]
      exact subset_spanIn hs
    exact hden (T' := ∅) hHomΓ s (hHomS s hs) hmem
  choose! aγ haγp haγ using hdγ
  choose! as hasp has using hds
  refine ⟨Γ, (∏ γ ∈ Γ, aγ γ) * ∏ s ∈ hS'f.toFinset, as s, ?_, hΓ, ?_⟩
  · intro hm
    rcases Ideal.IsPrime.mem_or_mem inferInstance hm with h | h
    · obtain ⟨γ, hγ, h'⟩ := Ideal.IsPrime.prod_mem_iff.1 h
      exact haγp γ hγ h'
    · obtain ⟨s, hs, h'⟩ := Ideal.IsPrime.prod_mem_iff.1 h
      exact hasp s hs h'
  · intro R hR hfU
    have hBR := le_of_mem_spec hB hR
    have hAR : ∀ a : c.A, algebraMap K K' (a : K) ∈ R := fun a => hBR (algebraMap_mem_polynomialChart c.A v a)
    rw [MulMemClass.coe_mul, map_mul] at hfU
    have hU1 := isUnitIn_left_of_isUnitIn_mul (hAR _) (hAR _) hfU
    have hU2 := isUnitIn_left_of_isUnitIn_mul (hAR _) (hAR _) (by rw [mul_comm] at hfU; exact hfU)
    rw [hIS' R hR]
    apply spanIn_eq_of_isUnitIn_mul_mem
    · intro s hs
      have hs' : s ∈ hS'f.toFinset := (Set.Finite.mem_toFinset hS'f).2 hs
      exact ⟨_, isUnitIn_of_isUnitIn_prod c.A hAR _ as hs' hU2, spanIn_subset_spanIn_of_le hBR _ (has s hs')⟩
    · intro γ hγ
      exact ⟨_, isUnitIn_of_isUnitIn_prod c.A hAR _ aγ hγ hU1, spanIn_subset_spanIn_of_le hBR _ (haγ γ hγ)⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LaurentMonomialCharts
