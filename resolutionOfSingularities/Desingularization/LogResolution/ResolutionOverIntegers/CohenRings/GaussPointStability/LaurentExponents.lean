import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LaurentMonomialPieces
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SaturatedMonomialAlgebra
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableNormOnToricChart
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase toricChart)
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.AwayToricChart (laurentMonomial)
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SaturatedMonomialChart (saturation isIntegral_of_le laurentMonomial_zero sum_eq_sum_filter_degree_eq)
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem coordinate_ne_zero {p : ℕ} (F₀ : EquivariantBoundaryVariety k K 0) (c : ZariskiChart p F₀.π F₀.X) {i : Fin c.n} (hi : i ∈ c.C.xs) :
    ((c.xA i : c.A) : K) ≠ 0 := by
  obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hS⟩ := F₀.idl c.A c.chart c.sub
  have hR : localizationAt c.A ⊥ ∈ spec c.A := ⟨⊥, Ideal.isPrime_bot, rfl⟩
  have h1 := hS _ hR
  rw [c.pi _ hR] at h1
  have hf : f ∈ spanIn (localizationAt c.A ⊥) S := Submodule.subset_span hfS
  rw [← h1] at hf
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hf
  intro h0
  apply hf0
  rw [← ha]
  have hz : ((∏ j, c.xA j ^ c.C.α j : c.A) : K) = 0 := by
    rw [SubmonoidClass.coe_finsetProd]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [SubmonoidClass.coe_pow, h0]
    exact zero_pow (by have := c.C.α_pos i hi; omega)
  rw [Subalgebra.smul_def, smul_eq_mul, hz, mul_zero]

open Classical in
noncomputable def laurentExponents {p : ℕ} {π : IdealSheaf k K} {U : PointSpace k K} (c : ZariskiChart p π U) {l : ℕ} (v : Fin l → K')
    (χ : K') : (Fin c.n → ℤ) × (Fin l → ℤ) :=
  if h : IsLaurentMonomial c v χ then (Classical.choose h, Classical.choose (Classical.choose_spec h)) else 0

theorem laurentExponents_spec {p : ℕ} {π : IdealSheaf k K} {U : PointSpace k K} {c : ZariskiChart p π U} {l : ℕ} {v : Fin l → K'} {χ : K'}
    (h : IsLaurentMonomial c v χ) : SupportedOnLogCoordinates c (laurentExponents c v χ) ∧ χ = laurentMonomial c v (laurentExponents c v χ) := by
  classical
  unfold laurentExponents
  rw [dif_pos h]
  exact Classical.choose_spec (Classical.choose_spec h)

theorem laurentMonomial_single {p : ℕ} {π : IdealSheaf k K} {U : PointSpace k K} (c : ZariskiChart p π U) {l : ℕ} (v : Fin l → K') (i : Fin c.n) :
    laurentMonomial c v ((Pi.single i 1 : Fin c.n → ℤ), (0 : Fin l → ℤ)) = algebraMap K K' ((c.xA i : c.A) : K) := by
  classical
  unfold laurentMonomial
  dsimp only
  rw [Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SaturatedMonomialChart.laurentMonomial_zero, mul_one]
  unfold coordinateMonomial
  rw [Finset.prod_eq_single i (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zpow_zero])
    (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, zpow_one]
end

variable (k : Type u) [CommRing k]

theorem homogeneousEqSumLaurentMonomials_of_integrallyClosed (hMonomialChartIntegrallyClosed : MonomialChartIntegrallyClosed k) : HomogeneousEqSumLaurentMonomials k := by
  intro K K' _ _ _ _ _ _ _ _ p F₀ l X' hp hsnc c E hE hT f d hf hfd
  classical
  have hv0 : ∀ j, X'.v j ≠ 0 := fun j => X'.indep.ne_zero j
  have hx0 : ∀ i ∈ c.C.xs, algebraMap K K' ((c.xA i : c.A) : K) ≠ 0 :=
    fun i hi => (map_ne_zero _).2 (coordinate_ne_zero F₀ c hi)
  let G0 : Finset ((Fin c.n → ℤ) × (Fin l → ℤ)) := E.image (laurentExponents c X'.v) ∪
    c.C.xs.image (fun i => ((Pi.single i 1 : Fin c.n → ℤ), (0 : Fin l → ℤ)))
  let M0 : AddSubmonoid ((Fin c.n → ℤ) × (Fin l → ℤ)) := AddSubmonoid.closure (G0 : Set _)
  have hG0 : ∀ q ∈ G0, SupportedOnLogCoordinates c q := by
    intro q hq
    rcases Finset.mem_union.1 hq with h | h
    · obtain ⟨χ, hχ, rfl⟩ := Finset.mem_image.1 h
      exact (laurentExponents_spec (hE χ hχ)).1
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
      intro i' hi'
      exact Pi.single_eq_of_ne (fun (e : i' = i) => hi' (e ▸ hi)) 1
  have hM : ∀ q ∈ M0, SupportedOnLogCoordinates c q := by
    intro q hq
    induction hq using AddSubmonoid.closure_induction with
    | mem x hx => exact hG0 x hx
    | zero => intro i _; rfl
    | add x y _ _ hx hy => exact supportedOnLogCoordinates_add hx hy
  have hFG : M0.FG := (AddSubmonoid.fg_iff _).2 ⟨↑G0, rfl, G0.finite_toSet⟩
  have hunit : ∀ i ∈ c.C.xs, ((Pi.single i 1 : Fin c.n → ℤ), (0 : Fin l → ℤ)) ∈ M0 := fun i hi =>
    AddSubmonoid.subset_closure (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))
  set AE := Algebra.adjoin k (((mapToExtensionField (K' := K') c.A : Subalgebra k K') : Set K') ∪ (E : Set K')) with hAE
  have hAEB : AE ≤ saturatedMonomialAlgebra c X'.v M0 := by
    rw [hAE, Algebra.adjoin_le_iff]
    rintro g (hg | hg)
    · exact Algebra.subset_adjoin (Or.inl hg)
    · exact Algebra.subset_adjoin (Or.inr ⟨laurentExponents c X'.v g, mem_saturation_of_mem (AddSubmonoid.subset_closure
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hg))), (laurentExponents_spec (hE g hg)).2⟩)
  have hToricLeSaturated : toricChart c.A (E : Set K') ≤ saturatedMonomialAlgebra c X'.v M0 := by
    show Algebra.adjoin k {x | IsIntegral AE x} ≤ _
    rw [Algebra.adjoin_le_iff]
    intro x hx
    exact hMonomialChartIntegrallyClosed K K' p F₀ l X'.v hp hsnc X'.indep X'.gen c M0 hFG hM hunit x (isIntegral_of_le hAEB hx)
  have hM0AE : ∀ q ∈ M0, laurentMonomial c X'.v q ∈ AE := by
    intro q hq
    induction hq using AddSubmonoid.closure_induction with
    | mem x hx =>
      rcases Finset.mem_union.1 hx with h | h
      · obtain ⟨χ, hχ, rfl⟩ := Finset.mem_image.1 h
        rw [← (laurentExponents_spec (hE χ hχ)).2]
        exact Algebra.subset_adjoin (Or.inr hχ)
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
        rw [laurentMonomial_single]
        exact Algebra.subset_adjoin (Or.inl ⟨_, (c.xA i).2, rfl⟩)
    | zero => rw [laurentMonomial_zero]; exact AE.one_mem
    | add x y hx' hy' hx hy => rw [laurentMonomial_add hx0 hv0 (hM x hx') (hM y hy')]; exact AE.mul_mem hx hy
  have hsatT : ∀ q ∈ saturation M0, laurentMonomial c X'.v q ∈ toricChart c.A (E : Set K') := by
    rintro q ⟨m, hm, hmq⟩
    show laurentMonomial c X'.v q ∈ Algebra.adjoin k {x | IsIntegral AE x}
    apply Algebra.subset_adjoin
    refine IsIntegral.of_pow hm ?_
    rw [← laurentMonomial_nsmul hx0 hv0 (supportedOnLogCoordinates_of_mem_saturation hM ⟨m, hm, hmq⟩) m]
    exact (isIntegral_algebraMap : IsIntegral AE (algebraMap AE K' ⟨_, hM0AE _ hmq⟩))
  obtain ⟨r, s, q, hq, hfs⟩ := exists_sum_eq_of_mem_saturatedMonomialAlgebra hx0 hv0 hM (hToricLeSaturated hf)
  have hdeg := sum_eq_sum_filter_degree_eq X'.F.G (fun m => chartElement (K' := K') c (s m) * laurentMonomial c X'.v (q m)) (fun m => (q m).2)
    (fun m => chartElement_mul_laurentMonomial_mem_piece X' c (s m) (q m)) d (hfs ▸ hfd)
  set I := Finset.univ.filter (fun m => (q m).2 = d) with hI
  have hqd : ∀ m : Fin I.card, (q (I.equivFin.symm m).1).2 = d := fun m =>
    (Finset.mem_filter.1 (I.equivFin.symm m).2).2
  refine ⟨I.card, fun m => s (I.equivFin.symm m).1, fun m => (q (I.equivFin.symm m).1).1,
    fun m i hi => supportedOnLogCoordinates_of_mem_saturation hM (hq _) i hi, fun m => ?_, ?_⟩
  · have h := hsatT _ (hq (I.equivFin.symm m).1)
    unfold laurentMonomial at h
    rw [hqd m] at h
    exact h
  · rw [hfs, hdeg, ← Finset.sum_coe_sort I]
    refine (Fintype.sum_equiv I.equivFin.symm _ _ fun m => ?_).symm
    unfold laurentMonomial
    rw [hqd m, mul_assoc]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SaturatedMonomialAlgebra
