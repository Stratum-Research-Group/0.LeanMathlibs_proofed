import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.MonomialDivisorCondition
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.PolynomialChartAdjoin
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.AdjoinedPrime
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.LaurentMonomialGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.LaurentMonomialSpans
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.LaurentMonomialSpansSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.LaurentMonomialsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.PolynomialChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.LaurentMonomialGeneratorsSupplement
open scoped BigOperators
section
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']

variable {p : ℕ} {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.prod_chartCoord_pow_mul_prod_pow_mem_polynomialChart (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) {l : ℕ} (v : Fin l → K') (a : Fin c.n → ℕ) (b : Fin l → ℕ) :
    (∏ i, (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.chartCoord (K' := K') c i) ^ a i) * ∏ j, v j ^ b j ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart.polynomialChart c.A v :=
  mul_mem (prod_mem fun i _ => pow_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.algebraMap_mem_polynomialChart c.A v (c.σ (c.C.coord i))) _)
    (prod_mem fun j _ => pow_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.var_mem_polynomialChart c.A v j) _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.algebraMap_presentation_prod_pow_mem_polynomialChart (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) {l : ℕ} (v : Fin l → K') :
    algebraMap K K' ((c.σ (∏ i, c.C.coord i ^ c.C.α i) : c.A) : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart.polynomialChart c.A v := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.algebraMap_mem_polynomialChart c.A v _

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.algebraMap_presentation_prod_pow_mem_pullToExtension {p : ℕ} (F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0) (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p F₀.π F₀.X) {l : ℕ} {v : Fin l → K'}
    (hind : AlgebraicIndependent K v) (p₀ : Ideal c.A) [p₀.IsPrime] :
    algebraMap K K' ((c.σ (∏ i, c.C.coord i ^ c.C.α i) : c.A) : K) ∈
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullToExtension F₀.X F₀.π (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart.polynomialChart c.A v) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.adjoinPrime c.A hind p₀)) := by
  have hR₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt c.A p₀ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c.A := ⟨p₀, inferInstance, rfl⟩
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.subset_spanIn
  refine ⟨_, ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt c.A p₀, c.sub hR₀, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.comapBase_localizationAt_adjoinPrime_dominates c.A hind p₀, ?_⟩, rfl⟩
  rw [c.pi _ hR₀]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.subset_spanIn rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.exists_laurentMonomial_generators_at_adjoinPrime (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hP1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.DivisorOfMonomialEqUnitMulMonomial k) {p : ℕ} [Fact p.Prime] (F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0)
    (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p F₀.π F₀.X) {l : ℕ} {v : Fin l → K'}
    (hind : AlgebraicIndependent K v) (hBc : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart.polynomialChart c.A v)) (I : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K')
    (hmono : ∀ R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.prodAffineSpace F₀.X v, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMonomialIdealAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.productBoundaryIdeal F₀.X F₀.π v) I R') (p₀ : Ideal c.A) [p₀.IsPrime]
    (hx0 : algebraMap K K' ((c.σ (∏ i, c.C.coord i ^ c.C.α i) : c.A) : K) ≠ 0)
    (hxp : c.σ (∏ i, c.C.coord i ^ c.C.α i) ∈ p₀) :
    ∃ Γ : Finset K', (∀ γ ∈ Γ, γ ≠ 0 ∧ γ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart.polynomialChart c.A v ∧ ∃ z, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.IsSupportedOnLogCoords c z ∧ γ = _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.laurentMonomial c v z) ∧
      I (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart.polynomialChart c.A v) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.adjoinPrime c.A hind p₀)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart.polynomialChart c.A v) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.adjoinPrime c.A hind p₀)) (Γ : Set K') := by
  classical
  set Rq := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart.polynomialChart c.A v) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.adjoinPrime c.A hind p₀) with hRqdef
  have hRq : Rq ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart.polynomialChart c.A v) := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.localizationAt_adjoinPrime_mem_spec c.A hind p₀
  have hRqW : Rq ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.prodAffineSpace F₀.X v := ⟨c.A, c.chart, c.sub, hRq⟩
  have hBR : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart.polynomialChart c.A v ≤ Rq := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.le_of_mem_spec hB hRq
  have hnoeth : IsNoetherianRing Rq := (hB.pt ⟨_, hBc, hRq⟩).2.2.2.1
  have hM := hmono Rq hRqW
  obtain ⟨T, hTS, hTf, hTspan⟩ := hB.fin_span hnoeth (S := I Rq ∩ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.boundaryMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.productBoundaryIdeal F₀.X F₀.π v) Rq)
    (fun m hm => hm.2.1)
  have hxN : algebraMap K K' ((c.σ (∏ i, c.C.coord i ^ c.C.α i) : c.A) : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn Rq :=
    ⟨hBR (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.algebraMap_presentation_prod_pow_mem_polynomialChart c v), fun h => ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.isUnitIn_localizationAt_adjoinPrime_algebraMap_iff c.A hind p₀ _).1 h) hxp⟩
  have hel : algebraMap K K' ((c.σ (∏ i, c.C.coord i ^ c.C.α i) : c.A) : K) * ∏ j, v j ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.productBoundaryIdeal F₀.X F₀.π v Rq :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.subset_spanIn ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.algebraMap_presentation_prod_pow_mem_pullToExtension F₀ c hind p₀, rfl⟩
  have hex : ∀ m ∈ hTf.toFinset, ∃ (a : Fin c.n → ℕ) (b : Fin l → ℕ) (u : K'), (∀ i, i ∉ c.C.xs → a i = 0) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn Rq u ∧ m = u * ((∏ i, (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.chartCoord (K' := K') c i) ^ a i) * ∏ j, v j ^ b j) := by
    intro m hm
    rw [Set.Finite.mem_toFinset] at hm
    obtain ⟨-, hmR, hm0, hrad⟩ := hTS hm
    obtain ⟨hxR, N, hN⟩ := hrad hel
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hN
    have hdiv : (algebraMap K K' ((c.σ (∏ i, c.C.coord i ^ c.C.α i) : c.A) : K) * ∏ j, v j) ^ N / m ∈ Rq := by
      rw [← hr, Subalgebra.smul_def, smul_eq_mul, mul_div_cancel_right₀ _ hm0]; exact r.2
    obtain ⟨a, b, u, ha, hu, e⟩ := hP1 K K' p F₀.π F₀.X c l v hind hx0 Rq hRq hxN m hmR hm0 ⟨N, hdiv⟩
    exact ⟨a, b, u, ha, hu, by rw [e, mul_assoc]; rfl⟩
  choose! a b u ha hu he using hex
  let χ : K' → K' := fun m => (∏ i, (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.chartCoord (K' := K') c i) ^ a m i) * ∏ j, v j ^ b m j
  refine ⟨hTf.toFinset.image χ, ?_, ?_⟩
  · intro γ hγ
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hγ
    have hm' := hm
    rw [Set.Finite.mem_toFinset] at hm'
    refine ⟨fun h0 => (hTS hm').2.2.1 (by rw [he m hm]; simp only [χ] at h0; rw [h0, mul_zero]),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.prod_chartCoord_pow_mul_prod_pow_mem_polynomialChart c v _ _, ⟨(fun i => (a m i : ℤ), fun j => (b m j : ℤ)), fun i hi => ?_, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.prod_chartCoord_pow_mul_prod_pow_eq_laurentMonomial c v _ _⟩⟩
    show ((a m i : ℕ) : ℤ) = 0; rw [ha m hm i hi]; rfl
  · rw [hM, ← hTspan]
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.spanIn_eq_spanIn_image_of_eq_unit_mul (R := Rq) (T := T) χ (fun m => if m ∈ T then u m else 1)
      (fun m _ => hBR (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.prod_chartCoord_pow_mul_prod_pow_mem_polynomialChart c v _ _))
      (fun m hm => by
        have hm' : m ∈ hTf.toFinset := (Set.Finite.mem_toFinset hTf).2 hm
        rw [if_pos hm]; exact ⟨hu m hm', he m hm'⟩)
    rw [this, Finset.coe_image, Set.Finite.coe_toFinset]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.isUnitIn_algebraMap_of_isUnitIn_prod {p : ℕ} {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) {R : Subalgebra k K'}
    (hR : ∀ a : c.A, algebraMap K K' (a : K) ∈ R) {ι : Type*} [DecidableEq ι] (s : Finset ι) (g : ι → c.A)
    {i : ι} (hi : i ∈ s) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (algebraMap K K' (((∏ x ∈ s, g x : c.A)) : K))) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (algebraMap K K' ((g i : c.A) : K)) := by
  rw [← Finset.mul_prod_erase s g hi, MulMemClass.coe_mul, map_mul] at h
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.isUnitIn_left_of_isUnitIn_mul (hR _) (hR _) h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.exists_laurentMonomial_generators_on_basicOpen (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.GradingProperties k) (hP1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.DivisorOfMonomialEqUnitMulMonomial k) {p : ℕ} [Fact p.Prime]
    (F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0) (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p F₀.π F₀.X) {l : ℕ} {v : Fin l → K'} (hind : AlgebraicIndependent K v)
    (hBc : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart.polynomialChart c.A v)) (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusGrading k K' l) (hK : ∀ f : K, algebraMap K K' f ∈ G.pc 0)
    (hv : ∀ i, v i ∈ G.pc (Pi.single i 1)) (I : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K') (hIinv : G.IsHomogeneousIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.prodAffineSpace F₀.X v) I)
    (hmono : ∀ R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.prodAffineSpace F₀.X v, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMonomialIdealAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.productBoundaryIdeal F₀.X F₀.π v) I R') (p₀ : Ideal c.A) [p₀.IsPrime]
    (hx0 : algebraMap K K' ((c.σ (∏ i, c.C.coord i ^ c.C.α i) : c.A) : K) ≠ 0)
    (hxp : c.σ (∏ i, c.C.coord i ^ c.C.α i) ∈ p₀) :
    ∃ (Γ : Finset K') (f : c.A), f ∉ p₀ ∧ (∀ γ ∈ Γ, γ ≠ 0 ∧ γ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart.polynomialChart c.A v ∧ ∃ z, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.IsSupportedOnLogCoords c z ∧ γ = _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.laurentMonomial c v z) ∧
      ∀ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart.polynomialChart c.A v), _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (algebraMap K K' (f : K)) → I R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R (Γ : Set K') := by
  classical
  obtain ⟨Γ, hΓ, hQ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.exists_laurentMonomial_generators_at_adjoinPrime hB hP1 F₀ c hind hBc I hmono p₀ hx0 hxp
  set Rq := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart.polynomialChart c.A v) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.adjoinPrime c.A hind p₀) with hRqdef
  have hRq : Rq ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart.polynomialChart c.A v) := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.localizationAt_adjoinPrime_mem_spec c.A hind p₀
  have hBinv := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.polynomialChart_isHomogeneous hG c.A v G hK hv
  obtain ⟨S, hSB, hShom, hSI⟩ := hIinv (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart.polynomialChart c.A v) hBc hBinv (fun R hR => ⟨c.A, c.chart, c.sub, hR⟩)
  obtain ⟨S', hS'S, hS'f, hS'span⟩ := hB.fin_span (hB.chart hBc).1 hSB
  have hIS' : ∀ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart.polynomialChart c.A v), I R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R S' := fun R hR => by
    rw [hSI R hR]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.spanIn_eq_of_le_of_spanIn_eq (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.le_of_mem_spec hB hR) hS'span.symm
  have hHomΓ : ∀ γ ∈ (Γ : Set K'), _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsHomogeneous G γ := fun γ hγ => by
    obtain ⟨-, -, z, -, rfl⟩ := hΓ γ hγ; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.isHomogeneous_laurentMonomial c v G hK hv z
  have hHomS : ∀ s ∈ S', _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsHomogeneous G s := fun s hs => hShom s (hS'S hs)
  have hden : ∀ {T T' : Set K'}, (∀ f ∈ T, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsHomogeneous G f) → ∀ x, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsHomogeneous G x → x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn Rq T →
      ∃ a : c.A, a ∉ p₀ ∧ algebraMap K K' (a : K) * x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart.polynomialChart c.A v) T := by
    intro T _ hT x hx hmem
    obtain ⟨h, hhB, hhom, hhU, hh⟩ := hG.denom hBinv hRq hT hx hmem
    obtain ⟨d, hd⟩ := hhom
    obtain ⟨a, ha, hap⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.exists_eq_algebraMap_of_mem_piece_of_notMem_adjoinPrime c.A hind p₀ hG G hK hv ⟨h, hhB⟩ hd ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.isUnitIn_localizationAt_adjoinPrime_iff c.A hind p₀ ⟨h, hhB⟩).1 hhU)
    exact ⟨a, hap, by rw [← ha]; exact hh⟩
  have hdγ : ∀ γ ∈ Γ, ∃ a : c.A, a ∉ p₀ ∧ algebraMap K K' (a : K) * γ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart.polynomialChart c.A v) S' := by
    intro γ hγ
    have hmem : γ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn Rq S' := by rw [← hIS' Rq hRq, hQ]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.subset_spanIn hγ
    exact hden (T' := ∅) hHomS γ (hHomΓ γ hγ) hmem
  have hds : ∀ s ∈ hS'f.toFinset, ∃ a : c.A, a ∉ p₀ ∧ algebraMap K K' (a : K) * s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart.polynomialChart c.A v) Γ := by
    intro s hs
    rw [Set.Finite.mem_toFinset] at hs
    have hmem : s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn Rq (Γ : Set K') := by rw [← hQ, hIS' Rq hRq]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.subset_spanIn hs
    exact hden (T' := ∅) hHomΓ s (hHomS s hs) hmem
  choose! aγ haγp haγ using hdγ
  choose! as hasp has using hds
  refine ⟨Γ, (∏ γ ∈ Γ, aγ γ) * ∏ s ∈ hS'f.toFinset, as s, ?_, hΓ, ?_⟩
  · intro hm
    rcases Ideal.IsPrime.mem_or_mem inferInstance hm with h | h
    · obtain ⟨γ, hγ, h'⟩ := Ideal.IsPrime.prod_mem_iff.1 h; exact haγp γ hγ h'
    · obtain ⟨s, hs, h'⟩ := Ideal.IsPrime.prod_mem_iff.1 h; exact hasp s hs h'
  · intro R hR hfU
    have hBR := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.le_of_mem_spec hB hR
    have hAR : ∀ a : c.A, algebraMap K K' (a : K) ∈ R := fun a => hBR (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.algebraMap_mem_polynomialChart c.A v a)
    rw [MulMemClass.coe_mul, map_mul] at hfU
    have hU1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.isUnitIn_left_of_isUnitIn_mul (hAR _) (hAR _) hfU
    have hU2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.isUnitIn_left_of_isUnitIn_mul (hAR _) (hAR _) (by rw [mul_comm] at hfU; exact hfU)
    rw [hIS' R hR]
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.spanIn_eq_of_isUnitIn_mul_mem
    · intro s hs
      have hs' : s ∈ hS'f.toFinset := (Set.Finite.mem_toFinset hS'f).2 hs
      exact ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.isUnitIn_algebraMap_of_isUnitIn_prod c hAR _ as hs' hU2, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.spanIn_subset_spanIn_of_le hBR _ (has s hs')⟩
    · intro γ hγ
      exact ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.isUnitIn_algebraMap_of_isUnitIn_prod c hAR _ aγ hγ hU1, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.spanIn_subset_spanIn_of_le hBR _ (haγ γ hγ)⟩

end
end

end Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.LaurentMonomialGeneratorsSupplement
