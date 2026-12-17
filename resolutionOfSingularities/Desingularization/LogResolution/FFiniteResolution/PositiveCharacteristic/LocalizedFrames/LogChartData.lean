import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeChartRadical
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.TorusLocalization
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeWeightIdealMonomial
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePointGoodOfGood
universe u
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

structure LogChartData (i : K →ₐ[k] K') (v : Fin 1 → K') (hv0 : ∀ b, v b ≠ 0) (Nf : Fin 1 → ℕ) (g : K)
    (y : Subalgebra k K) (y' : Subalgebra k K') where
  A1 : Subalgebra k K
  r : ℕ
  c : ℕ
  d : ℕ
  e : Fin r → Kˣ
  Q : AddSubmonoid (Fin r → ℤ)
  a : Fin r → ℤ
  yy : Fin c → K
  W : Fin d → K
  a₀ : Fin r → ℤ
  hyA1 : y ∈ spec A1
  hLC : IsLogChart (fun S => spanIn S {i g}) (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePointGoodOfGood.cubeChart i A1 e v hv0 Q a Nf) (appendUnits i e v hv0) (cubeChartMonoid Q a Nf) (i ∘ yy) (i ∘ W)
    (Fin.append a₀ 1)
  hy' : y' ∈ spec (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePointGoodOfGood.cubeChart i A1 e v hv0 Q a Nf)

theorem nonempty_logChartData [Desingularization.LogResolution.FFiniteCharPos k] (hB : SubalgebraSpecProperties k) (hGC : LogChartOnBasicOpen k) (hCS : LogChartSaturatedBaseChange k) (hMonomialDivEqUnitMulMonomial : MonomialDivisorEqUnitMulMonomial k)
    (i : K →ₐ[k] K') (v : Fin 1 → K') (Nf : Fin 1 → ℕ) (hv : AlgebraicIndependent i.fieldRange v)
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) (hv0 : ∀ b, v b ≠ 0)
    (y : Subalgebra k K) (π : IdealSheaf k K) (g : K) (hRpt : IsPoint y) (hgR : g ∈ y) (hg0 : g ≠ 0)
    (hπR : π y = spanIn y {g}) (hgood : IsLogRegular π y) (y' : Subalgebra k K') (hR' : y' ∈ spec (cubeChartOfGenerator i y g v Nf))
    (hdom : Dominates y' (y.map i)) : Nonempty (LogChartData i v hv0 Nf g y y') := by
  obtain ⟨C⟩ := hgood
  let π₀ : IdealSheaf k K := fun S => spanIn S {g}
  let C₀ : LogCoordinates y (π₀ y) := logCoordOfRadEq C (by rw [hπR])
  have hgMono : g ∈ monomials π₀ y := by
    refine ⟨hgR, hg0, fun x hx => ⟨spanIn_subset y (Set.singleton_subset_iff.2 hgR) hx, 1, ?_⟩⟩
    rw [pow_one]; exact hx
  obtain ⟨a, haQ, hu⟩ := hMonomialDivEqUnitMulMonomial K π₀ y hRpt C₀ g hgMono
  set u := g / laurentMonomial C₀.e a with hudef
  have hgu : g = u * laurentMonomial C₀.e a := by rw [hudef, div_mul_cancel₀ _ (laurentMonomial_ne_zero _ _)]
  obtain ⟨A, hA, hRA⟩ := hRpt
  obtain ⟨f, hfA, hfU, hT⟩ := hB.spread hRA (T := {g, u}) (Set.toFinite _)
    (by rintro x (rfl | rfl); exacts [hgR, hu.1])
  have hA' := hB.away_chart hA hfA hfU.2.1
  have hRA' : y ∈ spec (localizationAway A f) := by rw [hA'.2]; exact ⟨hRA, hfU⟩
  obtain ⟨s, hsA', hsU, a₀, hLC⟩ := hGC K π₀ (localizationAway A f) y hA'.1 hRA'
    ⟨{g}, Set.finite_singleton g, ⟨Set.singleton_subset_iff.2 (hT (by simp)), fun _ _ => rfl⟩⟩ C₀
  have hA1 := hB.away_chart hA'.1 hsA' hsU.2.1
  have hRA1 : y ∈ spec (localizationAway (localizationAway A f) s) := by rw [hA1.2]; exact ⟨hRA', hsU⟩
  have hA'A1 : localizationAway A f ≤ localizationAway (localizationAway A f) s := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have huA1 : u ∈ localizationAway (localizationAway A f) s := hA'A1 (hT (by simp))
  have hLCc := hLC
  obtain ⟨-, -, -, -, ⟨-, hPA, -⟩, -, ha₀Q, -, hrad⟩ := hLCc
  have hQA1 : ∀ q ∈ C₀.Q, laurentMonomial C₀.e q ∈ localizationAway (localizationAway A f) s :=
    fun q hq => hPA (Or.inl (Or.inl ⟨q, hq, rfl⟩))
  have hLC1 := isLogChart_cubeBase hB i v hv hgen hv0 hLC
  let π₂ : IdealSheaf k K' := fun S => spanIn S {i g}
  obtain ⟨-, hLC3⟩ := hCS K' _ π₂ (cubeBase i (localizationAway (localizationAway A f) s) v) (C₀.r + 1) C₀.c C₀.d (appendUnits i C₀.e v hv0) (prodNonnegExponents 1 C₀.Q)
    (cubeChartMonoid C₀.Q a Nf) (i ∘ C₀.y) (i ∘ C₀.W) (Fin.append a₀ 1) hLC1 (prodNonnegExponents_le_cubeChartMonoid _ _ _) (cubeChartMonoid_fg C₀.fg a Nf) (mem_saturation_of_nsmul_mem _)
    (radicalIn_spanIn_map_eq_of_mem_spec_cubeChart hB i v hv0 Nf hQA1 haQ ha₀Q huA1 hgu hrad)
  have hR'A3 : y' ∈ spec (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePointGoodOfGood.cubeChart i (localizationAway (localizationAway A f) s) C₀.e v hv0 C₀.Q a Nf) :=
    mem_spec_cubeChart_of_dominates hB i v hv0 Nf hRA1 hQA1 haQ hu hgu hLC3.1 hR' hdom
  exact ⟨⟨_, _, _, _, C₀.e, C₀.Q, a, C₀.y, C₀.W, a₀, hRA1, hLC3, hR'A3⟩⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeWeightIdealMonomial
