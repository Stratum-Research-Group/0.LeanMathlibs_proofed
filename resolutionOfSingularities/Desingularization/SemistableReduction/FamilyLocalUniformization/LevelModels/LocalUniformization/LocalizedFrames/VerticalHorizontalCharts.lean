import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeChartLogChart
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.PowerSeriesCoefficients.HorizontalCubeChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.LocalizationOfMonomials
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

def _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.verticalCubeChart (i : K →ₐ[k] K') (A1 : Subalgebra vk.integer K) {r : ℕ} (e : Fin r → Kˣ) (v : Fin 1 → K') (hv0 : ∀ b, v b ≠ 0)
    (Qc : Set (k × (Fin (r + 1) → ℤ))) : Subalgebra vk.integer K' :=
  Algebra.adjoin vk.integer ((Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.adjoinVars i A1 v : Set K') ∪ {f | ∃ q ∈ Qc, f = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.appendVarUnits i e v hv0) q})

structure _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.VerticalChartData (i : K →ₐ[k] K') (v : Fin 1 → K') (hv0 : ∀ b, v b ≠ 0) (g : K)
    (y : Subalgebra vk.integer K) (y' : Subalgebra vk.integer K') where
  A1 : Subalgebra vk.integer K
  r : ℕ
  c : ℕ
  d : ℕ
  e : Fin r → Kˣ
  Qc : Set (k × (Fin (r + 1) → ℤ))
  yy : Fin c → K
  W : Fin d → K
  a₀ : k × (Fin (r + 1) → ℤ)
  hyA1 : y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A1
  hLC : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart (fun S => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S {i g}) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.verticalCubeChart i A1 e v hv0 Qc) (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.appendVarUnits i e v hv0) Qc (i ∘ yy) (i ∘ W) a₀
  hy' : y' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.verticalCubeChart i A1 e v hv0 Qc)
  hv : ((1 : k), Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.inrExponents r 1 (Pi.single 0 1)) ∈ Qc

structure _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.HorizontalChartData (i : K →ₐ[k] K') (v : Fin 1 → K') (g : K)
    (y : Subalgebra vk.integer K) (y' : Subalgebra vk.integer K') where
  A1 : Subalgebra vk.integer K
  hyA1 : y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A1
  hg : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn y g
  hch : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.horizontalCubeChart i A1 v)
  hy' : y' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.horizontalCubeChart i A1 v)

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.nonempty_verticalChart_or_horizontalChart (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hGC : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartNearGoodPoint vk) (hCS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartBaseChange vk) (hMonomialEqUnitMulTerm : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.MonomialEqUnitMulTerm vk)
    (i : K →ₐ[k] K') (v : Fin 1 → K') (Nf : Fin 1 → ℕ) (hv : AlgebraicIndependent i.fieldRange v)
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) (hv0 : ∀ b, v b ≠ 0)
    (y : Subalgebra vk.integer K) (π : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf vk K) (g : K) (hRpt : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint y) (hgR : g ∈ y) (hg0 : g ≠ 0)
    (hπR : π y = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span y {g}) (hgood : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates π y) (y' : Subalgebra vk.integer K') (hR' : y' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.cubeChartOfGenerator i y g v Nf))
    (hdom : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates y' (y.map (i.restrictScalars vk.integer))) :
    Nonempty (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.VerticalChartData i v hv0 g y y') ∨ Nonempty (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.HorizontalChartData i v g y y') := by
  obtain ⟨C⟩ := hgood
  let π₀ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf vk K := fun S => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S {g}
  let C₀ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates y (π₀ y) := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.ofRadicalEq C (by rw [hπR])
  have hgMono : g ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials π₀ y := by
    refine ⟨hgR, hg0, fun x hx => ⟨Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.span_subset_of_subset y (Set.singleton_subset_iff.2 hgR) hx, 1, ?_⟩⟩
    rw [pow_one]; exact hx
  obtain ⟨a, haQ, ha0, hu⟩ := hMonomialEqUnitMulTerm K π₀ y hRpt C₀ g hgMono
  have hta : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C₀.e a ≠ 0 := mul_ne_zero ((map_ne_zero (algebraMap k K)).2 ha0) (Units.ne_zero _)
  set u := g / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C₀.e a with hudef
  have hgu : g = u * Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C₀.e a := by rw [hudef, div_mul_cancel₀ _ hta]
  obtain ⟨A, hA, hRA⟩ := hRpt
  obtain ⟨f, hfA, hfU, hT⟩ := hB.spread hRA (T := {g, u}) (Set.toFinite _)
    (by rintro x (rfl | rfl); exacts [hgR, hu.1])
  have hA' := hB.away_chart hA hfA hfU.2.1
  have hRA' : y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A f) := by rw [hA'.2]; exact ⟨hRA, hfU⟩
  obtain ⟨s, hsA', hsU, a₀, hLC⟩ := hGC K π₀ (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A f) y hA'.1 hRA'
    ⟨{g}, Set.finite_singleton g, ⟨Set.singleton_subset_iff.2 (hT (by simp)), fun _ _ => rfl⟩⟩ C₀
  have hA1 := hB.away_chart hA'.1 hsA' hsU.2.1
  have hRA1 : y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A f) s) := by rw [hA1.2]; exact ⟨hRA', hsU⟩
  have hA'A1 : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A f ≤ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A f) s := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have huA1 : u ∈ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A f) s := hA'A1 (hT (by simp))
  by_cases hm : C₀.m = 0
  · right
    obtain ⟨hr0, hky⟩ := C₀.hor hm
    have htU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn y (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C₀.e a) := by
      have h1 : ∀ b : k × (Fin C₀.r → ℤ), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C₀.e b = algebraMap k K b.1 := fun b => by
        have : IsEmpty (Fin C₀.r) := by rw [hr0]; infer_instance
        simp [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm]
      rw [h1]
      exact ⟨hky _, (map_ne_zero _).2 ha0, by rw [← map_inv₀]; exact hky _⟩
    have hgU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn y g := by
      rw [hgu]
      exact ⟨y.mul_mem hu.1 htU.1, mul_ne_zero hu.2.1 htU.2.1, by rw [mul_inv]; exact y.mul_mem hu.2.2 htU.2.2⟩
    exact ⟨⟨Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A f) s, hRA1, hgU,
      Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.isAffineChart_horizontalCubeChart hB i hA1.1 v hv hgen,
      Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.mem_spec_horizontalCubeChart_of_dominates hB i v Nf hRA1 hgU (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.isAffineChart_horizontalCubeChart hB i hA1.1 v hv hgen) hR' hdom⟩⟩
  · left
    have hvQ : ((1 : k), Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.inrExponents C₀.r 1 (Pi.single 0 1)) ∈ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.cubeMonoid C₀.monoid a Nf := by
      refine Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.prodNonnegExponents_subset_cubeMonoid C₀.t haQ Nf ⟨?_, fun b => ?_⟩
      · have h0 : (fun j => Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.inrExponents C₀.r 1 (Pi.single 0 1) (Fin.castAdd 1 j)) = 0 := by funext j; simp
        show ((1 : k), fun j => Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.inrExponents C₀.r 1 (Pi.single 0 1) (Fin.castAdd 1 j)) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk C₀.t
        rw [h0]; exact Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.one_mem_polytopeMonoid
      · have : b = 0 := Subsingleton.elim b 0
        subst this; simp
    have hgA1 : g ∈ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A f) s := hA'A1 (hT (by simp))
    have hQA1 : ∀ q ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk C₀.t, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C₀.e q ∈ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A f) s := fun q hq => by
      obtain ⟨-, -, ⟨hPA, -⟩, -⟩ := hLC
      exact hPA (Algebra.subset_adjoin (Or.inl (Or.inl ⟨q, hq, rfl⟩)))
    have hLC3 := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.isLogChart_cubeChart hB i v hv hgen hv0 Nf (t := C₀.t) (Nat.pos_of_ne_zero hm) hgA1 hLC haQ ha0
    exact ⟨⟨Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A f) s, C₀.r, C₀.c, C₀.d, C₀.e, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.cubeMonoid C₀.monoid a Nf, C₀.y, C₀.W, (a₀.1, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.inlExponents C₀.r 1 a₀.2), hRA1, hLC3,
      Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.mem_spec_cubeChart_of_dominates hB i v hv0 Nf (t := C₀.t) hRA1 hQA1 haQ ha0 hu hgu hLC3.1 hR' hdom, hvQ⟩⟩

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial
