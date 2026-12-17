import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.IsUnitIn
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.PointReadingUnits
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.BallSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.BlowupCenterHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.InhomogeneousFractionsIntegrallyClosed
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.BallPointChartHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RelativeUnits end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RelativeUnits
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BlowupChartAtCenter end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BlowupChartAtCenter

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BlowupLocalGeometry
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RelativeUnits
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RelativeUnits

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BlowupChartAtCenter

universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  {Vp : PerfectCompleteValuation p O}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BlowupLocalGeometry.isUnitIn_baseMonomial_of_one_mem_boundaryIdeal {mt : ℕ} {tt : Fin mt → k} {F₀ : InvertibleBoundaryVariety k K 0 p tt} {l : ℕ} (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K') (cB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p F₀.π F₀.X) (Q : UntiltPoint Vp k K' tt)
    (hQX : Q.R ∈ X'.F.X) (h1 : (1 : K') ∈ X'.F.π Q.R) (hcB : ∀ a ∈ cB.A, algebraMap K K' a ∈ Q.R) :
    IsUnitIn Q.R (algebraMap K K' ((∏ i, cB.xA i ^ cB.C.α i : cB.A) : K)) := by
  have hloc := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators.PointSeminormEvaluation.isUnitIn_or_isUnitIn_of_isUnitIn_add Q
  have := Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.BaseFractions.isLocalRing_of_isUnitIn_add hloc
  have hw : Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.trivialSeminorm Q.R hloc ∈ X'.F.tube X'.F.X :=
    ⟨hQX, h1, Q.R, hQX, Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.trivialSeminorm_isCentredAt Q.R hloc⟩
  obtain ⟨-, w₀, hres, hw₀, -⟩ := (X'.tube _).1 hw
  have hdX : comapBase (K := K) Q.R ∈ F₀.X := by
    have e : w₀.R = comapBase (K := K) Q.R := hres.1
    rw [← e]; exact hw₀.1
  have hq := Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.BaseFractions.comapMaximalIdeal_isPrime cB.A Q.R hcB
  have heq := Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.eq_of_dominates F₀.toEquivariantBoundaryVariety hdX (cB.sub ⟨_, hq, rfl⟩) (Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.BaseFractions.comapBase_isUnitIn_or_of_isUnitIn_add hloc)
    (Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.BaseFractions.dominates_localizationAt_comapMaximalIdeal cB.A Q.R hcB)
  have hspec : comapBase (K := K) Q.R ∈ spec cB.A := ⟨_, hq, heq.symm⟩
  have hπ := cB.pi _ hspec
  rw [X'.piEq _ hQX] at h1
  have hle : Submodule.span Q.R ((algebraMap K K') '' {f | ∃ R ∈ F₀.X, Dominates (comapBase Q.R) R ∧ f ∈ F₀.π R}) ≤
      Submodule.span Q.R {algebraMap K K' ((∏ i, cB.xA i ^ cB.C.α i : cB.A) : K)} := by
    rw [Submodule.span_le]
    rintro _ ⟨f, ⟨R, hR, hd, hf⟩, rfl⟩
    have hRe := Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.eq_of_dominates F₀.toEquivariantBoundaryVariety hdX hR (Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.BaseFractions.comapBase_isUnitIn_or_of_isUnitIn_add hloc) hd
    subst hRe
    rw [hπ] at hf
    obtain ⟨r, hr, rfl⟩ := Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.NormalizationDenominators.mem_spanIn_singleton_iff.1 hf
    rw [map_mul]
    exact Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.NormalizationDenominators.mem_spanIn_singleton_iff.2 ⟨_, Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.BaseFractions.mem_comapBase_iff.1 hr, rfl⟩
  have h1' : (1 : K') ∈ spanIn Q.R {algebraMap K K' ((∏ i, cB.xA i ^ cB.C.α i : cB.A) : K)} := hle h1
  obtain ⟨q, hq', hq1⟩ := Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.NormalizationDenominators.mem_spanIn_singleton_iff.1 h1'
  have hmQ := hcB _ (∏ i, cB.xA i ^ cB.C.α i : cB.A).2
  refine ⟨hmQ, fun h0 => ?_, ?_⟩
  · rw [h0, mul_zero] at hq1; exact one_ne_zero hq1
  · rw [inv_eq_of_mul_eq_one_left hq1.symm]; exact hq'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BlowupLocalGeometry.isUnitIn_coordinate_of_isUnitIn_baseMonomial {mt : ℕ} {tt : Fin mt → k} {F₀ : InvertibleBoundaryVariety k K 0 p tt} (cB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p F₀.π F₀.X) {Q : Subalgebra k K'}
    (hcB : ∀ a ∈ cB.A, algebraMap K K' a ∈ Q)
    (hm : IsUnitIn Q (algebraMap K K' ((∏ i, cB.xA i ^ cB.C.α i : cB.A) : K))) {i : Fin cB.n}
    (hi : i ∈ cB.C.xs) : IsUnitIn Q (algebraMap K K' ((cB.xA i : cB.A) : K)) := by
  have hα : cB.C.α i = (cB.C.α i - 1) + 1 := (Nat.sub_add_cancel (cB.C.α_pos i hi)).symm
  have e : ((∏ j, cB.xA j ^ cB.C.α j : cB.A) : K) = ((cB.xA i : cB.A) : K) *
      (((∏ j ∈ Finset.univ.erase i, cB.xA j ^ cB.C.α j : cB.A) : K) *
        ((cB.xA i : cB.A) : K) ^ (cB.C.α i - 1)) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j => cB.xA j ^ cB.C.α j) (Finset.mem_univ i)]
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow]
    conv_lhs => rw [hα]
    ring
  rw [e, map_mul] at hm
  exact isUnitIn_of_isUnitIn_mul (hcB _ (Subtype.property _))
    (hcB _ (cB.A.mul_mem (Subtype.property _) (cB.A.pow_mem (Subtype.property _) _))) hm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BlowupLocalGeometry.isUnitIn_monomial_of_isUnitIn_baseMonomial {mt : ℕ} {tt : Fin mt → k} {F₀ : InvertibleBoundaryVariety k K 0 p tt} (cB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p F₀.π F₀.X) {Q : Subalgebra k K'}
    (hcB : ∀ a ∈ cB.A, algebraMap K K' a ∈ Q)
    (hm : IsUnitIn Q (algebraMap K K' ((∏ i, cB.xA i ^ cB.C.α i : cB.A) : K))) (e : Fin cB.n → ℕ)
    (he : ∀ i ∉ cB.C.xs, e i = 0) : IsUnitIn Q (algebraMap K K' ((∏ i, cB.xA i ^ e i : cB.A) : K)) := by
  have eq : algebraMap K K' ((∏ i, cB.xA i ^ e i : cB.A) : K) =
      ∏ i, algebraMap K K' ((cB.xA i : cB.A) : K) ^ e i := by
    rw [SubmonoidClass.coe_finsetProd, map_prod]
    simp only [map_pow, SubmonoidClass.coe_pow]
  rw [eq]
  refine isUnitIn_prod _ _ fun i _ => ?_
  by_cases hi : i ∈ cB.C.xs
  · exact isUnitIn_pow (isUnitIn_coordinate_of_isUnitIn_baseMonomial cB hcB hm hi) _
  · rw [he i hi, pow_zero]; exact isUnitIn_one Q

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BlowupLocalGeometry.seminorm_eq_one_of_isUnitIn {mt : ℕ} {tt : Fin mt → k} {P : UntiltPoint Vp k K' tt} {R : Subalgebra k K'} (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R) {x : K'} (hx : IsUnitIn R x) :
    P.seminorm x = 1 :=
  le_antisymm (hc.2 x hx.1).1 (not_lt.1 fun h => ((hc.2 x hx.1).2.1 h) hx)

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BlowupLocalGeometry.isLocalSubalgebra_of_isUnitIn_add {k L : Type u} [CommRing k] [Field L] [Algebra k L] {R : Subalgebra k L}
    (h : ∀ x ∈ R, ∀ y ∈ R, IsUnitIn R (x + y) → IsUnitIn R x ∨ IsUnitIn R y) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsLocalSubalgebra R := fun x hx =>
  h x hx (1 - x) (R.sub_mem R.one_mem hx) (by rw [add_sub_cancel]; exact isUnitIn_one R)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BlowupLocalGeometry.blowupGeometryOfLocalHyps (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e' m : ℕ} (s : Fin e' → Λ) (tt : Fin m → Λ) (φ : Λ →+* Λ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BlowupChartAtCenter.BlowupGeometryOfLocalHyps Λ p κ red s tt φ := by
  intro hC hN hM hL hH _hB K K' _ _ _ _ _ _ _ _ F₀ N l X' V O _ _ _ Vp hS R D _hBM P₁ j₁ τ₁ hP hlift
  have hCy : UntiltFieldIsValued Vp := hS.2.2.2.2.2
  obtain ⟨R1, hR1X, hcen, hloc1, hA0R1⟩ := hC K K' p F₀ κ N X' V O Vp hS R D P₁ j₁ τ₁ hP hlift
  obtain ⟨I, R0, r, g, j, hR0T, hdom, hA0R0, hR0fr, hg, hIspan, hjI, hj0, hspec⟩ :=
    hN K K' p F₀ X' D.cB R1 hR1X hloc1 hA0R1
  have hloc0 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsLocalSubalgebra R0 := by
    obtain ⟨A', -, -, q, hq, hR0q⟩ := hR0T
    subst hR0q
    exact isLocalSubalgebra_of_isUnitIn_add fun x hx y hy h => Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.isUnitIn_or_of_isUnitIn_add hq hx hy h
  have h01 : R0 ≤ R1 := hdom.1
  have hgR1 : ∀ i, g i / j ∈ R1 := fun i => (Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.NormalizationDenominators.le_and_div_mem_of_mem_spec_normalization hspec).2 _ (hg i).1
  have hjspan : j ∈ spanIn R0 (Set.range g) := hIspan ▸ hjI
  obtain ⟨i0, hi0⟩ := exists_isUnitIn_div_of_mem_spanIn hloc1 h01 g hjspan hj0 hgR1
  set σ := Equiv.swap (0 : Fin (r + 1)) i0 with hσ
  have hσ0 : σ 0 = i0 := Equiv.swap_apply_left _ _
  choose w c e b hw using fun i => hM K K' p F₀ X' D.cB R0 hR0T hloc0 hA0R0 hR0fr (g (σ i)) (hg (σ i)).2
  have hmA0 : ∀ i, algebraMap K K' ((∏ t, D.cB.xA t ^ e i t : D.cB.A) : K) * ∏ a, X'.v a ^ b i a ∈
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' D.cB := fun i =>
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' D.cB).mul_mem (Algebra.subset_adjoin (Or.inl ⟨_, Subtype.property _, rfl⟩))
      ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' D.cB).prod_mem fun a _ => (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' D.cB).pow_mem (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)) _)
  obtain ⟨f, hfdef⟩ : ∃ f : Fin (r + 1) → K', ∀ i,
      f i = w i * (algebraMap K K' ((∏ t, D.cB.xA t ^ e i t : D.cB.A) : K) * ∏ a, X'.v a ^ b i a) :=
    ⟨_, fun i => rfl⟩
  have hfG : ∀ i, f i = g (σ i) * c i := fun i => by rw [hfdef]; exact (hw i).2.2.2.2.2.symm
  have hfA0 : ∀ i, f i ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' D.cB := fun i => by rw [hfdef]; exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' D.cB).mul_mem (hw i).1 (hmA0 i)
  have hf0 : f 0 ≠ 0 := by rw [hfG]; exact mul_ne_zero (hg (σ 0)).2.2.1 (hw 0).2.2.2.1.2.1
  have hJ : I R0 = spanIn R0 (Set.range f) := by
    have hr : Set.range (fun i => g (σ i)) = Set.range g := (Equiv.surjective σ).range_comp g
    rw [hIspan, show f = (fun i => g (σ i) * c i) from funext hfG,
      spanIn_range_mul_eq_of_isUnitIn (fun i => g (σ i)) c (fun i => (hw i).2.2.2.1), hr]
  have hratio : ∀ i, f i / f 0 ∈ R1 := fun i => by
    rw [hfG, hfG]
    refine mul_div_mul_mem_of_isUnitIn (hgR1 _) (by rw [hσ0]; exact hi0) (h01 (hw i).2.2.2.1.1) (isUnitIn_of_le h01 (hw 0).2.2.2.1) hj0
  obtain ⟨hBnR1, hfrac⟩ := hL K' (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' D.cB) R0 R1 f (I R0) j hA0R0 hR0fr hloc1 hdom hfA0 hf0 hJ hjI hj0
    hratio (hJ ▸ hspec)
  obtain ⟨A, hAch, hAX, hA0A, hR1A⟩ := hH K K' p F₀ X' D.cB R1 hR1X hA0R1
  have hAR1 : A ≤ R1 := Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.le_of_mem_spec hR1A
  obtain ⟨u, huB, huU, hAu⟩ := exists_isUnitIn_le_adjoin_inv_of_fg hAch.1 hAR1 hfrac
  have hPX : P₁.R ∈ X'.F.X := hP.1
  have h1 : (1 : K') ∈ X'.F.π P₁.R := hP.2.1
  have hcB : ∀ a ∈ D.cB.A, algebraMap K K' a ∈ P₁.R := fun a ha =>
    hcen.1 (hA0R1 (Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)))
  have hU0 : IsUnitIn P₁.R (f 0) := by
    rw [hfdef]
    refine isUnitIn_mul (isUnitIn_of_le (h01.trans hcen.1) (hw 0).2.1) (isUnitIn_mul ?_ ?_)
    · exact isUnitIn_monomial_of_isUnitIn_baseMonomial D.cB hcB (isUnitIn_baseMonomial_of_one_mem_boundaryIdeal X' D.cB P₁ hPX h1 hcB) (e 0) (hw 0).2.2.2.2.1
    · exact isUnitIn_prod _ _ fun a _ => isUnitIn_pow (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators.PointSeminormEvaluation.isUnitIn_var_of_one_mem_boundaryIdeal X' P₁ hPX h1 a) _
  refine ⟨r, f, w, e, b, u, A, fun i => ⟨(hw i).1, hcen.1 (hA0R1 (hw i).1),
    seminorm_eq_one_of_isUnitIn hcen (isUnitIn_of_le h01 (hw i).2.1)⟩, fun i => (hw i).2.2.2.2.1, hfdef, hf0,
    fun h => ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartLiftSeminorm.seminorm_eq_zero_iff_not_isUnitIn hCy P₁ hU0.1).1 h) hU0, fun i => ?_,
    fun x hx => hcen.1 (hBnR1 hx), fun x hx => (hcen.2 x (hBnR1 hx)).1, huB, seminorm_eq_one_of_isUnitIn hcen huU, hA0A, hAu,
    hAch, hAX⟩
  have e1 : f i = f i / f 0 * f 0 := by rw [div_mul_cancel₀ _ hf0]
  rw [e1, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartLiftSeminorm.seminorm_mul hCy P₁ (hcen.1 (hratio i)) hU0.1]
  exact mul_le_of_le_one_left (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartLiftSeminorm.seminorm_nonneg P₁ _) (hcen.2 _ (hratio i)).1

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BlowupLocalGeometry
