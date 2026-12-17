import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.ChartReadingBallPointsOfMonomialBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.BlowupChartExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.AdjoinVariables
open Desingularization.LogResolution.ExistenceOfResolution.Denominators Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators 

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading

universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.AdjoinVariables.adjoinVariables (B : Subalgebra k K) {l : ℕ} (v : Fin l → K') : Subalgebra k K' :=
  Algebra.adjoin k (((mapToExtensionField (K' := K') B : Subalgebra k K') : Set K') ∪ Set.range v)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.AdjoinVariables.algebraMap_mem_adjoinVariables (B : Subalgebra k K) {l : ℕ} (v : Fin l → K') {b : K} (hb : b ∈ B) :
    algebraMap K K' b ∈ adjoinVariables B v :=
  Algebra.subset_adjoin (Or.inl (Subalgebra.mem_map.2 ⟨b, hb, rfl⟩))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.AdjoinVariables.var_mem_adjoinVariables (B : Subalgebra k K) {l : ℕ} (v : Fin l → K') (i : Fin l) : v i ∈ adjoinVariables B v :=
  Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.AdjoinVariables.evalVariables (B : Subalgebra k K) {l : ℕ} (v : Fin l → K') : MvPolynomial (Fin l) B →+* K' :=
  MvPolynomial.eval₂Hom ((algebraMap K K').comp (B.val : B →+* K)) v

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.AdjoinVariables.evalVariables_mem_adjoinVariables (B : Subalgebra k K) {l : ℕ} (v : Fin l → K') (q : MvPolynomial (Fin l) B) :
    evalVariables B v q ∈ adjoinVariables B v := by
  induction q using MvPolynomial.induction_on with
  | C b => simp only [evalVariables, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]; exact algebraMap_mem_adjoinVariables B v b.2
  | add a b ha hb => rw [map_add]; exact Subalgebra.add_mem _ ha hb
  | mul_X a i ha => rw [map_mul]; exact Subalgebra.mul_mem _ ha (by simp [evalVariables]; exact var_mem_adjoinVariables B v i)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.AdjoinVariables.evalVariables_injective (B : Subalgebra k K) {l : ℕ} {v : Fin l → K'} (hv : AlgebraicIndependent K v) :
    Function.Injective (evalVariables B v) := by
  have e : ∀ q, evalVariables B v q = MvPolynomial.aeval v (MvPolynomial.map (B.val : B →+* K) q) := by
    intro q
    simp only [evalVariables, MvPolynomial.coe_eval₂Hom, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  intro a b hab
  rw [e, e] at hab
  exact MvPolynomial.map_injective _ Subtype.val_injective (hv hab)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.AdjoinVariables.exists_evalVariables_eq_of_mem_adjoinVariables (B : Subalgebra k K) {l : ℕ} (v : Fin l → K') {x : K'} (hx : x ∈ adjoinVariables B v) :
    ∃ q, evalVariables B v q = x := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨i, rfl⟩
    · obtain ⟨b, hb, rfl⟩ := Subalgebra.mem_map.1 hx
      exact ⟨MvPolynomial.C ⟨b, hb⟩, by simp [evalVariables]⟩
    · exact ⟨MvPolynomial.X i, by simp [evalVariables]⟩
  | algebraMap c =>
    refine ⟨MvPolynomial.C (algebraMap k B c), ?_⟩
    simp only [evalVariables, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
    rw [IsScalarTower.algebraMap_apply k K K' c]; rfl
  | add x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a + b, map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a * b, map_mul _ _ _⟩

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.AdjoinVariables.mvPolynomialEquivAdjoinVariables (B : Subalgebra k K) {l : ℕ} {v : Fin l → K'} (hv : AlgebraicIndependent K v) :
    MvPolynomial (Fin l) B ≃+* adjoinVariables B v :=
  RingEquiv.ofBijective ((evalVariables B v).codRestrict (adjoinVariables B v).toSubsemiring (evalVariables_mem_adjoinVariables B v))
    ⟨fun a b h => evalVariables_injective B hv (congrArg Subtype.val h), fun y => by
      obtain ⟨q, hq⟩ := exists_evalVariables_eq_of_mem_adjoinVariables B v y.2
      exact ⟨q, Subtype.ext hq⟩⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.AdjoinVariables.mvPolynomialEquivAdjoinVariables_C (B : Subalgebra k K) {l : ℕ} {v : Fin l → K'} (hv : AlgebraicIndependent K v) (b : B) :
    ((mvPolynomialEquivAdjoinVariables B hv (MvPolynomial.C b) : adjoinVariables B v) : K') = algebraMap K K' b := by
  simp [mvPolynomialEquivAdjoinVariables, evalVariables]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.AdjoinVariables.mvPolynomialEquivAdjoinVariables_X (B : Subalgebra k K) {l : ℕ} {v : Fin l → K'} (hv : AlgebraicIndependent K v) (i : Fin l) :
    ((mvPolynomialEquivAdjoinVariables B hv (MvPolynomial.X i) : adjoinVariables B v) : K') = v i := by
  simp [mvPolynomialEquivAdjoinVariables, evalVariables]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.AdjoinVariables.liftAdjoinVariables (B : Subalgebra k K) {l : ℕ} {v : Fin l → K'} (hv : AlgebraicIndependent K v) {G : Type*}
    [CommRing G] (β : B →+* G) (gv : Fin l → G) : adjoinVariables B v →+* G :=
  (MvPolynomial.eval₂Hom β gv).comp (mvPolynomialEquivAdjoinVariables B hv).symm.toRingHom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.AdjoinVariables.liftAdjoinVariables_algebraMap (B : Subalgebra k K) {l : ℕ} {v : Fin l → K'} (hv : AlgebraicIndependent K v) {G : Type*}
    [CommRing G] (β : B →+* G) (gv : Fin l → G) (b : B) (h : algebraMap K K' b ∈ adjoinVariables B v) :
    liftAdjoinVariables B hv β gv ⟨_, h⟩ = β b := by
  have : (⟨_, h⟩ : adjoinVariables B v) = mvPolynomialEquivAdjoinVariables B hv (MvPolynomial.C b) :=
    Subtype.ext (mvPolynomialEquivAdjoinVariables_C B hv b).symm
  simp [liftAdjoinVariables, this]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.AdjoinVariables.liftAdjoinVariables_var (B : Subalgebra k K) {l : ℕ} {v : Fin l → K'} (hv : AlgebraicIndependent K v) {G : Type*}
    [CommRing G] (β : B →+* G) (gv : Fin l → G) (i : Fin l) (h : v i ∈ adjoinVariables B v) :
    liftAdjoinVariables B hv β gv ⟨_, h⟩ = gv i := by
  have : (⟨_, h⟩ : adjoinVariables B v) = mvPolynomialEquivAdjoinVariables B hv (MvPolynomial.X i) :=
    Subtype.ext (mvPolynomialEquivAdjoinVariables_X B hv i).symm
  simp [liftAdjoinVariables, this]

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.AdjoinVariables
