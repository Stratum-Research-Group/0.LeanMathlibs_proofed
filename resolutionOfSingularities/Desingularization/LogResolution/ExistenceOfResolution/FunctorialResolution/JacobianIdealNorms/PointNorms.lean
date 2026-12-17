import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.ChartIndependence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.AffineIdealSheaves
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.PointNorms
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.isAffineOpen_coe {V : Scheme.{u}} (U : V.affineOpens) : IsAffineOpen U.1 := U.2

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.extendIdeal {V : Scheme.{u}} (U : V.affineOpens) (J : Ideal Γ(V, U.1)) : V.IdealSheafData :=
  (_root_.Desingularization.Blowup.specIdealSheaf J).map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.isAffineOpen_coe U).fromSpec

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.range_untiltPoint_subset {V : Scheme.{u}} (U : V.affineOpens) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (h : ∀ z, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base z ∈ U.1) : Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base ⊆ Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.isAffineOpen_coe U).fromSpec.base := by
  rintro _ ⟨z, rfl⟩
  rw [(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.isAffineOpen_coe U).range_fromSpec]
  exact h z

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointRingHom {V : Scheme.{u}} (U : V.affineOpens) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (h : ∀ z, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base z ∈ U.1) : Γ(V, U.1) →+* (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}) :=
  (Spec.preimage (IsOpenImmersion.lift (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.isAffineOpen_coe U).fromSpec (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.range_untiltPoint_subset U χ j h))).hom

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (U : V.affineOpens) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p)
    (j : χ.S →+* WittVector p O) (h : ∀ z, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base z ∈ U.1) (a : Γ(V, U.1)) : ℝ :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm Vp (j (χ.C.equation p)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointRingHom U χ j h a) : ℝ)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.minors {R : Type*} [CommRing R] {M n : ℕ} (c : ℕ) (AA : Matrix (Fin M) (Fin n) R) : Set R :=
  {r | ∃ (f : Fin c → Fin M) (g : Fin c → Fin n), StrictMono f ∧ StrictMono g ∧ r = (AA.submatrix f g).det}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.jacobianMinorIdeal {R : Type*} [CommRing R] {M n : ℕ} (m h : ℕ) (AA : Matrix (Fin M) (Fin n) R) (τ : R) : Ideal R :=
  Ideal.span (insert (τ ^ (h + 1)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.minors (m + 1) AA))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.borderedMinors {R : Type*} [CommRing R] {M n : ℕ} (m : ℕ) (AA : Matrix (Fin M) (Fin n) R) (gv : Fin M → R) : Set R :=
  {r | ∃ (f : Fin (m + 1) → Fin M) (k : Fin m → Fin n), StrictMono f ∧ StrictMono k ∧
    r = (Matrix.of fun a (b : Fin (m + 1)) => Fin.cases (motive := fun _ => R) (gv (f a)) (fun b' => AA (f a) (k b')) b).det}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.borderedJacobianIdeal {R : Type*} [CommRing R] {M n : ℕ} (m h N : ℕ) (AA : Matrix (Fin M) (Fin n) R) (gv : Fin M → R) (τ : R) :
    Ideal R :=
  Ideal.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.borderedMinors m AA gv ∪ (fun r => τ ^ N * r) '' insert (τ ^ (h + 1)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.minors (m + 1) AA))

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.generatorMinorNorm (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (Jg : χ.S →+* MvPowerSeries (Fin χ.n) (WittVector p O)) {M : ℕ} (g : Fin M → χ.S) (ss : Fin M → WittVector p O)
    (m : ℕ) : NNReal :=
  sSup {r | ∃ (f : Fin (m + 1) → Fin M) (k : Fin (m + 1) → Fin χ.n), StrictMono f ∧ StrictMono k ∧
    r = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ.C Jg g ss).submatrix f k).det}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.generatorBorderedMinorNorm (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (Jg : χ.S →+* MvPowerSeries (Fin χ.n) (WittVector p O)) (Tl : χ.S) {M : ℕ} (g : Fin M → χ.S)
    (rr ss : Fin M → WittVector p O) (N m : ℕ) : NNReal :=
  sSup {r | ∃ (f : Fin (m + 1) → Fin M) (k : Fin m → Fin χ.n), StrictMono f ∧ StrictMono k ∧
    r = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (Matrix.det (Matrix.of fun a (b : Fin (m + 1)) =>
      Fin.cases (motive := fun _ => WittVector p O) (j Tl ^ (N - 1) * rr (f a))
        (fun b' => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ.C Jg g ss (f a) (k b')) b))}

end

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.JetNormsEqGeneratorNorms (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (V : Scheme.{u}) (I : V.IdealSheafData) (T : Γ(V, ⊤)) (N h m : ℕ), 2 ≤ N → h + 3 ≤ N →
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp →
  ∀ (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O) (M : ℕ) (Jg : χ.S →+* MvPowerSeries (Fin χ.n) (WittVector p O))
    (Tl : χ.S) (g : Fin M → χ.S) (rr ss : Fin M → WittVector p O),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IdealNormBoundedByFunctionPow Vp χ j I T N → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension χ.C j Jg → χ.IsLiftOfSection T Tl →
    (∃ k ∈ χ.C.xs, ∃ (r : ℕ) (v : χ.S), IsUnit v ∧ Tl = χ.C.coord k ^ r * v) →
    (∀ a, Ideal.Quotient.mk _ (g a) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (I.comap χ.c)) →
    (∀ a, j (g a) = j Tl ^ (N - 1) * rr a + ss a * j (χ.C.equation p)) →
    (∀ z : χ.S, Ideal.Quotient.mk _ z ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (I.comap χ.c) → ∃ (b : Fin M → χ.S) (w e : χ.S), IsUnit (j w) ∧
      w * z = ∑ a, b a * g a + e * χ.C.equation p) →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.firstJetInvariant Vp χ j I T N h m = max (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.generatorMinorNorm Vp χ j Jg g ss m) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j T ^ (h + 1)) ∧
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.secondJetInvariant Vp χ j I T N h m = max (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.generatorBorderedMinorNorm Vp χ j Jg Tl g rr ss N m) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j T ^ N * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.firstJetInvariant Vp χ j I T N h m)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.JetNormsLeGeneratorNorms (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (V : Scheme.{u}) (I : V.IdealSheafData) (T : Γ(V, ⊤)) (N h m : ℕ), 2 ≤ N → h + 3 ≤ N →
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp →
  ∀ (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O) (M : ℕ) (Jg : χ.S →+* MvPowerSeries (Fin χ.n) (WittVector p O))
    (Tl : χ.S) (g : Fin M → χ.S) (rr ss : Fin M → WittVector p O),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IdealNormBoundedByFunctionPow Vp χ j I T N → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension χ.C j Jg → χ.IsLiftOfSection T Tl →
    (∃ k ∈ χ.C.xs, ∃ (r : ℕ) (v : χ.S), IsUnit v ∧ Tl = χ.C.coord k ^ r * v) →
    (∀ a, Ideal.Quotient.mk _ (g a) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (I.comap χ.c)) →
    (∀ a, j (g a) = j Tl ^ (N - 1) * rr a + ss a * j (χ.C.equation p)) →
    (∀ z : χ.S, Ideal.Quotient.mk _ z ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (I.comap χ.c) → ∃ (b : Fin M → χ.S) (w e : χ.S), IsUnit (j w) ∧
      w * z = ∑ a, b a * g a + e * χ.C.equation p) →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMinorNorm Vp χ j I T N m ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.generatorMinorNorm Vp χ j Jg g ss m) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j T ^ (h + 1)) ∧
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.borderedJetMinorNorm Vp χ j I T N m ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.generatorBorderedMinorNorm Vp χ j Jg Tl g rr ss N m) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j T ^ N * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.firstJetInvariant Vp χ j I T N h m)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.PointNorms
