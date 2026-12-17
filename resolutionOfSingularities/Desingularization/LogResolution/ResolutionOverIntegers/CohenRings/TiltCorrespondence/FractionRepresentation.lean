import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TubePointToTiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuotientOfEvaluations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPairChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfTubePoint
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfTubePoint
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm (isUnitIn_inv isUnitIn_of_toFun_ne_zero toFun_ne_zero_of_isUnitIn toFun_zero)
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  NNReal
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfTubePoint.noZeroDivisors (V : PerfectCompleteValuation p O) : NoZeroDivisors O :=
  ⟨fun {a b} h => by
    have h2 := congrArg V.v h
    rw [map_mul, map_zero, mul_eq_zero] at h2
    rcases h2 with h2 | h2
    · exact Or.inl (V.eq_zero _ h2)
    · exact Or.inr (V.eq_zero _ h2)⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfTubePoint.isDomain (V : PerfectCompleteValuation p O) : IsDomain O := by
  have h10 : (1 : O) ≠ 0 := by
    intro h
    have h1 := V.v.map_one
    rw [h, V.v.map_zero] at h1
    exact zero_ne_one h1
  have : Nontrivial O := ⟨⟨1, 0, h10⟩⟩
  have := noZeroDivisors V
  exact NoZeroDivisors.to_isDomain O

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfTubePoint.fractionNorm_div (V : PerfectCompleteValuation p O) [IsDomain O] (a b : O) (hb : b ≠ 0) :
    fractionNorm V (algebraMap O (FractionRing O) a / algebraMap O (FractionRing O) b) = V.v a / V.v b := by
  unfold fractionNorm
  set z := algebraMap O (FractionRing O) a / algebraMap O (FractionRing O) b with hz
  have hs := IsLocalization.sec_spec (nonZeroDivisors O) z
  set n := (IsLocalization.sec (nonZeroDivisors O) z).1
  set d : O := ((IsLocalization.sec (nonZeroDivisors O) z).2 : O)
  have hd : d ≠ 0 := nonZeroDivisors.ne_zero (IsLocalization.sec (nonZeroDivisors O) z).2.2
  have hinj := IsFractionRing.injective O (FractionRing O)
  have hb' : algebraMap O (FractionRing O) b ≠ 0 := fun h => hb (hinj (by rw [h, map_zero]))
  rw [hz, div_mul_eq_mul_div, div_eq_iff hb', ← map_mul, ← map_mul] at hs
  have h2 := congrArg V.v (hinj hs)
  rw [map_mul, map_mul] at h2
  have hvd : V.v d ≠ 0 := fun h => hd (V.eq_zero _ h)
  have hvb : V.v b ≠ 0 := fun h => hb (V.eq_zero _ h)
  rw [div_eq_div_iff hvd hvb]
  rw [← h2]
end

section
variable {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfTubePoint.eval {N : ℕ} (b : Fin N → Kb) : MvPolynomial (Fin N) kb →+* Kb :=
  MvPolynomial.eval₂Hom (algebraMap kb Kb) b

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfTubePoint.eval_X {N : ℕ} (b : Fin N → Kb) (i : Fin N) : eval b (MvPolynomial.X i : MvPolynomial (Fin N) kb) = b i := by
  simp [eval]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfTubePoint.eval_C {N : ℕ} (b : Fin N → Kb) (c : kb) :
    eval b (MvPolynomial.C c) = algebraMap kb Kb c := by
  simp [eval]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfTubePoint.eval_mem (w : LocalSeminorm kb Kb) {N : ℕ} (b : Fin N → Kb) (hb : ∀ i, b i ∈ w.R)
    (f : MvPolynomial (Fin N) kb) : eval b f ∈ w.R := by
  refine MvPolynomial.induction_on (motive := fun f => eval b f ∈ w.R) f ?_ ?_ ?_
  · intro c; rw [eval_C (kb := kb)]; exact w.R.algebraMap_mem _
  · intro f g hf hg; rw [map_add]; exact w.R.add_mem hf hg
  · intro f i hf; rw [map_mul, eval_X]; exact w.R.mul_mem hf (hb i)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfTubePoint.eval_le_one (w : LocalSeminorm kb Kb) {N : ℕ} (b : Fin N → Kb) (hb : ∀ i, b i ∈ w.R) (hb1 : ∀ i, w.v (b i) ≤ 1)
    (f : MvPolynomial (Fin N) kb) : w.v (eval b f) ≤ 1 := by
  refine MvPolynomial.induction_on (motive := fun f => w.v (eval b f) ≤ 1) f ?_ ?_ ?_
  · intro c; rw [eval_C (kb := kb)]; exact w.triv _
  · intro f g hf hg; rw [map_add]
    exact (w.add _ (eval_mem w b hb f) _ (eval_mem w b hb g)).trans (max_le hf hg)
  · intro f i hf; rw [map_mul, eval_X, w.mul _ (eval_mem w b hb f) _ (hb i)]
    exact mul_le_one₀ hf (w.nonneg _) (hb1 i)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfTubePoint.HasFractionRepresentation (w : LocalSeminorm kb Kb) {N : ℕ} (b : Fin N → Kb) (x : Kb) : Prop :=
  ∃ f g : MvPolynomial (Fin N) kb, w.v (eval b g) ≠ 0 ∧ x = eval b f / eval b g

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfTubePoint.eval_ne_zero_of_toFun_ne_zero (w : LocalSeminorm kb Kb) {N : ℕ} {b : Fin N → Kb} {g : MvPolynomial (Fin N) kb}
    (h : w.v (eval b g) ≠ 0) : eval b g ≠ 0 := fun h0 => h (by rw [h0, toFun_zero])

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfTubePoint.hasFractionRepresentation_eval (w : LocalSeminorm kb Kb) {N : ℕ} (b : Fin N → Kb) (f : MvPolynomial (Fin N) kb) :
    HasFractionRepresentation w b (eval b f) :=
  ⟨f, 1, by rw [map_one, w.one]; exact one_ne_zero, by rw [map_one, div_one]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfTubePoint.toFun_eval_mul (w : LocalSeminorm kb Kb) {N : ℕ} {b : Fin N → Kb} (hb : ∀ i, b i ∈ w.R) (g g' : MvPolynomial (Fin N) kb) :
    w.v (eval b (g * g')) = w.v (eval b g) * w.v (eval b g') := by
  rw [map_mul, w.mul _ (eval_mem w b hb g) _ (eval_mem w b hb g')]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfTubePoint.hasFractionRepresentation_add (w : LocalSeminorm kb Kb) {N : ℕ} {b : Fin N → Kb} (hb : ∀ i, b i ∈ w.R) {x y : Kb}
    (hx : HasFractionRepresentation w b x) (hy : HasFractionRepresentation w b y) : HasFractionRepresentation w b (x + y) := by
  obtain ⟨f, g, hg, rfl⟩ := hx
  obtain ⟨f', g', hg', rfl⟩ := hy
  refine ⟨f * g' + f' * g, g * g', by rw [toFun_eval_mul w hb]; exact mul_ne_zero hg hg', ?_⟩
  rw [div_add_div _ _ (eval_ne_zero_of_toFun_ne_zero w hg) (eval_ne_zero_of_toFun_ne_zero w hg')]
  simp only [map_add, map_mul]
  ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfTubePoint.hasFractionRepresentation_mul (w : LocalSeminorm kb Kb) {N : ℕ} {b : Fin N → Kb} (hb : ∀ i, b i ∈ w.R) {x y : Kb}
    (hx : HasFractionRepresentation w b x) (hy : HasFractionRepresentation w b y) : HasFractionRepresentation w b (x * y) := by
  obtain ⟨f, g, hg, rfl⟩ := hx
  obtain ⟨f', g', hg', rfl⟩ := hy
  refine ⟨f * f', g * g', by rw [toFun_eval_mul w hb]; exact mul_ne_zero hg hg', ?_⟩
  rw [div_mul_div_comm]
  simp only [map_mul]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfTubePoint.fractionSubalgebra (w : LocalSeminorm kb Kb) {N : ℕ} (b : Fin N → Kb) (hb : ∀ i, b i ∈ w.R) : Subalgebra kb Kb where
  carrier := {x | HasFractionRepresentation w b x}
  mul_mem' := fun hx hy => hasFractionRepresentation_mul w hb hx hy
  add_mem' := fun hx hy => hasFractionRepresentation_add w hb hx hy
  algebraMap_mem' := fun a => by
    have h := hasFractionRepresentation_eval w b (MvPolynomial.C a : MvPolynomial (Fin N) kb)
    rw [eval_C] at h
    exact h
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfTubePoint
