import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuotientOfEvaluations
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointOverSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuotientOfEvaluationsSupplement
section
open NNReal
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.noZeroDivisors (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) : NoZeroDivisors O :=
  ⟨fun {a b} h => by
    have h2 := congrArg V.v h
    rw [map_mul, map_zero, mul_eq_zero] at h2
    rcases h2 with h2 | h2
    · exact Or.inl (V.eq_zero _ h2)
    · exact Or.inr (V.eq_zero _ h2)⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.isDomain (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) : IsDomain O := by
  have h10 : (1 : O) ≠ 0 := by
    intro h
    have h1 := V.v.map_one
    rw [h, V.v.map_zero] at h1
    exact zero_ne_one h1
  have : Nontrivial O := ⟨⟨1, 0, h10⟩⟩
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.noZeroDivisors V
  exact NoZeroDivisors.to_isDomain O

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.fractionFieldNorm_div (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) [IsDomain O] (a b : O) (hb : b ≠ 0) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.fractionFieldNorm V (algebraMap O (FractionRing O) a / algebraMap O (FractionRing O) b) = V.v a / V.v b := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.fractionFieldNorm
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

end

section
variable {p : ℕ} [Fact p.Prime] {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb] [CharP Kb p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalZMod_le_one (w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm kb Kb) {N : ℕ} (b : Fin N → Kb) (hb : ∀ i, b i ∈ w.R) (hb1 : ∀ i, w.v (b i) ≤ 1)
    (f : MvPolynomial (Fin N) (ZMod p)) : w.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalZMod (p := p) b f) ≤ 1 := by
  refine MvPolynomial.induction_on (motive := fun f => w.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalZMod (p := p) b f) ≤ 1) f ?_ ?_ ?_
  · intro c; rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalZMod_C (kb := kb)]; exact w.triv _
  · intro f g hf hg; rw [map_add]
    exact (w.add _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalZMod_mem w b hb f) _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalZMod_mem w b hb g)).trans (max_le hf hg)
  · intro f i hf; rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalZMod_X, w.mul _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalZMod_mem w b hb f) _ (hb i)]
    exact mul_le_one₀ hf (w.nonneg _) (hb1 i)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.isQuotientOfEvals_evalZMod (w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm kb Kb) {N : ℕ} (b : Fin N → Kb) (f : MvPolynomial (Fin N) (ZMod p)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.IsQuotientOfEvals (p := p) w b (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalZMod (p := p) b f) :=
  ⟨f, 1, by rw [map_one, w.one]; exact one_ne_zero, by rw [map_one, div_one]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.isQuotientOfEvals_add (w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm kb Kb) {N : ℕ} {b : Fin N → Kb} (hb : ∀ i, b i ∈ w.R) {x y : Kb}
    (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.IsQuotientOfEvals (p := p) w b x) (hy : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.IsQuotientOfEvals (p := p) w b y) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.IsQuotientOfEvals (p := p) w b (x + y) := by
  obtain ⟨f, g, hg, rfl⟩ := hx
  obtain ⟨f', g', hg', rfl⟩ := hy
  refine ⟨f * g' + f' * g, g * g', by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.toFun_evalZMod_mul w hb]; exact mul_ne_zero hg hg', ?_⟩
  rw [div_add_div _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalZMod_ne_zero_of_toFun_ne_zero w hg) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalZMod_ne_zero_of_toFun_ne_zero w hg')]
  simp only [map_add, map_mul]
  ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.isQuotientOfEvals_mul (w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm kb Kb) {N : ℕ} {b : Fin N → Kb} (hb : ∀ i, b i ∈ w.R) {x y : Kb}
    (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.IsQuotientOfEvals (p := p) w b x) (hy : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.IsQuotientOfEvals (p := p) w b y) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.IsQuotientOfEvals (p := p) w b (x * y) := by
  obtain ⟨f, g, hg, rfl⟩ := hx
  obtain ⟨f', g', hg', rfl⟩ := hy
  refine ⟨f * f', g * g', by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.toFun_evalZMod_mul w hb]; exact mul_ne_zero hg hg', ?_⟩
  rw [div_mul_div_comm]
  simp only [map_mul]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.quotientOfEvalsSubalgebra (w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm kb Kb) {N : ℕ} (b : Fin N → Kb) (hb : ∀ i, b i ∈ w.R)
    (hkb : ∀ a : kb, ∃ n : ℕ, (n : kb) = a) : Subalgebra kb Kb where
  carrier := {x | _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.IsQuotientOfEvals (p := p) w b x}
  mul_mem' := fun hx hy => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.isQuotientOfEvals_mul w hb hx hy
  add_mem' := fun hx hy => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.isQuotientOfEvals_add w hb hx hy
  algebraMap_mem' := fun a => by
    obtain ⟨n, rfl⟩ := hkb a
    have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.isQuotientOfEvals_evalZMod (p := p) w b (n : MvPolynomial (Fin N) (ZMod p))
    rw [map_natCast] at h
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.IsQuotientOfEvals (p := p) w b _
    rwa [map_natCast]
end

end

end Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuotientOfEvaluationsSupplement
