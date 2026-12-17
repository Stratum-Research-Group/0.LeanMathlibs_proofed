import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.OffLocus
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.FirstOrderQuotient
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.StalkDerivationData
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.FirstOrderTruncation
open TrivSqZeroExt

universe u

section

section
variable {A : Type u} [CommRing A] {n : ℕ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.coeff_single_one_mul (i : Fin n) (f g : MvPowerSeries (Fin n) A) :
    MvPowerSeries.coeff (Finsupp.single i 1) (f * g) =
      MvPowerSeries.constantCoeff f * MvPowerSeries.coeff (Finsupp.single i 1) g +
        MvPowerSeries.coeff (Finsupp.single i 1) f * MvPowerSeries.constantCoeff g := by
  classical
  rw [MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  simp [Finset.Nat.antidiagonal_succ, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.powerSeriesFirstOrderTrunc (ρ : A) : MvPowerSeries (Fin n) A →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.FirstOrderThickening A n where
  toFun f := inl (MvPowerSeries.constantCoeff f) + inr (fun i => ρ * MvPowerSeries.coeff (Finsupp.single i 1) f)
  map_one' := by
    ext i
    · simp
    · simp [MvPowerSeries.coeff_one]
  map_mul' f g := by
    ext i
    · simp
    · simp only [snd_add, snd_inl, snd_inr, zero_add, snd_mul, fst_add, fst_inl, fst_inr, add_zero, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.coeff_single_one_mul,
        Pi.zero_apply]
      ring
  map_zero' := by ext i <;> simp
  map_add' f g := by
    ext i
    · simp
    · simp [mul_add]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.powerSeriesFirstOrderTrunc_fst (ρ : A) (f : MvPowerSeries (Fin n) A) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.powerSeriesFirstOrderTrunc ρ f).fst = MvPowerSeries.constantCoeff f := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.powerSeriesFirstOrderTrunc]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.powerSeriesFirstOrderTrunc_snd (ρ : A) (f : MvPowerSeries (Fin n) A) (i : Fin n) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.powerSeriesFirstOrderTrunc ρ f).snd i = ρ * MvPowerSeries.coeff (Finsupp.single i 1) f := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.powerSeriesFirstOrderTrunc]

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n : ℕ} {S : Type u} [CommRing S]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.firstOrderTruncationMap (Jg : S →+* MvPowerSeries (Fin n) (WittVector p O)) (ρ : WittVector p O) :
    S →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.FirstOrderThickening (WittVector p O) n :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.powerSeriesFirstOrderTrunc ρ).comp Jg

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.firstOrderTruncationMap_apply {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {j : S →+* WittVector p O}
    {Jg : S →+* MvPowerSeries (Fin n) (WittVector p O)} (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j Jg) (ρ : WittVector p O) (s : S) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.firstOrderTruncationMap Jg ρ s = inl (j s) + inr (ρ • fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg s i) := by
  refine TrivSqZeroExt.ext ?_ ?_
  · simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.firstOrderTruncationMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.powerSeriesFirstOrderTrunc_fst, hG.1 s]
  · funext i
    simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.firstOrderTruncationMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.powerSeriesFirstOrderTrunc_snd,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.firstOrderQuotientMap (Jg : S →+* MvPowerSeries (Fin n) (WittVector p O)) (ξ ρ : WittVector p O)
    (ℓ : Fin n → WittVector p O) :
    S →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.FirstOrderQuotient ξ ρ ℓ :=
  (Ideal.Quotient.mk _).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.firstOrderTruncationMap Jg ρ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.firstOrderQuotientMap_apply {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {j : S →+* WittVector p O}
    {Jg : S →+* MvPowerSeries (Fin n) (WittVector p O)} (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j Jg) (ξ ρ : WittVector p O)
    (ℓ : Fin n → WittVector p O) (s : S) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.firstOrderQuotientMap Jg ξ ρ ℓ s = Ideal.Quotient.mk _ (inl (j s) + inr (ρ • fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg s i)) := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.firstOrderQuotientMap, RingHom.coe_comp, Function.comp_apply,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.firstOrderTruncationMap_apply hG]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.firstOrderQuotientMap_chart_equation {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {j : S →+* WittVector p O}
    {Jg : S →+* MvPowerSeries (Fin n) (WittVector p O)} (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j Jg) (ρ : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.firstOrderQuotientMap Jg (j (C.equation p)) ρ (fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg (C.equation p) i) (C.equation p) = 0 := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.firstOrderQuotientMap_apply hG]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_singleton _))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.quotientFirstOrderMap {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {j : S →+* WittVector p O}
    {Jg : S →+* MvPowerSeries (Fin n) (WittVector p O)} (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j Jg) (ρ : WittVector p O) :
    S ⧸ Ideal.span {C.equation p} →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.FirstOrderQuotient (j (C.equation p)) ρ (fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg (C.equation p) i) :=
  Ideal.Quotient.lift _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.firstOrderQuotientMap Jg _ ρ _) (by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.firstOrderQuotientMap_chart_equation hG, mul_zero])

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.quotientFirstOrderMap_mk {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {j : S →+* WittVector p O}
    {Jg : S →+* MvPowerSeries (Fin n) (WittVector p O)} (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j Jg) (ρ : WittVector p O) (s : S) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.quotientFirstOrderMap hG ρ (Ideal.Quotient.mk _ s) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.firstOrderQuotientMap Jg _ ρ _ s := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.reduction_firstOrderQuotientMap {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {j : S →+* WittVector p O}
    {Jg : S →+* MvPowerSeries (Fin n) (WittVector p O)} (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j Jg) (ξ ρ : WittVector p O)
    (ℓ : Fin n → WittVector p O) (s : S) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.reduction ξ ρ ℓ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.firstOrderQuotientMap Jg ξ ρ ℓ s) = Ideal.Quotient.mk _ (j s) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.firstOrderQuotientMap_apply hG, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TrivialSquareZeroQuotient.reduction_mk]
  simp

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.FirstOrderTruncation
