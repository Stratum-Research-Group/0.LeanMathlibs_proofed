import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.LiftExistenceDefs
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.ChartQuotientToField
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.CenterUniqueness
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.NormalizedBlowupMembership
import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltEmbedding
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EtaleDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BallCenters
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RelativeChartDistance
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ChartValuation.ChartValuation
section

open NNReal

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ChartValuation.exists_real_valuation_isEquiv {L : Type u} [Field L] (W : ValuationSubring L) (hW : IsDiscreteValuationRing W) :
    ∃ v : Valuation L ℝ≥0, v.IsEquiv W.valuation := by
  let w := (IsDiscreteValuationRing.maximalIdeal W).valuation L
  have he : (2 : ℝ≥0) ≠ 0 := two_ne_zero
  have hm : StrictMono (WithZeroMulInt.toNNReal he) := WithZeroMulInt.toNNReal_strictMono (by norm_num)
  refine ⟨w.map ⟨WithZeroMulInt.toNNReal he, hm.monotone⟩, ?_⟩
  rw [Valuation.isEquiv_iff_val_le_one]
  intro x
  change WithZeroMulInt.toNNReal he (w x) ≤ 1 ↔ _
  rw [← map_one (WithZeroMulInt.toNNReal he), hm.le_iff_le,
    ValuationSubring.valuation_le_one_iff]
  constructor
  · intro h
    obtain ⟨a, rfl⟩ := IsDiscreteValuationRing.exists_lift_of_le_one h
    exact a.2
  · intro h
    have := IsDedekindDomain.HeightOneSpectrum.valuation_le_one (K := L)
      (IsDiscreteValuationRing.maximalIdeal W) (⟨x, h⟩ : W)
    simpa using this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ChartValuation.exists_finset_adjoin_eq_top_of_essFiniteType {E : Type u} [CommRing E] [IsDomain E] (hE : Algebra.EssFiniteType ℤ E) [CharZero (FractionRing E)] :
    ∃ s : Finset (FractionRing E), IntermediateField.adjoin ℚ (s : Set (FractionRing E)) = ⊤ := by
  have : Algebra.EssFiniteType E (FractionRing E) :=
    Algebra.EssFiniteType.of_isLocalization (R := E) (S := FractionRing E) (nonZeroDivisors E)
  have : Algebra.EssFiniteType ℤ (FractionRing E) := Algebra.EssFiniteType.comp ℤ E (FractionRing E)
  have : @IsScalarTower ℤ ℚ (FractionRing E) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq (fun x => by simp only [algebraMap_int_eq, eq_intCast, map_intCast])
  have : Algebra.EssFiniteType ℚ (FractionRing E) := Algebra.EssFiniteType.of_comp ℤ ℚ (FractionRing E)
  exact IntermediateField.fg_top_iff.2 this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ChartValuation.essFiniteType_chartRing {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) : Algebra.EssFiniteType ℤ S := by
  have h := C.eft
  algebraize [C.τ]
  have : IsScalarTower ℤ (MvPolynomial (Fin n) ℤ) S := inferInstance
  exact Algebra.EssFiniteType.comp ℤ (MvPolynomial (Fin n) ℤ) S

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ChartValuation.essFiniteType_deformationRing {p : ℕ} [Fact p.Prime] {n nB l N : ℕ} {S SB S₁ : Type u} [CommRing S] [CommRing SB] [CommRing S₁]
    {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB} {B : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.BaseChartLift p CB l C} (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.EtaleDeformationData p B N S₁) :
    Algebra.EssFiniteType ℤ S₁ := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ChartValuation.essFiniteType_chartRing C
  have h := G.eft
  algebraize [(MvPolynomial.eval₂Hom G.ι₁ G.bv : MvPolynomial (Fin nB) S →+* S₁)]
  have : Algebra.EssFiniteType ℤ (MvPolynomial (Fin nB) S) := Algebra.EssFiniteType.comp ℤ S _
  have : IsScalarTower ℤ (MvPolynomial (Fin nB) S) S₁ := inferInstance
  exact Algebra.EssFiniteType.comp ℤ (MvPolynomial (Fin nB) S) S₁

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ChartValuation.essFiniteType_localizedQuotient {p : ℕ} [Fact p.Prime] {n nB l N : ℕ} {S SB S₁ : Type u} [CommRing S] [CommRing SB] [CommRing S₁]
    {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB} {B : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.BaseChartLift p CB l C} (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.EtaleDeformationData p B N S₁) (g₀ : S₁) :
    @Algebra.EssFiniteType ℤ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) g₀)) _ _ (Ring.toIntAlgebra _) := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ChartValuation.essFiniteType_deformationRing G
  have h : Algebra.EssFiniteType ℤ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) g₀)) := inferInstance
  convert h
  exact Subsingleton.elim _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ChartValuation.charZero_of_isLocalization_int {k K' : Type u} [CommRing k] [Field K'] [Algebra k K'] [FaithfulSMul k K']
    (M : Submonoid ℤ) (hk : IsLocalization M k) : CharZero K' := by
  have hinj := FaithfulSMul.algebraMap_injective k K'
  have : Nontrivial k := (algebraMap k K').domain_nontrivial
  have h0 : (0 : ℤ) ∉ M := by
    intro h
    have := IsLocalization.map_units k (⟨0, h⟩ : M)
    simp at this
  have hM : M ≤ nonZeroDivisors ℤ := le_nonZeroDivisors_of_noZeroDivisors h0
  have hinj2 : Function.Injective (algebraMap ℤ k) := IsLocalization.injective k hM
  refine ⟨fun m n h => ?_⟩
  have h1 : algebraMap k K' (algebraMap ℤ k m) = algebraMap k K' (algebraMap ℤ k n) := by simpa using h
  exact_mod_cast hinj2 (hinj h1)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ChartValuation.exists_lift_of_injective_of_forall_mem_range {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] (i : A →+* B)
    (hi : Function.Injective i) (f : R →+* B) (hf : ∀ z, ∃ y, i y = f z) :
    ∃ g : R →+* A, ∀ z, i (g z) = f z := by
  choose g hg using hf
  let g' : R →+* A :=
    { toFun := g
      map_one' := hi (by rw [hg, map_one, map_one])
      map_mul' := fun a b => hi (by rw [map_mul, hg, hg, hg, map_mul])
      map_zero' := hi (by rw [hg, map_zero, map_zero])
      map_add' := fun a b => hi (by rw [map_add, hg, hg, hg, map_add]) }
  exact ⟨g', hg⟩

section
variable {E L : Type u} [CommRing E] [Field L] [Algebra E L] {q : Ideal E} [hq : q.IsPrime] {W : ValuationSubring L}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ChartValuation.algebraMap_mem_of_forall_div_mem (hW1 : ∀ x y : E, y ∉ q → algebraMap E L x / algebraMap E L y ∈ W) (x : E) :
    algebraMap E L x ∈ W := by
  have h1 : (1 : E) ∉ q := fun h => hq.ne_top ((Ideal.eq_top_iff_one q).2 h)
  simpa using hW1 x 1 h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ChartValuation.valuation_algebraMap_eq_one_of_not_mem (hinj : Function.Injective (algebraMap E L))
    (hW1 : ∀ x y : E, y ∉ q → algebraMap E L x / algebraMap E L y ∈ W) (x : E) (hx : x ∉ q) :
    W.valuation (algebraMap E L x) = 1 := by
  have h0 : algebraMap E L x ≠ 0 := fun h => hx (by rw [(map_eq_zero_iff _ hinj).1 h]; exact q.zero_mem)
  have hm := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ChartValuation.algebraMap_mem_of_forall_div_mem hW1 x
  have hi : (algebraMap E L x)⁻¹ ∈ W := by simpa using hW1 1 x hx
  have hu : IsUnit (⟨_, hm⟩ : W) := IsUnit.of_mul_eq_one (⟨_, hi⟩ : W) (Subtype.ext (mul_inv_cancel₀ h0))
  exact (W.valuation_eq_one_iff _).mp hu

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ChartValuation.valuation_algebraMap_lt_one_iff_mem (hinj : Function.Injective (algebraMap E L))
    (hW1 : ∀ x y : E, y ∉ q → algebraMap E L x / algebraMap E L y ∈ W)
    (hW2 : ∀ x ∈ q, W.valuation (algebraMap E L x) < 1) (x : E) :
    W.valuation (algebraMap E L x) < 1 ↔ x ∈ q := by
  refine ⟨fun h => ?_, hW2 x⟩
  by_contra hx
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ChartValuation.valuation_algebraMap_eq_one_of_not_mem hinj hW1 x hx] at h
  exact lt_irrefl _ h

end

section
variable {L : Type u} [Field L] {W : ValuationSubring L} {v : Valuation L ℝ≥0}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ChartValuation.le_one_iff_mem (h : v.IsEquiv W.valuation) (x : L) : v x ≤ 1 ↔ x ∈ W := by
  rw [← W.valuation_le_one_iff, ← map_one v, ← map_one W.valuation]
  exact h.le_iff_le

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ChartValuation.lt_one_iff_valuation_lt_one (h : v.IsEquiv W.valuation) (x : L) : v x < 1 ↔ W.valuation x < 1 := by
  rw [← map_one v, ← map_one W.valuation]
  exact h.lt_iff_lt

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ChartValuation.valuation_eq_iff_of_isEquiv (h : v.IsEquiv W.valuation) (x y : L) : v x = v y ↔ W.valuation x = W.valuation y := by
  rw [le_antisymm_iff, le_antisymm_iff, h.le_iff_le, h.le_iff_le]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ChartValuation.valuation_eq_zero_iff (x : L) : v x = 0 ↔ x = 0 := Valuation.zero_iff v

end

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ChartValuation.ChartValuation
