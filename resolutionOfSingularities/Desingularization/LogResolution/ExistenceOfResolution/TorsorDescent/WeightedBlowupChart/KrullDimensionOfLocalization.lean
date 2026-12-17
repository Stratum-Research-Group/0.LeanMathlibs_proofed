import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.DimensionOverPrime.QuotientDimensionBound
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.KrullDimensionCondition
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.ValuationCenterIntegers
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.KrullDimensionOfLocalization
section
universe u

section
variable {k A : Type u} [CommRing k] [IsDomain k] [IsNoetherianRing k] [CommRing A] [IsDomain A]
  [Algebra k A] [FaithfulSMul k A]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HeightOfMaximalIdealOverPrime.exists_trdeg_eq_height_le_add_one [IsNoetherianRing A] [Algebra.FiniteType k A] (p : k)
    (hpm : (Ideal.span {p}).IsMaximal) (hp0 : p ≠ 0) (m : Ideal A) [hm : m.IsMaximal]
    (hpA : algebraMap k A p ∈ m) : ∃ n : ℕ, Algebra.trdeg k A = n ∧ m.height ≤ (n : ℕ∞) + 1 := by
  have hJm : Ideal.span {algebraMap k A p} ≤ m := (Ideal.span_singleton_le_iff_mem m).mpr hpA
  have hJ : Ideal.span {algebraMap k A p} ≠ ⊤ := fun h => hm.ne_top (top_le_iff.mp (h ▸ hJm))
  obtain ⟨s, hsd, hsn⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.DimensionOverPrime.exists_ringKrullDim_quotient_eq_le_trdeg p hpm hp0 hJ
  have hU1 : m.height ≤ (m.map (Ideal.Quotient.mk (Ideal.span {algebraMap k A p}))).height + 1 :=
    Ideal.height_le_height_add_one_of_mem hpA
  have hmJ : (m.map (Ideal.Quotient.mk (Ideal.span {algebraMap k A p}))).IsPrime :=
    Ideal.isPrime_map_quotientMk_of_isPrime hJm
  have hU2 := Ideal.height_le_ringKrullDim_of_ne_top hmJ.ne_top
  rw [hsd] at hU2
  have hU2' : (m.map (Ideal.Quotient.mk (Ideal.span {algebraMap k A p}))).height ≤ s := by
    exact_mod_cast hU2
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Algebra.trdeg k A = n :=
    Cardinal.lt_aleph0.mp (trdeg_lt_aleph0_of_finiteType (R := k) (S := A))
  rw [hn] at hsn
  have hsn' : s ≤ n := by exact_mod_cast hsn
  refine ⟨n, hn, ?_⟩
  calc m.height ≤ (m.map (Ideal.Quotient.mk (Ideal.span {algebraMap k A p}))).height + 1 := hU1
    _ ≤ (s : ℕ∞) + 1 := by gcongr
    _ ≤ (n : ℕ∞) + 1 := by gcongr

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.krullDimLocalizationLeTrdegAdd_of_chartAxioms (k : Type u) [CommRing k] (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.KrullDimLocalizationLeTrdegAddOne k := by
  intro K _ _ _ p A m hK hA hm hpm
  obtain ⟨⟨hdom, hnoeth, hchar⟩, hprime, -, hPU, -⟩ := hK
  obtain ⟨hAN, hAF, -, hAT⟩ := hB.chart hA
  have hinjA : Function.Injective (algebraMap k A) := by
    intro a b h
    apply FaithfulSMul.algebraMap_injective k K
    have := congrArg (fun x : A => (x : K)) h
    simpa using this
  have : FaithfulSMul k A := (faithfulSMul_iff_algebraMap_injective k A).mpr hinjA
  have hp0 : ((p : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr hprime.ne_zero
  have hpA : algebraMap k A (p : k) ∈ m := by rw [map_natCast]; exact hpm
  obtain ⟨n, hn, hht⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HeightOfMaximalIdealOverPrime.exists_trdeg_eq_height_le_add_one (p : k) hPU hp0 m hpA
  have h1 : Algebra.trdeg A K = 0 := by
    have : Algebra.IsAlgebraic A K := IsLocalization.isAlgebraic _ (nonZeroDivisors A)
    exact trdeg_eq_zero
  have h2 := trdeg_add_eq k A (A := K)
  rw [h1, add_zero] at h2
  refine ⟨n, h2.symm.trans hn, ?_⟩
  have hle := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CenterValuationDimension.le_localizationAt A m
  let _ : Algebra A (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A m) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CenterValuationDimension.isLocalization_atPrime_localizationAt hm.isPrime hle
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height m (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A m)]
  have : ((m.height : ℕ∞) : WithBot ℕ∞) ≤ (((n : ℕ∞) + 1 : ℕ∞) : WithBot ℕ∞) := by
    exact_mod_cast hht
  simpa using this

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.KrullDimensionOfLocalization
