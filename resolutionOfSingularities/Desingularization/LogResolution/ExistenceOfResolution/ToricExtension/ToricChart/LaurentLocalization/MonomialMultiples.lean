import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.BaseChangeChartImageSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.BaseChangeChartRing
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.BaseChangeEquation
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.BaseChangeEquationSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundaryHypothesesSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FlatToricBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.QuotientMonomialIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChartSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.MonomialMultiples
open scoped BigOperators TensorProduct
section
universe u

section
variable {k : Type u} [CommRing k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K'] {p : ℕ} {A : Subalgebra k K} {r l : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}
  {α : Fin r → ℤ} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α) {Q' : AddSubmonoid (Fin (r + l) → ℤ)}
  (hQ : ∀ q ∈ Q, Fin.append q 0 ∈ Q')

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.monomial_localizationQuotient (z : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing T hQ)) [z.IsPrime] (F : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing T hQ) (q : Q') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial k Q' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationQuotient z F) q = Ideal.Quotient.mk _ (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing T hQ) (Localization.AtPrime z) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial k Q' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing T hQ) q)) := by
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.mem_span_of_monomial_mul_mem (hk : IsDomain k) (hn : IsNoetherianRing k) (hp0 : (p : k) ≠ 0) (hpm : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMaximalSpanNatCast k p)
    (hQ'T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsToric Q') (hα' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsInterior Q' (Fin.append α 0)) (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.FlatHypothesesOfEtaleHypotheses k) (y : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing T hQ)
    (hy : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial k Q' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing T hQ) ⟨_, hα'.1⟩ * y ∈ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeEquation T hQ}) : y ∈ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeEquation T hQ} := by
  classical
  set I : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing T hQ) := Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeEquation T hQ} with hI
  set α' : Q' := ⟨_, hα'.1⟩ with hα'def
  by_contra hyI
  have hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.colonIdeal I y ≠ ⊤ := by
    intro h
    have h1 : (1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing T hQ) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.colonIdeal I y := h ▸ Submodule.mem_top
    have h2 : (1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing T hQ) * y ∈ I := h1
    rw [one_mul] at h2
    exact hyI h2
  obtain ⟨z, hz, hJz⟩ := Ideal.exists_le_maximal _ hJ
  haveI := hz.isPrime
  have hχz : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial k Q' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing T hQ) α' ∈ z := hJz hy
  have hFz : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeEquation T hQ ∈ z := hJz (show _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeEquation T hQ * y ∈ I from I.mul_mem_right y (Ideal.subset_span rfl))
  have hnf : ∀ q : Q', _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsInterior Q' (q : Fin (r + l) → ℤ) → (q : Fin (r + l) → ℤ) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.nonUnitExponents k Q' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing T hQ) z := by
    intro q hq
    refine ⟨q.2, ?_⟩
    rintro ⟨h, hn⟩
    exact hn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.monomial_mem_of_isInterior T hQ z hχz hq)
  have eh : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundaryHypotheses k Q' T.c (p : k) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing T hQ) z (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeEquation T hQ) :=
    { dom := hk, noethk := hn, p0 := hp0, pmax := hpm, toric := hQ'T, tower := inferInstance,
      etale := inferInstance, FFz := hFz,
      bdry := ⟨_, α'.2, fun ⟨_, hn⟩ => hn hχz⟩,
      sub_const_mem_monomialIdeal := by
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.const_natCast, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeEquation_eq, sub_sub_cancel_left]
        refine neg_mem ?_
        have hG := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.toBaseChangeChartRing_interiorTerm_mem_span T hQ hα'
        refine (Ideal.span_le.mpr ?_) hG
        rintro _ ⟨q, hq, rfl⟩
        exact Ideal.subset_span ⟨q, hnf q hq, rfl⟩ }
  have ch := hE Q' T.c (p : k) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing T hQ) z (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeEquation T hQ) eh
  have hEm : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMonoidIdeal Q' (∅ : Set (Fin (r + l) → ℤ)) := ⟨Set.empty_subset _, fun _ h => h.elim⟩
  have hA3 := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.quotientMonomialIdealProperties k Q' (p : k) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing T hQ) z (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeEquation T hQ) ch).2.2.1 ∅ ∅ hEm hEm).2 α'
  set f : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationQuotient z (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeEquation T hQ) := Ideal.Quotient.mk _ (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing T hQ) (Localization.AtPrime z) y) with hf
  have h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial k Q' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationQuotient z (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeEquation T hQ)) α' * f ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal k Q' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationQuotient z (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeEquation T hQ)) (∅ : Set (Fin (r + l) → ℤ)) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.monomialIdeal_eq_bot_of_forall_not_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationQuotient z (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeEquation T hQ)) (∅ : Set (Fin (r + l) → ℤ)) (fun _ h => h), Ideal.mem_bot, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.monomial_localizationQuotient, hf, ← map_mul, ← map_mul,
      Ideal.Quotient.eq_zero_iff_mem]
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hy
    rw [← ha, map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  have h1 := (hA3 f).mp h0
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.monomialIdeal_eq_bot_of_forall_not_mem _ _ (fun a h => by simp at h), Ideal.mem_bot, hf, Ideal.Quotient.eq_zero_iff_mem] at h1
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp h1
  obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective z.primeCompl a
  have h2 : algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing T hQ) (Localization.AtPrime z) (b * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeEquation T hQ) =
      algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing T hQ) (Localization.AtPrime z) (y * s) := by
    rw [map_mul, map_mul, ← ha, mul_right_comm, IsLocalization.mk'_spec]
  obtain ⟨c, hc⟩ := IsLocalization.exists_of_eq (M := z.primeCompl) h2
  have h3 : ((c : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing T hQ) * s) * y ∈ I := by
    have : ((c : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing T hQ) * s) * y = (c * b) * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeEquation T hQ := by
      rw [mul_assoc, mul_assoc, hc]; ring
    rw [this]
    exact I.mul_mem_left _ (Ideal.subset_span rfl)
  have h4 : (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing T hQ) * s ∈ z := hJz h3
  rcases Ideal.IsPrime.mem_or_mem inferInstance h4 with h5 | h5
  · exact c.2 h5
  · exact s.2 h5

end
end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.MonomialMultiples
