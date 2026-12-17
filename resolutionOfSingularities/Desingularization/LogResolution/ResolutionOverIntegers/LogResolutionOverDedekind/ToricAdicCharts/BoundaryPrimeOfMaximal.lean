import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.BoundaryPrimeFlatness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.MonomialIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.BaseChangeEquation
namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricTensorChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
universe w

variable {p : ℕ} [Fact p.Prime] {r c : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {S : Type w} [CommRing S]

theorem isBoundaryPrime_of_isMaximal (T : ToricAdicChartPair p Q c S) (z : Ideal S) (hz : z.IsMaximal) : IsBoundaryPrime T z := by
  haveI := T.isAdicComplete
  have hJ := IsAdicComplete.le_jacobson_bot (Ideal.span {(p : S), T.χ (Multiplicative.ofAdd T.α)})
  have hle : (⊥ : Ideal S).jacobson ≤ z := by
    show sInf _ ≤ z
    exact sInf_le ⟨bot_le, hz⟩
  exact ⟨hle (hJ (Ideal.subset_span (Set.mem_insert _ _))),
    hle (hJ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))⟩

theorem mem_span_boundaryEquation_of_character_mul_mem (T : ToricAdicChartPair p Q c S) (q : Q) (y : S)
    (hy : T.χ (Multiplicative.ofAdd q) * y ∈ Ideal.span {T.boundaryEquation}) : y ∈ Ideal.span {T.boundaryEquation} := by
  classical
  letI := algebraMonoidAlgebra T.toToricFPair
  set I : Ideal S := Ideal.span {T.boundaryEquation} with hI
  by_contra hyI
  let J : Ideal S :=
    { carrier := {s | s * y ∈ I}
      add_mem' := fun {a b} ha hb => by
        show (a + b) * y ∈ I
        rw [add_mul]
        exact I.add_mem ha hb
      zero_mem' := by
        show (0 : S) * y ∈ I
        rw [zero_mul]
        exact I.zero_mem
      smul_mem' := fun a x hx => by
        show a • x * y ∈ I
        rw [smul_eq_mul, mul_assoc]
        exact I.mul_mem_left a hx }
  have hmem : ∀ s, s ∈ J ↔ s * y ∈ I := fun s => Iff.rfl
  have hJ : J ≠ ⊤ := by
    intro h
    have h1 : (1 : S) ∈ J := h ▸ Submodule.mem_top
    have h2 : (1 : S) * y ∈ I := (hmem 1).mp h1
    rw [one_mul] at h2
    exact hyI h2
  obtain ⟨z, hz, hJz⟩ := Ideal.exists_le_maximal _ hJ
  haveI := hz.isPrime
  have hH := isBoundaryPrime_of_isMaximal T z hz
  have hEm : IsMonoidIdeal Q (∅ : Set (Fin r → ℤ)) := ⟨Set.empty_subset _, fun _ h => h.elim⟩
  have hA3 := ((flatness_of_isBoundaryPrime T z hH).2.2.1 ∅ ∅ hEm hEm).2 q
  set f : LocalizationQuotient z T.boundaryEquation := Ideal.Quotient.mk _ (algebraMap S (Localization.AtPrime z) y) with hf
  have hχ : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial ULiftInt.{w} Q (LocalizationQuotient z T.boundaryEquation) q = Ideal.Quotient.mk _ (algebraMap S (LocalizationAt z) (T.χ (Multiplicative.ofAdd q))) := by
    rw [MonomialIdealExpansion.monomial_localizationQuotient]; congr 2; exact FaceRetraction.algebraMonoidAlgebra_single T.toToricFPair q
  have h0 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial ULiftInt.{w} Q (LocalizationQuotient z T.boundaryEquation) q * f ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt.{w} Q (LocalizationQuotient z T.boundaryEquation) (∅ : Set (Fin r → ℤ)) := by
    rw [monomialIdeal_eq_bot_of_forall_not_mem (LocalizationQuotient z T.boundaryEquation) (∅ : Set (Fin r → ℤ)) (fun _ h => h), Ideal.mem_bot, hχ, hf, ← map_mul, ← map_mul,
      Ideal.Quotient.eq_zero_iff_mem]
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hy
    rw [← ha, map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  have h1 := (hA3 f).mp h0
  rw [monomialIdeal_eq_bot_of_forall_not_mem _ _ (fun a h => by simp at h), Ideal.mem_bot, hf, Ideal.Quotient.eq_zero_iff_mem] at h1
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp h1
  obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective z.primeCompl a
  have h2 : algebraMap S (Localization.AtPrime z) (b * T.boundaryEquation) = algebraMap S (Localization.AtPrime z) (y * s) := by
    rw [map_mul, map_mul, ← ha, mul_right_comm, IsLocalization.mk'_spec]
  obtain ⟨c', hc⟩ := IsLocalization.exists_of_eq (M := z.primeCompl) h2
  have h3 : ((c' : S) * s) * y ∈ I := by
    have : ((c' : S) * s) * y = (c' * b) * T.boundaryEquation := by
      rw [mul_assoc, mul_assoc, hc]; ring
    rw [this]
    exact I.mul_mem_left _ (Ideal.subset_span rfl)
  have h4 : (c' : S) * s ∈ z := hJz ((hmem _).mpr h3)
  rcases Ideal.IsPrime.mem_or_mem inferInstance h4 with h5 | h5
  · exact c'.2 h5
  · exact s.2 h5

theorem eq_zero_of_character_pow_mul_eq_zero (T : ToricAdicChartPair p Q c S) (q : Q) (N : ℕ) (x : S ⧸ Ideal.span {T.boundaryEquation})
    (hx : (Ideal.Quotient.mk _ (T.χ (Multiplicative.ofAdd q))) ^ N * x = 0) : x = 0 := by
  induction N generalizing x with
  | zero => rwa [pow_zero, one_mul] at hx
  | succ n ih =>
    have h1 : Ideal.Quotient.mk _ (T.χ (Multiplicative.ofAdd q)) * x = 0 :=
      ih _ (by rw [← mul_assoc, ← pow_succ]; exact hx)
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at h1
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact mem_span_boundaryEquation_of_character_mul_mem T q y h1

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricTensorChart
