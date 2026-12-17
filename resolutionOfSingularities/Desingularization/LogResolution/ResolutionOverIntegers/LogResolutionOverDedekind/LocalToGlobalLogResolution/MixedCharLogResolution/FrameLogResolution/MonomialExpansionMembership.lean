import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ToricResolutionHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToroidalContraction
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonomialExpansion
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogRegularLocus Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SncPrincipalization Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialContraction
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem unitMonomial_mem_of_mem {p : ℕ} {A : Subalgebra k K} {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}
    {α β : Fin r → ℤ} (T : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e α β) {q : Fin r → ℤ} (hq : q ∈ Q) : unitMonomial e q ∈ A :=
  T.emem q hq

end

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

def MonomialExpansionMemIffMonomialsMem : Prop := ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
  (A A' : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) {r : ℕ} (Q Q' : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α β : Fin r → ℤ),
  Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e α β → Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A' Q' e α β → Q ≤ Q' →
  A' = Algebra.adjoin (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) ((A : Set K) ∪ {f | ∃ q ∈ Q', f = unitMonomial e q}) →
  ∀ R ∈ spec A, ∀ R' ∈ spec A', R ≤ R' → unitMonomial e α ∈ nonUnitsIn R' →
  ∀ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K), IsReducedMonomialExpansion R e Q s h →
  ∀ E' : Set (Fin r → ℤ), IsMonoidIdeal Q' E' → (∑ q ∈ s, unitMonomial e q * h q) ∈ monomialSpanOfSet R' e E' →
    ∀ q ∈ s, unitMonomial e q ∈ monomialSpanOfSet R' e E'

theorem monomialExpansionMemIffMonomialsMem_of_classSumNotMem (hU : ClassSumNotMemNonunitMonomialIdeal.{u} p) (hM : ChartMonomialExpansionProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p))
    (hpu : ¬ IsUnit ((p : ℕ) : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p)) : MonomialExpansionMemIffMonomialsMem.{u} p := by
  intro K _ _ _ A A' r Q Q' e α β T T' hQQ' hA' R hR R' hR' hRR' hαR' s h hexp E' hE' hmem
  classical
  have hp : Nat.Prime p.p := Fact.out
  obtain ⟨-, -, hc', -, -, -, hf'⟩ := hM K A' p Q' e α β hp hpu T' R' hR' hαR'
  have hA'R' : A' ≤ R' := by
    obtain ⟨P, -, rfl⟩ := hR'
    intro x hx
    exact Algebra.subset_adjoin (Or.inl hx)
  have hmA' : ∀ q ∈ Q', unitMonomial e q ∈ R' := fun q hq => hA'R' (unitMonomial_mem_of_mem T' hq)
  have hsQ : ∀ q ∈ s, q ∈ Q := fun q hq => hexp.1 hq
  have hhR' : ∀ q ∈ s, h q ∈ R' := fun q hq => hRR' (hexp.2.2 q hq).1
  let le : (Fin r → ℤ) → (Fin r → ℤ) → Prop := fun x y => unitMonomial e (y - x) ∈ R'
  have leR : ∀ x, le x x := fun x => by
    show unitMonomial e (x - x) ∈ R'
    rw [sub_self, unitMonomial_zero]
    exact R'.one_mem
  have leT : ∀ x y z, le x y → le y z → le x z := fun x y z h1 h2 => by
    show unitMonomial e (z - x) ∈ R'
    rw [show z - x = (z - y) + (y - x) by abel, unitMonomial_add]
    exact R'.mul_mem h2 h1
  have hnon : ∀ x ∈ s, ∀ y ∈ s, le x y → ¬ IsUnitIn R' (unitMonomial e (y - x)) →
      unitMonomial e (y - x) ∈ nonunitMonomialIdeal R' e Q' := by
    intro x hx y hy hxy hnu
    obtain ⟨n, hn⟩ := T'.βint.2 y (hQQ' (hsQ y hy))
    obtain ⟨q'', hq'', u, hu, heq⟩ := hc' (unitMonomial e (y - x)) hxy (unitMonomial_ne_zero e _) ⟨n, by
      rw [← unitMonomial_sub, show n • β - (y - x) = (n • β - y) + x by abel, unitMonomial_add]
      exact R'.mul_mem (hmA' _ hn) (hmA' _ (hQQ' (hsQ x hx)))⟩
    have hq''U : ¬ IsUnitIn R' (unitMonomial e q'') := fun hU' => hnu (heq ▸ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogRegularLocus.isUnitIn_mul hu hU')
    rw [heq]
    exact mul_mem_spanIn hu.1 (Submodule.subset_span ⟨q'', hq'', rfl, hmA' _ hq'', hq''U⟩)
  let lt : (Fin r → ℤ) → (Fin r → ℤ) → Prop := fun x y => le x y ∧ (¬ le y x ∨ toLex x < toLex y)
  have ltT : ∀ x y z, lt x y → lt y z → lt x z := by
    rintro x y z ⟨h1, h1'⟩ ⟨h2, h2'⟩
    refine ⟨leT _ _ _ h1 h2, ?_⟩
    by_cases hzx : le z x
    · right
      have hyx : le y x := leT _ _ _ h2 hzx
      have hzy : le z y := leT _ _ _ hzx h1
      have a1 : toLex x < toLex y := h1'.resolve_left (not_not.2 hyx)
      have a2 : toLex y < toLex z := h2'.resolve_left (not_not.2 hzy)
      exact a1.trans a2
    · left
      exact hzx
  have ltI : ∀ x, ¬ lt x x := by
    rintro x ⟨h1, h1' | h1'⟩
    · exact h1' h1
    · exact _root_.lt_irrefl _ h1'
  let Tm : Finset (Fin r → ℤ) := s.filter (fun t => ∀ x ∈ s, ¬ lt x t)
  have hTs : Tm ⊆ s := Finset.filter_subset _ _
  have hbelow : ∀ q ∈ s, ∃ t ∈ Tm, le t q := by
    intro q hq
    let lt' : s → s → Prop := fun x y => lt x.1 y.1
    have : IsTrans s lt' := ⟨fun x y z h1 h2 => ltT _ _ _ h1 h2⟩
    have : Std.Irrefl lt' := ⟨fun x h1 => ltI _ h1⟩
    have wf : WellFounded lt' := Finite.wellFounded_of_trans_of_irrefl lt'
    obtain ⟨t, ht, hmin⟩ := wf.has_min {x : s | le x.1 q} ⟨⟨q, hq⟩, leR q⟩
    refine ⟨t.1, Finset.mem_filter.2 ⟨t.2, fun x hx hxt => hmin ⟨x, hx⟩ ?_ hxt⟩, ht⟩
    exact leT _ _ _ hxt.1 ht
  have hTanti : ∀ t ∈ Tm, ∀ t' ∈ Tm, le t' t → t = t' := by
    intro t ht t' ht' hle
    have h1 := (Finset.mem_filter.1 ht).2 t' (hTs ht')
    have h2 := (Finset.mem_filter.1 ht').2 t (hTs ht)
    have htt' : le t t' := by
      by_contra hn
      exact h1 ⟨hle, Or.inl hn⟩
    have n1 : ¬ toLex t' < toLex t := fun hl => h1 ⟨hle, Or.inr hl⟩
    have n2 : ¬ toLex t < toLex t' := fun hl => h2 ⟨htt', Or.inr hl⟩
    exact toLex.injective (le_antisymm (not_lt.1 n1) (not_lt.1 n2))
  let φ : (Fin r → ℤ) → (Fin r → ℤ) := fun q => if hq : q ∈ s then (hbelow q hq).choose else q
  have hφT : ∀ q ∈ s, φ q ∈ Tm := fun q hq => by
    simp only [φ, dif_pos hq]
    exact (hbelow q hq).choose_spec.1
  have hφle : ∀ q ∈ s, le (φ q) q := fun q hq => by
    simp only [φ, dif_pos hq]
    exact (hbelow q hq).choose_spec.2
  let H : (Fin r → ℤ) → K := fun t => ∑ q ∈ s.filter (fun q => φ q = t), unitMonomial e (q - t) * h q
  have hHt : ∀ t, H t = ∑ q ∈ s.filter (fun q => φ q = t), unitMonomial e (q - t) * h q := fun t => rfl
  have hsum : (∑ q ∈ s, unitMonomial e q * h q) = ∑ t ∈ Tm, unitMonomial e t * H t := by
    rw [← Finset.sum_fiberwise_of_maps_to hφT]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [hHt, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [← mul_assoc, ← unitMonomial_add, show t + (q - t) = q by abel]
  have hHR : ∀ t ∈ Tm, H t ∈ R' := by
    intro t _
    rw [hHt]
    refine Subalgebra.sum_mem _ (fun q hq => ?_)
    obtain ⟨hqs, hφq⟩ := Finset.mem_filter.1 hq
    have hle : le t q := by
      rw [← hφq]
      exact hφle q hqs
    exact R'.mul_mem hle (hhR' q hqs)
  have hHnot : ∀ t ∈ Tm, H t ∉ nonunitMonomialIdeal R' e Q' := by
    intro t ht hH
    have htS := hTs ht
    let c := s.filter (fun q => IsUnitIn R' (unitMonomial e (q - t)))
    have hcf : ∀ q ∈ s, IsUnitIn R' (unitMonomial e (q - t)) → φ q = t := by
      intro q hq hu
      have h1 : le q t := by
        show unitMonomial e (t - q) ∈ R'
        rw [unitMonomial_sub_eq_inv]
        exact hu.2.2
      exact (hTanti t ht (φ q) (hφT q hq) (leT _ _ _ (hφle q hq) h1)).symm
    have hsplit := Finset.sum_filter_add_sum_filter_not (s.filter (fun q => φ q = t))
      (fun q => IsUnitIn R' (unitMonomial e (q - t))) (fun q => unitMonomial e (q - t) * h q)
    have hc_eq : (s.filter (fun q => φ q = t)).filter (fun q => IsUnitIn R' (unitMonomial e (q - t))) = c := by
      ext q
      simp only [Finset.mem_filter, c]
      constructor
      · rintro ⟨⟨hq, -⟩, hu⟩
        exact ⟨hq, hu⟩
      · rintro ⟨hq, hu⟩
        exact ⟨⟨hq, hcf q hq hu⟩, hu⟩
    rw [hc_eq, ← hHt] at hsplit
    have hrest : (∑ q ∈ (s.filter (fun q => φ q = t)).filter (fun q => ¬ IsUnitIn R' (unitMonomial e (q - t))),
        unitMonomial e (q - t) * h q) ∈ nonunitMonomialIdeal R' e Q' := by
      apply sum_mem_spanIn
      intro q hq
      simp only [Finset.mem_filter] at hq
      obtain ⟨⟨hqs, hφq⟩, hnu⟩ := hq
      have hle : le t q := by
        rw [← hφq]
        exact hφle q hqs
      rw [mul_comm]
      exact mul_mem_spanIn (hhR' q hqs) (hnon t htS q hqs hle hnu)
    have hcsum : (∑ q ∈ c, unitMonomial e (q - t) * h q) ∈ nonunitMonomialIdeal R' e Q' := by
      have e1 : (∑ q ∈ c, unitMonomial e (q - t) * h q) = H t - (∑ q ∈ (s.filter (fun q => φ q = t)).filter
          (fun q => ¬ IsUnitIn R' (unitMonomial e (q - t))), unitMonomial e (q - t) * h q) := by
        rw [← hsplit]
        ring
      rw [e1]
      exact sub_mem_spanIn hH hrest
    exact hU K A A' Q Q' e α β T T' hQQ' hA' R hR R' hR' hRR' hαR' s h hexp c t htS
      (Finset.filter_subset _ _) (fun q hq => by simp [c, hq]) hcsum
  have hexp' : IsReducedMonomialExpansion R' e Q' Tm H := by
    refine ⟨fun q hq => hQQ' (hsQ q (hTs (Finset.mem_coe.1 hq))), fun x hx y hy hxy => ?_,
      fun t ht => ⟨hHR t ht, hHnot t ht⟩⟩
    have hle : le x y := by
      show unitMonomial e (y - x) ∈ R'
      rw [unitMonomial_sub]
      exact hxy
    exact (hTanti y hy x hx hle).symm
  have hmem' : (∑ t ∈ Tm, unitMonomial e t * H t) ∈ monomialSpanOfSet R' e E' := by
    rw [← hsum]
    exact hmem
  have hall := (hf' E' hE' Tm H hexp').1 hmem'
  intro q hq
  have e2 : unitMonomial e q = unitMonomial e (q - φ q) * unitMonomial e (φ q) := by
    rw [← unitMonomial_add]
    congr 1
    abel
  rw [e2]
  exact mul_mem_spanIn (hφle q hq) (hall (φ q) (hφT q hq))

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonomialExpansion
