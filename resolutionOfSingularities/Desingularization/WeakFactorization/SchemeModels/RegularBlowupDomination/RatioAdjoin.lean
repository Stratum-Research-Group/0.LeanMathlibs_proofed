import Desingularization.WeakFactorization.SchemeModels.RegularBlowupDomination.AdjoinElement
import Desingularization.Statements
namespace Desingularization.WeakFactorization.SchemeModels.RegularBlowupDomination
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra IsLocalRing Polynomial
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def HasRegularQuotients {A : Type*} [CommRing A] (a : A) {m : ℕ} (y : Fin m → A) : Prop :=
  ∀ U : Finset (Fin m), IsRegularLocalRing (A ⧸ Ideal.span (insert a (y '' (U : Set (Fin m)))))

theorem span_insert_insert_of_mem_span_singleton {A : Type*} [CommRing A] (u v : A) (X : Set A) (hv : v ∈ Ideal.span {u}) :
    Ideal.span (insert u (insert v X)) = Ideal.span (insert u X) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro x (rfl | rfl | hx)
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · exact Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _)) hv
    · exact Ideal.subset_span (Set.mem_insert_of_mem _ hx)
  · exact Ideal.span_mono (Set.insert_subset_insert (Set.subset_insert _ _))

theorem localizationAt_le_of_isUnitIn {A B : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) (hAB : A ≤ B)
    (h : ∀ y : A, y ∉ p → _root_.Desingularization.LogRegularModels.IsUnitIn B y) : _root_.Desingularization.LogRegularModels.localizationAt A p ≤ B := by
  show Algebra.adjoin k _ ≤ B
  refine Algebra.adjoin_le (Set.union_subset (fun x hx => hAB hx) ?_)
  rintro x ⟨b, hb, rfl⟩
  exact (h b hb).2.2

theorem eq_of_mem_spec_of_dominates_maximal (S B : Subalgebra k K) [IsLocalRing S] (hB : B ∈ _root_.Desingularization.LogRegularModels.spec S)
    (hdom : ∀ r : S, r ∈ maximalIdeal S → ¬ _root_.Desingularization.LogRegularModels.IsUnitIn B r) : B = S := by
  obtain ⟨p, hp, rfl⟩ := hB
  have hmax : maximalIdeal S ≤ p := by
    intro r hr
    by_contra hrp
    exact hdom r hr (not_not.1 fun h => hrp ((Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_iff_not_isUnitIn_localizationAt hp r).2 h))
  refine le_antisymm (localizationAt_le_of_isUnitIn hp le_rfl fun z hz => ?_) (le_localizationAt S p)
  have hzu : IsUnit z := by
    by_contra hu
    exact hz (hmax ((mem_maximalIdeal z).2 hu))
  exact (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isUnitIn_coe_iff_isUnit z).2 hzu

private theorem quotient_span_singleton_of_hasRegularQuotients {A : Type*} [CommRing A] {a : A} {m : ℕ} {y : Fin m → A}
    (h : HasRegularQuotients a y) : IsRegularLocalRing (A ⧸ Ideal.span {a}) := by
  have h0 := h ∅
  have e : insert a (y '' ((∅ : Finset (Fin m)) : Set (Fin m))) = {a} := by ext; simp
  rw [e] at h0
  exact h0

private theorem span_singleton_isPrime_of_hasRegularQuotients {A : Type*} [CommRing A] {a : A} {m : ℕ} {y : Fin m → A}
    (h : HasRegularQuotients a y) : (Ideal.span {a}).IsPrime := by
  haveI := quotient_span_singleton_of_hasRegularQuotients h
  haveI := Desingularization.LocalCoordinates.RegularAndNormalCrossings.RegularLocalRing.isDomain (A ⧸ Ideal.span {a})
  exact (Ideal.Quotient.isDomain_iff_prime _).1 inferInstance

theorem isRegularLocalRing_of_mem_spec_adjoin_ratios (m : ℕ) : ∀ (S : Subalgebra k K) [IsLocalRing S] [IsNoetherianRing S] (a : S) (y : Fin m → S)
    (B : Subalgebra k K), (a : K) ≠ 0 → HasRegularQuotients a y → (∀ r : S, r ∈ maximalIdeal S → ¬ _root_.Desingularization.LogRegularModels.IsUnitIn B r) →
    B ∈ _root_.Desingularization.LogRegularModels.spec (Algebra.adjoin k ((S : Set K) ∪ Set.range (fun t => (y t : K) / a))) → IsRegularLocalRing B := by
  induction m with
  | zero =>
    intro S _ _ a y B ha hreg hdom hB
    have hA : Algebra.adjoin k ((S : Set K) ∪ Set.range (fun t : Fin 0 => (y t : K) / a)) = S := by
      rw [Set.range_eq_empty, Set.union_empty, Algebra.adjoin_eq]
    rw [hA] at hB
    rw [eq_of_mem_spec_of_dominates_maximal S B hB hdom]
    have hq := quotient_span_singleton_of_hasRegularQuotients hreg
    have ha0 : a ≠ 0 := fun h => ha (by rw [h]; rfl)
    have haM : a ∈ maximalIdeal S := by
      by_contra h
      have hu : IsUnit a := by
        by_contra hu
        exact h ((mem_maximalIdeal a).2 hu)
      haveI := hq.toIsLocalRing
      exact not_subsingleton (S ⧸ Ideal.span {a})
        (Ideal.Quotient.subsingleton_iff.2 (Ideal.span_singleton_eq_top.2 hu))
    exact isRegularLocalRing_of_quotient_span_singleton haM ha0 hq
  | succ m ih =>
    intro S _ _ a y B ha hreg hdom hB
    classical
    set w : K := (y 0 : K) / a with hw
    have hBloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra B :=
      (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.1 hB).1
    have hAB : Algebra.adjoin k ((S : Set K) ∪ Set.range (fun t => (y t : K) / a)) ≤ B :=
      Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hB
    have hwB : w ∈ B := hAB (Algebra.subset_adjoin (Or.inr ⟨0, rfl⟩))
    have hS1B : adjoinElement S w ≤ B :=
      Algebra.adjoin_le (Set.union_subset (fun x hx => hAB (Algebra.subset_adjoin (Or.inl hx)))
        (Set.singleton_subset_iff.2 hwB))
    have hp := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isPrime_comapMaximalIdeal hS1B hBloc
    have hpB := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_comapMaximalIdeal_iff hS1B hBloc
    set p := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.comapMaximalIdeal hS1B hBloc with hpdef
    haveI : IsLocalRing (_root_.Desingularization.LogRegularModels.localizationAt (adjoinElement S w) p) :=
      Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocalSubalgebra_iff_isLocalRing.1
        (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocalSubalgebra_localizationAt hp)
    haveI : IsNoetherianRing (adjoinElement S w) := isNoetherianRing_adjoinElement S w
    haveI : IsNoetherianRing (_root_.Desingularization.LogRegularModels.localizationAt (adjoinElement S w) p) := by
      letI : Algebra (adjoinElement S w) (_root_.Desingularization.LogRegularModels.localizationAt (adjoinElement S w) p) :=
        (Subalgebra.inclusion (le_localizationAt (adjoinElement S w) p)).toAlgebra
      haveI := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocalizationAtPrime_localizationAt hp
        (le_localizationAt (adjoinElement S w) p)
      exact IsLocalization.isNoetherianRing p.primeCompl _ inferInstance
    have hS'B : _root_.Desingularization.LogRegularModels.localizationAt (adjoinElement S w) p ≤ B :=
      localizationAt_le_of_isUnitIn hp hS1B fun z hz => not_not.1 fun h => hz ((hpB z).2 h)
    set S' := _root_.Desingularization.LogRegularModels.localizationAt (adjoinElement S w) p with hS'
    have hSS' : S ≤ S' := (le_adjoinElement S w).trans (le_localizationAt _ p)
    set ι : S →+* S' := (Subalgebra.inclusion hSS').toRingHom with hι
    have hwS' : w ∈ S' := le_localizationAt _ p (mem_adjoinElement_self S w)
    refine ih S' (ι a) (fun t => ι (y t.succ)) B ha ?_ ?_ ?_
    · intro U
      have hpa := span_singleton_isPrime_of_hasRegularQuotients hreg
      have hpm : ∀ r : S, Subalgebra.inclusion (le_adjoinElement S w) r ∈ p ↔ r ∈ maximalIdeal S := by
        intro r
        rw [hpB]
        constructor
        · intro hn
          by_contra hr
          have hru : IsUnit r := by
            by_contra hu
            exact hr ((mem_maximalIdeal r).2 hu)
          exact hn (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mono
            ((le_adjoinElement S w).trans hS1B)
            ((Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isUnitIn_coe_iff_isUnit r).2 hru))
        · exact hdom r
      set U' : Finset (Fin (m + 1)) := insert 0 (U.map (Fin.succEmb m)) with hU'
      have hJ := hreg U'
      have haJ : a ∈ Ideal.span (insert a (y '' (U' : Set (Fin (m + 1))))) :=
        Ideal.subset_span (Set.mem_insert _ _)
      have hbJ : y 0 ∈ Ideal.span (insert a (y '' (U' : Set (Fin (m + 1))))) :=
        Ideal.subset_span (Set.mem_insert_of_mem _ ⟨0, by simp [hU'], rfl⟩)
      have key := isRegularLocalRing_chart_quotient S a (y 0) ha hpa w hw p hp hpm _ haJ hbJ hJ
      have hv : ι (y 0) ∈ Ideal.span {ι a} := by
        refine Ideal.mem_span_singleton'.2 ⟨⟨w, hwS'⟩, Subtype.ext ?_⟩
        show w * (a : K) = (y 0 : K)
        rw [hw, div_mul_cancel₀ _ ha]
      have hmap : (Ideal.span (insert a (y '' (U' : Set (Fin (m + 1)))))).map
          (Subalgebra.inclusion ((le_adjoinElement S w).trans (le_localizationAt _ p))).toRingHom =
          Ideal.span (insert (ι a) ((fun t => ι (y t.succ)) '' (U : Set (Fin m)))) := by
        rw [Ideal.map_span, ← span_insert_insert_of_mem_span_singleton _ _ _ hv]
        congr 1
        simp only [hU', Finset.coe_insert, Finset.coe_map, Set.image_insert_eq, Set.image_image, Fin.coe_succEmb]
        rfl
      rw [hmap] at key
      exact key
    · intro r hr hu
      apply hr
      obtain ⟨α, hα, β, hβ, hβu, hrαβ⟩ :=
        (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocalizationOf_localizationAt hp).2 r r.2
      have hβ0 : β ≠ 0 := hβu.2.1
      have hαB : _root_.Desingularization.LogRegularModels.IsUnitIn B α := by
        have hαeq : α = (r : K) * β := by rw [hrαβ, div_mul_cancel₀ _ hβ0]
        rw [hαeq]
        exact Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mul hu
          (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mono hS'B hβu)
      have hαp : (⟨α, hα⟩ : adjoinElement S w) ∉ p := fun h => (hpB _).1 h hαB
      have hαS' : _root_.Desingularization.LogRegularModels.IsUnitIn S' α :=
        not_not.1 fun h => hαp
          ((Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_iff_not_isUnitIn_localizationAt hp _).2 h)
      rw [← Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isUnitIn_coe_iff_isUnit, hrαβ, div_eq_mul_inv]
      exact Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mul hαS'
        (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.inv hβu)
    · refine Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_of_le_of_le hB ?_ ?_
      · refine Algebra.adjoin_le (Set.union_subset (fun x hx => Algebra.subset_adjoin (Or.inl (hSS' hx))) ?_)
        rintro x ⟨t, rfl⟩
        refine Fin.cases ?_ (fun s => ?_) t
        · exact Algebra.subset_adjoin (Or.inl hwS')
        · exact Algebra.subset_adjoin (Or.inr ⟨s, rfl⟩)
      · refine Algebra.adjoin_le (Set.union_subset (fun x hx => hS'B hx) ?_)
        rintro x ⟨t, rfl⟩
        exact hAB (Algebra.subset_adjoin (Or.inr ⟨t.succ, rfl⟩))

end Desingularization.WeakFactorization.SchemeModels.RegularBlowupDomination
