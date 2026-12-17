import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.WordExpansionCoeffSpan
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CoefficientSpans
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def WordAbsorbsLetters (R : Subalgebra k K) (l : List (LocalPresentation k K)) : Prop :=
  ∀ p ∈ l, ∀ X : Set K, coeffSpan R p.τ (coeffSpan R (wordExpansion l).τ X) ⊆ coeffSpan R (wordExpansion l).τ X ∧
    coeffSpan R (wordExpansion l).τ (coeffSpan R p.τ X) ⊆ coeffSpan R (wordExpansion l).τ X

theorem spanIn_spanIn (R : Subalgebra k K) (S : Set K) : spanIn R (spanIn R S) = spanIn R S := by
  show ((Submodule.span R (Submodule.span R S : Set K) : Submodule R K) : Set K) = _
  rw [Submodule.span_eq]
  rfl

theorem spanIn_coeffSpan (R : Subalgebra k K) {σ : Type} (τ : K → MvPowerSeries σ K) (S : Set K) :
    spanIn R (coeffSpan R τ S) = coeffSpan R τ S := spanIn_spanIn R _

theorem coeffSpan_wordExpansion_spanIn {R : Subalgebra k K} :
    ∀ l : List (LocalPresentation k K), (∀ p ∈ l, Preserves p.τ (R : Set K)) → ∀ S : Set K,
      coeffSpan R (wordExpansion l).τ (spanIn R S) = coeffSpan R (wordExpansion l).τ S
  | [], _, S => by rw [coeffSpan_wordExpansion_nil, coeffSpan_wordExpansion_nil, spanIn_spanIn]
  | q :: l, hk, S => by
    have hq := hk q (List.mem_cons_self ..)
    rw [coeffSpan_wordExpansion_cons q l hq, coeffSpan_wordExpansion_cons q l hq,
      coeffSpan_wordExpansion_spanIn l (fun s hs => hk s (List.mem_cons_of_mem _ hs)) S]

theorem coeffSpan_compExpansion_wordExpansion {R : Subalgebra k K} (l : List (LocalPresentation k K)) (hk : ∀ p ∈ l, Preserves p.τ (R : Set K))
    {σ : Type} (τ : K → MvPowerSeries σ K) (X : Set K) :
    coeffSpan R (compExpansion (wordExpansion l).τ τ) X = coeffSpan R (wordExpansion l).τ (coeffSpan R τ X) := by
  show spanIn R (coeffSet (compExpansion (wordExpansion l).τ τ) X) = coeffSpan R (wordExpansion l).τ (spanIn R (coeffSet τ X))
  rw [coeffSpan_wordExpansion_spanIn l hk, coeffSet_compExpansion]
  rfl

theorem hasZeroConstantCoeffIn_of_bot {R : Subalgebra k K} {σ σ' : Type} {c : σ → MvPowerSeries σ' K}
    (h : ∀ i, HasCoeffsIn ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) (c i) ∧ constantCoeff (c i) = 0) :
    HasZeroConstantCoeffIn (R : Set K) c :=
  fun i => ⟨fun d => GlobalPresentations.mem_of_mem_primeSubfield_bot R ((h i).1 d), (h i).2⟩

theorem coeffSpan_absorbs_of_absorbsBySubstitution {R : Subalgebra k K} (l : List (LocalPresentation k K)) (hk : ∀ p ∈ l, Preserves p.τ (R : Set K))
    (p : LocalPresentation k K) (hp : Preserves p.τ (R : Set K)) (ha : AbsorbsBySubstitution l p) (X : Set K) :
    coeffSpan R p.τ (coeffSpan R (wordExpansion l).τ X) ⊆ coeffSpan R (wordExpansion l).τ X ∧
      coeffSpan R (wordExpansion l).τ (coeffSpan R p.τ X) ⊆ coeffSpan R (wordExpansion l).τ X := by
  have := (wordExpansion l).fin
  obtain ⟨⟨φ, hφ, hφe⟩, ⟨φ', hφ', hφ'e⟩⟩ := ha
  constructor
  · rw [← coeffSpan_compExpansion_eq_coeffSpan_coeffSpan p.τ (wordExpansion l).τ hp]
    exact coeffSpan_subset_of_eq_subst (hasZeroConstantCoeffIn_of_bot hφ') hφ'e
  · rw [← coeffSpan_compExpansion_wordExpansion l hk p.τ X]
    exact coeffSpan_subset_of_eq_subst (hasZeroConstantCoeffIn_of_bot hφ) hφe

theorem coeffSpan_wordExpansion_append {R : Subalgebra k K} :
    ∀ l₁ l₂ : List (LocalPresentation k K), (∀ p ∈ l₁, Preserves p.τ (R : Set K)) → ∀ X : Set K,
      coeffSpan R (wordExpansion (l₁ ++ l₂)).τ X = coeffSpan R (wordExpansion l₁).τ (coeffSpan R (wordExpansion l₂).τ X)
  | [], l₂, _, X => by rw [List.nil_append, coeffSpan_wordExpansion_nil, spanIn_coeffSpan]
  | q :: l₁, l₂, hk, X => by
    have hq := hk q (List.mem_cons_self ..)
    rw [List.cons_append, coeffSpan_wordExpansion_cons q _ hq, coeffSpan_wordExpansion_cons q _ hq,
      coeffSpan_wordExpansion_append l₁ l₂ (fun s hs => hk s (List.mem_cons_of_mem _ hs)) X]

theorem coeffSpan_coeffSpan_wordExpansion_subset {R : Subalgebra k K} (q : LocalPresentation k K) (hq : Preserves q.τ (R : Set K)) :
    ∀ l : List (LocalPresentation k K), (∀ r ∈ l, Preserves r.τ (R : Set K)) → (∀ r ∈ l, PresentationsCommute R r q) → ∀ Y : Set K,
      coeffSpan R q.τ (coeffSpan R (wordExpansion l).τ Y) ⊆ coeffSpan R (wordExpansion l).τ (coeffSpan R q.τ Y)
  | [], _, _, Y => by rw [coeffSpan_wordExpansion_nil, coeffSpan_wordExpansion_nil, coeffSpan_expansion_spanIn q hq, spanIn_coeffSpan_expansion q hq]
  | r :: l, hk, hc, Y => by
    have hr := hk r (List.mem_cons_self ..)
    rw [coeffSpan_wordExpansion_cons r l hr, coeffSpan_wordExpansion_cons r l hr]
    refine subset_trans (coeffSpan_coeffSpan_subset_swap r.τ q.τ hr hq (hc r (List.mem_cons_self ..))) ?_
    exact coeffSpan_subset_coeffSpan (coeffSpan_coeffSpan_wordExpansion_subset q hq l (fun s hs => hk s (List.mem_cons_of_mem _ hs))
      (fun s hs => hc s (List.mem_cons_of_mem _ hs)) Y)

theorem wordAbsorbsLetters_append {R : Subalgebra k K} (l₁ l₂ : List (LocalPresentation k K))
    (hh : ∀ p ∈ l₁ ++ l₂, Preserves p.τ (R : Set K) ∧ p.T ∈ R ∧ p.IsGroupLaw) (h₁ : WordAbsorbsLetters R l₁)
    (h₂ : l₂.Pairwise (PresentationsCommute R)) (hx : ∀ p ∈ l₁, ∀ q ∈ l₂, PresentationsCommute R p q) : WordAbsorbsLetters R (l₁ ++ l₂) := by
  have hk₁ : ∀ p ∈ l₁, Preserves p.τ (R : Set K) := fun p hp => (hh p (List.mem_append_left _ hp)).1
  have hh₂ : ∀ p ∈ l₂, Preserves p.τ (R : Set K) ∧ p.T ∈ R ∧ p.IsGroupLaw :=
    fun p hp => hh p (List.mem_append_right _ hp)
  have hk₂ : ∀ p ∈ l₂, Preserves p.τ (R : Set K) := fun p hp => (hh₂ p hp).1
  intro p hp X
  rw [coeffSpan_wordExpansion_append l₁ l₂ hk₁, coeffSpan_wordExpansion_append l₁ l₂ hk₁]
  rcases List.mem_append.mp hp with hp | hp
  · refine ⟨(h₁ p hp _).1, ?_⟩
    exact subset_trans (coeffSpan_subset_coeffSpan (coeffSpan_wordExpansion_coeffSpan_subset p (hk₁ p hp) l₂ hk₂ (hx p hp) X)) (h₁ p hp _).2
  · refine ⟨?_, coeffSpan_subset_coeffSpan (coeffSpan_wordExpansion_absorbs_right l₂ hh₂ h₂ p hp X)⟩
    exact subset_trans (coeffSpan_coeffSpan_wordExpansion_subset p (hk₂ p hp) l₁ hk₁ (fun r hr => hx r hr p hp) _)
      (coeffSpan_subset_coeffSpan (coeffSpan_wordExpansion_absorbs_left l₂ hh₂ h₂ p hp X))

theorem wordAbsorbsLetters_singleton {R : Subalgebra k K} (p : LocalPresentation k K)
    (hp : Preserves p.τ (R : Set K) ∧ p.T ∈ R ∧ p.IsGroupLaw) : WordAbsorbsLetters R [p] := by
  have hh : ∀ r ∈ [p], Preserves r.τ (R : Set K) ∧ r.T ∈ R ∧ r.IsGroupLaw := by
    intro r hr
    rw [List.mem_singleton] at hr
    subst hr
    exact hp
  intro q hq X
  exact ⟨coeffSpan_wordExpansion_absorbs_left [p] hh (List.pairwise_singleton _ _) q hq X,
    coeffSpan_wordExpansion_absorbs_right [p] hh (List.pairwise_singleton _ _) q hq X⟩

theorem wordAbsorbsLetters_take_of_isAdmissibleWord {R : Subalgebra k K} (l : List (LocalPresentation k K))
    (hh : ∀ p ∈ l, Preserves p.τ (R : Set K) ∧ p.T ∈ R ∧ p.IsGroupLaw) {b : ℕ} (hw : IsAdmissibleWord R b l) :
    WordAbsorbsLetters R (l.take (b + 1)) := by
  have hh' : ∀ p ∈ l.take (b + 1), Preserves p.τ (R : Set K) ∧ p.T ∈ R ∧ p.IsGroupLaw :=
    fun p hp => hh p (List.mem_of_mem_take hp)
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · cases l with
    | nil => intro p hp; simp at hp
    | cons q l =>
      show WordAbsorbsLetters R [q]
      exact wordAbsorbsLetters_singleton q (hh q (List.mem_cons_self ..))
  · intro p hp X
    exact coeffSpan_absorbs_of_absorbsBySubstitution _ (fun r hr => (hh' r hr).1) p (hh' p hp).1 (hw.2.2 hb p hp) X

theorem wordExpansion_absorbs_letters_of_isAdmissibleWord : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} (l : List (LocalPresentation k K)) {I : Set K},
    (∀ p ∈ l, Preserves p.τ R ∧ p.T ∈ R ∧ p.IsGroupLaw) → ∀ {b : ℕ}, IsAdmissibleWord R b l → ∀ p ∈ l,
    coeffSpan R p.τ (coeffSpan R (wordExpansion l).τ I) ⊆ coeffSpan R (wordExpansion l).τ I ∧ coeffSpan R (wordExpansion l).τ (coeffSpan R p.τ I) ⊆ coeffSpan R (wordExpansion l).τ I := by
  intro K _ _ R l I hh b hw p hp
  have key := wordAbsorbsLetters_append (l.take (b + 1)) (l.drop (b + 1))
    (by rw [List.take_append_drop]; exact hh) (wordAbsorbsLetters_take_of_isAdmissibleWord l hh hw) hw.1 hw.2.1
  rw [List.take_append_drop] at key
  exact key p hp I

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CoefficientSpans
