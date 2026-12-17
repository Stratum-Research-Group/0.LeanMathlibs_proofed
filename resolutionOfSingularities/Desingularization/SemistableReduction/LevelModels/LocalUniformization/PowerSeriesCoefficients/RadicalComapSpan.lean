import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussPointChains
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainLiftsToEquivariant
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

def comapSpan (R : Subalgebra vk.integer K) (J : Set K) : Ideal R :=
  Submodule.comap (Algebra.linearMap R K) (Submodule.span R J)

lemma mem_comapSpan {R : Subalgebra vk.integer K} {J : Set K} (x : R) : x ∈ comapSpan R J ↔ (x : K) ∈ span R J := Iff.rfl

lemma mem_radical_iff {R : Subalgebra vk.integer K} {J : Set K} {f : K} :
    f ∈ radical R J ↔ ∃ h : f ∈ R, (⟨f, h⟩ : R) ∈ (comapSpan R J).radical := by
  constructor
  · rintro ⟨hf, n, hn⟩
    exact ⟨hf, n, (mem_comapSpan _).2 (by simpa using hn)⟩
  · rintro ⟨hf, n, hn⟩
    exact ⟨hf, n, by simpa [mem_comapSpan] using hn⟩

lemma span_subset_radical {R : Subalgebra vk.integer K} {S J : Set K} (h : S ⊆ radical R J) : span R S ⊆ radical R J := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact mem_radical_iff.2 ⟨zero_mem _, Ideal.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨hx1, hx2⟩ := mem_radical_iff.1 hx
    obtain ⟨hy1, hy2⟩ := mem_radical_iff.1 hy
    exact mem_radical_iff.2 ⟨add_mem hx1 hy1, Ideal.add_mem _ hx2 hy2⟩
  | smul a x _ hx =>
    obtain ⟨hx1, hx2⟩ := mem_radical_iff.1 hx
    refine mem_radical_iff.2 ⟨?_, ?_⟩
    · rw [Subalgebra.smul_def]; exact mul_mem a.2 hx1
    · have := Ideal.mul_mem_left _ a hx2
      convert this using 1

lemma span_subset_span_of_le {R R' : Subalgebra vk.integer K} (h : R ≤ R') {S : Set K} : span R S ⊆ span R' S := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  change x ∈ Submodule.span R' S
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx =>
    have := Submodule.smul_mem _ (⟨(a : K), h a.2⟩ : R') hx
    convert this using 1

lemma radical_subset_radical_of_le {R R' : Subalgebra vk.integer K} (h : R ≤ R') {S : Set K} : radical R S ⊆ radical R' S := by
  rintro f ⟨hf, n, hn⟩
  exact ⟨h hf, n, span_subset_span_of_le h hn⟩

lemma subset_radical {R : Subalgebra vk.integer K} {S : Set K} (h : S ⊆ R) : S ⊆ radical R S :=
  fun f hf => ⟨h hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩

lemma radical_subset_of_subset_radical {R : Subalgebra vk.integer K} {I J : Set K} (h : I ⊆ radical R J) : radical R I ⊆ radical R J := by
  rintro f ⟨hf, n, hn⟩
  obtain ⟨_, m, hm⟩ := span_subset_radical h hn
  exact ⟨hf, n * m, by rw [pow_mul]; exact hm⟩

lemma radical_subset {R : Subalgebra vk.integer K} {S : Set K} : radical R S ⊆ R := fun _ h => h.1

lemma isUnitIn_mono {R R' : Subalgebra vk.integer K} (h : R ≤ R') {f : K} (hf : IsUnitIn R f) : IsUnitIn R' f :=
  ⟨h hf.1, hf.2.1, h hf.2.2⟩

lemma hasCoeffsIn_mono {σ : Type} {S S' : Set K} (h : S ⊆ S') {F : MvPowerSeries σ K} (hF : HasCoeffsIn S F) : HasCoeffsIn S' F :=
  fun d => h (hF d)

lemma commuteUpToSubstitution_mono {R R' : Subalgebra vk.integer K} (h : R ≤ R') {p q : LocalPresentation vk K} (hc : CommuteUpToSubstitution R p q) : CommuteUpToSubstitution R' p q := by
  obtain ⟨g, h1, h2, h3⟩ := hc
  exact ⟨g, fun i => ⟨(h1 i).1, hasCoeffsIn_mono (S := (R : Set K)) h (h1 i).2.1, (h1 i).2.2⟩, h2, h3⟩

lemma commuteUpToSubstitutionOverSubfield_mono_subalgebra {R R' : Subalgebra vk.integer K} (h : R ≤ R') {K₀ : Subfield K} {p q : LocalPresentation vk K}
    (hc : CommuteUpToSubstitutionOverSubfield K₀ R p q) : CommuteUpToSubstitutionOverSubfield K₀ R' p q := by
  obtain ⟨g, h1, h2, h3⟩ := hc
  exact ⟨g, fun i => ⟨(h1 i).1, hasCoeffsIn_mono (S := (R : Set K)) h (h1 i).2.1, (h1 i).2.2⟩, h2, h3⟩

lemma isChangeOfParameters_mono {R R' : Subalgebra vk.integer K} (h : R ≤ R') {N N' : ℕ} {c : Fin N → MvPowerSeries (Fin N') K}
    (hc : IsChangeOfParameters R c) : IsChangeOfParameters R' c := by
  obtain ⟨h1, e, h2⟩ := hc
  exact ⟨fun i => ⟨hasCoeffsIn_mono (S := (R : Set K)) h (h1 i).1, (h1 i).2⟩, e, isUnitIn_mono h h2⟩

lemma le_of_mem_spec (hB : SpecLocalizationProperties vk) {A R : Subalgebra vk.integer K} (h : R ∈ spec A) : A ≤ R :=
  (hB.spec_iff.1 h).2.1

lemma exists_dominates_iff_le (hB : SpecLocalizationProperties vk) {A R : Subalgebra vk.integer K} (hR : IsLocalSubalgebra R) :
    (∃ R₀ ∈ spec A, Dominates R R₀) ↔ A ≤ R := by
  constructor
  · rintro ⟨R₀, h0, hd⟩
    exact (le_of_mem_spec hB h0).trans hd.1
  · intro h
    obtain ⟨R₀, ⟨h0, hd⟩, _⟩ := hB.centre hR h
    exact ⟨R₀, h0, hd⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainLiftsToEquivariant
