import Foliation.AllRanks.Global.LocalGoodness.NormalizedBlowupListedPieceWithoutTsharp
import Foliation.AllRanks.Global.LocalGoodness.LogTangentLocalisation

universe u

namespace Foliation.AllRanks.Global.LocalGoodness

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem subalgebra_smul_derivation_eq (C : Subalgebra k E) (c : C) (θ : Derivation k E E) : c • θ = (c : E) • θ :=
  Derivation.ext fun _ ↦ rfl

theorem mem_derivationSpan_iff_mem_span (C : Subalgebra k E) (T : Set (Derivation k E E)) (θ : Derivation k E E) :
    θ ∈ InvariantIdeals.derivationSpan (C : Set E) T ↔ θ ∈ Submodule.span C T := by
  rw [Submodule.mem_span_set']
  constructor
  · rintro ⟨n, c, δ, hc, hδ, rfl⟩
    refine ⟨n, fun i ↦ ⟨c i, hc i⟩, fun i ↦ ⟨δ i, hδ i⟩, ?_⟩
    simp only [subalgebra_smul_derivation_eq]
  · rintro ⟨n, f, g, rfl⟩
    refine ⟨n, fun i ↦ (f i : E), fun i ↦ (g i : Derivation k E E), fun i ↦ (f i).2, fun i ↦ (g i).2, ?_⟩
    simp only [subalgebra_smul_derivation_eq]

theorem derivationSpan_subset_derivationSpan_of_le {C D : Subalgebra k E} (h : C ≤ D) (T : Set (Derivation k E E)) :
    InvariantIdeals.derivationSpan (C : Set E) T ⊆ InvariantIdeals.derivationSpan (D : Set E) T := by
  rintro θ ⟨n, c, δ, hc, hδ, rfl⟩
  exact ⟨n, c, δ, fun i ↦ h (hc i), hδ, rfl⟩

theorem subset_derivationSpan (C : Subalgebra k E) (T : Set (Derivation k E E)) : T ⊆ InvariantIdeals.derivationSpan (C : Set E) T :=
  fun θ hθ ↦ (mem_derivationSpan_iff_mem_span C T θ).2 (Submodule.subset_span hθ)

theorem derivationSpan_derivationSpan_of_le {C D : Subalgebra k E} (h : C ≤ D) (T : Set (Derivation k E E)) :
    InvariantIdeals.derivationSpan (D : Set E) (InvariantIdeals.derivationSpan (C : Set E) T) = InvariantIdeals.derivationSpan (D : Set E) T := by
  ext θ
  rw [mem_derivationSpan_iff_mem_span, mem_derivationSpan_iff_mem_span]
  constructor
  · intro hθ
    refine (Submodule.span_le.2 ?_) hθ
    intro δ hδ
    exact (mem_derivationSpan_iff_mem_span D T δ).1 (derivationSpan_subset_derivationSpan_of_le h T hδ)
  · intro hθ
    exact Submodule.span_mono (subset_derivationSpan C T) hθ

theorem derivationSpan_subset_derivationSpan_of_subset (C : Subalgebra k E) {T T' : Set (Derivation k E E)} (h : T ⊆ T') :
    InvariantIdeals.derivationSpan (C : Set E) T ⊆ InvariantIdeals.derivationSpan (C : Set E) T' := by
  rintro θ ⟨n, c, δ, hc, hδ, rfl⟩
  exact ⟨n, c, δ, hc, fun i ↦ h (hδ i), rfl⟩

theorem mem_derivationSpan_of_pow_smul_mem_of_span_eq_top (C : Subalgebra k E) (T : Set (Derivation k E E)) (t : Set C) (ht : Ideal.span t = ⊤)
    (θ : Derivation k E E) (H : ∀ g ∈ t, ∃ n : ℕ, ((g : E) ^ n) • θ ∈ InvariantIdeals.derivationSpan (C : Set E) T) :
    θ ∈ InvariantIdeals.derivationSpan (C : Set E) T := by
  rw [mem_derivationSpan_iff_mem_span]
  refine Submodule.mem_of_span_eq_top_of_smul_pow_mem (Submodule.span C T) t ht θ fun r ↦ ?_
  obtain ⟨n, hn⟩ := H r.1 r.2
  refine ⟨n, ?_⟩
  rw [subalgebra_smul_derivation_eq, show (((r : C) ^ n : C) : E) = ((r : C) : E) ^ n from rfl]
  exact (mem_derivationSpan_iff_mem_span C T _).1 hn

theorem exists_pow_smul_mem_derivationSpan_of_mem_away (C : Subalgebra k E) {g : E} (hg : g ∈ C) (hg0 : g ≠ 0) (T : Set (Derivation k E E))
    {θ : Derivation k E E} (hθ : θ ∈ InvariantIdeals.derivationSpan (InvariantIdeals.awayIn C g : Set E) T) :
    ∃ n : ℕ, (g ^ n) • θ ∈ InvariantIdeals.derivationSpan (C : Set E) T := by
  obtain ⟨m, c, δ, hc, hδ, rfl⟩ := hθ
  choose N hN using fun i ↦ exists_pow_mul_mem C hg hg0 (hc i)
  refine ⟨Finset.univ.sup N, m, fun i ↦ g ^ (Finset.univ.sup N) * c i, δ, fun i ↦ ?_, hδ, ?_⟩
  · exact pow_mul_mem_of_le C hg (Finset.le_sup (Finset.mem_univ i)) (hN i)
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul]

variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K))

theorem foliationLogDerivationExtensions_awayE_eq_derivationSpan (C : Subalgebra k E) (hfg : C.FG) {g : E} (hg : g ∈ C) (hg0 : g ≠ 0) {P : Set E}
    (hPC : P ⊆ C) :
    InvariantIdeals.foliationLogDerivationExtensions K F (InvariantIdeals.awayIn C g) P =
      InvariantIdeals.derivationSpan (InvariantIdeals.awayIn C g : Set E) (InvariantIdeals.foliationLogDerivationExtensions K F C P) := by
  apply Set.Subset.antisymm
  · intro θ hθ
    obtain ⟨N, hN⟩ := exists_pow_smul_mem_foliationLogDerivationExtensions K F C hfg hg hg0 hPC hθ
    have hinv : g⁻¹ ∈ InvariantIdeals.awayIn C g := Algebra.subset_adjoin (Or.inr rfl)
    refine ⟨1, fun _ ↦ (g⁻¹) ^ N, fun _ ↦ (g ^ N) • θ, fun _ ↦ pow_mem hinv _, fun _ ↦ hN, ?_⟩
    rw [Fin.sum_univ_one, smul_smul, ← mul_pow, inv_mul_cancel₀ hg0, one_pow, one_smul]
  · intro θ hθ
    have hsub : InvariantIdeals.foliationLogDerivationExtensions K F C P ⊆ (logDerivationExtensionSubmodule K F (InvariantIdeals.awayIn C g) P : Set (Derivation k E E)) :=
      foliationLogDerivationExtensions_subset_awayIn K F C hg hg0 hPC
    have := (mem_derivationSpan_iff_mem_span _ _ θ).1 hθ
    exact (Submodule.span_le.2 hsub) this

theorem mem_foliationLogDerivationExtensions_of_mem_awayE_of_span_eq_top (C : Subalgebra k E) {P : Set E} (hPC : P ⊆ C) (t : Set C) (ht : Ideal.span t = ⊤)
    (ht0 : ∀ g ∈ t, (g : E) ≠ 0) (θ : Derivation k E E)
    (H : ∀ g ∈ t, θ ∈ InvariantIdeals.foliationLogDerivationExtensions K F (InvariantIdeals.awayIn C (g : E)) P) : θ ∈ InvariantIdeals.foliationLogDerivationExtensions K F C P := by
  have hne : t.Nonempty := by
    by_contra h0
    rw [Set.not_nonempty_iff_eq_empty] at h0
    rw [h0, Ideal.span_empty] at ht
    exact bot_ne_top ht
  obtain ⟨g₀, hg₀⟩ := hne
  have hF := ((InvariantIdeals.mem_foliationLogDerivationExtensions_iff K F _ P θ).1 (H g₀ hg₀)).1
  rw [InvariantIdeals.mem_foliationLogDerivationExtensions_iff]

  let MC : Submodule C E := Submodule.span C {1}
  have hMC : ∀ y : E, y ∈ MC ↔ y ∈ C := by
    intro y
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a, rfl⟩; rw [Subalgebra.smul_def, smul_eq_mul, mul_one]; exact a.2
    · intro hy; exact ⟨⟨y, hy⟩, by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]⟩
  refine ⟨hF, fun c hc ↦ ?_, fun x hx hxP ↦ ?_⟩
  · rw [← hMC]
    refine Submodule.mem_of_span_eq_top_of_smul_pow_mem MC t ht (θ c) fun r ↦ ?_
    have hT := (InvariantIdeals.mem_foliationLogDerivationExtensions_iff K F _ P θ).1 (H r.1 r.2)
    have hca : c ∈ InvariantIdeals.awayIn C ((r : C) : E) := Algebra.subset_adjoin (Or.inl hc)
    obtain ⟨n, hn⟩ := exists_pow_mul_mem C r.1.2 (ht0 r.1 r.2) (hT.2.1 c hca)
    refine ⟨n, ?_⟩
    rw [Subalgebra.smul_def, smul_eq_mul, hMC]
    exact hn
  · show θ x ∈ (Submodule.span C P : Set E)
    refine Submodule.mem_of_span_eq_top_of_smul_pow_mem (Submodule.span C P) t ht (θ x) fun r ↦ ?_
    have hT := (InvariantIdeals.mem_foliationLogDerivationExtensions_iff K F _ P θ).1 (H r.1 r.2)
    have hxa : x ∈ InvariantIdeals.awayIn C ((r : C) : E) := Algebra.subset_adjoin (Or.inl hx)
    have hxP' : x ∈ spanIn (InvariantIdeals.awayIn C ((r : C) : E)) P := by
      have hle : (Submodule.span C P : Set E) ⊆ (Submodule.span (InvariantIdeals.awayIn C ((r : C) : E)) P : Set E) := by
        intro z hz
        refine Submodule.span_induction (p := fun y _ ↦ y ∈ Submodule.span (InvariantIdeals.awayIn C ((r : C) : E)) P)
          (fun y hy ↦ Submodule.subset_span hy) (zero_mem _) (fun _ _ _ _ h1 h2 ↦ add_mem h1 h2) ?_ hz
        intro a y _ hy
        have := Submodule.smul_mem (Submodule.span (InvariantIdeals.awayIn C ((r : C) : E)) P)
          (⟨(a : E), Algebra.subset_adjoin (Or.inl a.2)⟩ : InvariantIdeals.awayIn C ((r : C) : E)) hy
        rw [Subalgebra.smul_def] at this ⊢
        exact this
      exact hle hxP
    obtain ⟨n, hn⟩ := exists_pow_mul_mem_span C r.1.2 (ht0 r.1 r.2) (hT.2.2 x hxa hxP')
    refine ⟨n, ?_⟩
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact hn

end Foliation.AllRanks.Global.LocalGoodness
