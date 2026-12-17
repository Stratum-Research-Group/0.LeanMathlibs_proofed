import Foliation.AllRanks.Global.LocalGoodness.LogTangentLocalisation

universe u

namespace Foliation.AllRanks.Global.LocalGoodness

open Compat.Torification InvariantIdeals Statement.RationalCharts

section S2

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

attribute [local instance] algebraAway

set_option synthInstance.maxHeartbeats 200000

theorem fractionFieldIn_awayIn (C : Subalgebra k E) {g : E} (hg : g ∈ C) : fractionFieldIn (awayIn C g) = fractionFieldIn C := by
  apply le_antisymm
  · unfold fractionFieldIn
    rw [IntermediateField.adjoin_le_iff]
    have : awayIn C g ≤ (IntermediateField.adjoin k (C : Set E)).toSubalgebra := by
      unfold awayIn
      rw [Algebra.adjoin_le_iff]
      rintro y (hy | hy)
      · exact IntermediateField.subset_adjoin k _ hy
      · rw [Set.mem_singleton_iff] at hy
        rw [hy]
        show g⁻¹ ∈ IntermediateField.adjoin k (C : Set E)
        exact inv_mem (IntermediateField.subset_adjoin k _ hg)
    exact fun x hx => this hx
  · exact IntermediateField.adjoin.mono k _ _ (fun x hx => KummerCharts.le_awayIn C g hx)

theorem awayIn_fg (C : Subalgebra k E) (hfg : C.FG) (g : E) : (awayIn C g).FG := by
  obtain ⟨s, hs⟩ := hfg
  classical
  refine ⟨insert g⁻¹ s, ?_⟩
  rw [Finset.coe_insert]
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro x (hx | hx)
    · rw [Set.mem_singleton_iff.1 hx]; exact KummerCharts.inv_mem_awayIn C g
    · exact KummerCharts.le_awayIn C g (hs ▸ Algebra.subset_adjoin hx)
  · unfold awayIn
    rw [Algebra.adjoin_le_iff]
    rintro y (hy | hy)
    · rw [← hs] at hy
      exact Algebra.adjoin_mono (Set.subset_insert _ _) hy
    · rw [Set.mem_singleton_iff] at hy
      exact Algebra.subset_adjoin (by rw [hy]; exact Set.mem_insert _ _)

variable [CharZero k] (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E)
  (F : Submodule K (Derivation k K K))

theorem le_fractionFieldIn_awayIn {C : Subalgebra k E} (hKC : K ≤ fractionFieldIn C) {g : E} (hg : g ∈ C) :
    K ≤ fractionFieldIn (awayIn C g) := by rw [fractionFieldIn_awayIn C hg]; exact hKC

include hK in
theorem tsharp_away_projective (C : Subalgebra k E) (hfg : C.FG) (hKC : K ≤ fractionFieldIn C) {g : E} (hg : g ∈ C)
    (hg0 : g ≠ 0) {P : Set E} (hPC : P ⊆ C) (h : Module.Projective C (foliationLogDerivations K F C P)) :
    Module.Projective (awayIn C g) (foliationLogDerivations K F (awayIn C g) P) := by
  haveI : Module.Projective C (logDerivationExtensionSubmodule K F C P) := Module.Projective.of_equiv (restrictLinearEquiv K hK F C P hKC).symm
  haveI := isLocalization_awayIn C hg hg0
  haveI := isLocalizedModule_tsharpInclusionAway K F C hfg hg hg0 hPC
  haveI : Module.Projective (awayIn C g) (logDerivationExtensionSubmodule K F (awayIn C g) P) :=
    Module.projective_of_isLocalizedModule (Submonoid.powers (⟨g, hg⟩ : C)) (tsharpInclusionAway K F C hg hg0 hPC)
  exact Module.Projective.of_equiv (restrictLinearEquiv K hK F (awayIn C g) P (le_fractionFieldIn_awayIn K hKC hg))

include hK in
theorem tsharp_away_finite (C : Subalgebra k E) (hfg : C.FG) (hKC : K ≤ fractionFieldIn C) {g : E} (hg : g ∈ C)
    (hg0 : g ≠ 0) {P : Set E} (hPC : P ⊆ C) (h : Module.Finite C (foliationLogDerivations K F C P)) :
    Module.Finite (awayIn C g) (foliationLogDerivations K F (awayIn C g) P) := by
  haveI : Module.Finite C (logDerivationExtensionSubmodule K F C P) := Module.Finite.equiv (restrictLinearEquiv K hK F C P hKC).symm
  haveI := isLocalization_awayIn C hg hg0
  haveI := isLocalizedModule_tsharpInclusionAway K F C hfg hg hg0 hPC
  haveI : Module.Finite (awayIn C g) (logDerivationExtensionSubmodule K F (awayIn C g) P) :=
    Module.Finite.of_isLocalizedModule (Submonoid.powers (⟨g, hg⟩ : C)) (Rₚ := awayIn C g)
      (tsharpInclusionAway K F C hg hg0 hPC)
  exact Module.Finite.equiv (restrictLinearEquiv K hK F (awayIn C g) P (le_fractionFieldIn_awayIn K hKC hg))

set_option maxHeartbeats 1000000 in
include hK in
theorem tsharp_away_free (C : Subalgebra k E) (hfg : C.FG) (hKC : K ≤ fractionFieldIn C) {g : E} (hg : g ∈ C)
    (hg0 : g ≠ 0) {P : Set E} (hPC : P ⊆ C) (h : Module.Free C (foliationLogDerivations K F C P)) :
    Module.Free (awayIn C g) (foliationLogDerivations K F (awayIn C g) P) ∧
      Module.finrank (awayIn C g) (foliationLogDerivations K F (awayIn C g) P) = Module.finrank C (foliationLogDerivations K F C P) := by
  haveI : Module.Free C (logDerivationExtensionSubmodule K F C P) := Module.Free.of_equiv (restrictLinearEquiv K hK F C P hKC).symm
  haveI := isLocalization_awayIn C hg hg0
  haveI := isLocalizedModule_tsharpInclusionAway K F C hfg hg hg0 hPC
  haveI : Module.Free (awayIn C g) (logDerivationExtensionSubmodule K F (awayIn C g) P) :=
    Module.free_of_isLocalizedModule (Submonoid.powers (⟨g, hg⟩ : C)) (tsharpInclusionAway K F C hg hg0 hPC)
  refine ⟨Module.Free.of_equiv (restrictLinearEquiv K hK F (awayIn C g) P (le_fractionFieldIn_awayIn K hKC hg)), ?_⟩
  have h1 : Module.finrank (awayIn C g) (logDerivationExtensionSubmodule K F (awayIn C g) P) = Module.finrank C (logDerivationExtensionSubmodule K F C P) :=
    Module.finrank_of_isLocalizedModule_of_free (awayIn C g) (Submonoid.powers (⟨g, hg⟩ : C))
      (tsharpInclusionAway K F C hg hg0 hPC)
  have h2 := (restrictLinearEquiv K hK F (awayIn C g) P (le_fractionFieldIn_awayIn K hKC hg)).finrank_eq
  have h3 := (restrictLinearEquiv K hK F C P hKC).finrank_eq
  exact h2.symm.trans (h1.trans h3)

omit [CharZero k] in
theorem latticesInValuationSpans_iff_field (C : Subalgebra k E) (P : Set E) (L : IntermediateField k E) (hL : fractionFieldIn C = L) :
    LatticesInValuationSpans K F C P ↔ ∀ μ : AddValuation L (WithTop ℤ), IsDivisorialCenteredOver L C P μ →
      foliationValuationLattice K F L μ ⊆ derivationSpan (valuationRingIn L μ) (foliationLogDerivationExtensions K F C P) := by
  subst hL; rfl

omit [CharZero k] in
theorem derivationSpan_mono' {O : Set E} {S S' : Set (Derivation k E E)} (h : S ⊆ S') : derivationSpan O S ⊆ derivationSpan O S' := by
  rintro θ ⟨n, c, δ, hc, hδ, rfl⟩
  exact ⟨n, c, δ, hc, fun i => h (hδ i), rfl⟩

omit [CharZero k] in
theorem derivationSpan_subset_of_mul {O : Set E} (hmul : ∀ x ∈ O, ∀ y ∈ O, x * y ∈ O) {S S' : Set (Derivation k E E)}
    (h : ∀ δ ∈ S, ∃ u ∈ O, ∃ δ' ∈ S', δ = u • δ') : derivationSpan O S ⊆ derivationSpan O S' := by
  rintro θ ⟨n, c, δ, hc, hδ, rfl⟩
  choose u hu δ' hδ' he using fun i => h (δ i) (hδ i)
  refine ⟨n, fun i => c i * u i, δ', fun i => hmul _ (hc i) _ (hu i), hδ', ?_⟩
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [he i, smul_smul]

omit [CharZero k] in

theorem latticesInValuationSpans_away (C : Subalgebra k E) {g : E} (hg : g ∈ C) (hg0 : g ≠ 0) {P : Set E} (hPC : P ⊆ C)
    (h : LatticesInValuationSpans K F C P) : LatticesInValuationSpans K F (awayIn C g) P := by
  rw [latticesInValuationSpans_iff_field K F (awayIn C g) P (fractionFieldIn C) (fractionFieldIn_awayIn C hg)]
  intro μ hμ
  have hμ' : IsDivisorialCenteredOver (fractionFieldIn C) C P μ := ⟨hμ.1, fun x hx => hμ.2.1 x (KummerCharts.le_awayIn C g hx), hμ.2.2⟩
  exact (h μ hμ').trans (derivationSpan_mono' (foliationLogDerivationExtensions_subset_awayIn K F C hg hg0 hPC))

omit [CharZero k] in
theorem one_mem_valuationRingIn (C : Subalgebra k E) {μ : AddValuation (fractionFieldIn C) (WithTop ℤ)}
    (hC : ∀ x ∈ C, x ∈ valuationRingIn (fractionFieldIn C) μ) : (1 : E) ∈ valuationRingIn (fractionFieldIn C) μ := hC 1 C.one_mem

omit [CharZero k] in
theorem pow_mem_valuationRingIn (C : Subalgebra k E) {μ : AddValuation (fractionFieldIn C) (WithTop ℤ)}
    (hC : ∀ x ∈ C, x ∈ valuationRingIn (fractionFieldIn C) μ) {x : E} (hx : x ∈ valuationRingIn (fractionFieldIn C) μ) (n : ℕ) :
    x ^ n ∈ valuationRingIn (fractionFieldIn C) μ := by
  induction n with
  | zero => rw [pow_zero]; exact one_mem_valuationRingIn C hC
  | succ n ih => rw [pow_succ]; exact valuationRingIn_mul _ μ ih hx

omit [CharZero k] in

theorem latticesInValuationSpans_of_local (C : Subalgebra k E) (hfg : C.FG) {P : Set E} (hPC : P ⊆ C)
    (H : ∀ μ : AddValuation (fractionFieldIn C) (WithTop ℤ), IsDivisorialCenteredOver (fractionFieldIn C) C P μ →
      ∃ g ∈ C, g ≠ 0 ∧ (∃ hg : g ∈ fractionFieldIn C, μ ⟨g, hg⟩ = 0) ∧ LatticesInValuationSpans K F (awayIn C g) P) :
    LatticesInValuationSpans K F C P := by
  intro μ hμ
  obtain ⟨g, hg, hg0, ⟨hgF, hμg⟩, hpg⟩ := H μ hμ
  rw [latticesInValuationSpans_iff_field K F (awayIn C g) P (fractionFieldIn C) (fractionFieldIn_awayIn C hg)] at hpg
  have hginv : g⁻¹ ∈ valuationRingIn (fractionFieldIn C) μ := by
    refine ⟨inv_mem hgF, ?_⟩
    have e : (⟨g⁻¹, inv_mem hgF⟩ : fractionFieldIn C) = (⟨g, hgF⟩ : fractionFieldIn C)⁻¹ := rfl
    rw [e, AddValuation.map_inv, hμg, neg_zero]
  have hCg : ∀ x ∈ awayIn C g, x ∈ valuationRingIn (fractionFieldIn C) μ := by
    intro x hx
    unfold awayIn at hx
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with hy | hy
      · exact hμ.2.1 y hy
      · rw [Set.mem_singleton_iff] at hy; rw [hy]; exact hginv
    | algebraMap r => exact hμ.2.1 _ (C.algebraMap_mem r)
    | add x y _ _ hx hy => exact valuationRingIn_add _ μ hx hy
    | mul x y _ _ hx hy => exact valuationRingIn_mul _ μ hx hy
  have hμ' : IsDivisorialCenteredOver (fractionFieldIn C) (awayIn C g) P μ := ⟨hμ.1, hCg, hμ.2.2⟩
  refine (hpg μ hμ').trans (derivationSpan_subset_of_mul (fun x hx y hy => valuationRingIn_mul _ μ hx hy) ?_)
  intro δ hδ
  obtain ⟨N, hN⟩ := exists_pow_smul_mem_foliationLogDerivationExtensions K F C hfg hg hg0 hPC hδ
  refine ⟨(g⁻¹) ^ N, pow_mem_valuationRingIn C hμ.2.1 hginv N, (g ^ N) • δ, hN, ?_⟩
  rw [smul_smul, ← mul_pow, inv_mul_cancel₀ hg0, one_pow, one_smul]

set_option maxHeartbeats 1000000 in
include hK in

theorem tsharp_projective_finite_of_cover (C : Subalgebra k E) (hfg : C.FG) (hKC : K ≤ fractionFieldIn C) {P : Set E}
    (hPC : P ⊆ C) (t : Finset C) (ht : Ideal.span (t : Set C) = ⊤) (ht0 : ∀ r ∈ t, (r : E) ≠ 0)
    (H : ∀ r ∈ t, Module.Projective (awayIn C (r : E)) (foliationLogDerivations K F (awayIn C (r : E)) P) ∧
      Module.Finite (awayIn C (r : E)) (foliationLogDerivations K F (awayIn C (r : E)) P)) :
    Module.Projective C (foliationLogDerivations K F C P) ∧ Module.Finite C (foliationLogDerivations K F C P) := by
  haveI : Algebra.FiniteType k C := (Subalgebra.fg_iff_finiteType C).1 hfg
  haveI : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing k C
  haveI hloc : ∀ r : t, IsLocalization.Away r.1 (awayIn C (r.1 : E)) := fun r =>
    isLocalization_awayIn C r.1.2 (ht0 r.1 r.2)
  haveI hlm : ∀ r : t, IsLocalizedModule.Away r.1 (tsharpInclusionAway K F C r.1.2 (ht0 r.1 r.2) hPC) := fun r =>
    isLocalizedModule_tsharpInclusionAway K F C hfg r.1.2 (ht0 r.1 r.2) hPC
  have hKr : ∀ r : t, K ≤ fractionFieldIn (awayIn C (r.1 : E)) := fun r => le_fractionFieldIn_awayIn K hKC r.1.2
  have hfin : ∀ r : t, Module.Finite (awayIn C (r.1 : E)) (logDerivationExtensionSubmodule K F (awayIn C (r.1 : E)) P) := fun r =>
    haveI := (H r.1 r.2).2
    Module.Finite.equiv (restrictLinearEquiv K hK F _ P (hKr r)).symm
  have hproj : ∀ r : t, Module.Projective (awayIn C (r.1 : E)) (logDerivationExtensionSubmodule K F (awayIn C (r.1 : E)) P) := fun r =>
    haveI := (H r.1 r.2).1
    Module.Projective.of_equiv (restrictLinearEquiv K hK F _ P (hKr r)).symm
  haveI hF : Module.Finite C (logDerivationExtensionSubmodule K F C P) :=
    Module.Finite.of_localizationSpan_finite' t ht (fun r => tsharpInclusionAway K F C r.1.2 (ht0 r.1 r.2) hPC) hfin
  have hflat : Module.Flat C (logDerivationExtensionSubmodule K F C P) := by
    refine Module.flat_of_isLocalized_span (R := C) C (logDerivationExtensionSubmodule K F C P) (t : Set C) ht
      (fun r => logDerivationExtensionSubmodule K F (awayIn C (r.1 : E)) P) (fun r => tsharpInclusionAway K F C r.1.2 (ht0 r.1 r.2) hPC) ?_
    intro r
    haveI := hproj ⟨r.1, r.2⟩
    haveI : Module.Flat C (awayIn C (r.1 : E)) := IsLocalization.flat (awayIn C (r.1 : E)) (Submonoid.powers r.1)
    exact Module.Flat.trans C (awayIn C (r.1 : E)) (logDerivationExtensionSubmodule K F (awayIn C (r.1 : E)) P)
  haveI := hflat
  haveI : Module.FinitePresentation C (logDerivationExtensionSubmodule K F C P) := Module.finitePresentation_of_finite C _
  haveI : Module.Projective C (logDerivationExtensionSubmodule K F C P) := Module.Flat.projective_of_finitePresentation
  exact ⟨Module.Projective.of_equiv (restrictLinearEquiv K hK F C P hKC), Module.Finite.equiv (restrictLinearEquiv K hK F C P hKC)⟩

end S2

end Foliation.AllRanks.Global.LocalGoodness
