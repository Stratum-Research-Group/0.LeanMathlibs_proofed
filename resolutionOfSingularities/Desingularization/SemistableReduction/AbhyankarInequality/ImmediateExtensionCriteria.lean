import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.AbhyankarInequality.TermSumApproximation
import Desingularization.SemistableReduction.AbhyankarInequality.FrobeniusImageSpan
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.ImmediateExtensions

theorem noImmediateArtinSchreierExt_of_termSumsDense {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} {p : ℕ} [Fact p.Prime] [CharP k p] (_hw : IsTrivialOnBase k Ω w)
    (hHensel1 : NewtonHenselPolynomial k Ω w) (hTermDense : TermSumsDense k Ω w) : NoImmediateArtinSchreierExt k Ω w p := by
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  intro κ E L T δ hT hE _ hδ hEL hLead y hy hyE
  have hE' : ∀ a, a ∈ E ↔ a ∈ Desingularization.henselization w (adjoin k T) := fun a => Set.ext_iff.1 hE a
  obtain ⟨-, hdense⟩ := hTermDense κ E T hT hE
  obtain ⟨s₀, hs₀T, hdist, happ⟩ := hdense _ hyE 1 one_pos
  have hTSubHensel : T ⊆ Desingularization.henselization w (adjoin k T) := fun t ht =>
    HenselizationClosureDistance.self_subset_henselization w _ (subset_adjoin k T ht)
  have hEL' : Desingularization.henselization w (adjoin k T) ⊆ L := fun a ha => hEL ((hE' a).2 ha)
  classical
  let f : ℝ≥0 → Ω := fun v => if h : ∃ u ∈ s₀, w u = v then h.choose else 0
  have hf : ∀ u ∈ s₀, f (w u) = u := by
    intro u hu
    have h : ∃ u' ∈ s₀, w u' = w u := ⟨u, hu, rfl⟩
    simp only [f, dif_pos h]
    exact hdist _ h.choose_spec.1 _ hu h.choose_spec.2
  have hsum : ∑ v ∈ s₀.image w, f v = ∑ u ∈ s₀, u := by
    rw [Finset.sum_image (by intro u hu u' hu' e; exact hdist u hu u' hu' e)]
    exact Finset.sum_congr rfl (fun u hu => hf u hu)
  have hgood : ∀ v ∈ s₀.image w, FrobeniusImageTermSystem.IsZeroOrTermOfValue w T v (f v) := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
    rw [hf u hu]
    exact Or.inr ⟨hs₀T (Finset.mem_coe.2 hu), rfl⟩
  exact (hE' y).2 (FrobeniusImageTermSystem.mem_henselization_of_approx_by_termSums hHensel1 hT hTSubHensel hEL' hLead δ hδ _ y hy ((hE' _).1 hyE) _ f
    hgood (by rw [hsum]; exact happ) le_rfl)

theorem noImmediatePurelyInseparableExt_of_bestApproxInTermSpan {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} {p : ℕ} [Fact p.Prime] [CharP k p] (_hw : IsTrivialOnBase k Ω w)
    (hTermApprox : BestApproxInTermSpan k Ω w) : NoImmediatePurelyInseparableExt k Ω w p := by
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  exact Desingularization.SemistableReduction.ImmediateExtensions.FrobeniusImageTermSystem.noImmediatePurelyInseparableExt_of_bestApproxInTermSpan hTermApprox

end Desingularization.SemistableReduction.ImmediateExtensions
