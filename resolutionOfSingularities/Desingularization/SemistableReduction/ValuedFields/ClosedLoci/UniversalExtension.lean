import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.ResidueTranscendenceBasis
open Cardinal

namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.MaximalImmediateExtension

open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u

theorem universal_extension : universalExtension.{u} := by
  intro P _ _ hP M σ hσ hcase
  obtain ⟨T, T', hT, hT', ⟨e⟩⟩ := exists_basis M σ hcase
  choose t ht1 ht2 using fun r : T => residue_surjective (r : residue P)
  choose t' ht1' ht2' using fun r : T' => residue_surjective (r : residue P)
  let τ : T → P := fun r => t' (e r)
  have hind₁ : AlgebraicIndependent (coefficientField M.subtype) (fun r => residuePolynomial (t r)) := by
    have : (fun r : T => residuePolynomial (t r)) = Subtype.val := funext ht2
    rw [this]; exact hT.1
  have hind₂ : AlgebraicIndependent (coefficientField σ) (fun r => residuePolynomial (τ r)) := by
    have : (fun r : T => residuePolynomial (τ r)) = (Subtype.val : T' → residue P) ∘ e :=
      funext fun r => ht2' (e r)
    rw [this]; exact hT'.1.comp e e.injective
  let Φ : MvPolynomial T M →+* P × P :=
    (MvPolynomial.eval₂Hom M.subtype t).prod (MvPolynomial.eval₂Hom σ τ)
  have hG₀ : graded (⊤ : Subfield P) Φ.range := by
    rintro _ ⟨f, rfl⟩
    exact ⟨gaussNorm_eq M.subtype σ (fun a => (hσ a).symm) t τ ht1 (fun r => ht1' (e r)) hind₁
      hind₂ f, trivial⟩
  obtain ⟨G, hle, hG⟩ := exists_maximal ⊤ Φ.range hG₀
  have memΦ : ∀ f, Φ f ∈ G := fun f => hle ⟨f, rfl⟩
  have eΦ : ∀ f, Φ f = (MvPolynomial.eval₂ M.subtype t f, MvPolynomial.eval₂ σ τ f) :=
    fun f => rfl
  have h1 : Function.Surjective (formalSeries G) := by
    haveI := hT.isAlgebraic
    refine formalSeries_surjective_of_isMaximallyComplete hP hP hG (K₁ := Algebra.adjoin (coefficientField M.subtype)
      (Set.range (Subtype.val : T → residue P))) Subtype.val_injective ?_
    letI : Field G := (isField hG).toField
    have hsub : (Algebra.adjoin (coefficientField M.subtype) (Set.range (Subtype.val : T → residue P))).toSubring ≤
        (coefficientField (formalSeries G)).toSubring := by
      rw [Algebra.adjoin_eq_ring_closure, Subring.closure_le]
      rintro _ (⟨⟨r, c, hc1, hc2⟩, rfl⟩ | ⟨r, rfl⟩)
      · refine ⟨⟨_, memΦ (MvPolynomial.C c)⟩, ?_, ?_⟩
        · simpa [formalSeries, eΦ] using hc1
        · convert hc2 using 1 <;> first | rfl | simp [formalSeries, eΦ]
      · refine ⟨⟨_, memΦ (MvPolynomial.X r)⟩, ?_, ?_⟩
        · simpa [formalSeries, eΦ] using ht1 r
        · simpa [formalSeries, eΦ] using ht2 r
    intro r
    exact hsub r.2
  have h2 : Function.Surjective (seminorm G) := by
    haveI := hT'.isAlgebraic
    have memS : ∀ f, (Φ f).swap ∈ swapGenerators G := fun f => mem_swap.2 (by simpa using memΦ f)
    have h2' : Function.Surjective (formalSeries (swapGenerators G)) := by
      refine formalSeries_surjective_of_isMaximallyComplete hP hP (isMaximal_swap hG) (K₁ := Algebra.adjoin (coefficientField σ)
        (Set.range (Subtype.val : T' → residue P))) Subtype.val_injective ?_
      letI : Field (swapGenerators G) := (isField (isMaximal_swap hG)).toField
      have hsub : (Algebra.adjoin (coefficientField σ) (Set.range (Subtype.val : T' → residue P))).toSubring ≤
          (coefficientField (formalSeries (swapGenerators G))).toSubring := by
        rw [Algebra.adjoin_eq_ring_closure, Subring.closure_le]
        rintro _ (⟨⟨r, c, hc1, hc2⟩, rfl⟩ | ⟨r, rfl⟩)
        · refine ⟨⟨_, memS (MvPolynomial.C c)⟩, ?_, ?_⟩
          · simpa [formalSeries, eΦ] using hc1
          · convert hc2 using 1 <;> first | rfl | simp [formalSeries, eΦ]
        · refine ⟨⟨_, memS (MvPolynomial.X (e.symm r))⟩, ?_, ?_⟩
          · simpa [formalSeries, eΦ, τ] using ht1' r
          · simpa [formalSeries, eΦ, τ] using ht2' r
      intro r
      exact hsub r.2
    intro b
    obtain ⟨⟨z, hz⟩, hzb⟩ := h2' b
    exact ⟨⟨z.swap, mem_swap.1 hz⟩, hzb⟩
  let e₁ := RingEquiv.ofBijective (formalSeries G) ⟨fst_injective hG.prop, h1⟩
  let e₂ := RingEquiv.ofBijective (seminorm G) ⟨restrict_injective hG.prop, h2⟩
  have key : ∀ z, (e₁.symm.trans e₂) (formalSeries G z) = seminorm G z := fun z => by
    change e₂ (e₁.symm (e₁ z)) = _
    rw [e₁.symm_apply_apply]; rfl
  refine ⟨e₁.symm.trans e₂, fun x => ?_, fun x => ?_⟩
  · obtain ⟨z, rfl⟩ := h1 x
    rw [key]; exact (norm_distinguished hG.prop z).symm
  · have hm : ((x : P), σ x) ∈ G := by simpa [eΦ] using memΦ (MvPolynomial.C x)
    exact key ⟨_, hm⟩

end Desingularization.SemistableReduction.RegularModels.HullDynamics.MaximalImmediateExtension
