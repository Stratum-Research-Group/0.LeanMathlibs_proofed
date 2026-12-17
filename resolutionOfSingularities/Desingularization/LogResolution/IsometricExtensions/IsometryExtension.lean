import Desingularization.LogResolution.IsometricExtensions.TranscendenceBasisCardinality
open Cardinal

namespace Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u

theorem isometryExtends : IsometryExtends.{u} := by
  intro P _ _ hP M σ hσ hcase
  obtain ⟨T, T', hT, hT', ⟨e⟩⟩ := exists_transcendenceBasis_equiv M σ hcase
  choose t ht1 ht2 using fun r : T => exists_residue_eq (r : Desingularization.NonarchimedeanAnalysis.NormResidueField P)
  choose t' ht1' ht2' using fun r : T' => exists_residue_eq (r : Desingularization.NonarchimedeanAnalysis.NormResidueField P)
  let τ : T → P := fun r => t' (e r)
  have hind₁ : AlgebraicIndependent (residueFieldOfImage M.subtype) (fun r => residue (t r)) := by
    have : (fun r : T => residue (t r)) = Subtype.val := funext ht2
    rw [this]; exact hT.1
  have hind₂ : AlgebraicIndependent (residueFieldOfImage σ) (fun r => residue (τ r)) := by
    have : (fun r : T => residue (τ r)) = (Subtype.val : T' → Desingularization.NonarchimedeanAnalysis.NormResidueField P) ∘ e :=
      funext fun r => ht2' (e r)
    rw [this]; exact hT'.1.comp e e.injective
  let Φ : MvPolynomial T M →+* P × P :=
    (MvPolynomial.eval₂Hom M.subtype t).prod (MvPolynomial.eval₂Hom σ τ)
  have hG₀ : IsIsometricGraph (⊤ : Subfield P) Φ.range := by
    rintro _ ⟨f, rfl⟩
    exact ⟨norm_eval₂_eq_of_algebraicIndependent_residue M.subtype σ (fun a => (hσ a).symm) t τ ht1 (fun r => ht1' (e r)) hind₁
      hind₂ f, trivial⟩
  obtain ⟨G, hle, hG⟩ := exists_ge_maximal ⊤ Φ.range hG₀
  have memΦ : ∀ f, Φ f ∈ G := fun f => hle ⟨f, rfl⟩
  have eΦ : ∀ f, Φ f = (MvPolynomial.eval₂ M.subtype t f, MvPolynomial.eval₂ σ τ f) :=
    fun f => rfl
  have h1 : Function.Surjective (fstHom G) := by
    haveI := hT.isAlgebraic
    refine surjective_fstHom_of_isMaximalValuedField hP hP hG (K₁ := Algebra.adjoin (residueFieldOfImage M.subtype)
      (Set.range (Subtype.val : T → Desingularization.NonarchimedeanAnalysis.NormResidueField P))) Subtype.val_injective ?_
    letI : Field G := (isField_of_maximal hG).toField
    have hsub : (Algebra.adjoin (residueFieldOfImage M.subtype) (Set.range (Subtype.val : T → Desingularization.NonarchimedeanAnalysis.NormResidueField P))).toSubring ≤
        (residueFieldOfImage (fstHom G)).toSubring := by
      rw [Algebra.adjoin_eq_ring_closure, Subring.closure_le]
      rintro _ (⟨⟨r, c, hc1, hc2⟩, rfl⟩ | ⟨r, rfl⟩)
      · refine ⟨⟨_, memΦ (MvPolynomial.C c)⟩, ?_, ?_⟩
        · simpa [fstHom, eΦ] using hc1
        · convert hc2 using 1 <;> first | rfl | simp [fstHom, eΦ]
      · refine ⟨⟨_, memΦ (MvPolynomial.X r)⟩, ?_, ?_⟩
        · simpa [fstHom, eΦ] using ht1 r
        · simpa [fstHom, eΦ] using ht2 r
    intro r
    exact hsub r.2
  have h2 : Function.Surjective (sndHom G) := by
    haveI := hT'.isAlgebraic
    have memS : ∀ f, (Φ f).swap ∈ swap G := fun f => mem_swap.2 (by simpa using memΦ f)
    have h2' : Function.Surjective (fstHom (swap G)) := by
      refine surjective_fstHom_of_isMaximalValuedField hP hP (maximal_swap hG) (K₁ := Algebra.adjoin (residueFieldOfImage σ)
        (Set.range (Subtype.val : T' → Desingularization.NonarchimedeanAnalysis.NormResidueField P))) Subtype.val_injective ?_
      letI : Field (swap G) := (isField_of_maximal (maximal_swap hG)).toField
      have hsub : (Algebra.adjoin (residueFieldOfImage σ) (Set.range (Subtype.val : T' → Desingularization.NonarchimedeanAnalysis.NormResidueField P))).toSubring ≤
          (residueFieldOfImage (fstHom (swap G))).toSubring := by
        rw [Algebra.adjoin_eq_ring_closure, Subring.closure_le]
        rintro _ (⟨⟨r, c, hc1, hc2⟩, rfl⟩ | ⟨r, rfl⟩)
        · refine ⟨⟨_, memS (MvPolynomial.C c)⟩, ?_, ?_⟩
          · simpa [fstHom, eΦ] using hc1
          · convert hc2 using 1 <;> first | rfl | simp [fstHom, eΦ]
        · refine ⟨⟨_, memS (MvPolynomial.X (e.symm r))⟩, ?_, ?_⟩
          · simpa [fstHom, eΦ, τ] using ht1' r
          · simpa [fstHom, eΦ, τ] using ht2' r
      intro r
      exact hsub r.2
    intro b
    obtain ⟨⟨z, hz⟩, hzb⟩ := h2' b
    exact ⟨⟨z.swap, mem_swap.1 hz⟩, hzb⟩
  let e₁ := RingEquiv.ofBijective (fstHom G) ⟨fstHom_injective hG.prop, h1⟩
  let e₂ := RingEquiv.ofBijective (sndHom G) ⟨sndHom_injective hG.prop, h2⟩
  have key : ∀ z, (e₁.symm.trans e₂) (fstHom G z) = sndHom G z := fun z => by
    change e₂ (e₁.symm (e₁ z)) = _
    rw [e₁.symm_apply_apply]; rfl
  refine ⟨e₁.symm.trans e₂, fun x => ?_, fun x => ?_⟩
  · obtain ⟨z, rfl⟩ := h1 x
    rw [key]; exact (norm_fstHom_eq_norm_sndHom hG.prop z).symm
  · have hm : ((x : P), σ x) ∈ G := by simpa [eΦ] using memΦ (MvPolynomial.C x)
    exact key ⟨_, hm⟩

end Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph
