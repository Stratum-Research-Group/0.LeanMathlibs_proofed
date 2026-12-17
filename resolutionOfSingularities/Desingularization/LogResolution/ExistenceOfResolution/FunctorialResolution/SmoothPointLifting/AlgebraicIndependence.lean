import Mathlib.FieldTheory.FinTrdeg
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPointLifting.AlgebraicIndependence
universe u

section

open Cardinal

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPointLifting.exists_embedding_of_algebraicIndependent {k₀ K Ω : Type u} [Field k₀] [Field K] [Field Ω] [IsAlgClosed Ω] [Algebra k₀ K]
    [FinTrdeg k₀ K] (ι₀ : k₀ →+* Ω)
    (hinf : ∀ n : ℕ, ∃ z : Fin n → Ω, @AlgebraicIndependent _ k₀ Ω z _ _ ι₀.toAlgebra) :
    ∃ ι : K →+* Ω, ι.comp (algebraMap k₀ K) = ι₀ := by
  let _ : Algebra k₀ Ω := ι₀.toAlgebra
  obtain ⟨s, hs⟩ := exists_finset_isTranscendenceBasis k₀ K
  obtain ⟨z, hz⟩ := hinf s.card
  let z' : s → Ω := z ∘ s.equivFin
  have hz' : AlgebraicIndependent k₀ z' := hz.comp _ s.equivFin.injective
  let S := Algebra.adjoin k₀ (Set.range ((↑) : s → K))
  let e := hs.1.aevalEquiv
  let g : S →+* Ω := (MvPolynomial.aeval z').toRingHom.comp e.symm.toRingHom
  have hg : Function.Injective g :=
    (algebraicIndependent_iff_injective_aeval.mp hz').comp e.symm.injective
  let _ : Algebra S Ω := g.toAlgebra
  have : Algebra.IsAlgebraic S K := hs.isAlgebraic
  have : Module.IsTorsionFree S K :=
    Module.isTorsionFree_iff_algebraMap_injective.2 Subtype.val_injective
  have : Module.IsTorsionFree S Ω := Module.isTorsionFree_iff_algebraMap_injective.2 hg
  let ι : K →ₐ[S] Ω := IsAlgClosed.lift
  refine ⟨ι.toRingHom, ?_⟩
  ext c
  have h1 : algebraMap k₀ K c = algebraMap S K (algebraMap k₀ S c) := rfl
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h1, ι.commutes]
  show (MvPolynomial.aeval z') (e.symm (algebraMap k₀ S c)) = ι₀ c
  rw [e.symm.commutes]
  exact (MvPolynomial.aeval z').commutes c

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPointLifting.exists_algebraicIndependent_over_of_finite_trdeg {F : Type*} {k₀ Ω : Type u} [Field F] [Field k₀] [Field Ω] [Algebra F k₀] [Algebra F Ω]
    (ι₀ : k₀ →+* Ω) (htow : ι₀.comp (algebraMap F k₀) = algebraMap F Ω) [FinTrdeg F k₀]
    (hinf : ∀ N : ℕ, ∃ τ : Fin N → Ω, AlgebraicIndependent F τ) :
    ∀ n : ℕ, ∃ z : Fin n → Ω, @AlgebraicIndependent _ k₀ Ω z _ _ ι₀.toAlgebra := by
  let _ : Algebra k₀ Ω := ι₀.toAlgebra
  have : IsScalarTower F k₀ Ω := IsScalarTower.of_algebraMap_eq' htow.symm
  have : FaithfulSMul k₀ Ω := (faithfulSMul_iff_algebraMap_injective k₀ Ω).2 ι₀.injective
  have : FaithfulSMul F k₀ :=
    (faithfulSMul_iff_algebraMap_injective F k₀).2 (algebraMap F k₀).injective
  have h1 : ℵ₀ ≤ Algebra.trdeg k₀ Ω := by
    by_contra h
    push Not at h
    have h2 : Algebra.trdeg F Ω < ℵ₀ := by
      rw [← trdeg_add_eq F k₀ (A := Ω)]
      exact Cardinal.add_lt_aleph0 (trdeg_lt_aleph0 F k₀) h
    obtain ⟨N, hN⟩ := Cardinal.lt_aleph0.1 h2
    obtain ⟨τ, hτ⟩ := hinf (N + 1)
    have h3 := hτ.lift_cardinalMk_le_trdeg
    rw [hN, Cardinal.mk_fin] at h3
    simp only [Cardinal.lift_natCast, Nat.cast_le] at h3
    omega
  obtain ⟨J, hJ⟩ := exists_isTranscendenceBasis k₀ Ω
  have hJi : Infinite J := by
    rw [Cardinal.infinite_iff, hJ.cardinalMk_eq_trdeg]
    exact h1
  intro n
  let emb : Fin n ↪ J := (Fin.valEmbedding).trans (Infinite.natEmbedding J)
  exact ⟨fun i => (emb i : Ω), hJ.1.comp (fun i => emb i) emb.injective⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPointLifting.AlgebraicIndependence
