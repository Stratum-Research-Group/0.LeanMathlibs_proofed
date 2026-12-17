import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AlgebraicIndependenceProductMap

open Set Algebra

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure

open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid

section
variable {K κ : Type*} [Field K] [Field κ] [Algebra K κ]

theorem exists_algebraicIndependent_of_not_isRkFinite (hinf : ¬ (algebraicMatroid K κ).IsRkFinite univ) (J : Type*) [Finite J] :
    ∃ t : J → κ, AlgebraicIndependent K t := by
  obtain ⟨B, hB⟩ := (algebraicMatroid K κ).exists_isBase
  have hi : B.Infinite := fun hf => hinf (by
    have := (Matroid.isRkFinite_of_finite (algebraicMatroid K κ) hf).closure
    rwa [hB.closure_eq] at this)
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  let g : J → B := fun j => hi.natEmbedding _ (e j : ℕ)
  have hg : Function.Injective g := fun a b h =>
    e.injective (Fin.ext ((hi.natEmbedding _).injective h))
  exact ⟨fun j => (g j : κ), (AlgebraicIndependent.matroid_indep_iff.mp hB.indep).comp g hg⟩

theorem exists_injective_algHom_of_not_isRkFinite [IsAlgClosed κ] (hinf : ¬ (algebraicMatroid K κ).IsRkFinite univ) (D : Type*) [CommRing D]
    [IsDomain D] [Algebra K D] [Algebra.FiniteType K D] :
    ∃ ψ : D →ₐ[K] κ, Function.Injective ψ := by
  classical
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K D
  have hfin : s.Finite := by
    rw [← Cardinal.lt_aleph0_iff_set_finite, hs.cardinalMk_eq_trdeg]
    exact trdeg_lt_aleph0_of_finiteType
  have : Finite s := hfin.to_subtype
  obtain ⟨t, ht⟩ := exists_algebraicIndependent_of_not_isRkFinite hinf s
  let A := Algebra.adjoin K (range ((↑) : s → D))
  let e : MvPolynomial s K ≃ₐ[K] A := hs.1.aevalEquiv
  let φ : A →ₐ[K] κ := (MvPolynomial.aeval t).comp e.symm.toAlgHom
  have hφ : Function.Injective φ :=
    (algebraicIndependent_iff_injective_aeval.mp ht).comp e.symm.injective
  let _ : Algebra A κ := φ.toRingHom.toAlgebra
  have : IsScalarTower K A κ := IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  have : Module.IsTorsionFree A κ := Module.isTorsionFree_iff_algebraMap_injective.2 hφ
  have : Module.IsTorsionFree A D :=
    Module.isTorsionFree_iff_algebraMap_injective.2 Subtype.val_injective
  have : Algebra.IsAlgebraic A D := hs.isAlgebraic
  let ψ : D →ₐ[K] κ := (IsAlgClosed.lift : D →ₐ[A] κ).restrictScalars K
  have hψ : ∀ i : s, ψ (i : D) = t i := fun i => by
    have h1 : ((i : D)) = algebraMap A D (e (MvPolynomial.X i)) := by
      simp [e, AlgebraicIndependent.aevalEquiv]
    rw [h1]
    change (IsAlgClosed.lift : D →ₐ[A] κ) (algebraMap A D _) = _
    rw [AlgHom.commutes]
    change φ (e (MvPolynomial.X i)) = t i
    simp [φ]
  refine ⟨ψ, injective_of_indep_image ψ (z := s) (fun x => ?_) ?_ ?_⟩
  · have hb : (algebraicMatroid K D).IsBase s := AlgebraicIndependent.matroid_isBase_iff.mpr hs
    rw [hb.closure_eq]
    exact mem_univ x
  · intro a ha b hb h
    have := ht.injective ((hψ ⟨a, ha⟩).symm.trans (h.trans (hψ ⟨b, hb⟩)))
    exact congrArg Subtype.val this
  · have : ψ '' s = range t := by
      ext y; constructor
      · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, ha⟩, (hψ ⟨a, ha⟩).symm⟩
      · rintro ⟨i, rfl⟩; exact ⟨i, i.2, hψ i⟩
    rw [this]
    exact AlgebraicIndependent.matroid_indep_iff.mpr ht.to_subtype_range

end

section
universe v
variable {L κ : Type v} [Field L] [Field κ] [Algebra L κ] [IsAlgClosed κ]

attribute [local instance] MvPolynomial.algebraMvPolynomial in
theorem exists_algEquiv_specialization (κ₀ : IntermediateField L κ) (hinf : ¬ (algebraicMatroid κ₀ κ).IsRkFinite univ)
    {ι : Type} [Finite ι] (x x' : ι → κ)
    (h : ∀ f : MvPolynomial ι L, MvPolynomial.aeval x f = 0 → MvPolynomial.aeval x' f = 0) :
    ∃ τ : κ ≃ₐ[L] κ, ∀ f : MvPolynomial ι κ₀,
      MvPolynomial.aeval (fun i => τ (x i)) f = 0 → MvPolynomial.aeval x' f = 0 := by
  classical
  let A := MvPolynomial ι L
  let S := MvPolynomial ι κ₀
  have : Module.Free L κ₀ := Module.Free.of_divisionRing L κ₀
  have : Module.Flat A S := Module.Flat.isBaseChange L A κ₀ S (Algebra.IsPushout.out)
  have : Algebra.HasGoingDown A S := Algebra.HasGoingDown.of_flat
  let p : Ideal A := RingHom.ker (MvPolynomial.aeval x : A →ₐ[L] κ)
  let Q : Ideal S := RingHom.ker (MvPolynomial.aeval x' : S →ₐ[κ₀] κ)
  have : p.IsPrime := RingHom.ker_isPrime _
  have : Q.IsPrime := RingHom.ker_isPrime _
  have : (Q.under A).IsPrime := Ideal.IsPrime.under A Q
  have : Q.LiesOver (Q.under A) := ⟨rfl⟩
  have hle : p ≤ Q.under A := fun f hf => by
    change MvPolynomial.aeval x' (MvPolynomial.map (algebraMap L κ₀) f) = 0
    rw [MvPolynomial.aeval_map_algebraMap]
    exact h f hf
  obtain ⟨P, hPQ, hP, hPo⟩ := Ideal.exists_ideal_le_liesOver_of_le Q hle
  let D := S ⧸ P
  have : IsDomain D := Ideal.Quotient.isDomain P
  have : Algebra.FiniteType κ₀ D := inferInstance
  obtain ⟨ψ, hψ⟩ := exists_injective_algHom_of_not_isRkFinite hinf D
  let f : A ⧸ p →ₐ[L] κ := Ideal.kerLiftAlg (MvPolynomial.aeval x : A →ₐ[L] κ)
  have hf : Function.Injective f := Ideal.kerLiftAlg_injective _
  have hcomap : p ≤ P.comap ((IsScalarTower.toAlgHom L A S : A →ₐ[L] S) : A →+* S) :=
    fun a ha => by rw [hPo.over] at ha; exact ha
  let q : A ⧸ p →ₐ[L] D := Ideal.quotientMapₐ P (IsScalarTower.toAlgHom L A S) hcomap
  have hq : Function.Injective q := Ideal.quotientMap_injective' (H := hcomap)
    (fun a ha => by rw [hPo.over]; exact ha)
  let g : A ⧸ p →ₐ[L] κ := (ψ.restrictScalars L).comp q
  have hg : Function.Injective g := hψ.comp hq
  have htr : trdeg L (A ⧸ p) < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
  obtain ⟨τ, hτ⟩ := exists_algEquiv_comp_eq_of_injective htr f g hf hg
  have hx : ∀ i, τ (x i) = ψ (Ideal.Quotient.mk P (MvPolynomial.X i)) := fun i => by
    have e1 : f (Ideal.Quotient.mk p (MvPolynomial.X i)) = x i := by
      show MvPolynomial.aeval x (MvPolynomial.X i) = x i
      exact MvPolynomial.aeval_X x i
    have e2 : q (Ideal.Quotient.mk p (MvPolynomial.X i)) =
        Ideal.Quotient.mk P (MvPolynomial.X i) := by
      show Ideal.Quotient.mk P (MvPolynomial.map (algebraMap L κ₀) (MvPolynomial.X i)) = _
      rw [MvPolynomial.map_X]
    rw [← e1, hτ]
    change ψ (q _) = _
    rw [e2]
  refine ⟨τ, fun F hF => ?_⟩
  have h1 : MvPolynomial.aeval (fun i => τ (x i)) F = ψ (Ideal.Quotient.mk P F) := by
    simp_rw [hx]
    have := congrArg (fun φ : S →ₐ[κ₀] κ => φ F)
      (MvPolynomial.aeval_unique (ψ.comp (Ideal.Quotient.mkₐ κ₀ P)))
    exact this.symm
  rw [h1, ← map_zero ψ] at hF
  have h2 : F ∈ P := Ideal.Quotient.eq_zero_iff_mem.1 (hψ hF)
  exact hPQ h2

end

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure
