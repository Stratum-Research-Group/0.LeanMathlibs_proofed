import Desingularization.SemistableReduction.SeriesFamilies.AdjoinVarsEtale
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.CubeGoodOfGood
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem linearIndependent_monomials_of_algebraicIndependent (i : K →ₐ[k] K') {m : ℕ} (v : Fin m → K') (hv : AlgebraicIndependent i.fieldRange v) :
    LinearIndependent i.fieldRange (fun p : Fin m →₀ ℕ => p.prod fun b n => v b ^ n) := by
  have h1 := (MvPolynomial.basisMonomials (Fin m) i.fieldRange).linearIndependent.map'
    (MvPolynomial.aeval (R := i.fieldRange) v).toLinearMap
    (LinearMap.ker_eq_bot.2 ((algebraicIndependent_iff_injective_aeval).1 hv))
  have heq : (fun p : Fin m →₀ ℕ => p.prod fun b n => v b ^ n) =
      ⇑(MvPolynomial.aeval (R := i.fieldRange) v).toLinearMap ∘
        ⇑(MvPolynomial.basisMonomials (Fin m) i.fieldRange) := by
    funext p
    simp [MvPolynomial.coe_basisMonomials, MvPolynomial.aeval_monomial]
  rw [heq]
  exact h1

theorem monomialsLinearIndependent_extendUnitsByVars (i : K →ₐ[k] K') {m : ℕ} (v : Fin m → K') (hv : AlgebraicIndependent i.fieldRange v)
    (hv0 : ∀ b, v b ≠ 0) {r c d : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K)
    (W : Fin d → K) (h : MonomialsLinearIndependent (k := k) e Q y W) :
    MonomialsLinearIndependent (k := k) (extendUnitsByVars i e v hv0) (prodNatSubmonoid m Q) (i ∘ y) (i ∘ W) := by
  classical
  set f0 : Q × ((Fin c ⊕ Fin d) →₀ ℕ) → K :=
    fun t => laurentMonomial e (t.1 : Fin r → ℤ) * t.2.prod fun j n => Sum.elim y W j ^ n with hf0
  let b : Q × ((Fin c ⊕ Fin d) →₀ ℕ) → i.fieldRange :=
    fun t => ⟨i (f0 t), AlgHom.mem_fieldRange.2 ⟨_, rfl⟩⟩
  have hb : LinearIndependent k b := by
    apply LinearIndependent.of_comp (IntermediateField.val i.fieldRange).toLinearMap
    exact h.map' i.toLinearMap (LinearMap.ker_eq_bot.2 i.toRingHom.injective)
  have hbc := linearIndependent_smul hb (linearIndependent_monomials_of_algebraicIndependent i v hv)
  let E : prodNatSubmonoid m Q × ((Fin c ⊕ Fin d) →₀ ℕ) → (Q × ((Fin c ⊕ Fin d) →₀ ℕ)) × (Fin m →₀ ℕ) := fun t =>
    ((⟨fun j => (t.1 : Fin (r + m) → ℤ) (Fin.castAdd m j), t.1.2.1⟩, t.2),
      Finsupp.equivFunOnFinite.symm (fun b => ((t.1 : Fin (r + m) → ℤ) (Fin.natAdd r b)).toNat))
  have hE : Function.Injective E := by
    rintro ⟨⟨q, hq⟩, α⟩ ⟨⟨q', hq'⟩, α'⟩ hqq
    simp only [E, Prod.mk.injEq, Subtype.mk.injEq] at hqq
    obtain ⟨⟨h1, h2⟩, h3⟩ := hqq
    refine Prod.ext (Subtype.ext ?_) h2
    show q = q'
    rw [eq_embedLeft_add_embedRight q, eq_embedLeft_add_embedRight q', h1]
    congr 1
    have h4 : ∀ b, q (Fin.natAdd r b) = q' (Fin.natAdd r b) := by
      intro b
      have := congrArg (fun f : Fin m →₀ ℕ => f b) h3
      simp only [Finsupp.coe_equivFunOnFinite_symm] at this
      rw [← Int.toNat_of_nonneg (hq.2 b), ← Int.toNat_of_nonneg (hq'.2 b), this]
    simp only [h4]
  unfold MonomialsLinearIndependent
  convert hbc.comp E hE using 1
  funext ⟨⟨q, hq⟩, α⟩
  have hs : ∀ j, Sum.elim (i ∘ y) (i ∘ W) j = i (Sum.elim y W j) := by rintro (j | j) <;> rfl
  simp only [Function.comp_apply, E, b, hf0]
  rw [laurentMonomial_extendUnitsByVars_of_mem_prodNatSubmonoid i e v hv0 hq]
  show _ = i ((laurentMonomial e fun j => q (Fin.castAdd m j)) * α.prod fun j n => Sum.elim y W j ^ n) * _
  rw [map_mul, map_finsuppProd, Finsupp.prod_fintype (Finsupp.equivFunOnFinite.symm _) (fun b n => v b ^ n)
    (fun _ => pow_zero _)]
  simp only [Finsupp.coe_equivFunOnFinite_symm, map_pow, hs]
  ring
end
end Desingularization.SemistableReduction.BallFamilies.CubeGoodOfGood
