import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.AdjoinVarsEtale
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem linearIndependent_monomials (i : K →ₐ[k] K') {m : ℕ} (v : Fin m → K') (hv : AlgebraicIndependent i.fieldRange v) :
    LinearIndependent i.fieldRange (fun p : Fin m →₀ ℕ => p.prod fun b n => v b ^ n) := by
  have hli := (MvPolynomial.basisMonomials (Fin m) i.fieldRange).linearIndependent.map'
    (MvPolynomial.aeval (R := i.fieldRange) v).toLinearMap
    (LinearMap.ker_eq_bot.2 ((algebraicIndependent_iff_injective_aeval).1 hv))
  have hfun : (fun p : Fin m →₀ ℕ => p.prod fun b n => v b ^ n) =
      ⇑(MvPolynomial.aeval (R := i.fieldRange) v).toLinearMap ∘
        ⇑(MvPolynomial.basisMonomials (Fin m) i.fieldRange) := by
    funext p
    simp [MvPolynomial.coe_basisMonomials, MvPolynomial.aeval_monomial]
  rw [hfun]
  exact hli

theorem linearIndependent_laurentMonomials (i : K →ₐ[k] K') {m : ℕ} (v : Fin m → K') (hv : AlgebraicIndependent i.fieldRange v) (hv0 : ∀ b, v b ≠ 0) :
    LinearIndependent i.fieldRange (fun z : Fin m → ℤ => ∏ b, v b ^ z b) := by
  classical
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  let c : Fin m → ℕ := fun b => ∑ z ∈ s, (z b).natAbs
  have hc : ∀ z ∈ s, ∀ b, 0 ≤ z b + c b := by
    intro z hz b
    have h1 : (z b).natAbs ≤ c b :=
      Finset.single_le_sum (f := fun z : Fin m → ℤ => (z b).natAbs) (fun _ _ => Nat.zero_le _) hz
    have h2 : ((z b).natAbs : ℤ) ≤ (c b : ℤ) := by exact_mod_cast h1
    have h3 : -((z b).natAbs : ℤ) ≤ z b := by rw [Int.natCast_natAbs]; exact neg_abs_le _
    linarith
  let E : s → (Fin m →₀ ℕ) := fun z => Finsupp.equivFunOnFinite.symm (fun b => (z.1 b + c b).toNat)
  have hE : Function.Injective E := by
    intro z z' h
    apply Subtype.ext
    funext b
    have h1 := congrArg (fun f : Fin m →₀ ℕ => f b) h
    simp only [E, Finsupp.coe_equivFunOnFinite_symm] at h1
    have h2 : ((z.1 b + c b).toNat : ℤ) = ((z'.1 b + c b).toNat : ℤ) := by rw [h1]
    rw [Int.toNat_of_nonneg (hc z.1 z.2 b), Int.toNat_of_nonneg (hc z'.1 z'.2 b)] at h2
    linarith
  have h1 := (linearIndependent_monomials i v hv).comp E hE
  have hw0 : (∏ b, (v b ^ c b)⁻¹) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun b _ => inv_ne_zero (pow_ne_zero _ (hv0 b))
  have h2 := h1.map' (LinearMap.mulLeft i.fieldRange (∏ b, (v b ^ c b)⁻¹))
    (LinearMap.ker_eq_bot.2 (mul_right_injective₀ hw0))
  have heq : ((fun z : Fin m → ℤ => ∏ b, v b ^ z b) ∘ (Subtype.val : s → Fin m → ℤ)) =
      ⇑(LinearMap.mulLeft i.fieldRange (∏ b, (v b ^ c b)⁻¹)) ∘
        (fun p : Fin m →₀ ℕ => p.prod fun b n => v b ^ n) ∘ E := by
    funext z
    simp only [Function.comp_apply, LinearMap.mulLeft_apply, E]
    rw [Finsupp.prod_fintype (Finsupp.equivFunOnFinite.symm _) (fun b n => v b ^ n) (fun _ => pow_zero _),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [Finsupp.coe_equivFunOnFinite_symm, ← zpow_natCast (v b) (z.1 b + c b).toNat,
      Int.toNat_of_nonneg (hc z.1 z.2 b), zpow_add₀ (hv0 b), zpow_natCast, mul_comm (v b ^ z.1 b),
      inv_mul_cancel_left₀ (pow_ne_zero _ (hv0 b))]
  rw [heq]
  exact h2

theorem logMonomialsLinearIndependent_appendVarUnits (i : K →ₐ[k] K') {m : ℕ} (v : Fin m → K') (hv : AlgebraicIndependent i.fieldRange v)
    (hv0 : ∀ b, v b ≠ 0) {r c d : ℕ} (e : Fin r → Kˣ) (Q : Set (k × (Fin r → ℤ))) (Q' : Set (k × (Fin (r + m) → ℤ)))
    (y : Fin c → K) (W : Fin d → K) (h : LogMonomialsLinearIndependent (k := k) e Q y W) :
    LogMonomialsLinearIndependent (k := k) (appendVarUnits i e v hv0) Q' (i ∘ y) (i ∘ W) := by
  classical
  set f0 : (Fin r → ℤ) × ((Fin c ⊕ Fin d) →₀ ℕ) → K :=
    fun t => laurentMonomial e t.1 * t.2.prod fun j n => Sum.elim y W j ^ n with hf0
  let b : (Fin r → ℤ) × ((Fin c ⊕ Fin d) →₀ ℕ) → i.fieldRange :=
    fun t => ⟨i (f0 t), AlgHom.mem_fieldRange.2 ⟨_, rfl⟩⟩
  have hb : LinearIndependent k b := by
    apply LinearIndependent.of_comp (IntermediateField.val i.fieldRange).toLinearMap
    exact h.map' i.toLinearMap (LinearMap.ker_eq_bot.2 i.toRingHom.injective)
  have hbc := linearIndependent_smul hb (linearIndependent_laurentMonomials i v hv hv0)
  let E : (Fin (r + m) → ℤ) × ((Fin c ⊕ Fin d) →₀ ℕ) →
      ((Fin r → ℤ) × ((Fin c ⊕ Fin d) →₀ ℕ)) × (Fin m → ℤ) := fun t =>
    ((fun j => t.1 (Fin.castAdd m j), t.2), fun b => t.1 (Fin.natAdd r b))
  have hE : Function.Injective E := by
    rintro ⟨q, α⟩ ⟨q', α'⟩ hqq
    simp only [E, Prod.mk.injEq] at hqq
    obtain ⟨⟨h1, h2⟩, h3⟩ := hqq
    refine Prod.ext ?_ h2
    show q = q'
    rw [eq_inlExponents_add_inrExponents q, eq_inlExponents_add_inrExponents q', h1, h3]
  unfold LogMonomialsLinearIndependent
  convert hbc.comp E hE using 1
  funext ⟨q, α⟩
  have hs : ∀ j, Sum.elim (i ∘ y) (i ∘ W) j = i (Sum.elim y W j) := by rintro (j | j) <;> rfl
  simp only [Function.comp_apply, E, b, hf0]
  rw [laurentMonomial_appendVarUnits]
  show _ = i ((laurentMonomial e fun j => q (Fin.castAdd m j)) * α.prod fun j n => Sum.elim y W j ^ n) * _
  rw [map_mul, map_finsuppProd]
  simp only [map_pow, hs]
  ring
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood
