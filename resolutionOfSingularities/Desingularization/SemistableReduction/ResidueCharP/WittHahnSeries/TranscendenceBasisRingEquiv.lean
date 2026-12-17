import Mathlib
open Cardinal Algebra

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries

theorem exists_ringEquiv_of_transcendenceBasis_equiv {R K L : Type u} [Field R] [Field K] [Field L] [Algebra R K] [Algebra R L] [IsAlgClosed K]
    [IsAlgClosed L] {ι₁ ι₂ : Type u} (v : ι₁ → K) (w : ι₂ → L) (e : ι₁ ≃ ι₂) (hv : IsTranscendenceBasis R v)
    (hw : IsTranscendenceBasis R w) : ∃ E : K ≃+* L, ∀ r, E (algebraMap R K r) = algebraMap R L r := by
  let _ := IsAlgClosed.isAlgClosure_of_transcendence_basis v hv
  let _ := IsAlgClosed.isAlgClosure_of_transcendence_basis w hw
  let e' : Algebra.adjoin R (Set.range v) ≃ₐ[R] Algebra.adjoin R (Set.range w) :=
    hv.1.aevalEquiv.symm.trans ((MvPolynomial.renameEquiv R e).trans hw.1.aevalEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv K L e'.toRingEquiv, fun r => ?_⟩
  have h1 : algebraMap R K r = algebraMap (Algebra.adjoin R (Set.range v)) K (algebraMap R _ r) := rfl
  rw [h1, IsAlgClosure.equivOfEquiv_algebraMap]
  have h2 : e'.toRingEquiv (algebraMap R _ r) = algebraMap R _ r := e'.commutes r
  rw [h2]; rfl

theorem exists_ringEquiv_extending_of_trdeg_eq {k R K L : Type u} [Field k] [Field R] [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
    [Algebra k R] [Algebra k K] [Algebra k L] [Algebra R K] [Algebra R L] [IsScalarTower k R K] [IsScalarTower k R L]
    (hKL : trdeg k K = trdeg k L) (hinf : ℵ₀ ≤ trdeg k K) (hfin : trdeg k R < ℵ₀) :
    ∃ E : K ≃+* L, ∀ r, E (algebraMap R K r) = algebraMap R L r := by
  have h1 : trdeg R K = trdeg k K :=
    Cardinal.eq_of_add_eq_of_aleph0_le (trdeg_add_eq k R (A := K)) (hfin.trans_le hinf) hinf
  have h2 : trdeg R L = trdeg k L :=
    Cardinal.eq_of_add_eq_of_aleph0_le (trdeg_add_eq k R (A := L)) (hfin.trans_le (hKL ▸ hinf)) (hKL ▸ hinf)
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis R K
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis R L
  have h3 : Cardinal.mk s = Cardinal.mk t := by
    rw [hs.cardinalMk_eq_trdeg, ht.cardinalMk_eq_trdeg, h1, h2, hKL]
  obtain ⟨e⟩ := Cardinal.eq.1 h3
  exact exists_ringEquiv_of_transcendenceBasis_equiv _ _ e hs ht

theorem exists_ringAut_comp_eq_of_isAlgebraic {k R κ : Type u} [Field k] [Field R] [Field κ] [IsAlgClosed κ] [Algebra k R] [Algebra k κ]
    (r₁ r₂ : R →+* κ) (h₁ : ∀ a, r₁ (algebraMap k R a) = algebraMap k κ a)
    (h₂ : ∀ a, r₂ (algebraMap k R a) = algebraMap k κ a) (T : Finset R)
    (hT : Algebra.IsAlgebraic (Algebra.adjoin k (T : Set R)) R)
    (hκ : ∀ n : ℕ, ∃ a : Fin n → κ, AlgebraicIndependent k a) : ∃ τ : κ ≃+* κ, ∀ x, τ (r₁ x) = r₂ x := by
  have hinf : ℵ₀ ≤ trdeg k κ := Cardinal.aleph0_le.2 fun n => by
    obtain ⟨a, ha⟩ := hκ n
    simpa using ha.lift_cardinalMk_le_trdeg
  have hfin : trdeg k R < ℵ₀ :=
    lt_of_le_of_lt (Algebra.IsAlgebraic.trdeg_le_cardinalMk k (T : Set R))
      (Cardinal.mk_lt_aleph0_iff.2 (Finite.of_fintype _))
  have t1 : @IsScalarTower k R κ _ r₁.toAlgebra.toSMul _ := by
    let _ := r₁.toAlgebra
    exact IsScalarTower.of_algebraMap_eq fun x => (h₁ x).symm
  have t2 : @IsScalarTower k R κ _ r₂.toAlgebra.toSMul _ := by
    let _ := r₂.toAlgebra
    exact IsScalarTower.of_algebraMap_eq fun x => (h₂ x).symm
  obtain ⟨E, hE⟩ := @exists_ringEquiv_extending_of_trdeg_eq k R κ κ _ _ _ _ _ _ _ _ _ r₁.toAlgebra r₂.toAlgebra t1 t2 rfl hinf hfin
  exact ⟨E, fun x => hE x⟩

end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
