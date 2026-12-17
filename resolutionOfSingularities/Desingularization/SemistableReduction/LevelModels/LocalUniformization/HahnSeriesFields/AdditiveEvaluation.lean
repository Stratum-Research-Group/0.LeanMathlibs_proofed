import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StabilizerInvariantField
open Set Polynomial Pointwise

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
namespace AdditivePolynomialFamily
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ConnectedSubgroup
universe u v w

variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] [IsAlgClosed κ]
  {p : ℕ} [hp : Fact p.Prime] [CharP κ p]
variable {G : Type w} [Group G] [MulDistribMulAction (κ ≃ₐ[L] κ) G] {N : ℕ}
variable {h : (Fin N → κ) → κ → G} {u : MvPolynomial (Fin N) L}

lemma apply_evalAdditive_map_eq_thetaProduct (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ) (H : IsEquivariantAdditiveFamily h u)
    {e : ℕ} {R : Type v} [CommRing R] {ψ ψ' : R →+* κ} {K : IntermediateField L κ}
    {ι₀ : K →+* R} (hψ : Function.Injective ψ) (h0 : ∀ c, ψ (ι₀ c) = algebraMap K κ c)
    (h0' : ∀ c, ψ' (ι₀ c) = algebraMap K κ c) {T : Set κ}
    (fT : (AlgebraicIndependent.matroid L κ).IsRkFinite T)
    (hrg : ∀ r, ψ r ∈ (AlgebraicIndependent.matroid L κ).closure T)
    {a : Fin N → κ} (haK : ∀ n, a n ∈ K) {β β' : Fin e → Fin N → κ} {Y : Fin e → Fin N → R}
    (hY : ∀ l n, ψ (Y l n) = β l n) (hY' : ∀ l n, ψ' (Y l n) = β' l n)
    (hUa : MvPolynomial.aeval a u ≠ 0) (hUβ : ∀ l, MvPolynomial.aeval (β l) u ≠ 0)
    (hUβ' : ∀ l, MvPolynomial.aeval (β' l) u ≠ 0)
    {Pt : R[X]} {Qt : Fin e → R[X]} (hpar : IsPolynomialParametrization p (h a) (thetaProduct h β) (Pt.map ψ) fun l => (Qt l).map ψ)
    (t' : κ) : h a (evalAdditive p (Pt.map ψ') t') = thetaProduct h β' fun l => evalAdditive p ((Qt l).map ψ') t' := by
  obtain ⟨t, ht⟩ := exists_notMem_closure hinf fT
  let Ψ := Polynomial.eval₂RingHom ψ t
  let Ψ' := Polynomial.eval₂RingHom ψ' t'
  have hΨ : Function.Injective Ψ := eval₂RingHom_injective_of_not_mem_closure hψ hrg ht
  let ι₀L : L →+* R[X] := C.comp (ι₀.comp (algebraMap L K))
  have hL : ∀ (Φ : R →+* κ), (∀ c, Φ (ι₀ c) = algebraMap K κ c) → ∀ (s : κ) (c : L),
      Polynomial.eval₂RingHom Φ s (ι₀L c) = algebraMap L κ c := by
    intro Φ hΦ s c
    show Polynomial.eval₂ Φ s (C (ι₀ (algebraMap L K c))) = _
    rw [eval₂_C, hΦ, ← IsScalarTower.algebraMap_apply]
  let xt : (Fin (e + 1) × Fin N) ⊕ Fin (e + 1) → R[X] :=
    Sum.elim (fun q => (Fin.cons (C (ι₀ ⟨a q.2, haK q.2⟩)) (fun l => C (Y l q.2)) :
      Fin (e + 1) → R[X]) q.1)
      (Fin.cons (toAdditivePolynomial p Pt) (fun l => -toAdditivePolynomial p (Qt l)) : Fin (e + 1) → R[X])
  have e1 : ∀ (Φ : R →+* κ) (s : κ) (γ : Fin e → Fin N → κ), (∀ c, Φ (ι₀ c) = algebraMap K κ c) →
      (∀ l n, Φ (Y l n) = γ l n) →
      affinePoint (Fin.cons a γ : Fin (e + 1) → Fin N → κ)
        (Fin.cons (evalAdditive p (Pt.map Φ) s) (fun l => -evalAdditive p ((Qt l).map Φ) s) : Fin (e + 1) → κ) =
        fun z => Polynomial.eval₂RingHom Φ s (xt z) := by
    intro Φ s γ hΦ hγ
    funext z
    rcases z with ⟨j, n⟩ | j
    · cases j using Fin.cases with
      | zero => simp [affinePoint, xt, hΦ]
      | succ l => simp [affinePoint, xt, hγ]
    · cases j using Fin.cases with
      | zero => simp [affinePoint, xt, eval₂_toAdditivePolynomial]
      | succ l => simp [affinePoint, xt, eval₂_toAdditivePolynomial]
  have hU1 : ∀ (γ : Fin e → Fin N → κ), (∀ l, MvPolynomial.aeval (γ l) u ≠ 0) →
      ∀ j, MvPolynomial.aeval ((Fin.cons a γ : Fin (e + 1) → Fin N → κ) j) u ≠ 0 := by
    intro γ hγ j
    cases j using Fin.cases with
    | zero => simpa using hUa
    | succ l => simpa using hγ l
  have hw : thetaProduct h (Fin.cons a β : Fin (e + 1) → Fin N → κ)
      (Fin.cons (evalAdditive p (Pt.map ψ) t) (fun l => -evalAdditive p ((Qt l).map ψ) t) : Fin (e + 1) → κ) = 1 := by
    rw [thetaProduct_succ, Fin.cons_zero, Fin.tail_cons, Fin.tail_cons, Fin.cons_zero,
      show (fun l => -evalAdditive p ((Qt l).map ψ) t) = -(fun l => evalAdditive p ((Qt l).map ψ) t) from rfl,
      (isAdditive_thetaProduct_of_aeval_ne_zero hinf H hUβ).map_neg, ← hpar.2 t, mul_inv_cancel]
  have := H.spec (e + 1) (fun _ => 1) _ (Fin.cons a β' : Fin (e + 1) → Fin N → κ) _
    (Fin.cons (evalAdditive p (Pt.map ψ') t') (fun l => -evalAdditive p ((Qt l).map ψ') t') : Fin (e + 1) → κ)
    (hU1 β hUβ) (hU1 β' hUβ') (fun f hf => by
      rw [e1 ψ t β h0 hY] at hf
      rw [e1 ψ' t' β' h0' hY']
      exact aeval_eq_zero_of_injective_specialization Ψ Ψ' ι₀L hΨ (hL ψ h0 t) (hL ψ' h0' t') xt f hf) hw
  change thetaProduct h _ _ = 1 at this
  rw [thetaProduct_succ, Fin.cons_zero, Fin.tail_cons, Fin.tail_cons, Fin.cons_zero,
    show (fun l => -evalAdditive p ((Qt l).map ψ') t') = -(fun l => evalAdditive p ((Qt l).map ψ') t') from rfl,
    (isAdditive_thetaProduct_of_aeval_ne_zero hinf H hUβ').map_neg, mul_inv_eq_one] at this
  exact this

end AdditivePolynomialFamily
end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
