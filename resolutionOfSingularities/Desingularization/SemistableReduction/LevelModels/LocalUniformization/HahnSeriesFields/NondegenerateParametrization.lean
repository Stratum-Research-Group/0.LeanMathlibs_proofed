import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AdditiveEvaluation
open Set Polynomial Pointwise

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
namespace AdditivePolynomialFamily
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ConnectedSubgroup
universe u v w

variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] [IsAlgClosed κ]
  {p : ℕ} [hp : Fact p.Prime] [CharP κ p]
variable {G : Type w} [Group G] [MulDistribMulAction (κ ≃ₐ[L] κ) G] {N : ℕ}
variable {h : (Fin N → κ) → κ → G} {u : MvPolynomial (Fin N) L}

theorem exists_isPolynomialParametrization_leadingCoeff_det_ne_zero (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ) (H : IsEquivariantAdditiveFamily h u)
    {n : ℕ} (hF : HasBoundedSupport (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) G n) {e : ℕ}
    (he : ∀ β : Fin e → Fin N → κ, IsJointlyGeneric L ∅ β → (e : ℕ∞) ≤ genericDim (κ ≃ₐ[L] κ)
      (AlgebraicIndependent.matroid L κ) (imageClosure h β))
    (hL1 : ∀ (α : Fin N → κ) (β : Fin e → Fin N → κ),
      IsJointlyGeneric L ∅ (Fin.cons α β : Fin (e + 1) → Fin N → κ) → ∀ s, ∃ z, thetaProduct h β z = h α s)
    (k : Type u) [Field k] [Infinite k] [Algebra k L] {α β : Fin e → Fin N → κ}
    (hab : IsJointlyGeneric L ∅ (fun x : Fin e ⊕ Fin e => Sum.elim α β x)) :
    ∃ (a : Fin e → Fin N → k) (P' : Fin e → κ[X]) (Q' : Fin e → Fin e → κ[X]),
      (∀ l, MvPolynomial.aeval (fun n => algebraMap L κ (algebraMap k L (a l n))) u ≠ 0) ∧
      (∀ i, IsPolynomialParametrization p (h (α i)) (thetaProduct h fun l n => algebraMap L κ (algebraMap k L (a l n)))
        (P' i) (Q' i)) ∧
      (∀ i l, (Q' i l).natDegree ≤ (P' i).natDegree) ∧
      (Matrix.of fun i l => (Q' i l).coeff (P' i).natDegree).det ≠ 0 := by
  classical
  obtain ⟨P, Q, hPQ, hdeg, hdet⟩ := exists_isPolynomialParametrization_det_ne_zero hinf H hF he hL1 (p := p) hab
  set Sα := range fun x : Fin e × Fin N => α x.1 x.2
  set y : Fin e × Fin N → κ := fun x => β x.1 x.2
  set T := Sα ∪ range y
  have fSα : (AlgebraicIndependent.matroid L κ).IsRkFinite Sα := isRkFinite_range_uncurry α
  have fT : (AlgebraicIndependent.matroid L κ).IsRkFinite T := fSα.union (isRkFinite_range_of_finite y)
  set K := matroidClosureField L Sα
  have hy : AlgebraicIndependent K y := by
    have hr : range (fun x : (Fin e ⊕ Fin e) × Fin N => Sum.elim α β x.1 x.2) = Sα ∪ range y := by
      ext z; constructor
      · rintro ⟨⟨j | j, n⟩, rfl⟩
        · exact Or.inl ⟨(j, n), rfl⟩
        · exact Or.inr ⟨(j, n), rfl⟩
      · rintro (⟨⟨j, n⟩, rfl⟩ | ⟨⟨j, n⟩, rfl⟩)
        · exact ⟨(Sum.inl j, n), rfl⟩
        · exact ⟨(Sum.inr j, n), rfl⟩
    have := (isGenericOver_and_of_range_eq_union isRkFinite_empty hr (by simp [Fintype.card_prod, Fintype.card_sum]; ring) hab).2
    rw [empty_union] at this
    exact this.algebraicIndependent fSα
  have hUα : ∀ i, MvPolynomial.aeval (α i) u ≠ 0 := fun i => hab.aeval_ne_zero H isRkFinite_empty (Sum.inl i)
  have hUβ : ∀ l, MvPolynomial.aeval (β l) u ≠ 0 := fun l => hab.aeval_ne_zero H isRkFinite_empty (Sum.inr l)
  have hTα : ∀ i, range (α i) ∪ range (fun x : Fin e × Fin N => β x.1 x.2) ⊆ T := fun i =>
    union_subset_union_left _ (by rintro _ ⟨n, rfl⟩; exact ⟨(i, n), rfl⟩)
  have hPF : ∀ i k, (P i).coeff k ∈ stabilizerInvariantField L T := fun i k => stabilizerInvariantField_mono (hTα i) ((hPQ i).2.1 k)
  have hQF : ∀ i l k, (Q i l).coeff k ∈ stabilizerInvariantField L T := fun i l k => stabilizerInvariantField_mono (hTα i) ((hPQ i).2.2 l k)
  set D := Finset.univ.sup fun i => (P i).natDegree
  have hD : ∀ i, (P i).natDegree ≤ D := fun i =>
    Finset.le_sup (f := fun i => (P i).natDegree) (Finset.mem_univ i)
  set A := Matrix.of fun i l => (Q i l).coeff (P i).natDegree
  let I := (Fin e × Fin (D + 1)) ⊕ (Fin e × Fin e × Fin (D + 1)) ⊕ Fin e ⊕ Unit ⊕ Fin e
  let x : I → κ := Sum.elim (fun q => (P q.1).coeff q.2)
    (Sum.elim (fun q => (Q q.1 q.2.1).coeff q.2.2)
      (Sum.elim (fun i => ((P i).leadingCoeff)⁻¹)
        (Sum.elim (fun _ => A.det⁻¹) (fun l => (MvPolynomial.aeval (β l) u)⁻¹))))
  have hxF : ∀ c, x c ∈ stabilizerInvariantField L T := by
    rintro (⟨i, k⟩ | ⟨i, l, k⟩ | i | ⟨⟩ | l)
    · exact hPF i k
    · exact hQF i l k
    · exact inv_mem (hPF i _)
    · exact inv_mem (det_mem_stabilizerInvariantField A fun i l => hQF i l _)
    · exact inv_mem (aeval_mem_stabilizerInvariantField (by rintro _ ⟨n, rfl⟩; exact Or.inr ⟨(l, n), rfl⟩) u)
  have hadj : ∀ z, z ∈ IntermediateField.adjoin L T → z ∈ IntermediateField.adjoin K (range y) := by
    have : IntermediateField.adjoin L T ≤
        (IntermediateField.adjoin K (range y)).restrictScalars L := by
      rw [IntermediateField.adjoin_le_iff]
      rintro z (hz | hz)
      · exact IntermediateField.algebraMap_mem _ (⟨z, mem_matroidClosureField_iff.2 (subset_closure_of_subset rfl subset_rfl hz)⟩ : K)
      · exact IntermediateField.subset_adjoin K _ hz
    exact fun z hz => this hz
  have hx : ∀ c, ∃ j, x c ^ p ^ j ∈ IntermediateField.adjoin K (range y) := fun c => by
    obtain ⟨j, hj⟩ := (mem_stabilizerInvariantField_iff_pow_mem_adjoin p).1 (hxF c)
    exact ⟨j, hadj _ hj⟩
  let ιk : k →+* K := (algebraMap L K).comp (algebraMap k L)
  have hk₀ : (range ιk).Infinite := Set.infinite_range_of_injective ιk.injective
  obtain ⟨R, _, ψ, ψ', ι₀, y', hψ, h0, h0', hy'k, hY, hX, hrg⟩ :=
    exists_specialization_ringHom p (range ιk) hk₀ y hy x hx
  choose a ha using hy'k
  choose Y hY1 hY2 using hY
  choose rx hrx using hX
  refine ⟨fun l n => a (l, n), ?_⟩
  set β'' : Fin e → Fin N → κ := fun l n => algebraMap L κ (algebraMap k L (a (l, n)))
  have hβ'' : ∀ l n, algebraMap K κ (y' (l, n)) = β'' l n := by
    intro l n
    rw [← ha (l, n), RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]
  have hrgT : ∀ r, ψ r ∈ (AlgebraicIndependent.matroid L κ).closure T := by
    intro r
    obtain ⟨j, hj⟩ := hrg r
    exact mem_closure_of_pow_mem (pow_pos hp.out.pos j) (mem_closure_of_mem_adjoin subset_union_left subset_union_right hj)
  have hcP : ∀ i k, ∃ r, ψ r = (P i).coeff k := by
    intro i k
    by_cases hk : k ≤ D
    · exact ⟨rx (Sum.inl (i, ⟨k, Nat.lt_succ_of_le hk⟩)), hrx _⟩
    · exact ⟨0, by rw [map_zero, coeff_eq_zero_of_natDegree_lt (by have := hD i; omega)]⟩
  have hcQ : ∀ i l k, ∃ r, ψ r = (Q i l).coeff k := by
    intro i l k
    by_cases hk : k ≤ D
    · exact ⟨rx (Sum.inr (Sum.inl (i, l, ⟨k, Nat.lt_succ_of_le hk⟩))), hrx _⟩
    · exact ⟨0, by
        rw [map_zero, coeff_eq_zero_of_natDegree_lt (by have := hD i; have := hdeg i l; omega)]⟩
  choose Pt hPt using fun i => exists_polynomial_map_eq_of_coeff_mem_range ψ (P i) (hcP i)
  choose Qt hQt using fun i l => exists_polynomial_map_eq_of_coeff_mem_range ψ (Q i l) (hcQ i l)
  have ndPt : ∀ i, (Pt i).natDegree = (P i).natDegree := fun i => by
    rw [← hPt i, natDegree_map_eq_of_injective hψ]
  have ndQt : ∀ i l, (Qt i l).natDegree = (Q i l).natDegree := fun i l => by
    rw [← hQt i l, natDegree_map_eq_of_injective hψ]
  have lcP : ∀ i, ψ' (Pt i).leadingCoeff ≠ 0 := by
    intro i
    have e1 : ψ (Pt i).leadingCoeff = (P i).leadingCoeff := by
      rw [← leadingCoeff_map_of_injective hψ, hPt i]
    refine map_ne_zero_of_inv_mem_range hψ (r := rx (Sum.inr (Sum.inr (Sum.inl i)))) ?_ ?_
    · rw [e1]; exact leadingCoeff_ne_zero.2 (hPQ i).1.1
    · rw [hrx, e1]; rfl
  set P' : Fin e → κ[X] := fun i => (Pt i).map ψ'
  set Q' : Fin e → Fin e → κ[X] := fun i l => (Qt i l).map ψ'
  have ndP' : ∀ i, (P' i).natDegree = (P i).natDegree := fun i => by
    rw [natDegree_map_of_leadingCoeff_ne_zero ψ' (lcP i), ndPt]
  have P'0 : ∀ i, P' i ≠ 0 := fun i => leadingCoeff_ne_zero.1 (by
    rw [leadingCoeff_map_of_leadingCoeff_ne_zero ψ' (lcP i)]; exact lcP i)
  have hdeg' : ∀ i l, (Q' i l).natDegree ≤ (P' i).natDegree := fun i l =>
    natDegree_map_le.trans (by rw [ndQt, ndP']; exact hdeg i l)
  set At := Matrix.of fun i l => (Qt i l).coeff (Pt i).natDegree
  have hAt : ψ.mapMatrix At = A := by
    ext i l
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, At, A]
    rw [ndPt, ← coeff_map, hQt i l]
  have hdetAt : ψ At.det = A.det := by rw [RingHom.map_det, hAt]
  have hdet' : ψ' At.det ≠ 0 :=
    map_ne_zero_of_inv_mem_range hψ (r := rx (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))
      (by rw [hdetAt]; exact hdet) (by rw [hrx, hdetAt]; rfl)
  have hA' : (Matrix.of fun i l => (Q' i l).coeff (P' i).natDegree) = ψ'.mapMatrix At := by
    ext i l
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, At, Q']
    rw [ndP', ← ndPt, coeff_map]
  have ev : ∀ (Φ : R →+* κ), (∀ c, Φ (ι₀ c) = algebraMap K κ c) → ∀ (z : Fin N → R),
      Φ (MvPolynomial.eval₂ (ι₀.comp (algebraMap L K)) z u) =
        MvPolynomial.aeval (fun i => Φ (z i)) u := by
    intro Φ hΦ z
    rw [MvPolynomial.eval₂_comp_left, MvPolynomial.aeval_def]
    congr 1
    exact RingHom.ext fun c => by
      simp only [RingHom.comp_apply, hΦ, ← IsScalarTower.algebraMap_apply]
  have hU'' : ∀ l, MvPolynomial.aeval (fun n => β'' l n) u ≠ 0 := by
    intro l
    have e1 := ev ψ h0 (fun n => Y (l, n))
    have e2 := ev ψ' h0' (fun n => Y (l, n))
    simp only [hY1, hY2, hβ''] at e1 e2
    rw [← e2]
    refine map_ne_zero_of_inv_mem_range hψ (r := rx (Sum.inr (Sum.inr (Sum.inr (Sum.inr l))))) ?_ ?_
    · rw [e1]; exact hUβ l
    · rw [hrx, e1]; rfl
  have hαK : ∀ i n, α i n ∈ K := fun i n => mem_matroidClosureField_iff.2 (subset_closure_of_subset rfl subset_rfl ⟨(i, n), rfl⟩)
  refine ⟨P', Q', hU'', fun i => ⟨P'0 i, fun t' => ?_⟩, hdeg', by rw [hA', ← RingHom.map_det]; exact hdet'⟩
  have hpar : IsPolynomialParametrization p (h (α i)) (thetaProduct h β) ((Pt i).map ψ) fun l => (Qt i l).map ψ := by
    have : (fun l => (Qt i l).map ψ) = Q i := funext (hQt i)
    rw [hPt i, this]; exact (hPQ i).1
  exact apply_evalAdditive_map_eq_thetaProduct hinf H hψ h0 h0' fT hrgT (hαK i) (β := β) (β' := β'')
    (Y := fun l n => Y (l, n)) (fun l n => hY1 (l, n)) (fun l n => (hY2 (l, n)).trans (hβ'' l n))
    (hUα i) hUβ hU'' hpar t'

end AdditivePolynomialFamily
end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
