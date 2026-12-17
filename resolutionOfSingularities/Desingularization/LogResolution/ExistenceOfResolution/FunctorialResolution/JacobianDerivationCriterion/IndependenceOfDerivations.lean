import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.MaximalIdealMembership
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianDerivationCriterion.DerivationCombinations
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianDerivationCriterion.IndependenceOfDerivations
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

section

section

variable {R Oy : Type*} [CommRing R] [IsLocalRing R] [CommRing Oy] [IsDomain Oy] [IsLocalRing Oy]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianDerivationCriterion.derivations_independent_of_jacobian_minor (ev : R →+* Oy) [IsLocalHom ev] {n M c : ℕ} (D : R → (Fin n → Oy)) (w : Oy) (r : Fin M → Fin n → Oy)
    (hw : IsUnit w) (hL : ∀ a b, ev b = 0 → D (a * b) = ev a • D b)
    (hA : ∀ a b, ev a = 0 → ev b = 0 → D (a + b) = D a + D b) (Q : Ideal R)
    (hM : ∀ a, ev a = 0 → a ∈ maximalIdeal R ^ 2 ⊔ Q → ∀ i, D a i ∈ maximalIdeal Oy)
    (AA : Matrix (Fin M) (Fin n) R) (gx : Fin M → R) (τ : R) (N h : ℕ) (hN : h + 3 ≤ N)
    (hτ0 : ev τ ≠ 0) (hτm : ev τ ∈ maximalIdeal Oy) (hg0 : ∀ k, ev (gx k) = 0)
    (hgD : ∀ k i, D (gx k) i = ev τ ^ N * w * (ev (AA k i) + ev τ ^ (N - 1) * r k i))
    (f0 : Fin c → Fin M) (J : Fin c → Fin n) (hjac : τ ^ (h + 1) ∈ Ideal.span {(AA.submatrix f0 J).det})
    (e : Fin c → R)
    (he : ∀ i, τ ^ N * (AA.submatrix f0 J).det * e i = (AA.submatrix f0 J).adjugate.mulVec (fun a => gx (f0 a)) i) :
    (∀ i, e i ∈ maximalIdeal R) ∧
      ∀ s : Fin c → R, ∑ i, s i * e i ∈ maximalIdeal R ^ 2 ⊔ Q → ∀ i, s i ∈ maximalIdeal R := by
  obtain ⟨hev, hDE⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianDerivationCriterion.derivation_combination_of_jacobian_minor ev D w r hL hA AA gx τ N h hN hτ0 hτm hg0 hgD f0 J hjac e he
  refine ⟨fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.mem_maximalIdeal_of_map_mem ev (by rw [hev i]; exact Ideal.zero_mem _), fun s hs l => ?_⟩
  have hz := hM _ (by rw [map_sum]; exact Finset.sum_eq_zero fun i _ => by rw [map_mul, hev i, mul_zero]) hs (J l)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianDerivationCriterion.derivation_sum_smul ev D hL hA s e hev] at hz
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hz
  choose m hm hDm using fun i => hDE i l
  simp only [hDm] at hz
  have hsum : ∑ i, ev (s i) * (w * (1 : Matrix (Fin c) (Fin c) Oy) i l + m i) =
      ev (s l) * w + ∑ i, ev (s i) * m i := by
    rw [show (∑ i, ev (s i) * (w * (1 : Matrix (Fin c) (Fin c) Oy) i l + m i)) =
        ∑ i, ev (s i) * (w * (1 : Matrix (Fin c) (Fin c) Oy) i l) + ∑ i, ev (s i) * m i by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring]
    congr 1
    rw [Finset.sum_eq_single l (fun b _ hb => by rw [Matrix.one_apply_ne hb]; ring) (by simp)]
    rw [Matrix.one_apply_eq]
    ring
  rw [hsum] at hz
  have h3 : ∑ i, ev (s i) * m i ∈ maximalIdeal Oy :=
    Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hm i)
  have h2 : ev (s l) * w ∈ maximalIdeal Oy := by
    have := Ideal.sub_mem _ hz h3
    rwa [add_sub_cancel_right] at this
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.mem_maximalIdeal_of_map_mem ev ?_
  by_contra hc
  exact (notMem_maximalIdeal.2 ((notMem_maximalIdeal.1 hc).mul hw)) h2

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianDerivationCriterion.IndependenceOfDerivations
