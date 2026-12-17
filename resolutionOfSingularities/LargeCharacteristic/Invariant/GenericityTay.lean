import LargeCharacteristic.Taylor
import LargeCharacteristic.TaylorExistence
import Mathlib.RingTheory.MvPowerSeries.Evaluation
import Mathlib.RingTheory.MvPowerSeries.Substitution

noncomputable section

namespace LargeCharacteristic

open MvPowerSeries

section GenericityTay

variable {V ζ A : Type*} [Field A] [Finite ζ]

open MvPowerSeries.WithPiTopology

private def genericityEval (a : ζ → MvPowerSeries V A) (ha : ∀ z, constantCoeff (a z) = 0) :
    MvPowerSeries ζ (MvPowerSeries V A) →+* MvPowerSeries V A :=
  letI : UniformSpace A := ⊥
  haveI : DiscreteTopology A := ⟨rfl⟩
  MvPowerSeries.eval₂Hom (φ := RingHom.id (MvPowerSeries V A)) continuous_id
    (MvPowerSeries.hasSubst_of_constantCoeff_zero ha).hasEval

private theorem genericityEval_X (a : ζ → MvPowerSeries V A) (ha : ∀ z, constantCoeff (a z) = 0)
    (z : ζ) : genericityEval a ha (X z) = a z := by
  letI : UniformSpace A := ⊥
  haveI : DiscreteTopology A := ⟨rfl⟩
  show MvPowerSeries.eval₂Hom (φ := RingHom.id (MvPowerSeries V A)) continuous_id
    (MvPowerSeries.hasSubst_of_constantCoeff_zero ha).hasEval (X z) = a z
  rw [MvPowerSeries.coe_eval₂Hom, MvPowerSeries.eval₂_X]

private theorem genericityEval_C (a : ζ → MvPowerSeries V A) (ha : ∀ z, constantCoeff (a z) = 0)
    (c : MvPowerSeries V A) : genericityEval a ha (C c) = c := by
  letI : UniformSpace A := ⊥
  haveI : DiscreteTopology A := ⟨rfl⟩
  show MvPowerSeries.eval₂Hom (φ := RingHom.id (MvPowerSeries V A)) continuous_id
    (MvPowerSeries.hasSubst_of_constantCoeff_zero ha).hasEval (C c) = c
  rw [MvPowerSeries.coe_eval₂Hom, MvPowerSeries.eval₂_C]
  rfl

end GenericityTay

variable {p : ℕ}

theorem genericity_exists_isTayMap [Fact p.Prime] {k k' β ζ σ : Type*} [Field k] [Field k']
    [CharP k p] [Finite ζ] {b : β → k} (hb : IsPBasis p b) (j : k →+* k') (s : Set β)
    (hind : IsPIndependent p (fun i : {i // i ∉ s} => j (b i))) :
    ∃ θ : MvPowerSeries ζ k →+* MvPowerSeries (ζ ⊕ (s ⊕ σ)) k', IsTayMap p j b s θ := by
  obtain ⟨T, hT⟩ := exists_isTaylorMap hb s (fun i : s => (Sum.inr (Sum.inl i) : ζ ⊕ (s ⊕ σ)))
  let E := genericityEval (A := k') (fun z : ζ => (X (Sum.inl z) : MvPowerSeries (ζ ⊕ (s ⊕ σ)) k'))
    (fun z => constantCoeff_X _)
  refine ⟨E.comp (MvPowerSeries.map ((MvPowerSeries.map j).comp T)), hb, hind, fun z => ?_, T, hT,
    fun c => ?_⟩
  · simp only [RingHom.coe_comp, Function.comp_apply, MvPowerSeries.map_X]
    exact genericityEval_X _ _ z
  · simp only [RingHom.coe_comp, Function.comp_apply, MvPowerSeries.map_C]
    exact genericityEval_C _ _ _

theorem genericity_ringHom_ext [Fact p.Prime] {R A τ ι : Type*} [CommRing R] [CommRing A]
    [CharP A p] {b : ι → R} (hb : IsPGenerating p b) {φ ψ : R →+* MvPowerSeries τ A}
    (h0 : ∀ x, constantCoeff (φ x) = constantCoeff (ψ x)) (hbase : ∀ i, φ (b i) = ψ (b i)) :
    φ = ψ := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hC : Function.Injective (MvPowerSeries.C : A →+* MvPowerSeries τ A) := fun x y h => by
    simpa using congrArg MvPowerSeries.constantCoeff h
  have : CharP (MvPowerSeries τ A) p := charP_of_injective_ringHom hC p
  have hcomb : ∀ (χ : R →+* MvPowerSeries τ A) (a : (ι →₀ ℕ) →₀ R),
      χ (PBasis.combination p b a) = a.sum fun μ c => χ c ^ p * μ.prod fun i m => χ (b i) ^ m := by
    intro χ a
    unfold PBasis.combination PBasis.monomial
    simp [Finsupp.sum, Finsupp.prod, map_sum, map_prod, map_mul, map_pow]
  have key : ∀ n : ℕ, ∀ x, (n : ℕ∞) ≤ (φ x - ψ x).order := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [zero_add, Nat.cast_one, MvPowerSeries.one_le_order_iff_constCoeff_eq_zero]
        rw [map_sub, h0, sub_self]
      · obtain ⟨a, -, rfl⟩ := hb x
        have hdiff : φ (PBasis.combination p b a) - ψ (PBasis.combination p b a) =
            a.sum fun μ c => (φ c - ψ c) ^ p * μ.prod fun i m => φ (b i) ^ m := by
          rw [hcomb φ, hcomb ψ]
          simp only [hbase]
          rw [← Finsupp.sum_sub]
          apply Finsupp.sum_congr
          intro μ _
          rw [sub_pow_char, sub_mul]
        rw [hdiff]
        apply MvPowerSeries.le_order
        intro d hd
        rw [Finsupp.sum, map_sum]
        apply Finset.sum_eq_zero
        intro μ _
        apply MvPowerSeries.coeff_of_lt_order
        refine lt_of_lt_of_le hd ?_
        refine le_trans ?_ MvPowerSeries.le_order_mul
        refine le_trans ?_ le_self_add
        refine le_trans ?_ (MvPowerSeries.le_order_pow _)
        have h1 : ((n + 1 : ℕ) : ℕ∞) ≤ ((p * n : ℕ) : ℕ∞) := by
          exact_mod_cast (by nlinarith : n + 1 ≤ p * n)
        refine le_trans h1 ?_
        rw [Nat.cast_mul, ← nsmul_eq_mul]
        gcongr
        exact ih _
  ext1 x
  rw [← sub_eq_zero, ← MvPowerSeries.order_eq_top_iff, ENat.eq_top_iff_forall_ge]
  exact fun m => key m x

end LargeCharacteristic

end
