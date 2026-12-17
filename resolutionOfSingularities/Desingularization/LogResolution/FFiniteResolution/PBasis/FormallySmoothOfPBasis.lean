import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisLiftUniqueness
open Finset

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

universe u

variable (p : ℕ) [hp : Fact p.Prime]

theorem formallySmoothOfPBasis : FormallySmoothOfPBasis.{u} p := by
  intro K _ _ _ ι _ _ t ht
  refine Algebra.FormallySmooth.of_comp_surjective ?_
  intro B _ _ I hI f
  by_cases hB : Subsingleton B
  · let z : K →ₐ[ZMod p] B :=
      { toFun := fun _ => 0
        map_one' := Subsingleton.elim _ _
        map_mul' := fun _ _ => Subsingleton.elim _ _
        map_zero' := rfl
        map_add' := fun _ _ => Subsingleton.elim _ _
        commutes' := fun _ => Subsingleton.elim _ _ }
    refine ⟨z, ?_⟩
    ext x
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (f x)
    rw [← hy, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
    exact congrArg _ (Subsingleton.elim _ _)
  · rw [not_subsingleton_iff_nontrivial] at hB
    have : CharP B p := charP_of_injective_algebraMap (algebraMap (ZMod p) B).injective p
    have hv : ∀ i, ∃ b, Ideal.Quotient.mk I b = f (t i) := fun i => Ideal.Quotient.mk_surjective _
    choose v hv using hv
    obtain ⟨φ, ⟨hφ, -⟩, -⟩ := pBasisLiftUniqueOfNilpotent p K B t ht I 2 hI (f : K →+* B ⧸ I) v hv
    refine ⟨{ φ with commutes' := fun r => ?_ }, ?_⟩
    · exact RingHom.congr_fun (Subsingleton.elim (φ.comp (algebraMap (ZMod p) K)) (algebraMap (ZMod p) B)) r
    · ext x
      exact RingHom.congr_fun hφ x

def RingHomEqOfUltrametricNormCloseOnPBasis : Prop :=
  ∀ (K C : Type u) [CommRing K] [CharP K p] [CommRing C] [CharP C p] {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : ι → K), IsPBasis p t → ∀ (N : C → NNReal),
      (∀ x y, N (x + y) ≤ max (N x) (N y)) → (∀ x y, N (x * y) ≤ N x * N y) → (∀ x, N (x ^ p) ≤ N x ^ p) →
      (∀ x, N x = 0 → x = 0) → ∀ (φ ψ : K →+* C) (ρ : NNReal), ρ < 1 →
      (∀ g, N (φ g) ≤ 1) → (∀ g, N (ψ g) ≤ 1) → (∀ g, N (φ g - ψ g) ≤ ρ) → (∀ i, φ (t i) = ψ (t i)) → φ = ψ

omit hp in
theorem finset_sum_le_of_forall_le_of_map_add_le_max {C α : Type*} [AddCommMonoid C] (N : C → NNReal) (hN : ∀ x y, N (x + y) ≤ max (N x) (N y))
    {s : Finset α} (hs : s.Nonempty) (f : α → C) (c : NNReal) (hf : ∀ a ∈ s, N (f a) ≤ c) : N (∑ a ∈ s, f a) ≤ c := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (by simp)
  | cons a s ha hs ih =>
    rw [Finset.sum_cons]
    exact (hN _ _).trans (max_le (hf a (by simp)) (ih fun b hb => hf b (by simp [hb])))

theorem ringHomEqOfUltrametricNormCloseOnPBasis : RingHomEqOfUltrametricNormCloseOnPBasis.{u} p := by
  intro K C _ _ _ _ ι _ _ t ht N hadd hmul hpow h0 φ ψ ρ hρ hφ hψ hd h1
  have hne : (univ : Finset (ι → Fin p)).Nonempty :=
    ⟨fun _ => ⟨0, hp.out.pos⟩, mem_univ _⟩
  have key : ∀ k g, N (φ g - ψ g) ≤ ρ ^ (p ^ k) := by
    intro k; induction k with
    | zero => intro g; simpa using hd g
    | succ k ih =>
      intro g
      rw [eq_sum_pMonomial_mul_components_pow ht g]
      simp only [map_sum, map_mul, map_pow, map_pMonomial]
      rw [show ψ ∘ t = φ ∘ t from funext fun i => (h1 i).symm, ← sum_sub_distrib]
      refine finset_sum_le_of_forall_le_of_map_add_le_max N hadd hne _ _ fun I _ => ?_
      rw [← mul_sub, ← sub_pow_char]
      calc N (pMonomial p (φ ∘ t) I * (φ (components ht g I) - ψ (components ht g I)) ^ p)
          ≤ N (pMonomial p (φ ∘ t) I) * N ((φ (components ht g I) - ψ (components ht g I)) ^ p) := hmul _ _
        _ ≤ 1 * (ρ ^ p ^ k) ^ p := by
            refine mul_le_mul' ?_ ((hpow _).trans (pow_le_pow_left₀ zero_le (ih _) p))
            rw [← map_pMonomial]; exact hφ _
        _ = ρ ^ p ^ (k+1) := by rw [one_mul, ← pow_mul, pow_succ]
  refine RingHom.ext fun g => ?_
  rw [← sub_eq_zero]
  refine h0 _ ?_
  by_contra hne'
  obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one (pos_iff_ne_zero.mpr hne') hρ
  have h2 : ρ ^ p ^ n ≤ ρ ^ n :=
    pow_le_pow_of_le_one zero_le hρ.le (Nat.lt_pow_self hp.out.one_lt).le
  exact absurd ((key n g).trans h2) (not_le.mpr hn)

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents
