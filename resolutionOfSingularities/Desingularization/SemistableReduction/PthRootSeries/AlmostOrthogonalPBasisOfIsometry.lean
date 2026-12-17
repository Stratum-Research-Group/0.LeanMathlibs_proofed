import Desingularization.SemistableReduction.PthRootSeries.BoundedSeriesFieldOfAmalgamation
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.BoundedFractionRing
open Desingularization.NonarchimedeanAnalysis (HasBoundedCoeffs supNorm IsOrthonormalPBasis)
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {F S : Type u} [Field F] [NormedField S] [IsUltrametricDist S] {p : ℕ} [hp : Fact p.Prime]
  [CharP S p] {σ τ : Type} [Fintype σ] [DecidableEq σ] [DecidableEq τ]

lemma supported_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries τ S) {n : ℕ}
    (h : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast n (f i)) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro J _; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast.add (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

instance instCharPMvPowerSeries : CharP (MvPowerSeries τ S) p :=
  charP_of_injective_ringHom (f := (C : S →+* MvPowerSeries τ S)) MvPowerSeries.C_injective p

theorem ringHom_ext_of_constantCoeff_of_pBasis (u : σ → F)
    (hspan : ∀ x : F, ∃ a : (σ → Fin p) → F, x = ∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p)
    (T1 T2 : F →+* MvPowerSeries τ S) (hc : ∀ x, constantCoeff (T1 x) = constantCoeff (T2 x))
    (hu : ∀ m, T1 (u m) = T2 (u m)) : T1 = T2 := by
  have key : ∀ N x, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (p ^ N) (T1 x - T2 x) := by
    intro N
    induction N with
    | zero =>
      intro x J hJ
      have hJ0 : J = 0 := by
        rw [pow_zero] at hJ
        exact (Finsupp.degree_eq_zero_iff J).1 (by omega)
      subst hJ0
      rw [map_sub, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hc, sub_self]
    | succ N ih =>
      intro x
      obtain ⟨a, ha⟩ := hspan x
      rw [ha]
      have hm : ∀ I : σ → Fin p, T1 (∏ m, u m ^ (I m : ℕ)) = T2 (∏ m, u m ^ (I m : ℕ)) := fun I => by
        simp only [map_prod, map_pow, hu]
      have : T1 (∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p) - T2 (∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p) =
          ∑ I, T2 (∏ m, u m ^ (I m : ℕ)) * (T1 (a I) - T2 (a I)) ^ p := by
        rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [map_mul, map_mul, hm, map_pow, map_pow, sub_pow_char, mul_sub]
      rw [this]
      refine supported_sum _ _ fun I _ => ?_
      have h2 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast.pow (ih (a I)) p
      rw [← pow_succ] at h2
      exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast.mul_left h2 _
  apply RingHom.ext
  intro x
  rw [← sub_eq_zero]
  ext J
  rw [map_zero]
  apply key (J.degree + 1) x J
  calc J.degree < J.degree + 1 := Nat.lt_succ_self _
    _ ≤ p ^ (J.degree + 1) := (Nat.lt_pow_self hp.out.one_lt).le
end

section
variable {p : ℕ} {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

theorem isAlmostOrthogonalPBasis_reindex {E : Type u} [NormedField E] (e : τ ≃ σ) {u : σ → E} (h : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) :
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun t => u (e t)) := by
  let A : (τ → Fin p) ≃ (σ → Fin p) := Equiv.arrowCongr e (Equiv.refl _)
  have hA : ∀ I : τ → Fin p, ∀ s, A I s = I (e.symm s) := fun I s => rfl
  have hmon : ∀ I : τ → Fin p, (∏ t, u (e t) ^ (I t : ℕ)) = ∏ s, u s ^ (A I s : ℕ) := fun I => by
    refine Fintype.prod_equiv e _ _ fun t => ?_
    rw [hA, e.symm_apply_apply]
  have hsum : ∀ b : (σ → Fin p) → E, ∑ I : τ → Fin p, (∏ t, u (e t) ^ (I t : ℕ)) * b (A I) ^ p =
      ∑ J : σ → Fin p, (∏ s, u s ^ (J s : ℕ)) * b J ^ p := fun b => by
    refine Fintype.sum_equiv A _ _ fun I => ?_
    rw [hmon]
  refine ⟨fun x => ?_, fun a J => ⟨?_, fun t => (h.2 (fun _ => 0) (A J)).2 (e t)⟩⟩
  · obtain ⟨a, ha⟩ := h.1 x
    exact ⟨fun I => a (A I), by rw [hsum, ha]⟩
  · have e1 : a = fun I => (fun K => a (A.symm K)) (A I) := by
      funext I; simp
    rw [e1, hsum]
    simpa using (h.2 (fun K => a (A.symm K)) (A J)).1
end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.BoundedFractionRing
