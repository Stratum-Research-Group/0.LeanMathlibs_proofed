import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.PBasisConstantCoeff
namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.MonomialGenerators

open scoped BigOperators
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.BirationalAlgebra.LogCharts Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PBasisConstantCoefficient

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K] (p : ℕ) [hp : Fact p.Prime] [CharP K p]
variable {r c d : ℕ} (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K)

def monomialGenerators (Q : AddSubmonoid (Fin r → ℤ)) (a : Fin r → ℤ) (n : ℕ) : Set K :=
  {m | ∃ b, p ^ n • b + a ∈ Q ∧ m = laurentMonomial e b}

def generatorSet (R : Subalgebra k K) (Q : AddSubmonoid (Fin r → ℤ)) : Set K :=
  {x | ∃ u ∈ R, ∃ a' ∈ Q, ∃ α β, x = generator p e y W u a' α β}

variable {p e y W}

theorem laurentMonomial_add (a b : Fin r → ℤ) : laurentMonomial e (a + b) = laurentMonomial e a * laurentMonomial e b := by
  simp only [laurentMonomial_eq_prod, Pi.add_apply]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_add₀ (e i).ne_zero _ _

theorem mul_mem_spanIn {R : Subalgebra k K} {S : Set K} {x m : K} (hx : x ∈ R) (hm : m ∈ S) :
    x * m ∈ Desingularization.LogRegularModels.spanIn R S :=
  Submodule.smul_mem (Submodule.span R S) (⟨x, hx⟩ : R) (Submodule.subset_span hm)

theorem pBasisConstCoeff_generator_mul_mem_spanIn (hPB : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (logCoordinates e y W)) (R : Subalgebra k K)
    (Q : AddSubmonoid (Fin r → ℤ)) (a : Fin r → ℤ) (n : ℕ) (hy : ∀ j, y j ∈ R) (hW : ∀ l, W l ∈ R)
    (u : K) (hu : u ∈ R) (a' : Fin r → ℤ) (ha' : a' ∈ Q) (α : Fin c → ℕ) (β : Fin d → ℕ) (b : Fin r → ℤ)
    (hb : p ^ n • b + a ∈ Q) :
    pBasisConstCoeff p e y W hPB (generator p e y W u a' α β * laurentMonomial e b) ∈ Desingularization.LogRegularModels.spanIn R (monomialGenerators p e Q a (n + 1)) := by
  classical
  have h1 : generator p e y W u a' α β * laurentMonomial e b = generator p e y W u (a' + b) α β := by
    simp only [generator, laurentMonomial_add]; ring
  rw [h1, generator_eq_pthRootPart_pow_mul, pBasisConstCoeff_pow_mul_prod]
  split_ifs with hγ
  · have hdiv : ∀ i, a' i + b i = p * ((a' i + b i) / p) := fun i => by
      have h1 := congrArg Fin.val (congrFun hγ (Sum.inl i))
      simp only [exponentResidue, Sum.elim_inl, Pi.add_apply, Pi.zero_apply] at h1
      have h0 : (0 : ℤ) ≤ (a' i + b i) % p := Int.emod_nonneg _ (by exact_mod_cast hp.out.ne_zero)
      have h2 : (a' i + b i) % p = 0 := by
        have h3 : ((0 : Fin p) : ℕ) = 0 := rfl
        omega
      have := Int.emod_add_mul_ediv (a' i + b i) p
      linarith
    have hv : pthRootPart p e y W u (a' + b) α β =
        (u * (∏ j, y j ^ (α j / p)) * ∏ l, W l ^ (β l / p)) * laurentMonomial e (fun i => (a' i + b i) / p) := by
      rw [pthRootPart, laurentMonomial_eq_prod]; simp only [Pi.add_apply]; ring
    rw [hv]
    refine mul_mem_spanIn ?_ ⟨fun i => (a' i + b i) / p, ?_, rfl⟩
    · exact R.mul_mem (R.mul_mem hu (Subalgebra.prod_mem _ fun j _ => R.pow_mem (hy j) _))
        (Subalgebra.prod_mem _ fun l _ => R.pow_mem (hW l) _)
    · have heq : p ^ (n + 1) • (fun i => (a' i + b i) / (p : ℤ)) + a = p ^ n • a' + (p ^ n • b + a) := by
        funext i
        simp only [Pi.add_apply, Pi.smul_apply]
        simp only [nsmul_eq_mul]
        have h := hdiv i
        push_cast
        rw [pow_succ]
        linear_combination (-(p : ℤ) ^ n) * h
      rw [heq]
      exact Q.add_mem (Q.nsmul_mem ha' _) hb
  · exact Submodule.zero_mem _

theorem pBasisConstCoeff_mul_mem_spanIn_of_mem_closure (hPB : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (logCoordinates e y W)) (R : Subalgebra k K)
    (Q : AddSubmonoid (Fin r → ℤ)) (a : Fin r → ℤ) (n : ℕ) (hy : ∀ j, y j ∈ R) (hW : ∀ l, W l ∈ R)
    (s : K) (hs : s ∈ AddSubgroup.closure (generatorSet p e y W R Q)) (b : Fin r → ℤ) (hb : p ^ n • b + a ∈ Q) :
    pBasisConstCoeff p e y W hPB (s * laurentMonomial e b) ∈ Desingularization.LogRegularModels.spanIn R (monomialGenerators p e Q a (n + 1)) := by
  induction hs using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨u, hu, a', ha', α, β, rfl⟩ := hx
    exact pBasisConstCoeff_generator_mul_mem_spanIn hPB R Q a n hy hW u hu a' ha' α β b hb
  | zero => rw [zero_mul, pBasisConstCoeff_zero]; exact Submodule.zero_mem _
  | add x z _ _ hx hz => rw [add_mul, pBasisConstCoeff_add]; exact Submodule.add_mem _ hx hz
  | neg x _ hx => rw [neg_mul, pBasisConstCoeff_neg]; exact Submodule.neg_mem _ hx

theorem pBasisConstCoeff_pow (hPB : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (logCoordinates e y W)) (x : K) : pBasisConstCoeff p e y W hPB (x ^ p) = x := by
  have h := pBasisConstCoeff_pow_mul_prod hPB x 0
  simpa using h

theorem mem_spanIn_succ_of_pow_mem_spanIn (hPB : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (logCoordinates e y W)) (R : Subalgebra k K)
    (Q : AddSubmonoid (Fin r → ℤ)) (a : Fin r → ℤ) (n : ℕ) (hy : ∀ j, y j ∈ R) (hW : ∀ l, W l ∈ R)
    (hG : (R : Set K) ⊆ AddSubgroup.closure (generatorSet p e y W R Q)) (x : K)
    (hx : x ^ p ∈ Desingularization.LogRegularModels.spanIn R (monomialGenerators p e Q a n)) : x ∈ Desingularization.LogRegularModels.spanIn R (monomialGenerators p e Q a (n + 1)) := by
  have P : ∀ z ∈ Submodule.span R (monomialGenerators p e Q a n), ∀ s ∈ R,
      pBasisConstCoeff p e y W hPB (s * z) ∈ Desingularization.LogRegularModels.spanIn R (monomialGenerators p e Q a (n + 1)) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem m hm =>
      intro s hs
      obtain ⟨b, hb, rfl⟩ := hm
      exact pBasisConstCoeff_mul_mem_spanIn_of_mem_closure hPB R Q a n hy hW s (hG hs) b hb
    | zero => intro s _; rw [mul_zero, pBasisConstCoeff_zero]; exact Submodule.zero_mem _
    | add z w _ _ hz hw => intro s hs; rw [mul_add, pBasisConstCoeff_add]; exact Submodule.add_mem _ (hz s hs) (hw s hs)
    | smul t z _ hz =>
      intro s hs
      rw [Subalgebra.smul_def, smul_eq_mul, ← mul_assoc]
      exact hz _ (R.mul_mem hs t.2)
  have := P _ hx 1 R.one_mem
  rwa [one_mul, pBasisConstCoeff_pow] at this

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.MonomialGenerators
