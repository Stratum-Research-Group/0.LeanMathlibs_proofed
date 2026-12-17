import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.LogChartRing
namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PBasisConstantCoefficient

open scoped BigOperators
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.BirationalAlgebra.LogCharts Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing

universe u

section
variable {K : Type u} [Field K] (p : ℕ) [hp : Fact p.Prime] [CharP K p]
variable {r c d : ℕ} (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K)

noncomputable def pBasisConstCoeff (hPB : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (logCoordinates e y W)) (f : K) : K :=
  Classical.choose (hPB f).exists 0

variable {p e y W}

theorem pBasisConstCoeff_eq_of_eq_sum (hPB : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (logCoordinates e y W)) {f : K}
    (cf : (Fin r ⊕ Fin c ⊕ Fin d → Fin p) → K)
    (h : f = ∑ I, (∏ i, logCoordinates e y W i ^ (I i : ℕ)) * cf I ^ p) : pBasisConstCoeff p e y W hPB f = cf 0 := by
  have := (hPB f).unique (Classical.choose_spec (hPB f).exists) h
  unfold pBasisConstCoeff; rw [this]

theorem pBasisConstCoeff_add (hPB : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (logCoordinates e y W)) (f g : K) :
    pBasisConstCoeff p e y W hPB (f + g) = pBasisConstCoeff p e y W hPB f + pBasisConstCoeff p e y W hPB g := by
  have hf := Classical.choose_spec (hPB f).exists
  have hg := Classical.choose_spec (hPB g).exists
  refine (pBasisConstCoeff_eq_of_eq_sum hPB (fun I => Classical.choose (hPB f).exists I + Classical.choose (hPB g).exists I) ?_).trans rfl
  conv_lhs => rw [hf, hg]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [add_pow_char, mul_add]

theorem pBasisConstCoeff_zero (hPB : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (logCoordinates e y W)) : pBasisConstCoeff p e y W hPB 0 = 0 := by
  have h := pBasisConstCoeff_add hPB 0 0
  rw [add_zero] at h
  exact left_eq_add.mp h |>.symm ▸ rfl

theorem pBasisConstCoeff_neg (hPB : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (logCoordinates e y W)) (f : K) :
    pBasisConstCoeff p e y W hPB (-f) = -pBasisConstCoeff p e y W hPB f := by
  have h := pBasisConstCoeff_add hPB f (-f)
  rw [add_neg_cancel, pBasisConstCoeff_zero] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem pBasisConstCoeff_pow_mul_prod (hPB : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (logCoordinates e y W)) (v : K) (γ : Fin r ⊕ Fin c ⊕ Fin d → Fin p) :
    pBasisConstCoeff p e y W hPB (v ^ p * ∏ i, logCoordinates e y W i ^ (γ i : ℕ)) = if γ = 0 then v else 0 := by
  classical
  rw [pBasisConstCoeff_eq_of_eq_sum hPB (fun I => if I = γ then v else 0)]
  · by_cases h : γ = 0
    · simp [h]
    · simp [h, Ne.symm h]
  · simp [ite_pow, zero_pow hp.out.ne_zero, mul_comm]

variable (p e y W)

noncomputable def generator (u : K) (a : Fin r → ℤ) (α : Fin c → ℕ) (β : Fin d → ℕ) : K :=
  u ^ p * laurentMonomial e a * (∏ j, y j ^ α j) * ∏ l, W l ^ β l

theorem emod_toNat_lt (a : ℤ) : (a % (p : ℤ)).toNat < p := by
  have h0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have h1 := Int.emod_nonneg a h0
  have h2 := Int.emod_lt_of_pos a (by exact_mod_cast hp.out.pos : (0 : ℤ) < p)
  omega

def exponentResidue (a : Fin r → ℤ) (α : Fin c → ℕ) (β : Fin d → ℕ) : Fin r ⊕ Fin c ⊕ Fin d → Fin p :=
  Sum.elim (fun i => ⟨(a i % (p : ℤ)).toNat, emod_toNat_lt p (a i)⟩)
    (Sum.elim (fun j => ⟨α j % p, Nat.mod_lt _ hp.out.pos⟩) (fun l => ⟨β l % p, Nat.mod_lt _ hp.out.pos⟩))

noncomputable def pthRootPart (u : K) (a : Fin r → ℤ) (α : Fin c → ℕ) (β : Fin d → ℕ) : K :=
  u * (∏ i, (e i : K) ^ (a i / (p : ℤ))) * (∏ j, y j ^ (α j / p)) * ∏ l, W l ^ (β l / p)

theorem laurentMonomial_eq_prod (a : Fin r → ℤ) : laurentMonomial e a = ∏ i, (e i : K) ^ a i := by
  simp [laurentMonomial, Units.coe_prod, Units.val_zpow_eq_zpow_val]

theorem generator_eq_pthRootPart_pow_mul (u : K) (a : Fin r → ℤ) (α : Fin c → ℕ) (β : Fin d → ℕ) :
    generator p e y W u a α β = pthRootPart p e y W u a α β ^ p * ∏ i, logCoordinates e y W i ^ (exponentResidue p a α β i : ℕ) := by
  have hE : laurentMonomial e a = (∏ i, (e i : K) ^ (a i / (p : ℤ))) ^ p * ∏ i, (e i : K) ^ (a i % (p : ℤ)).toNat := by
    rw [laurentMonomial_eq_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hne : (e i : K) ≠ 0 := (e i).ne_zero
    have h0 : (0 : ℤ) ≤ a i % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp.out.ne_zero)
    rw [← zpow_natCast, ← zpow_natCast, Int.toNat_of_nonneg h0, ← zpow_mul, ← zpow_add₀ hne]
    congr 1
    have := Int.emod_add_mul_ediv (a i) (p : ℤ)
    linarith
  have hY : ∀ {m : ℕ} (z : Fin m → K) (α : Fin m → ℕ),
      ∏ j, z j ^ α j = (∏ j, z j ^ (α j / p)) ^ p * ∏ j, z j ^ (α j % p) := by
    intro m z α
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← pow_mul, ← pow_add, Nat.div_add_mod']
  have hT : ∏ i, logCoordinates e y W i ^ (exponentResidue p a α β i : ℕ) =
      (∏ i, (e i : K) ^ (a i % (p : ℤ)).toNat) * ((∏ j, y j ^ (α j % p)) * ∏ l, W l ^ (β l % p)) := by
    simp [Fintype.prod_sum_type, logCoordinates, exponentResidue]
  rw [generator, pthRootPart, hE, hY y α, hY W β, hT]
  ring

end

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PBasisConstantCoefficient
