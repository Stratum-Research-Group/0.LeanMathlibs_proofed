import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.HomogeneityConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.GradedIntegralClosure
open Polynomial LaurentPolynomial

universe u

section

section

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.coeff_mul_T (g : S[T;T⁻¹]) (n m : ℤ) : (g * T n).coeff m = g.coeff (m - n) := by
  rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_mul_single_apply, mul_one, sub_eq_add_neg]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.coeff_toLaurent_nat (f : S[X]) (k : ℕ) : (toLaurent f).coeff (k : ℤ) = f.coeff k := by
  rw [coeff_toLaurent, ← toFinsupp_apply]
  exact Finsupp.mapDomain_apply_of_injective (Nat.castEmbedding (R := ℤ)).injective _ k

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.coeff_toLaurent_neg (f : S[X]) (m : ℤ) (hm : m < 0) : (toLaurent f).coeff m = 0 := by
  rw [coeff_toLaurent]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨k, rfl⟩
  have : (0 : ℤ) ≤ (Nat.castEmbedding (R := ℤ)) k := by simp
  omega

end

section

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

attribute [local instance] Polynomial.algebra

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.isIntegral_coeff_of_rel (f : S[T;T⁻¹]) (d : ℕ) (c : Fin d → S[T;T⁻¹])
    (hc : ∀ j m, (c j).coeff m ∈ Set.range (algebraMap R S))
    (hrel : f ^ d + ∑ j : Fin d, c j * f ^ (j : ℕ) = 0) (m : ℤ) : IsIntegral R (f.coeff m) := by
  classical
  obtain ⟨nf, F, hF⟩ := exists_T_pow f
  choose nc E hE using fun j => exists_T_pow (c j)
  set M : ℕ := nf + ∑ j, nc j with hM
  have hnc : ∀ j, nc j ≤ M := fun j => by
    have := Finset.single_le_sum (f := nc) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  set Y : S[X] := F * X ^ (M - nf) with hYdef
  have hY : toLaurent Y = f * T (M : ℤ) := by
    rw [hYdef, map_mul, toLaurent_X_pow, hF, mul_T_assoc]
    congr 2
    push_cast [show nf ≤ M by omega]
    ring
  have hdj : ∀ j : Fin d, nc j ≤ (d - (j : ℕ)) * M := fun j => by
    have h1 : 1 ≤ d - (j : ℕ) := by omega
    calc nc j ≤ M := hnc j
      _ = 1 * M := (one_mul M).symm
      _ ≤ (d - (j : ℕ)) * M := Nat.mul_le_mul_right _ h1
  set E' : Fin d → S[X] := fun j => E j * X ^ ((d - (j : ℕ)) * M - nc j) with hE'def
  have hE' : ∀ j : Fin d, toLaurent (E' j) = c j * T (((d - (j : ℕ) : ℕ) : ℤ) * M) := fun j => by
    rw [hE'def]
    dsimp only
    rw [map_mul, toLaurent_X_pow, hE, mul_T_assoc]
    congr 2
    push_cast [hdj j]
    ring
  have hrelY : Y ^ d + ∑ j : Fin d, E' j * Y ^ (j : ℕ) = 0 := by
    apply Polynomial.toLaurent_injective
    rw [map_zero, map_add, map_pow, map_sum, hY]
    have hterm : ∀ j : Fin d, toLaurent (E' j * Y ^ (j : ℕ)) = c j * f ^ (j : ℕ) * T ((d : ℤ) * M) := by
      intro j
      rw [map_mul, map_pow, hE', hY, mul_pow, T_pow]
      have e : ((d - (j : ℕ) : ℕ) : ℤ) * M + ((j : ℕ) : ℤ) * M = (d : ℤ) * M := by
        rw [Nat.cast_sub j.2.le]; ring
      rw [← e, T_add]
      ring
    simp_rw [hterm]
    rw [mul_pow, T_pow, ← Finset.sum_mul]
    have e2 : ((d : ℕ) : ℤ) * (M : ℤ) = (d : ℤ) * M := rfl
    rw [e2, ← add_mul, hrel, zero_mul]
  have hlift : ∀ j : Fin d, ∃ q : R[X], q.map (algebraMap R S) = E' j := fun j => by
    have : E' j ∈ Polynomial.lifts (algebraMap R S) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro k
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.coeff_toLaurent_nat, hE', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.coeff_mul_T]
      exact hc j _
    exact (Polynomial.mem_lifts _).1 this
  choose E'' hE'' using hlift
  have hYint : IsIntegral R[X] Y := by
    refine ⟨X ^ d + ∑ j : Fin d, Polynomial.C (E'' j) * X ^ (j : ℕ),
      Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _), ?_⟩
    rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    have : ∀ j, algebraMap R[X] S[X] (E'' j) = E' j := fun j => hE'' j
    simp only [this]
    exact hrelY
  have hcoef : ∀ k : ℕ, IsIntegral R (Y.coeff k) := fun k => hYint.coeff k
  have hfm : f.coeff m = (toLaurent Y).coeff (m + M) := by
    rw [hY, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.coeff_mul_T]; congr 1; ring
  by_cases hm : 0 ≤ m + M
  · rw [hfm, show m + (M : ℤ) = ((m + M).toNat : ℕ) by omega, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.coeff_toLaurent_nat]
    exact hcoef _
  · rw [hfm, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.coeff_toLaurent_neg _ _ (by omega)]
    exact isIntegral_zero

end

section

variable {S : Type u} [CommRing S] (𝒜 : ℤ → AddSubgroup S) [GradedRing 𝒜]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.gradingCoaction : S →+* S[T;T⁻¹] :=
  (DirectSum.toSemiring (fun i => (AddMonoidAlgebra.singleAddHom i : S →+ S[T;T⁻¹]).comp (𝒜 i).subtype)
    (by
      show AddMonoidAlgebra.single (0 : ℤ) (1 : S) = 1
      exact AddMonoidAlgebra.one_def.symm) (by
      intro i j a b
      show AddMonoidAlgebra.single (i + j) ((a : S) * b) =
        AddMonoidAlgebra.single i (a : S) * AddMonoidAlgebra.single j (b : S)
      rw [AddMonoidAlgebra.single_mul_single])).comp (DirectSum.decomposeRingEquiv 𝒜).toRingHom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.gradingCoaction_of_mem {i : ℤ} (x : 𝒜 i) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.gradingCoaction 𝒜 (x : S) = AddMonoidAlgebra.single i (x : S) := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.gradingCoaction, DirectSum.decomposeRingEquiv, DirectSum.decompose_coe]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.gradingCoaction_coeff (s : S) (m : ℤ) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.gradingCoaction 𝒜 s).coeff m = (DirectSum.decompose 𝒜 s m : S) := by
  classical
  conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 s]
  rw [map_sum]
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.gradingCoaction_of_mem, AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp only [DFinsupp.mem_support_toFun, ne_eq, not_not] at h
    rw [h]; rfl

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.integral_closure_graded : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.GradedComponentsOfIntegralAreIntegral.{u} := by
  intro R S _ _ _ 𝒜 _ hR s hs m
  obtain ⟨p, hp, hps⟩ := hs
  set d := p.natDegree
  have hrel0 : s ^ d + ∑ j : Fin d, algebraMap R S (p.coeff j) * s ^ (j : ℕ) = 0 := by
    rw [hp.as_sum] at hps
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X_pow] at hps
    rw [Fin.sum_univ_eq_sum_range (fun j => algebraMap R S (p.coeff j) * s ^ j)]
    exact hps
  have hrel : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.gradingCoaction 𝒜 s ^ d + ∑ j : Fin d, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.gradingCoaction 𝒜 (algebraMap R S (p.coeff j)) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.gradingCoaction 𝒜 s ^ (j : ℕ) = 0 := by
    have := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.gradingCoaction 𝒜) hrel0
    simpa only [map_add, map_pow, map_sum, map_mul, map_zero] using this
  have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.isIntegral_coeff_of_rel (R := R) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.gradingCoaction 𝒜 s) d (fun j => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.gradingCoaction 𝒜 (algebraMap R S (p.coeff j)))
    (fun j m' => by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.gradingCoaction_coeff]
      obtain ⟨r', hr'⟩ := hR (p.coeff j) m'
      exact ⟨r', hr'⟩) hrel m
  rwa [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.gradingCoaction_coeff] at h

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.GradedIntegralClosure
