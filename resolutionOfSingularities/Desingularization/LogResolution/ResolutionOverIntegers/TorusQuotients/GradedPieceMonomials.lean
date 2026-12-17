import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GradedPieceMonomials
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K']

theorem zpow_mem_piece {j : ℕ} (G : TorusGrading k K' j) {x : K'} (i : Fin j) (hx : x ∈ G.pc (Pi.single i 1)) :
    ∀ n : ℤ, x ^ n ∈ G.pc (Pi.single i n) := by
  have hnat : ∀ n : ℕ, x ^ n ∈ G.pc (Pi.single i (n : ℤ)) := by
    intro n
    induction n with
    | zero => simpa using G.one
    | succ n ih =>
      have e : (Pi.single i ((n + 1 : ℕ) : ℤ) : Fin j → ℤ) = Pi.single i (n : ℤ) + Pi.single i 1 := by
        rw [← Pi.single_add]; push_cast; rfl
      rw [pow_succ, e]
      exact G.mul _ _ _ _ ih hx
  intro n
  cases n with
  | ofNat n => simpa using hnat n
  | negSucc n =>
    rw [zpow_negSucc]
    have e : (Pi.single i (Int.negSucc n) : Fin j → ℤ) = -(Pi.single i ((n + 1 : ℕ) : ℤ)) := by
      rw [← Pi.single_neg, Int.negSucc_eq]; push_cast; rfl
    rw [e]
    exact G.inv _ _ (hnat (n + 1))

theorem prod_zpow_mem_piece {j : ℕ} (G : TorusGrading k K' j) (v : Fin j → K') (hv : ∀ i, v i ∈ G.pc (Pi.single i 1))
    (d : Fin j → ℤ) : ∏ i, v i ^ d i ∈ G.pc d := by
  classical
  have : ∀ t : Finset (Fin j), ∏ i ∈ t, v i ^ d i ∈ G.pc (∑ i ∈ t, Pi.single i (d i)) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using G.one
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact G.mul _ _ _ _ (zpow_mem_piece G a (hv a) (d a)) ih
  simpa [Finset.univ_sum_single] using this Finset.univ

theorem eq_zero_of_sum_eq_zero_of_mem_piece {j : ℕ} (G : TorusGrading k K' j) {ι : Type*} (T : Finset ι) (deg : ι → Fin j → ℤ)
    (hdeg : Set.InjOn deg T) (z : ι → K') (hz : ∀ m ∈ T, z m ∈ G.pc (deg m)) (h0 : ∑ m ∈ T, z m = 0) :
    ∀ m ∈ T, z m = 0 := by
  classical
  let w : (Fin j → ℤ) → K' := fun e => ∑ m ∈ T with deg m = e, z m
  have hw : ∀ m ∈ T, w (deg m) = z m := by
    intro m hm
    refine Finset.sum_eq_single_of_mem m (Finset.mem_filter.2 ⟨hm, rfl⟩) fun b hb hbm => ?_
    obtain ⟨hbT, hbd⟩ := Finset.mem_filter.1 hb
    exact absurd (hdeg hbT hm hbd) hbm
  have hwmem : ∀ e ∈ T.image deg, w e ∈ G.pc e := by
    intro e _
    refine Submodule.sum_mem _ fun m hm => ?_
    obtain ⟨hmT, hme⟩ := Finset.mem_filter.1 hm
    exact hme ▸ hz m hmT
  have hsum : ∑ e ∈ T.image deg, w e = 0 := by
    rw [Finset.sum_fiberwise_of_maps_to (fun m hm => Finset.mem_image_of_mem deg hm)]
    exact h0
  have key := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero G.pc).1 G.indep (T.image deg) w hwmem hsum
  intro m hm
  rw [← hw m hm]
  exact key _ (Finset.mem_image_of_mem deg hm)
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem exists_eq_algebraMap_mul_prod_var_of_mem_piece {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ} (X' : FrameOverBase F₀ l K') {d : Fin l → ℤ} {x : K'} (hx : x ∈ X'.F.G.pc d) :
    ∃ h : K, x = algebraMap K K' h * ∏ i, X'.v i ^ d i := by
  classical
  have hv0 : ∀ i, X'.v i ≠ 0 := X'.indep.ne_zero
  have hvd : ∀ e : Fin l → ℤ, ∏ i, X'.v i ^ e i ≠ 0 := fun e =>
    Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hv0 i)
  have hmem : ∀ e, ∏ i, X'.v i ^ e i ∈ X'.F.G.pc e := prod_zpow_mem_piece X'.F.G X'.v X'.degv
  set y := x * (∏ i, X'.v i ^ d i)⁻¹ with hydef
  have hy : y ∈ X'.F.G.pc 0 := by
    have := X'.F.G.mul _ _ _ _ hx (X'.F.G.inv _ _ (hmem d))
    rwa [add_neg_cancel] at this
  suffices hs : ∃ h : K, y = algebraMap K K' h by
    obtain ⟨h, hh⟩ := hs
    exact ⟨h, by rw [← hh, hydef, inv_mul_cancel_right₀ (hvd d)]⟩
  by_cases hy0 : y = 0
  · exact ⟨0, by rw [hy0, map_zero]⟩
  have htop : y ∈ IntermediateField.adjoin K (Set.range X'.v) := by rw [X'.gen]; trivial
  obtain ⟨a, ha, b, hb, hab⟩ := IntermediateField.mem_adjoin_iff_div.1 htop
  rw [Algebra.adjoin_range_eq_range_aeval] at ha hb
  obtain ⟨A, rfl⟩ := ha
  obtain ⟨B, rfl⟩ := hb
  change y = MvPolynomial.aeval X'.v A / MvPolynomial.aeval X'.v B at hab
  have hb0 : MvPolynomial.aeval X'.v B ≠ 0 := fun h => hy0 (by rw [hab, h, div_zero])
  let deg : (Fin l →₀ ℕ) → Fin l → ℤ := fun m i => (m i : ℤ)
  have hexp : ∀ C : MvPolynomial (Fin l) K, ∀ T : Finset (Fin l →₀ ℕ), C.support ⊆ T →
      MvPolynomial.aeval X'.v C = ∑ m ∈ T, algebraMap K K' (C.coeff m) * ∏ i, X'.v i ^ deg m i := by
    intro C T hT
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    simp only [deg, zpow_natCast]
    refine Finset.sum_subset hT fun m _ hm => ?_
    rw [MvPolynomial.notMem_support_iff.1 hm, map_zero, zero_mul]
  set T := A.support ∪ B.support
  have hA := hexp A T Finset.subset_union_left
  have hB := hexp B T Finset.subset_union_right
  have hyB : y * MvPolynomial.aeval X'.v B = MvPolynomial.aeval X'.v A := by
    rw [hab, div_mul_cancel₀ _ hb0]
  let z : (Fin l →₀ ℕ) → K' := fun m => y * (algebraMap K K' (B.coeff m) * ∏ i, X'.v i ^ deg m i) -
    algebraMap K K' (A.coeff m) * ∏ i, X'.v i ^ deg m i
  have hz0 : ∑ m ∈ T, z m = 0 := by
    simp only [z, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hA, ← hB, hyB, sub_self]
  have hzmem : ∀ m ∈ T, z m ∈ X'.F.G.pc (deg m) := by
    intro m _
    refine Submodule.sub_mem _ ?_ ?_
    · have := X'.F.G.mul _ _ _ _ hy (X'.F.G.mul _ _ _ _ (X'.deg0 (B.coeff m)) (hmem (deg m)))
      simpa using this
    · simpa using X'.F.G.mul _ _ _ _ (X'.deg0 (A.coeff m)) (hmem (deg m))
  have hinj : Set.InjOn deg T := fun m _ m' _ h => Finsupp.ext fun i => by
    have := congrFun h i
    simp only [deg] at this
    exact_mod_cast this
  have hall := eq_zero_of_sum_eq_zero_of_mem_piece X'.F.G T deg hinj z hzmem hz0
  obtain ⟨m, hm⟩ : B.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    apply hb0
    rw [hexp B ∅ (by rw [h])]
    simp
  have hzm := hall m (Finset.mem_union_right _ hm)
  have hBm : B.coeff m ≠ 0 := MvPolynomial.mem_support_iff.1 hm
  simp only [z, sub_eq_zero, ← mul_assoc] at hzm
  have e := mul_right_cancel₀ (hvd (deg m)) hzm
  refine ⟨A.coeff m / B.coeff m, ?_⟩
  rw [map_div₀, eq_div_iff ((map_ne_zero _).2 hBm), e]
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GradedPieceMonomials
