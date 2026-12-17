import Desingularization.LogResolution.IsometricExtensions.CoefficientMapSubst
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem

section
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

lemma eq_on_adjoin_of_eq_on {R : Type*} [CommRing R] [Algebra k R] [Nontrivial R] (α β : L →ₐ[k] R)
    (S : Set L) (h : ∀ x ∈ S, α x = β x) : ∀ x ∈ IntermediateField.adjoin k S, α x = β x := by
  let E : L →ₗ[k] R := α.toLinearMap - β.toLinearMap
  have hEa : ∀ x, E x = α x - β x := fun x => rfl
  have hE : ∀ x y, E (x * y) = α x * E y + E x * β y := by
    intro x y
    rw [hEa, hEa, hEa, map_mul, map_mul]
    ring
  have h0 := Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap.twistedDerivation_eq_zero_on_adjoin α β E hE (Subtype.val : S → L)
    (fun i => by rw [hEa, h i.1 i.2, sub_self])
  rw [Subtype.range_coe] at h0
  intro x hx
  have hx0 := h0 x hx
  rwa [hEa, sub_eq_zero] at hx0

lemma eq_C_of_mem_bot {σ : Type} {P : Type u} [CommRing P] [Algebra k P]
    (Φ : L →ₐ[k] MvPowerSeries σ P) (η : L →ₐ[k] P) {b : L}
    (hb : b ∈ (⊥ : IntermediateField k L)) : Φ b = C (η b) := by
  obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 hb
  rw [AlgHom.commutes, AlgHom.commutes, MvPowerSeries.algebraMap_apply]

end

section
variable {σ τ : Type} {R : Type u} [CommRing R]

lemma degree_embDomain (e : σ ↪ τ) (I : σ →₀ ℕ) : (Finsupp.embDomain e I).degree = I.degree := by
  rw [Finsupp.degree_apply, Finsupp.degree_apply, Finsupp.support_embDomain, Finset.sum_map]
  exact Finset.sum_congr rfl fun a _ => Finsupp.embDomain_apply_self e I a

lemma hasOrderAtLeast_killCompl (e : σ ↪ τ) {d : ℕ} {f : MvPowerSeries τ R} (hf : HasOrderAtLeast d f) :
    HasOrderAtLeast d (killCompl e f) := fun I hI => by
  rw [coeff_killCompl]
  exact hf _ (by rw [degree_embDomain]; exact hI)

end

section
variable {k : Type u} [Field k] {L P : Type u} [Field L] [Algebra k L] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [hp : Fact p.Prime] {n : ℕ}
  {η : L →ₐ[k] P} {Φ : L →ₐ[k] MvPowerSeries (Fin n) P}

lemma exists_hasOrderAtLeast_X_sub_sum (hVC : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ) (m : Fin n) (d : ℕ) (c : ℝ) (hc : 1 < c) :
    ∃ (r : ℕ) (h : Fin r → L) (a : Fin r → P), (∀ s, ‖a s‖ * ‖η (h s)‖ ≤ c) ∧
      HasOrderAtLeast d (X m - ∑ s, a s • Φ (h s)) := by
  obtain ⟨r, h, a, ha, hI⟩ := hVC.gen d m c hc
  refine ⟨r, h, a, ha, fun I hI' => ?_⟩
  have hd : d < p ^ d := Nat.lt_pow_self hp.out.one_lt
  rw [map_sub, hI I (fun m' => lt_of_le_of_lt (Finsupp.le_degree m' I) (by omega)), sub_self]

lemma exists_sum_mul_coeff_single_eq_ite (hVC : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ) (m : Fin n) :
    ∃ (r : ℕ) (h : Fin r → L) (a : Fin r → P),
      ∀ m', ∑ s, a s * coeff (Finsupp.single m' 1) (Φ (h s)) = if m' = m then 1 else 0 := by
  obtain ⟨r, h, a, -, hI⟩ := exists_hasOrderAtLeast_X_sub_sum hVC m 2 2 (by norm_num)
  refine ⟨r, h, a, fun m' => ?_⟩
  have key := hI (Finsupp.single m' 1) (by simp)
  rw [map_sub, sub_eq_zero, map_sum, coeff_X] at key
  simp only [coeff_smul, Finsupp.single_left_inj one_ne_zero] at key
  exact key.symm

end

end Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem
