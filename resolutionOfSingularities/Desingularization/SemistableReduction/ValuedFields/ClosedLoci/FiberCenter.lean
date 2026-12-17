import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.FractionFieldMap
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberBaseChange

section
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

lemma eqOn_adjoin {R : Type*} [CommRing R] [Algebra k R] [Nontrivial R] (α β : L →ₐ[k] R)
    (S : Set L) (h : ∀ x ∈ S, α x = β x) : ∀ x ∈ IntermediateField.adjoin k S, α x = β x := by
  let E : L →ₗ[k] R := α.toLinearMap - β.toLinearMap
  have hEa : ∀ x, E x = α x - β x := fun x => rfl
  have hE : ∀ x y, E (x * y) = α x * E y + E x * β y := by
    intro x y
    rw [hEa, hEa, hEa, map_mul, map_mul]
    ring
  have h0 := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NewtonIteration.adjoin_twist α β E hE (Subtype.val : S → L)
    (fun i => by rw [hEa, h i.1 i.2, sub_self])
  rw [Subtype.range_coe] at h0
  intro x hx
  have hx0 := h0 x hx
  rwa [hEa, sub_eq_zero] at hx0

lemma center_eq_bot {σ : Type} {P : Type u} [CommRing P] [Algebra k P]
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

lemma order_restrict_complement (e : σ ↪ τ) {d : ℕ} {f : MvPowerSeries τ R} (hf : order d f) :
    order d (killCompl e f) := fun I hI => by
  rw [coeff_killCompl]
  exact hf _ (by rw [degree_embDomain]; exact hI)

end

section
variable {k : Type u} [Field k] {L P : Type u} [Field L] [Algebra k L] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [hp : Fact p.Prime] {n : ℕ}
  {η : L →ₐ[k] P} {Φ : L →ₐ[k] MvPowerSeries (Fin n) P}

lemma order_of_generator (hVC : IsValuationCompatible p η Φ) (m : Fin n) (d : ℕ) (c : ℝ) (hc : 1 < c) :
    ∃ (r : ℕ) (h : Fin r → L) (a : Fin r → P), (∀ s, ‖a s‖ * ‖η (h s)‖ ≤ c) ∧
      order d (X m - ∑ s, a s • Φ (h s)) := by
  obtain ⟨r, h, a, ha, hI⟩ := hVC.gen d m c hc
  refine ⟨r, h, a, ha, fun I hI' => ?_⟩
  have hd : d < p ^ d := Nat.lt_pow_self hp.out.one_lt
  rw [map_sub, hI I (fun m' => lt_of_le_of_lt (Finsupp.le_degree m' I) (by omega)), sub_self]

lemma linearPart_of_generator (hVC : IsValuationCompatible p η Φ) (m : Fin n) :
    ∃ (r : ℕ) (h : Fin r → L) (a : Fin r → P),
      ∀ m', ∑ s, a s * coeff (Finsupp.single m' 1) (Φ (h s)) = if m' = m then 1 else 0 := by
  obtain ⟨r, h, a, -, hI⟩ := order_of_generator hVC m 2 2 (by norm_num)
  refine ⟨r, h, a, fun m' => ?_⟩
  have hm := hI (Finsupp.single m' 1) (by simp)
  rw [map_sub, sub_eq_zero, map_sum, coeff_X] at hm
  simp only [coeff_smul, Finsupp.single_left_inj one_ne_zero] at hm
  exact hm.symm

lemma linearPart_ne_zero_of_center (hVC : IsValuationCompatible p η Φ) (t : Fin n → L) (T : Set L)
    (hT : T ⊆ ↑(⊥ : IntermediateField k L) ∪ Set.range t)
    (hsep : ∀ g : L, IsSeparable (IntermediateField.adjoin k T) g) :
    Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart (fun a => Φ (t a)) ≠ 0 := by
  intro h0
  unfold Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart at h0
  obtain ⟨c, hc0, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  apply hc0
  refine vector_eq_zero_of_span_eq_top Φ η hVC.const T hsep (linearPart_of_generator hVC) c fun x hx => ?_
  rcases hT hx with hb | ⟨a, rfl⟩
  · exact linearDerivation_C Φ c (center_eq_bot Φ η hb)
  · have ha := congrFun hMc a
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at ha
    rw [linearDerivation_apply, ← ha]
    exact Finset.sum_congr rfl fun m _ => mul_comm _ _

theorem isFiber_of_center (hVC : IsValuationCompatible p η Φ) (t : Fin n → L) (T : Set L)
    (hT : T ⊆ ↑(⊥ : IntermediateField k L) ∪ Set.range t)
    (hsep : ∀ g : L, IsSeparable (IntermediateField.adjoin k T) g) : IsFibration ⊥ t η Φ where
  ctr := ⟨hVC.const, hVC.contr, fun b hb => center_eq_bot Φ η hb⟩
  et := linearPart_ne_zero_of_center hVC t T hT hsep
  univ := by
    intro Q _ _ _ i hi σ' _ Ψ' hctr
    obtain ⟨ρ, hρ1, hρ⟩ := universal_subst_eq Φ η hVC.const t (linearPart_ne_zero_of_center hVC t T hT hsep) T hsep Q
      i Ψ' (fun h => hctr.const h) (fun x hx => by
        rcases hT hx with hb | hr
        · exact Or.inr ⟨center_eq_bot Φ η hb, hctr.cst x hb⟩
        · exact Or.inl hr)
    refine ⟨ρ, fun m => ⟨hasIntegralCoeffs_of_universal Φ η Q i hi ρ hρ1 Ψ' hρ
      (fun h I => (hctr.contr h I).trans (le_of_eq (hi _))) m
      (fun d c hc => order_of_generator hVC m d c hc), order_eq_one_iff.1 (hρ1 m)⟩, hρ⟩

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberBaseChange
