import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ThetaProduct
open Set Polynomial

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
namespace AdditivePolynomialFamily
universe v

section
variable {κ : Type v} [Field κ] [IsAlgClosed κ] (p : ℕ) [hp : Fact p.Prime] [CharP κ p]

noncomputable def toAdditivePolynomial {R : Type*} [CommRing R] (a : R[X]) : R[X] :=
  ∑ k ∈ Finset.range (a.natDegree + 1), C (a.coeff k) * X ^ p ^ k

omit [IsAlgClosed κ] hp [CharP κ p] in
lemma eval₂_toAdditivePolynomial {R : Type*} [CommRing R] (Φ : R →+* κ) (a : R[X]) (x : κ) :
    (toAdditivePolynomial p a).eval₂ Φ x = evalAdditive p (a.map Φ) x := by
  rw [toAdditivePolynomial, eval₂_finsetSum, evalAdditive, sum_over_range' _ (fun n => zero_mul _) (a.natDegree + 1)
    (lt_of_le_of_lt natDegree_map_le (Nat.lt_succ_self _))]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [coeff_map]

theorem exists_specialization_ringHom {K : Type v} [Field K] [Algebra K κ] (k₀ : Set K) (hk₀ : k₀.Infinite)
    {ι : Type} [Fintype ι] (y : ι → κ) (hy : AlgebraicIndependent K y)
    {I : Type} [Fintype I] (x : I → κ)
    (hx : ∀ a, ∃ j, x a ^ p ^ j ∈ IntermediateField.adjoin K (range y)) :
    ∃ (R : Type v) (_ : CommRing R) (ψ ψ' : R →+* κ) (ι₀ : K →+* R) (y' : ι → K),
      Function.Injective ψ ∧ (∀ c, ψ (ι₀ c) = algebraMap K κ c) ∧
      (∀ c, ψ' (ι₀ c) = algebraMap K κ c) ∧ (∀ i, y' i ∈ k₀) ∧
      (∀ i, ∃ r, ψ r = y i ∧ ψ' r = algebraMap K κ (y' i)) ∧ (∀ a, ∃ r, ψ r = x a) ∧
      ∀ r, ∃ j, ψ r ^ p ^ j ∈ IntermediateField.adjoin K (range y) := by
  classical
  have : ExpChar κ p := ExpChar.prime hp.out
  have : CharP K p := (algebraMap K κ).charP (algebraMap K κ).injective p
  have : ExpChar K p := ExpChar.prime hp.out
  choose jx hjx using hx
  set J := Finset.univ.sup jx
  have hxq : ∀ a, x a ^ p ^ J ∈ IntermediateField.adjoin K (range y) := by
    intro a
    have hle : jx a ≤ J := Finset.le_sup (Finset.mem_univ a)
    have : x a ^ p ^ J = (x a ^ p ^ jx a) ^ p ^ (J - jx a) := by
      rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hle]
    rw [this]
    exact pow_mem (hjx a) _
  have hfg : ∀ a, ∃ f g : MvPolynomial ι K, MvPolynomial.aeval y g ≠ 0 ∧
      x a ^ p ^ J * MvPolynomial.aeval y g = MvPolynomial.aeval y f := by
    intro a
    obtain ⟨f, g, hfg⟩ := (IntermediateField.mem_adjoin_range_iff K y _).1 (hxq a)
    by_cases hg : MvPolynomial.aeval y g = 0
    · refine ⟨0, 1, by simp, ?_⟩
      rw [hfg, hg, div_zero]; simp
    · exact ⟨f, g, hg, by rw [hfg, div_mul_cancel₀ _ hg]⟩
  choose F Gd hGd hFG using hfg
  set g₀ := ∏ a, Gd a
  have hg₀ : MvPolynomial.aeval y g₀ ≠ 0 := by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun a _ => hGd a
  have g₀ne : g₀ ≠ 0 := fun h => hg₀ (by rw [h, map_zero])
  obtain ⟨y', hy'k, hy'⟩ : ∃ y' : ι → K, (∀ i, y' i ∈ k₀) ∧ MvPolynomial.eval y' g₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact g₀ne (MvPolynomial.funext_set (fun _ => k₀) (fun _ => hk₀) fun z hz => by
      simpa using hcon z fun i => hz i (mem_univ i))
  have hGd' : ∀ a, MvPolynomial.eval y' (Gd a) ≠ 0 := by
    intro a
    rw [map_prod] at hy'
    exact Finset.prod_ne_zero_iff.1 hy' a (Finset.mem_univ a)
  let T : Submonoid (MvPolynomial ι K) :=
    { carrier := {g | MvPolynomial.eval y' g ≠ 0}
      mul_mem' := fun {a b} ha hb => by
        simp only [mem_ofPred_eq, map_mul] at ha hb ⊢; exact mul_ne_zero ha hb
      one_mem' := by simp }
  have hTy : ∀ t : T, MvPolynomial.aeval y (t : MvPolynomial ι K) ≠ 0 := by
    intro t h0
    have : (t : MvPolynomial ι K) = 0 := hy (h0.trans (map_zero _).symm)
    exact t.2 (by rw [this, map_zero])
  have hTy' : ∀ t : T, algebraMap K κ (MvPolynomial.eval y' (t : MvPolynomial ι K)) ≠ 0 :=
    fun t => (_root_.map_ne_zero _).2 t.2
  let R := Localization T
  let ψ₀ : R →+* κ := IsLocalization.lift (M := T) (S := R)
    (g := (MvPolynomial.aeval y : MvPolynomial ι K →ₐ[K] κ).toRingHom)
    fun t => isUnit_iff_ne_zero.2 (hTy t)
  let ψ₀' : R →+* κ := IsLocalization.lift (M := T) (S := R)
    (g := (algebraMap K κ).comp (MvPolynomial.eval y')) fun t => isUnit_iff_ne_zero.2 (hTy' t)
  have hTn : T ≤ nonZeroDivisors (MvPolynomial ι K) := fun t ht =>
    mem_nonZeroDivisors_of_ne_zero fun h0 => ht (by rw [h0, map_zero])
  have hψ₀ : Function.Injective ψ₀ := by
    refine (IsLocalization.lift_injective_iff _).2 fun a b => ⟨fun h => ?_, fun h => ?_⟩
    · rw [IsLocalization.injective R hTn h]
    · have : a = b := hy h
      rw [this]
  let Fr := iterateFrobeniusEquiv κ p J
  have hFr1 : ∀ w : κ, Fr.symm (w ^ p ^ J) = w := fun w =>
    Fr.symm_apply_eq.2 (by simp [Fr, iterateFrobenius_def])
  have hFr2 : ∀ w : κ, (Fr.symm w) ^ p ^ J = w := fun w => by
    have := Fr.apply_symm_apply w
    rwa [iterateFrobeniusEquiv_def] at this
  let ψ : R →+* κ := Fr.symm.toRingHom.comp ψ₀
  let ψ' : R →+* κ := Fr.symm.toRingHom.comp ψ₀'
  let ι₀ : K →+* R := (algebraMap (MvPolynomial ι K) R).comp
    (MvPolynomial.C.comp (iterateFrobenius K p J))
  refine ⟨R, inferInstance, ψ, ψ', ι₀, y', ?_, ?_, ?_, hy'k, ?_, ?_, ?_⟩
  · exact Fr.symm.injective.comp hψ₀
  · intro c
    simp [ψ, ψ₀, ι₀, IsLocalization.lift_eq, iterateFrobenius_def, hFr1]
  · intro c
    simp [ψ', ψ₀', ι₀, IsLocalization.lift_eq, iterateFrobenius_def, hFr1]
  · intro i
    refine ⟨algebraMap (MvPolynomial ι K) R (MvPolynomial.X i ^ p ^ J), ?_, ?_⟩
    · simp [ψ, ψ₀, IsLocalization.lift_eq, hFr1]
    · simp [ψ', ψ₀', IsLocalization.lift_eq, hFr1]
  · intro a
    refine ⟨IsLocalization.mk' R (F a) (⟨Gd a, hGd' a⟩ : T), ?_⟩
    have : ψ₀ (IsLocalization.mk' R (F a) (⟨Gd a, hGd' a⟩ : T)) = x a ^ p ^ J := by
      rw [IsLocalization.lift_mk'_spec]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [← hFG a, mul_comm]
    simp only [ψ, RingHom.comp_apply, this]
    exact hFr1 _
  · intro r
    refine ⟨J, ?_⟩
    obtain ⟨⟨f, t⟩, rfl⟩ := IsLocalization.mk'_surjective T r
    simp only [ψ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hFr2]
    have : ψ₀ (IsLocalization.mk' R f t) =
        MvPolynomial.aeval y f / MvPolynomial.aeval y (t : MvPolynomial ι K) := by
      rw [IsLocalization.lift_mk'_spec]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [mul_div_cancel₀ _ (hTy t)]
    rw [this]
    exact (IntermediateField.mem_adjoin_range_iff K y _).2 ⟨f, t, rfl⟩

end

end AdditivePolynomialFamily
end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
