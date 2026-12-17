import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.JacobianAndRescaling
open Polynomial
open scoped NNReal TensorProduct
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CharacteristicRoots

variable {F : Type u} [Field F]

theorem valuation_multiset_sum_le (w : Valuation F ℝ≥0) (s : Multiset F) (c : ℝ≥0) (h : ∀ x ∈ s, w x ≤ c) :
    w s.sum ≤ c := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons]
    exact Valuation.map_add_le w (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem valuation_multiset_prod_le_pow_card (w : Valuation F ℝ≥0) (s : Multiset F) (c : ℝ≥0) (h : ∀ x ∈ s, w x ≤ c) :
    w s.prod ≤ c ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, Multiset.card_cons, map_mul, pow_succ, mul_comm]
    exact mul_le_mul' (ih fun x hx => h x (by simp [hx])) (h a (by simp))

theorem valuation_esymm_le_pow (w : Valuation F ℝ≥0) (s : Multiset F) (c : ℝ≥0) (h : ∀ x ∈ s, w x ≤ c) (i : ℕ) :
    w (s.esymm i) ≤ c ^ i := by
  refine valuation_multiset_sum_le w _ _ fun x hx => ?_
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hx
  obtain ⟨hts, hc⟩ := Multiset.mem_powersetCard.mp ht
  rw [← hc]
  exact valuation_multiset_prod_le_pow_card w t c fun x hx => h x (Multiset.mem_of_le hts hx)

theorem mem_spectrum_lmul_iff {B : Type u} [CommRing B] [Algebra F B] (b : B) (z : F) :
    z ∈ spectrum F (Algebra.lmul F B b : Module.End F B) ↔ z ∈ spectrum F b := by
  rw [spectrum.mem_iff, spectrum.mem_iff, not_iff_not]
  have h : algebraMap F (Module.End F B) z - Algebra.lmul F B b
      = Algebra.lmul F B (algebraMap F B z - b) := by
    rw [map_sub, AlgHom.commutes]
  rw [h]
  constructor
  · rintro ⟨u, hu⟩
    refine isUnit_iff_exists_inv.mpr ⟨(u⁻¹ : (Module.End F B)ˣ).val 1, ?_⟩
    have h1 : (u.val * (u⁻¹ : (Module.End F B)ˣ).val) 1 = 1 := by rw [Units.mul_inv]; rfl
    rw [hu] at h1
    simpa [sub_mul] using h1
  · exact fun h => h.map (Algebra.lmul F B)

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CharacteristicRoots

namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CharacteristicRoots

theorem rootBoundIffCoeffBound : RootBoundIffCoeffBound := by
  intro F _ _ w p θ hp
  constructor
  · intro h i hi
    have hk := Polynomial.coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits p)
      (Nat.sub_le p.natDegree i)
    rw [hk, hp.leadingCoeff, one_mul, Nat.sub_sub_self hi, map_mul, map_pow, Valuation.map_neg,
      map_one, one_pow, one_mul]
    exact valuation_esymm_le_pow w _ _ (fun x hx => h x (isRoot_of_mem_roots hx)) i
  · intro h z hz
    by_contra hc
    replace hc := not_le.mp hc
    have hz0 : w z ≠ 0 := (lt_of_le_of_lt zero_le hc).ne'
    have hn : p.natDegree ≠ 0 := by
      intro h0
      have := (Polynomial.Monic.natDegree_eq_zero hp).mp h0
      rw [this] at hz
      simp [IsRoot] at hz
    have hev := congrArg (eval z) hp.as_sum
    rw [show eval z p = 0 from hz, eval_add, eval_pow, eval_X, eval_finsetSum] at hev
    simp only [eval_mul, eval_C, eval_pow, eval_X] at hev
    have heq : z ^ p.natDegree = -∑ i ∈ Finset.range p.natDegree, p.coeff i * z ^ i :=
      eq_neg_of_add_eq_zero_left hev.symm
    have hlt : w (∑ i ∈ Finset.range p.natDegree, p.coeff i * z ^ i) < w z ^ p.natDegree := by
      refine Valuation.map_sum_lt w (pow_ne_zero _ hz0) fun i hi => ?_
      have hi' : i < p.natDegree := Finset.mem_range.mp hi
      have h1 := h (p.natDegree - i) (Nat.sub_le _ _)
      rw [Nat.sub_sub_self hi'.le] at h1
      have h2 : θ ^ (p.natDegree - i) < w z ^ (p.natDegree - i) :=
        pow_lt_pow_left₀ hc zero_le (by omega)
      have h3 : w z ^ (p.natDegree - i) * w z ^ i = w z ^ p.natDegree := by
        rw [← pow_add]; congr 1; omega
      rw [map_mul, map_pow, ← h3]
      exact mul_lt_mul_of_pos_right (lt_of_le_of_lt h1 h2) (pow_pos (pos_iff_ne_zero.mpr hz0) _)
    rw [← Valuation.map_neg, ← heq, map_pow] at hlt
    exact lt_irrefl _ hlt

theorem charpolyRootsEqValues : CharpolyRootsEqValues := by
  intro T E F _ _ _ _ _ _ _ _ π g z
  let _ : Algebra T F := π.toAlgebra
  have hπ : ∀ t, algebraMap T F t = π t := fun _ => rfl
  let gF : F ⊗[T] E := 1 ⊗ₜ g
  have hlm : (Algebra.lmul F (F ⊗[T] E) gF : Module.End F (F ⊗[T] E))
      = (Algebra.lmul T E g : Module.End T E).baseChange F := by
    ext x
    simp [gF]
  have hroot : ((LinearMap.charpoly (Algebra.lmul T E g)).map π).IsRoot z ↔ z ∈ spectrum F gF := by
    rw [← mem_spectrum_lmul_iff, ← Module.End.hasEigenvalue_iff_mem_spectrum,
      Module.End.hasEigenvalue_iff_isRoot_charpoly, hlm, LinearMap.charpoly_baseChange]
    rfl
  rw [hroot]
  constructor
  · intro h
    obtain ⟨m, hm, hmem⟩ := exists_max_ideal_of_mem_nonunits (spectrum.mem_iff.mp h)
    let _ := Ideal.Quotient.field m
    have : Algebra.IsIntegral F (F ⊗[T] E ⧸ m) := Algebra.IsIntegral.of_finite _ _
    have bij := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := F) (K := F ⊗[T] E ⧸ m)
    let ε : F ≃+* (F ⊗[T] E ⧸ m) := RingEquiv.ofBijective (algebraMap F _) bij
    let ι : E →+* F ⊗[T] E := (Algebra.TensorProduct.includeRight : E →ₐ[T] F ⊗[T] E).toRingHom
    refine ⟨ε.symm.toRingHom.comp ((Ideal.Quotient.mk m).comp ι), ?_, ?_⟩
    · ext t
      show ε.symm (Ideal.Quotient.mk m (1 ⊗ₜ algebraMap T E t)) = π t
      rw [RingEquiv.symm_apply_eq]
      show _ = Ideal.Quotient.mk m (algebraMap F (F ⊗[T] E) (π t))
      congr 1
      rw [Algebra.algebraMap_eq_smul_one t, ← hπ, Algebra.TensorProduct.algebraMap_apply,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      simp [Algebra.algebraMap_eq_smul_one]
    · show ε.symm (Ideal.Quotient.mk m gF) = z
      rw [RingEquiv.symm_apply_eq]
      show _ = Ideal.Quotient.mk m (algebraMap F (F ⊗[T] E) z)
      exact (Ideal.Quotient.eq.mpr (by simpa using m.neg_mem hmem))
  · rintro ⟨χ, hχ, rfl⟩
    let χa : E →ₐ[T] F := { χ with commutes' := fun t => by
                                    exact DFunLike.congr_fun hχ t }
    let Φ : F ⊗[T] E →ₐ[F] F := Algebra.TensorProduct.lift (AlgHom.id F F) χa fun _ _ => Commute.all _ _
    rw [spectrum.mem_iff]
    intro hu
    have h1 := hu.map Φ
    have h2 : Φ (algebraMap F _ (χ g) - gF) = 0 := by
      simp [Φ, gF, χa]
    rw [h2] at h1
    exact not_isUnit_zero h1

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
