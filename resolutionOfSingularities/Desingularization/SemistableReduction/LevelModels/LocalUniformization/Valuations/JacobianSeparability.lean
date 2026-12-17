import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Mathlib
open MvPolynomial

namespace Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.MultivariateHensel

theorem derivation_aeval {E K M : Type*} [Field E] [Field K] [Algebra E K] [AddCommGroup M] [Module K M]
    [Module E M] [IsScalarTower E K M] (D : Derivation E K M) {n : ℕ} (y : Fin n → K)
    (P : MvPolynomial (Fin n) E) : D (aeval y P) = ∑ j, aeval y (pderiv j P) • D (y j) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have e : ∀ j, aeval y (pderiv j (p * X i)) =
        y i * aeval y (pderiv j p) + if j = i then aeval y p else 0 := by
      intro j
      rw [Derivation.leibniz, pderiv_X]
      by_cases h : j = i
      · subst h; simp; ring
      · simp [h, Pi.single_apply, mul_comm]
    rw [map_mul, aeval_X, Derivation.leibniz, hp]
    simp only [e, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_smul, ← Finset.smul_sum]
    abel

theorem isSeparable_of_det_jacobian_ne_zero {E L : Type*} [Field E] [Field L] [Algebra E L] {n : ℕ}
    (G : Fin n → MvPolynomial (Fin n) E) (Y : Fin n → L) (hG : ∀ i, aeval Y (G i) = 0)
    (hJ : (Matrix.of fun i j => aeval Y (pderiv j (G i))).det ≠ 0) (j : Fin n) :
    IsSeparable E (Y j) := by
  set K := IntermediateField.adjoin E (Set.range Y) with hK
  have hfin : Algebra.EssFiniteType E K :=
    IntermediateField.essFiniteType_iff.2
      (IntermediateField.fg_adjoin_of_finite (Set.finite_range Y))
  let yK : Fin n → K := fun j => ⟨Y j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩
  have hval : ∀ P : MvPolynomial (Fin n) E, ((aeval yK P : K) : L) = aeval Y P := fun P => by
    have := congrArg (fun φ => φ P) (MvPolynomial.comp_aeval yK K.val)
    exact this
  set A : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => aeval yK (pderiv j (G i)) with hAdef
  have hA : A.det ≠ 0 := by
    intro h
    apply hJ
    have : (K.val.toRingHom.mapMatrix A).det = 0 := by rw [← RingHom.map_det, h, map_zero]
    convert this using 2
    ext i j
    simp [hAdef, hval]
  set D := KaehlerDifferential.D E K with hDdef
  have h0 : ∀ i, ∑ j, A i j • D (yK j) = 0 := fun i => by
    have := derivation_aeval D yK (G i)
    have hz : aeval yK (G i) = 0 := Subtype.ext (by rw [hval, hG]; rfl)
    rw [hz, map_zero] at this
    exact this.symm
  have h1 : ∀ k, D (yK k) = 0 := by
    intro k
    have : A.det • D (yK k) = 0 := by
      calc A.det • D (yK k) = ∑ j, (A.adjugate * A) k j • D (yK j) := by
            rw [Matrix.adjugate_mul]
            simp [Matrix.smul_apply, Matrix.one_apply, ite_smul]
        _ = ∑ i, A.adjugate k i • ∑ j, A i j • D (yK j) := by
            simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
            rw [Finset.sum_comm]
        _ = 0 := by simp [h0]
    exact (smul_eq_zero.1 this).resolve_left hA
  have hD : ∀ x : K, D x = 0 := by
    rintro ⟨x, hx⟩
    refine IntermediateField.adjoin_induction E (motive := fun x hx => D ⟨x, hx⟩ = 0)
      ?_ ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨k, rfl⟩
      exact h1 k
    · intro c
      exact D.map_algebraMap c
    · intro x y hx hy ihx ihy
      show D (⟨x, hx⟩ + ⟨y, hy⟩) = 0
      rw [map_add, ihx, ihy, add_zero]
    · intro x hx ihx
      show D (⟨x, hx⟩ : K)⁻¹ = 0
      rw [Derivation.leibniz_inv, ihx, smul_zero]
    · intro x y hx hy ihx ihy
      show D (⟨x, hx⟩ * ⟨y, hy⟩) = 0
      rw [Derivation.leibniz, ihx, ihy, smul_zero, smul_zero, add_zero]
  have hU : Algebra.FormallyUnramified E K := by
    constructor
    refine ⟨fun a b => ?_⟩
    have htop := KaehlerDifferential.span_range_derivation E K
    have hbot : Submodule.span K (Set.range (KaehlerDifferential.D E K)) = ⊥ := by
      rw [Submodule.span_eq_bot]
      rintro _ ⟨x, rfl⟩
      exact hD x
    rw [htop] at hbot
    have ha : a ∈ (⊤ : Submodule K _) := Submodule.mem_top
    have hb : b ∈ (⊤ : Submodule K _) := Submodule.mem_top
    rw [hbot, Submodule.mem_bot] at ha hb
    rw [ha, hb]
  have := Algebra.FormallyUnramified.isSeparable E K
  have hs := Algebra.IsSeparable.isSeparable E (yK j)
  unfold IsSeparable at hs ⊢
  rwa [show Y j = K.val (yK j) from rfl, minpoly.algHom_eq K.val Subtype.val_injective]

end Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.MultivariateHensel
