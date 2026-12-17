import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdicFormallyEtaleLift
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Ideal.Quotient.PowTransition
namespace Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdicFormallyEtaleLiftSupplement
section

variable {R : Type*} [CommRing R]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.FormallyEtaleAdicLift.exists_lift_of_formallyEtale_of_isAdicComplete {P S : Type*} [CommRing P] [CommRing S] [Algebra P S]
    [Algebra.FormallyEtale P S] (J : Ideal R) (hJ : IsAdicComplete J R) (ξ : R) (hξ : ξ ∈ J)
    (φ : P →+* R) (η : S →+* R ⧸ Ideal.span {ξ})
    (hη : ∀ q, η (algebraMap P S q) = Ideal.Quotient.mk _ (φ q)) :
    ∃ j : S →+* R, (∀ q, j (algebraMap P S q) = φ q) ∧
      ∀ s, Ideal.Quotient.mk (Ideal.span {ξ}) (j s) = η s := by
  let _ : Algebra P R := φ.toAlgebra
  let K : ℕ → Ideal R := fun m => (Ideal.span {ξ}) * J ^ m
  have hKI : ∀ m, K m ≤ (Ideal.span {ξ}) := fun m => Ideal.mul_le_left
  have hKJ : ∀ m, K m ≤ J ^ m := fun m => Ideal.mul_le_right
  have hKmono : ∀ {m n : ℕ}, m ≤ n → K n ≤ K m :=
    fun h => Ideal.mul_mono_right (Ideal.pow_le_pow_right h)
  have hIK : ∀ m, (Ideal.span {ξ}) ^ (m + 1) ≤ K m := by
    intro m
    rw [pow_succ']
    exact Ideal.mul_mono_right
      (Ideal.pow_right_mono ((Ideal.span_singleton_le_iff_mem _).2 hξ) m)
  let ηₐ : S →ₐ[P] R ⧸ (Ideal.span {ξ}) :=
    { η with
      commutes' := fun q => by
        show η (algebraMap P S q) = _
        rw [hη, ← Ideal.Quotient.mk_algebraMap, RingHom.algebraMap_toAlgebra] }
  let fac : ∀ m, R ⧸ K m →ₐ[P] R ⧸ (Ideal.span {ξ}) :=
    fun m => Ideal.Quotient.factorₐ P (hKI m)
  have hsurj : ∀ m, Function.Surjective (fac m) :=
    fun m => Ideal.Quotient.factor_surjective (hKI m)
  have hnil : ∀ m, IsNilpotent (RingHom.ker (fac m : R ⧸ K m →+* R ⧸ (Ideal.span {ξ}))) := by
    intro m
    refine ⟨m + 1, ?_⟩
    rw [show (fac m : R ⧸ K m →+* R ⧸ (Ideal.span {ξ})) = Ideal.Quotient.factor (hKI m) from
      Ideal.Quotient.coe_factorₐ _ _, Ideal.Quotient.factor_ker, Ideal.zero_eq_bot,
      ← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
    exact hIK m
  let g : ∀ m, S →ₐ[P] R ⧸ K m :=
    fun m => Algebra.FormallySmooth.liftOfSurjective ηₐ (fac m) (hsurj m) (hnil m)
  have hg : ∀ m s, fac m (g m s) = η s :=
    fun m s => Algebra.FormallySmooth.liftOfSurjective_apply _ _ _ _ s
  have hcomp : ∀ m n (h : m ≤ n) s, Ideal.Quotient.factor (hKmono h) (g n s) = g m s := by
    intro m n h s
    have := Algebra.FormallyUnramified.ext' (fac m : R ⧸ K m →+* R ⧸ (Ideal.span {ξ})) (hnil m)
      ((Ideal.Quotient.factorₐ P (hKmono h)).comp (g n)) (g m) (fun s => by
        show fac m (Ideal.Quotient.factorₐ P (hKmono h) (g n s)) = fac m (g m s)
        rw [hg m s, ← hg n s]
        obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (g n s)
        rw [← hr]
        simp only [fac, Ideal.Quotient.factorₐ_apply_mk])
    exact AlgHom.congr_fun this s
  let r : ℕ → S → R := fun m s => Function.surjInv Ideal.Quotient.mk_surjective (g m s)
  have hr : ∀ m s, Ideal.Quotient.mk (K m) (r m s) = g m s :=
    fun m s => Function.surjInv_eq _ _
  have hstep : ∀ s m, r (m + 1) s - r m s ∈ K m := by
    intro s m
    rw [← Ideal.Quotient.eq, hr m s, ← hcomp m (m + 1) (Nat.le_succ m) s, ← hr (m + 1) s]
    exact (Ideal.Quotient.factor_mk _ _).symm
  choose jf hjf using fun s => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.FormallyEtaleAdicLift.exists_limit_of_sub_mem_span_mul_pow J hJ.toIsPrecomplete ξ (fun m => r m s) (hstep s)
  have key : ∀ s n, Ideal.Quotient.mk (K n) (jf s) = g n s := fun s n => by
    rw [← hr n s, Ideal.Quotient.eq]; exact hjf s n
  have eqOf : ∀ a b : R,
      (∀ n, Ideal.Quotient.mk (K n) a = Ideal.Quotient.mk (K n) b) → a = b := by
    intro a b h
    rw [← sub_eq_zero]
    apply hJ.toIsHausdorff.haus
    intro n
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.FormallyEtaleAdicLift.smodEq_pow_smul_top_iff_sub_mem, sub_zero]
    exact hKJ n (Ideal.Quotient.eq.1 (h n))
  let j : S →+* R :=
    { toFun := jf
      map_one' := eqOf _ _ fun n => by simp only [key, map_one]
      map_mul' := fun a b => eqOf _ _ fun n => by simp only [key, map_mul]
      map_zero' := eqOf _ _ fun n => by simp only [key, map_zero]
      map_add' := fun a b => eqOf _ _ fun n => by simp only [key, map_add] }
  refine ⟨j, fun q => eqOf _ _ fun n => ?_, fun s => ?_⟩
  · show Ideal.Quotient.mk (K n) (jf (algebraMap P S q)) = _
    rw [key, AlgHom.commutes]
    rw [← Ideal.Quotient.mk_algebraMap, RingHom.algebraMap_toAlgebra]
  · show Ideal.Quotient.mk (Ideal.span {ξ}) (jf s) = η s
    rw [← hg 0 s, ← key s 0]
    simp only [fac, Ideal.Quotient.factorₐ_apply_mk]

end

end Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdicFormallyEtaleLiftSupplement
