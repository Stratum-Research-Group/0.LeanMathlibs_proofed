import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.IdealNormsWithinTubes
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.PowerSeriesAdicLimit
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.TaylorFirstOrder
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.ringHom_eq_of_formallyEtale_of_sq_eq_bot {σ T B : Type*} [CommRing T] [CommRing B] (τ : MvPolynomial σ ℤ →+* T)
    (hτ : τ.FormallyEtale) (I : Ideal B) (hI : I ^ 2 = ⊥) (φ₁ φ₂ : T →+* B) (hc : φ₁.comp τ = φ₂.comp τ)
    (hm : ∀ x, φ₁ x - φ₂ x ∈ I) : φ₁ = φ₂ := by
  let _ : Algebra (MvPolynomial σ ℤ) T := τ.toAlgebra
  let _ : Algebra (MvPolynomial σ ℤ) B := (φ₁.comp τ).toAlgebra
  have : Algebra.FormallyEtale (MvPolynomial σ ℤ) T := hτ
  let g₁ : T →ₐ[MvPolynomial σ ℤ] B := { φ₁ with commutes' := fun _ => rfl }
  let g₂ : T →ₐ[MvPolynomial σ ℤ] B :=
    { φ₂ with commutes' := fun r => (RingHom.congr_fun hc r).symm }
  have h : g₁ = g₂ := Algebra.FormallyUnramified.ext I ⟨2, hI⟩ fun x => by
    rw [Ideal.Quotient.eq]; exact hm x
  exact RingHom.ext fun x => AlgHom.congr_fun h x

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.coeff_single_mul {n : ℕ} {R : Type*} [CommRing R] (i : Fin n) (F G : MvPowerSeries (Fin n) R) :
    MvPowerSeries.coeff (Finsupp.single i 1) (F * G) =
      MvPowerSeries.constantCoeff F * MvPowerSeries.coeff (Finsupp.single i 1) G +
        MvPowerSeries.coeff (Finsupp.single i 1) F * MvPowerSeries.constantCoeff G := by
  classical
  rw [MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map,
    Finset.Nat.sum_antidiagonal_succ]
  simp [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.firstOrderEval {n : ℕ} {R : Type*} [CommRing R] (𝔞 : Ideal R) (η : Fin n → R) (hη : ∀ i, η i ∈ 𝔞) :
    MvPowerSeries (Fin n) R →+* R ⧸ 𝔞 ^ 2 where
  toFun F := Ideal.Quotient.mk _
    (MvPowerSeries.constantCoeff F + ∑ i, MvPowerSeries.coeff (Finsupp.single i 1) F * η i)
  map_one' := by
    have : ∀ i : Fin n, MvPowerSeries.coeff (Finsupp.single i 1) (1 : MvPowerSeries (Fin n) R) = 0 := by
      intro i; rw [MvPowerSeries.coeff_one, if_neg]; simp
    simp [this]
  map_mul' F G := by
    rw [← map_mul, Ideal.Quotient.eq]
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.coeff_single_mul, map_mul]
    set a := MvPowerSeries.constantCoeff F
    set b := MvPowerSeries.constantCoeff G
    set x := ∑ i, MvPowerSeries.coeff (Finsupp.single i 1) F * η i
    set y := ∑ i, MvPowerSeries.coeff (Finsupp.single i 1) G * η i
    have hs : ∑ i, (a * MvPowerSeries.coeff (Finsupp.single i 1) G + MvPowerSeries.coeff (Finsupp.single i 1) F * b) * η i
        = a * y + b * x := by
      simp only [add_mul, Finset.sum_add_distrib, x, y, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring
    rw [hs]
    have hx : x ∈ 𝔞 := Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hη i)
    have hy : y ∈ 𝔞 := Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hη i)
    have : a * b + (a * y + b * x) - (a + x) * (b + y) = -(x * y) := by ring
    rw [this, pow_two]
    exact neg_mem (Ideal.mul_mem_mul hx hy)
  map_zero' := by simp
  map_add' F G := by
    rw [← map_add]; congr 1
    simp only [map_add, add_mul, Finset.sum_add_distrib]; ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.firstOrderEval_apply {n : ℕ} {R : Type*} [CommRing R] (𝔞 : Ideal R) (η : Fin n → R) (hη : ∀ i, η i ∈ 𝔞)
    (F : MvPowerSeries (Fin n) R) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.firstOrderEval 𝔞 η hη F = Ideal.Quotient.mk _
      (MvPowerSeries.constantCoeff F + ∑ i, MvPowerSeries.coeff (Finsupp.single i 1) F * η i) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.firstOrderEval_linear {n : ℕ} {R : Type*} [CommRing R] (𝔞 : Ideal R) (η : Fin n → R) (hη : ∀ i, η i ∈ 𝔞)
    (a b : R) (i : Fin n) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.firstOrderEval 𝔞 η hη (algebraMap R _ a + algebraMap R _ b * MvPowerSeries.X i) =
      Ideal.Quotient.mk _ (a + b * η i) := by
  classical
  rw [firstOrderEval_apply]
  congr 1
  simp [MvPowerSeries.coeff_X, MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C,
    Finsupp.single_left_inj one_ne_zero]

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.taylor_first_order {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j j' : S →+* WittVector p O)
    (J' : S →+* MvPowerSeries (Fin n) (WittVector p O)) (hJ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j' J') (𝔞 : Ideal (WittVector p O))
    (η : Fin n → WittVector p O) (hη : ∀ i, η i ∈ 𝔞) (ht : ∀ i, j (C.coord i) = j' (C.coord i) + j' (C.logCoordOrOne i) * η i)
    (hd : ∀ s, j s - j' s ∈ 𝔞) (s : S) : j s - j' s - ∑ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff J' s i * η i ∈ 𝔞 ^ 2 := by
  classical
  have hI : (𝔞.map (Ideal.Quotient.mk (𝔞 ^ 2))) ^ 2 = ⊥ := by
    rw [← Ideal.map_pow, Ideal.map_quotient_self]
  have key := ringHom_eq_of_formallyEtale_of_sq_eq_bot C.τ C.etale _ hI
    ((Ideal.Quotient.mk (𝔞 ^ 2)).comp j) ((firstOrderEval 𝔞 η hη).comp J') ?_ ?_
  · have h := RingHom.congr_fun key s
    simp only [RingHom.comp_apply, firstOrderEval_apply, hJ'.1] at h
    rw [Ideal.Quotient.eq] at h
    unfold LogResolutionTower.linearJetCoeff
    convert h using 1
    ring
  · apply MvPolynomial.ringHom_ext
    · intro r
      rw [eq_intCast MvPolynomial.C r, map_intCast, map_intCast]
    · intro i
      show Ideal.Quotient.mk _ (j (C.coord i)) = firstOrderEval 𝔞 η hη (J' (C.coord i))
      rw [hJ'.2 i, firstOrderEval_linear, ht i]
  · intro x
    simp only [RingHom.comp_apply, firstOrderEval_apply, hJ'.1, ← map_sub]
    apply Ideal.mem_map_of_mem
    rw [← sub_sub]
    exact Ideal.sub_mem _ (hd x) (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hη i))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.linearPart_sub_mem {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j j' : S →+* WittVector p O)
    (J J' : S →+* MvPowerSeries (Fin n) (WittVector p O)) (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j J) (hJ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j' J')
    (𝔞 : Ideal (WittVector p O)) (hd : ∀ s, j s - j' s ∈ 𝔞) (s : S) (i : Fin n) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff J s i - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff J' s i ∈ 𝔞 := by
  classical
  let K : Ideal (MvPowerSeries (Fin n) (WittVector p O)) :=
    { carrier := {F | MvPowerSeries.constantCoeff F ∈ 𝔞 ∧
        ∀ k, MvPowerSeries.coeff (Finsupp.single k 1) F ∈ 𝔞}
      add_mem' := fun {F G} hF hG => ⟨by rw [map_add]; exact 𝔞.add_mem hF.1 hG.1,
        fun k => by rw [map_add]; exact 𝔞.add_mem (hF.2 k) (hG.2 k)⟩
      zero_mem' := ⟨by simp, fun k => by simp⟩
      smul_mem' := fun H F hF => ⟨by rw [smul_eq_mul, map_mul]; exact 𝔞.mul_mem_left _ hF.1,
        fun k => by
          rw [smul_eq_mul, coeff_single_mul]
          exact 𝔞.add_mem (𝔞.mul_mem_left _ (hF.2 k)) (𝔞.mul_mem_left _ hF.1)⟩ }
  have memK : ∀ F, F ∈ K ↔ (MvPowerSeries.constantCoeff F ∈ 𝔞 ∧
      ∀ k, MvPowerSeries.coeff (Finsupp.single k 1) F ∈ 𝔞) := fun _ => Iff.rfl
  let 𝔪 : Ideal (MvPowerSeries (Fin n) (WittVector p O)) := 𝔞.comap MvPowerSeries.constantCoeff
  have hsq : 𝔪 ^ 2 ≤ K := by
    rw [pow_two, Ideal.mul_le]
    intro F hF G hG
    refine (memK _).2 ⟨by rw [map_mul]; exact 𝔞.mul_mem_left _ hG, fun k => ?_⟩
    rw [coeff_single_mul]
    exact 𝔞.add_mem (𝔞.mul_mem_right _ hF) (𝔞.mul_mem_left _ hG)
  have hI : (𝔪.map (Ideal.Quotient.mk K)) ^ 2 = ⊥ := by
    rw [← Ideal.map_pow]
    exact (Ideal.map_eq_bot_iff_le_ker _).2 (by rw [Ideal.mk_ker]; exact hsq)
  have hC : ∀ a ∈ 𝔞, algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) a ∈ K :=
    fun a ha => (memK _).2 ⟨by simpa [MvPowerSeries.algebraMap_apply] using ha,
      fun k => by simp [MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C]⟩
  have key := ringHom_eq_of_formallyEtale_of_sq_eq_bot C.τ C.etale _ hI
    ((Ideal.Quotient.mk K).comp J) ((Ideal.Quotient.mk K).comp J') ?_ ?_
  · have h := RingHom.congr_fun key s
    simp only [RingHom.comp_apply] at h
    rw [Ideal.Quotient.eq] at h
    have h' := ((memK _).1 h).2 i
    rw [map_sub] at h'
    exact h'
  · apply MvPolynomial.ringHom_ext
    · intro r
      rw [eq_intCast MvPolynomial.C r, map_intCast, map_intCast]
    · intro i
      show Ideal.Quotient.mk K (J (C.coord i)) = Ideal.Quotient.mk K (J' (C.coord i))
      rw [Ideal.Quotient.eq]
      have e : J (C.coord i) - J' (C.coord i) =
          algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))
              (j (C.coord i) - j' (C.coord i)) +
            algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))
              (j (C.logCoordOrOne i) - j' (C.logCoordOrOne i)) * MvPowerSeries.X i := by
        rw [hJ.2 i, hJ'.2 i, map_sub, map_sub]
        ring
      rw [e]
      exact K.add_mem (hC _ (hd _)) (K.mul_mem_right _ (hC _ (hd _)))
  · intro x
    simp only [RingHom.comp_apply]
    rw [← map_sub]
    apply Ideal.mem_map_of_mem
    show MvPowerSeries.constantCoeff (J x - J' x) ∈ 𝔞
    rw [map_sub, hJ.1, hJ'.1]
    exact hd x

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.TaylorFirstOrder
