import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib

open IsLocalRing

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.CohenStructureTheorem

variable {O A : Type*} [CommRing O] [CommRing A] [IsLocalRing A]

noncomputable abbrev evalHom {m : ℕ} (φ : O →+* A) (t : Fin m → A) : MvPolynomial (Fin m) O →+* A :=
  MvPolynomial.eval₂Hom φ t

theorem exists_isHomogeneous_one_sub_evalHom_mem_sq {m : ℕ} (φ : O →+* A) (hφ : Function.Surjective ((residue A).comp φ))
    (t : Fin m → A) (ht : Ideal.span (Set.range t) = maximalIdeal A) (b : A) (hb : b ∈ maximalIdeal A) :
    ∃ Q : MvPolynomial (Fin m) O, Q.IsHomogeneous 1 ∧ b - evalHom φ t Q ∈ maximalIdeal A ^ 2 := by
  rw [← ht] at hb
  induction hb using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X _ _, by simp⟩
  | zero => exact ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨Q1, h1, e1⟩ := hx
    obtain ⟨Q2, h2, e2⟩ := hy
    refine ⟨Q1 + Q2, h1.add h2, ?_⟩
    have := Ideal.add_mem _ e1 e2
    rw [map_add]; convert this using 1; ring
  | smul r x hx ih =>
    obtain ⟨Q, hQ, e⟩ := ih
    obtain ⟨o, ho⟩ := hφ (residue A r)
    refine ⟨MvPolynomial.C o * Q, by simpa using (MvPolynomial.isHomogeneous_C _ o).mul hQ, ?_⟩
    have hxm : x ∈ maximalIdeal A := by rw [← ht]; exact hx
    have hr : r - φ o ∈ maximalIdeal A := by
      rw [← residue_eq_zero_iff, map_sub]
      simp only [RingHom.coe_comp, Function.comp_apply] at ho
      rw [ho, sub_self]
    have h1 : (r - φ o) * x ∈ maximalIdeal A ^ 2 := by
      rw [pow_two]; exact Ideal.mul_mem_mul hr hxm
    have h2 : φ o * (x - evalHom φ t Q) ∈ maximalIdeal A ^ 2 := Ideal.mul_mem_left _ _ e
    have := Ideal.add_mem _ h1 h2
    simp only [smul_eq_mul, map_mul, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C] at this ⊢
    convert this using 1; ring

theorem exists_isHomogeneous_sub_evalHom_mem_pow_succ {m : ℕ} (φ : O →+* A) (hφ : Function.Surjective ((residue A).comp φ))
    (t : Fin m → A) (ht : Ideal.span (Set.range t) = maximalIdeal A) :
    ∀ (n : ℕ) (y : A), y ∈ maximalIdeal A ^ n →
      ∃ P : MvPolynomial (Fin m) O, P.IsHomogeneous n ∧ y - evalHom φ t P ∈ maximalIdeal A ^ (n + 1) := by
  intro n
  induction n with
  | zero =>
    intro y _
    obtain ⟨o, ho⟩ := hφ (residue A y)
    refine ⟨MvPolynomial.C o, MvPolynomial.isHomogeneous_C _ o, ?_⟩
    rw [zero_add, pow_one, ← residue_eq_zero_iff, map_sub]
    simp only [RingHom.coe_comp, Function.comp_apply] at ho
    simp [ho]
  | succ n ih =>
    intro y hy
    rw [pow_succ] at hy
    refine Submodule.mul_induction_on (C := fun y => ∃ P : MvPolynomial (Fin m) O,
      P.IsHomogeneous (n + 1) ∧ y - evalHom φ t P ∈ maximalIdeal A ^ (n + 1 + 1)) hy ?_ ?_
    · intro a ha b hb
      obtain ⟨P, hP, eP⟩ := ih a ha
      obtain ⟨Q, hQ, eQ⟩ := exists_isHomogeneous_one_sub_evalHom_mem_sq φ hφ t ht b hb
      refine ⟨P * Q, hP.mul hQ, ?_⟩
      have hPn : evalHom φ t P ∈ maximalIdeal A ^ n := by
        have : a - (a - evalHom φ t P) = evalHom φ t P := by ring
        rw [← this]
        exact Ideal.sub_mem _ ha (Ideal.pow_le_pow_right (Nat.le_succ n) eP)
      have h1 : (a - evalHom φ t P) * b ∈ maximalIdeal A ^ (n + 1 + 1) := by
        rw [pow_succ _ (n + 1)]; exact Ideal.mul_mem_mul eP hb
      have h2 : evalHom φ t P * (b - evalHom φ t Q) ∈ maximalIdeal A ^ (n + 1 + 1) := by
        have : n + 1 + 1 = n + 2 := rfl
        rw [this, pow_add]; exact Ideal.mul_mem_mul hPn eQ
      have := Ideal.add_mem _ h1 h2
      rw [map_mul]; convert this using 1; ring
    · intro x y hx hy
      obtain ⟨P1, h1, e1⟩ := hx
      obtain ⟨P2, h2, e2⟩ := hy
      refine ⟨P1 + P2, h1.add h2, ?_⟩
      have := Ideal.add_mem _ e1 e2
      rw [map_add]; convert this using 1; ring

section

variable {m : ℕ} (φ : O →+* A) (hφ : Function.Surjective ((residue A).comp φ)) (t : Fin m → A)
  (ht : Ideal.span (Set.range t) = maximalIdeal A) (a : A)

noncomputable def remainder : (n : ℕ) → {y : A // y ∈ maximalIdeal A ^ n}
  | 0 => ⟨a, by simp⟩
  | n + 1 => ⟨(remainder n).1 - evalHom φ t (exists_isHomogeneous_sub_evalHom_mem_pow_succ φ hφ t ht n _ (remainder n).2).choose,
      (exists_isHomogeneous_sub_evalHom_mem_pow_succ φ hφ t ht n _ (remainder n).2).choose_spec.2⟩

noncomputable def homogeneousPiece (n : ℕ) : MvPolynomial (Fin m) O :=
  (exists_isHomogeneous_sub_evalHom_mem_pow_succ φ hφ t ht n _ (remainder φ hφ t ht a n).2).choose

theorem homogeneousPiece_isHomogeneous (n : ℕ) : (homogeneousPiece φ hφ t ht a n).IsHomogeneous n :=
  (exists_isHomogeneous_sub_evalHom_mem_pow_succ φ hφ t ht n _ (remainder φ hφ t ht a n).2).choose_spec.1

theorem remainder_succ (n : ℕ) :
    (remainder φ hφ t ht a (n + 1)).1 = (remainder φ hφ t ht a n).1 - evalHom φ t (homogeneousPiece φ hφ t ht a n) := rfl

theorem sub_evalHom_sum_homogeneousPiece (N : ℕ) :
    a - evalHom φ t (∑ n ∈ Finset.range N, homogeneousPiece φ hφ t ht a n) = (remainder φ hφ t ht a N).1 := by
  induction N with
  | zero => simp [remainder]
  | succ N ih => rw [Finset.sum_range_succ, map_add, remainder_succ, ← ih]; ring

noncomputable def expansionSeries : MvPowerSeries (Fin m) O :=
  fun α => MvPolynomial.coeff α (homogeneousPiece φ hφ t ht a α.degree)

theorem coeff_sum_homogeneousPiece (α : Fin m →₀ ℕ) (N : ℕ) (hN : α.degree < N) :
    MvPolynomial.coeff α (∑ n ∈ Finset.range N, homogeneousPiece φ hφ t ht a n) =
      MvPolynomial.coeff α (homogeneousPiece φ hφ t ht a α.degree) := by
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_eq_single α.degree (fun n _ hn => ?_) (fun h => absurd (Finset.mem_range.2 hN) h)
  exact (homogeneousPiece_isHomogeneous φ hφ t ht a n).coeff_eq_zero (Ne.symm hn)

end

open Filter Topology MvPowerSeries.WithPiTopology in
theorem exists_surjective_mvPowerSeries [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A] (φ : O →+* A)
    (hφ : Function.Surjective ((residue A).comp φ)) :
    ∃ (m : ℕ) (Φ : MvPowerSeries (Fin m) O →+* A), Function.Surjective Φ := by
  obtain ⟨m, t, ht⟩ :=
    (Submodule.fg_iff_exists_fin_generating_family).1 (IsNoetherian.noetherian (maximalIdeal A))
  have ht' : Ideal.span (Set.range t) = maximalIdeal A := ht
  have htm : ∀ i, t i ∈ maximalIdeal A := fun i => ht' ▸ Ideal.subset_span ⟨i, rfl⟩
  let _iA : WithIdeal A := ⟨maximalIdeal A⟩
  let _uO : UniformSpace O := ⊥
  have : DiscreteTopology O := ⟨rfl⟩
  have hadic : IsAdic (maximalIdeal A) := rfl
  have hc := (IsAdic.isAdicComplete_iff hadic).1 inferInstance
  have : CompleteSpace A := hc.1
  have : T2Space A := hc.2
  have hφc : Continuous φ := continuous_of_discreteTopology
  have ha : MvPowerSeries.HasEval t :=
    ⟨fun i => WithIdeal.isTopologicallyNilpotent_of_mem (htm i), by simp⟩
  refine ⟨m, MvPowerSeries.eval₂Hom hφc ha, fun a => ⟨expansionSeries φ hφ t ht' a, ?_⟩⟩
  have hT : Tendsto (fun N => ((∑ n ∈ Finset.range N, homogeneousPiece φ hφ t ht' a n : MvPolynomial (Fin m) O) :
      MvPowerSeries (Fin m) O)) atTop (𝓝 (expansionSeries φ hφ t ht' a)) := by
    rw [MvPowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
    intro α
    apply tendsto_atTop_of_eventually_const (i₀ := α.degree + 1)
    intro N hN
    rw [MvPolynomial.coeff_coe, coeff_sum_homogeneousPiece φ hφ t ht' a α N (by omega)]
    rfl
  have h1 := ((MvPowerSeries.continuous_eval₂ hφc ha).tendsto _).comp hT
  have h0 : Tendsto (fun N => (remainder φ hφ t ht' a N).1) atTop (𝓝 0) := by
    rw [(Ideal.hasBasis_nhds_zero_adic (maximalIdeal A)).tendsto_right_iff]
    intro n _
    filter_upwards [eventually_ge_atTop n] with N hN
    exact Ideal.pow_le_pow_right hN (remainder φ hφ t ht' a N).2
  have h2 : Tendsto (fun N => a - (remainder φ hφ t ht' a N).1) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).sub h0
  have heq : (MvPowerSeries.eval₂ φ t ∘ fun N => ((∑ n ∈ Finset.range N, homogeneousPiece φ hφ t ht' a n :
      MvPolynomial (Fin m) O) : MvPowerSeries (Fin m) O)) = fun N => a - (remainder φ hφ t ht' a N).1 := by
    funext N
    simp only [Function.comp_apply, MvPowerSeries.eval₂_coe]
    rw [← sub_evalHom_sum_homogeneousPiece φ hφ t ht' a N, sub_sub_cancel]; rfl
  rw [heq] at h1
  rw [MvPowerSeries.coe_eval₂Hom]
  exact tendsto_nhds_unique h1 h2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.CohenStructureTheorem
