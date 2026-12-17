import Desingularization.LogResolution.FFiniteResolution.GroundChange.AmbientBlock
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange
open Desingularization.LogResolution.ThickLocalUniformization

section
variable {p : ℕ}

theorem isPBasis_map_ringEquiv {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S) {ι : Type} [Fintype ι]
    [DecidableEq ι] {t : ι → R} (h : IsPBasis p t) : IsPBasis p (fun i => e (t i)) := by
  intro f
  obtain ⟨a, ha, hu⟩ := h (e.symm f)
  refine ⟨fun I => e (a I), ?_, ?_⟩
  · have h1 := congrArg e ha
    simp only [RingEquiv.apply_symm_apply, map_sum, map_mul, map_prod, map_pow] at h1
    exact h1
  · intro b hb
    have hb' : e.symm f = ∑ I, (∏ i, t i ^ (I i : ℕ)) * (e.symm (b I)) ^ p := by
      rw [hb]
      simp only [map_sum, map_mul, map_prod, map_pow, RingEquiv.symm_apply_apply]
    have h2 := hu _ hb'
    funext I
    have h3 := congrFun h2 I
    rw [← h3, RingEquiv.apply_symm_apply]

theorem isPBasis_comp_equiv {R : Type u} [CommRing R] {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι']
    [DecidableEq ι'] (σ : ι' ≃ ι) {t : ι → R} (h : IsPBasis p t) : IsPBasis p (fun i => t (σ i)) := by
  let φ : (ι → Fin p) ≃ (ι' → Fin p) := σ.symm.arrowCongr (Equiv.refl _)
  have hφ : ∀ I i', φ I i' = I (σ i') := fun I i' => by simp [φ, Equiv.arrowCongr_apply]
  have hprod : ∀ I : ι → Fin p, (∏ i', t (σ i') ^ (φ I i' : ℕ)) = ∏ i, t i ^ (I i : ℕ) := by
    intro I
    simp only [hφ]
    exact Equiv.prod_comp σ (fun i => t i ^ (I i : ℕ))
  have hsum : ∀ c : (ι' → Fin p) → R, (∑ I', (∏ i', t (σ i') ^ (I' i' : ℕ)) * c I' ^ p) =
      ∑ I, (∏ i, t i ^ (I i : ℕ)) * c (φ I) ^ p := by
    intro c
    refine (Equiv.sum_comp φ (fun I' => (∏ i', t (σ i') ^ (I' i' : ℕ)) * c I' ^ p)).symm.trans ?_
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [hprod]
  intro f
  obtain ⟨a, ha, hu⟩ := h f
  refine ⟨fun I' => a (φ.symm I'), ?_, ?_⟩
  · show f = ∑ I', (∏ i', t (σ i') ^ (I' i' : ℕ)) * (a (φ.symm I')) ^ p
    rw [hsum]
    simp only [Equiv.symm_apply_apply]
    exact ha
  · intro b hb
    have hb' : f = ∑ I', (∏ i', t (σ i') ^ (I' i' : ℕ)) * b I' ^ p := hb
    rw [hsum] at hb'
    have h2 := hu (fun I => b (φ I)) hb'
    funext I'
    rw [← h2]
    simp

theorem algebraicIndependentResidues_iff_of_ringEquiv {k₁ k₂ K : Type u} [Field k₁] [Field k₂] [Field K] [Algebra k₁ K] [Algebra k₂ K]
    (e : k₁ ≃+* k₂) (he : ∀ c, algebraMap k₂ K (e c) = algebraMap k₁ K c) (v : Valuation K ℝ≥0) {m : ℕ}
    (W : Fin m → K) : Desingularization.AlgebraicIndependentResidues k₁ v W ↔ Desingularization.AlgebraicIndependentResidues k₂ v W := by
  have hc : (algebraMap k₂ K).comp (e : k₁ →+* k₂) = algebraMap k₁ K := RingHom.ext he
  have hc' : (algebraMap k₁ K).comp (e.symm : k₂ →+* k₁) = algebraMap k₂ K := RingHom.ext fun c => by
    have h1 := he (e.symm c)
    rw [RingEquiv.apply_symm_apply] at h1
    exact h1.symm
  have key : ∀ P : MvPolynomial (Fin m) k₁,
      MvPolynomial.aeval W (MvPolynomial.map (e : k₁ →+* k₂) P) = MvPolynomial.aeval W P := by
    intro P
    simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, hc]
  have key' : ∀ P : MvPolynomial (Fin m) k₂,
      MvPolynomial.aeval W (MvPolynomial.map (e.symm : k₂ →+* k₁) P) = MvPolynomial.aeval W P := by
    intro P
    simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, hc']
  constructor
  · intro h P hP
    have hP' : MvPolynomial.map (e.symm : k₂ →+* k₁) P ≠ 0 := fun h0 =>
      hP (MvPolynomial.map_injective _ e.symm.injective (by rw [h0, map_zero]))
    have h1 := h _ hP'
    rwa [key'] at h1
  · intro h P hP
    have hP' : MvPolynomial.map (e : k₁ →+* k₂) P ≠ 0 := fun h0 =>
      hP (MvPolynomial.map_injective _ e.injective (by rw [h0, map_zero]))
    have h1 := h _ hP'
    rwa [key] at h1

theorem residueTrdeg_eq_of_ringEquiv {k₁ k₂ K : Type u} [Field k₁] [Field k₂] [Field K] [Algebra k₁ K] [Algebra k₂ K]
    (e : k₁ ≃+* k₂) (he : ∀ c, algebraMap k₂ K (e c) = algebraMap k₁ K c) (v : Valuation K ℝ≥0) :
    Desingularization.residueTrdeg k₁ v = Desingularization.residueTrdeg k₂ v := by
  unfold Desingularization.residueTrdeg
  simp only [algebraicIndependentResidues_iff_of_ringEquiv e he v]

theorem trdeg_eq_of_ringEquiv {k₁ k₂ K : Type u} [Field k₁] [Field k₂] [Field K] [Algebra k₁ K] [Algebra k₂ K]
    (e : k₁ ≃+* k₂) (he : ∀ c, algebraMap k₂ K (e c) = algebraMap k₁ K c) :
    Algebra.trdeg k₁ K = Algebra.trdeg k₂ K := by
  let _ : Algebra k₁ k₂ := (e : k₁ →+* k₂).toAlgebra
  have : IsScalarTower k₁ k₂ K := IsScalarTower.of_algebraMap_eq fun c => (he c).symm
  have : FaithfulSMul k₁ k₂ := (faithfulSMul_iff_algebraMap_injective k₁ k₂).mpr e.injective
  have : FaithfulSMul k₂ K :=
    (faithfulSMul_iff_algebraMap_injective k₂ K).mpr (algebraMap k₂ K).injective
  have : Algebra.IsAlgebraic k₁ k₂ :=
    ⟨fun y => by obtain ⟨x, rfl⟩ := e.surjective y; exact isAlgebraic_algebraMap x⟩
  rw [← trdeg_add_eq k₁ k₂ (A := K), trdeg_eq_zero, zero_add]

end

variable (p : ℕ) [Fact p.Prime]

theorem exists_normalizedGround_of_fFinite : ExistsNormalizedGroundOfFFinite.{u} p := by
  intro Ω _ _ _ w _ κ L _ hL _ hN hpos
  obtain ⟨a, b, c, d, M, sI, W, x', s', t'', h1, h2, h3, h4, h5⟩ := hN
  obtain ⟨e, he⟩ : ∃ e : κ ≃+* (algebraMap κ L).fieldRange,
      ∀ x, algebraMap (algebraMap κ L).fieldRange L (e x) = algebraMap κ L x :=
    ⟨RingEquiv.ofBijective (algebraMap κ L).rangeRestrictField (RingHom.rangeRestrictField_bijective _),
      fun _ => rfl⟩
  have h7 := isPBasis_map_ringEquiv e h2
  have hpb := isPBasis_comp_equiv finSumFinEquiv.symm h7
  have hfg : ∃ S : Finset L,
      Subfield.closure (((algebraMap κ L).fieldRange : Set L) ∪ (S : Set L)) = ⊤ := by
    obtain ⟨S, hS⟩ := IntermediateField.fg_top_iff.mpr hL.1
    refine ⟨S, ?_⟩
    have h6 := congrArg IntermediateField.toSubfield hS
    rw [IntermediateField.adjoin_toSubfield, IntermediateField.top_toSubfield] at h6
    rw [RingHom.coe_fieldRange]
    exact h6
  have htriv : ∀ x ∈ (algebraMap κ L).fieldRange, x ≠ 0 → Desingularization.restrict w L x = 1 := by
    intro x hx hx0
    obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.mp hx
    have hy : y ≠ 0 := fun h0 => hx0 (by rw [h0, map_zero])
    exact hL.2.1 y hy
  refine ⟨⟨(algebraMap κ L).fieldRange, a + d, _, hpb, hfg, htriv⟩, ?_, ?_⟩
  · refine ⟨a, b, c, d, M, fun i => e (sI i), W, x', fun i => e (s' i), t'', ?_, ?_, ?_, h4, ?_⟩
    · have he' : ∀ x, ((e x : (algebraMap κ L).fieldRange) : L) = algebraMap κ L x := he
      simp only [he']
      exact h1
    · convert h7 using 1
      funext i
      cases i <;> rfl
    · have he' : ∀ x, ((e x : (algebraMap κ L).fieldRange) : L) = algebraMap κ L x := he
      simp only [he']
      exact h3
    · exact (algebraicIndependentResidues_iff_of_ringEquiv e he (Desingularization.restrict w L) W).mp h5
  · have h6 := hpos
    unfold Desingularization.LogResolution.LocalMonomialization.HasPosCorank at h6
    rw [residueTrdeg_eq_of_ringEquiv e he, trdeg_eq_of_ringEquiv e he] at h6
    exact h6

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange
