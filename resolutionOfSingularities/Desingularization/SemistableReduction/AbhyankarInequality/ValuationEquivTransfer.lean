import Desingularization.SemistableReduction.AbhyankarInequality.ValuationExtensionProperties

open scoped NNReal
open IsLocalRing

universe u
namespace Desingularization.SemistableReduction.ImmediateExtensions.AlgClosedValuationExtension
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Field K'] [Algebra k K] [Algebra k K']
  (e : K ≃ₐ[k] K') {v : Valuation K ℝ≥0} {v' : Valuation K' ℝ≥0} (he : ∀ x, v' (e x) = v x)
include he

theorem valuation_symm_apply : ∀ x, v (e.symm x) = v' x := fun x => by rw [← he, e.apply_symm_apply]

theorem multiplicativelyIndependentValues_map {m : ℕ} {x : Fin m → K} (h : Desingularization.MultiplicativelyIndependentValues v x) :
    Desingularization.MultiplicativelyIndependentValues v' (fun i => e (x i)) := by
  refine ⟨fun i => by simpa using h.1 i, fun a ha => h.2 a ?_⟩
  simpa [he] using ha

theorem algebraicIndependentResidues_map {m : ℕ} {W : Fin m → K} (h : Desingularization.AlgebraicIndependentResidues k v W) :
    Desingularization.AlgebraicIndependentResidues k v' (fun i => e (W i)) := by
  intro P hP
  have : MvPolynomial.aeval (fun i => e (W i)) P = e (MvPolynomial.aeval W P) :=
    (MvPolynomial.comp_aeval_apply W (e : K →ₐ[k] K') P).symm
  rw [this, he]
  exact h P hP

theorem rationalRank_eq : Desingularization.rationalRank v = Desingularization.rationalRank v' := by
  unfold Desingularization.rationalRank
  congr 1
  ext m
  constructor
  · rintro ⟨x, hx⟩; exact ⟨_, multiplicativelyIndependentValues_map e he hx⟩
  · rintro ⟨x, hx⟩; exact ⟨_, multiplicativelyIndependentValues_map e.symm (valuation_symm_apply e he) hx⟩

theorem residueTrdeg_eq : Desingularization.residueTrdeg k v = Desingularization.residueTrdeg k v' := by
  unfold Desingularization.residueTrdeg
  congr 1
  ext m
  constructor
  · rintro ⟨x, hx⟩; exact ⟨_, algebraicIndependentResidues_map e he hx⟩
  · rintro ⟨x, hx⟩; exact ⟨_, algebraicIndependentResidues_map e.symm (valuation_symm_apply e he) hx⟩

theorem isRankOneFunctionFieldValuation_map (h : Desingularization.IsRankOneFunctionFieldValuation k v) : Desingularization.IsRankOneFunctionFieldValuation k v' := by
  obtain ⟨h1, h2, x, hx0, hx1⟩ := h
  refine ⟨(Algebra.EssFiniteType.iff_of_algEquiv e).1 h1, fun c hc => ?_, e x, by rwa [he],
    by rwa [he]⟩
  rw [← e.commutes c, he]
  exact h2 c hc

theorem isRegularLocalModel_map {R : Subalgebra k K} {m : ℕ} {z : Fin m → R} (h : Desingularization.IsRegularLocalModel v R z) :
    Desingularization.IsRegularLocalModel v' (R.map (e : K →ₐ[k] K')) (fun i => e.subalgebraMap R (z i)) := by
  obtain ⟨hreg, hfin, hfr, hle, hmax, hspan, hdim⟩ := h
  set φ := e.subalgebraMap R
  have := hreg
  have : IsRegularLocalRing (R.map (e : K →ₐ[k] K')) :=
    IsRegularLocalRing.of_ringEquiv φ.toRingEquiv
  refine ⟨this, (Algebra.EssFiniteType.iff_of_algEquiv φ).1 hfin, ?_, ?_, ?_, ?_, ?_⟩
  · refine IsFractionRing.of_field _ K' fun z => ?_
    obtain ⟨a, b, -, hab⟩ := IsFractionRing.div_surjective R (e.symm z)
    refine ⟨φ a, φ b, ?_⟩
    have := congrArg e hab
    rw [map_div₀, e.apply_symm_apply] at this
    exact this.symm
  · intro x
    obtain ⟨y, rfl⟩ := φ.surjective x
    show v' (e y) ≤ 1
    rw [he]; exact hle y
  · intro x
    obtain ⟨y, rfl⟩ := φ.surjective x
    show φ y ∈ maximalIdeal _ ↔ v' (e y) < 1
    rw [he, ← hmax y]
    simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact not_congr (isUnit_map_iff φ y)
  · rw [← map_ringEquiv_maximalIdeal φ.toRingEquiv, ← hspan, Ideal.map_span]
    congr 1
    ext y
    simp
  · rw [← ringKrullDim_eq_of_ringEquiv φ.toRingEquiv]; exact hdim

theorem isUnitTimesMonomial_map {R : Subalgebra k K} {m : ℕ} {x : Fin m → R} {ψ : K} (h : Desingularization.IsUnitTimesMonomial R x ψ) :
    Desingularization.IsUnitTimesMonomial (R.map (e : K →ₐ[k] K')) (fun i => e.subalgebraMap R (x i)) (e ψ) := by
  obtain ⟨u, a, rfl⟩ := h
  refine ⟨Units.map (e.subalgebraMap R).toRingEquiv.toMonoidHom u, a, ?_⟩
  simp only [map_mul, map_prod, map_zpow₀]
  rfl

theorem isLocalizationOfMonomialQuotientAlgebra_map {A R : Subalgebra k K} {A' : Subalgebra k K'}
    (hA : A.map (e : K →ₐ[k] K') = A') {r : ℕ} {x : Fin r → R} (h : Desingularization.IsLocalizationOfMonomialQuotientAlgebra v A R x) :
    Desingularization.IsLocalizationOfMonomialQuotientAlgebra v' A' (R.map (e : K →ₐ[k] K')) (fun i => e.subalgebraMap R (x i)) := by
  subst hA
  classical
  obtain ⟨s, b, hs, hb, hmb, hB, hR⟩ := h
  refine ⟨s.image e, e b, ?_, Subalgebra.mem_map.2 ⟨b, hb, rfl⟩, isUnitTimesMonomial_map e he hmb, ?_⟩
  · intro a ha
    obtain ⟨a0, ha0, rfl⟩ := Finset.mem_image.1 ha
    exact Subalgebra.mem_map.2 ⟨a0, hs a0 ha0, rfl⟩
  have hBm : A.map (e : K →ₐ[k] K') ⊔
      Algebra.adjoin k ((fun a => a / e b) '' ((s.image e : Finset K') : Set K')) =
      (A ⊔ Algebra.adjoin k ((fun a => a / b) '' (s : Set K))).map (e : K →ₐ[k] K') := by
    rw [Algebra.map_sup, AlgHom.map_adjoin, Finset.coe_image, Set.image_image, Set.image_image]
    simp [map_div₀]
  dsimp only
  rw [hBm]
  refine ⟨fun f hf => ?_, fun f => ⟨fun hf => ?_, ?_⟩⟩
  · obtain ⟨g, hg, rfl⟩ := Subalgebra.mem_map.1 hf
    rw [AlgEquiv.coe_toAlgHom, he]
    exact hB g hg
  · obtain ⟨g0, hg0, rfl⟩ := Subalgebra.mem_map.1 hf
    obtain ⟨g, hg, h', hh', hv1, hgh⟩ := (hR g0).1 hg0
    exact ⟨e g, Subalgebra.mem_map.2 ⟨g, hg, rfl⟩, e h', Subalgebra.mem_map.2 ⟨h', hh', rfl⟩,
      by rw [he, hv1], by rw [AlgEquiv.coe_toAlgHom, hgh, map_div₀]⟩
  · rintro ⟨g, hg, h', hh', hv1, rfl⟩
    obtain ⟨g0, hg0, rfl⟩ := Subalgebra.mem_map.1 hg
    obtain ⟨h0, hh0, rfl⟩ := Subalgebra.mem_map.1 hh'
    rw [AlgEquiv.coe_toAlgHom, he] at hv1
    exact Subalgebra.mem_map.2 ⟨g0 / h0, (hR _).2 ⟨g0, hg0, h0, hh0, hv1, rfl⟩, map_div₀ _ _ _⟩

theorem monomialChartUniformization_map (h : Desingularization.MonomialChartUniformization k v) : Desingularization.MonomialChartUniformization k v' := by
  intro A' hfg hfr hle Ψ' hΨ'
  classical
  set A := A'.map (e.symm : K' →ₐ[k] K) with hAdef
  have hAA : A.map (e : K →ₐ[k] K') = A' := by
    ext f
    simp [A, Subalgebra.mem_map]
  have hfgA : A.FG := hfg.map _
  have hfrA : IsFractionRing A K := by
    refine IsFractionRing.of_field _ _ fun z => ?_
    obtain ⟨a, b, -, hab⟩ := IsFractionRing.div_surjective A' (e z)
    refine ⟨(e.symm.subalgebraMap A') a, (e.symm.subalgebraMap A') b, ?_⟩
    have := congrArg e.symm hab
    rw [map_div₀, e.symm_apply_apply] at this
    exact this.symm
  have hleA : ∀ f ∈ A, v f ≤ 1 := fun f hf => by
    obtain ⟨g, hg, rfl⟩ := Subalgebra.mem_map.1 hf
    rw [AlgEquiv.coe_toAlgHom, valuation_symm_apply e he]
    exact hle g hg
  have hΨ : 0 ∉ Ψ'.image e.symm := by
    intro h0
    obtain ⟨y, hy, hy0⟩ := Finset.mem_image.1 h0
    rw [map_eq_zero_iff _ e.symm.injective] at hy0
    exact hΨ' (hy0 ▸ hy)
  obtain ⟨R, x, ⟨⟨c, y, hreg⟩, hvi, W, hW⟩, hAR, hden, hmon⟩ := h A hfgA hfrA hleA _ hΨ
  have hr := rationalRank_eq e he
  have hs := residueTrdeg_eq e he
  show ∃ (R' : Subalgebra k K') (x' : Fin (Desingularization.rationalRank v') → R'),
    ((∃ (c : ℕ) (y : Fin c → R'), Desingularization.IsRegularLocalModel v' R' (Fin.append x' y)) ∧
      Desingularization.MultiplicativelyIndependentValues v' (fun i => (x' i : K')) ∧
      ∃ W : Fin (Desingularization.residueTrdeg k v') → R', Desingularization.AlgebraicIndependentResidues k v' (fun i => (W i : K'))) ∧
    A' ≤ R' ∧ Desingularization.IsLocalizationOfMonomialQuotientAlgebra v' A' R' x' ∧ ∀ ψ ∈ Ψ', Desingularization.IsUnitTimesMonomial R' x' ψ ∧ (v' ψ ≤ 1 → ψ ∈ R')
  rw [← hr, ← hs]
  refine ⟨R.map (e : K →ₐ[k] K'), fun i => e.subalgebraMap R (x i),
    ⟨⟨c, fun j => e.subalgebraMap R (y j), ?_⟩, multiplicativelyIndependentValues_map e he hvi,
      fun j => e.subalgebraMap R (W j), algebraicIndependentResidues_map e he hW⟩, ?_, isLocalizationOfMonomialQuotientAlgebra_map e he hAA hden,
    fun ψ hψ => ?_⟩
  · have hfun : (Fin.append (fun i => e.subalgebraMap R (x i)) fun j => e.subalgebraMap R (y j)) =
        fun i => e.subalgebraMap R (Fin.append x y i) := by
      funext i
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp [Fin.append_left, Fin.append_right]
    rw [hfun]
    exact isRegularLocalModel_map e he hreg
  · rw [← hAA]
    exact Subalgebra.map_mono hAR
  · have hψ' : e.symm ψ ∈ Ψ'.image e.symm := Finset.mem_image_of_mem _ hψ
    obtain ⟨hm, hin⟩ := hmon _ hψ'
    refine ⟨by simpa using isUnitTimesMonomial_map e he hm, fun hv => ?_⟩
    have : v (e.symm ψ) ≤ 1 := by rw [valuation_symm_apply e he]; exact hv
    exact Subalgebra.mem_map.2 ⟨_, hin this, e.apply_symm_apply ψ⟩

end Desingularization.SemistableReduction.ImmediateExtensions.AlgClosedValuationExtension
