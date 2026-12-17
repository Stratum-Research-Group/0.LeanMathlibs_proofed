import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.GaussExtensionLocalUniformization
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.MoveAlgebraicity
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ : Type}

theorem isCarriedBy_of_dominates (τ : K → MvPowerSeries σ K) {R R' S : Subalgebra k K} (hD : Dominates R' R)
    (hC : IsCarriedBy R S τ) : IsCarriedBy R' S τ := by
  obtain ⟨hSR, hK, hT, hsep⟩ := hC
  obtain ⟨t, htS, htR, hrat, hkt⟩ := hT
  exact ⟨hSR.trans hD.1, hK, ⟨t, htS, hD.2 htR, hrat, hkt⟩, hsep⟩

noncomputable def mvPowerSeriesCoeffIn (S : Subalgebra k K) (σ : Type) : Subalgebra k (MvPowerSeries σ K) where
  carrier := {F | HasCoeffsIn (S : Set K) F}
  mul_mem' {F G} hF hG d := by
    classical
    rw [coeff_mul]; exact Subalgebra.sum_mem _ fun p _ => Subalgebra.mul_mem _ (hF _) (hG _)
  add_mem' {F G} hF hG d := by rw [map_add]; exact Subalgebra.add_mem _ (hF d) (hG d)
  algebraMap_mem' c d := by
    classical
    rw [MvPowerSeries.algebraMap_apply, coeff_C]
    split_ifs
    · exact Subalgebra.algebraMap_mem _ _
    · exact Subalgebra.zero_mem _

theorem mem_mvPowerSeriesCoeffIn {S : Subalgebra k K} {F : MvPowerSeries σ K} : F ∈ mvPowerSeriesCoeffIn S σ ↔ HasCoeffsIn (S : Set K) F := Iff.rfl

theorem polynomialSubalgebra_le_mvPowerSeriesCoeffIn (S : Subalgebra k K) : polynomialSubalgebra S σ ≤ mvPowerSeriesCoeffIn S σ := by
  unfold polynomialSubalgebra; rw [Algebra.adjoin_le_iff]
  classical
  rintro F (⟨s, hs, rfl⟩ | ⟨j, rfl⟩) d
  · rw [coeff_C]; split_ifs
    · exact hs
    · exact Subalgebra.zero_mem _
  · rw [coeff_X]; split_ifs
    · exact Subalgebra.one_mem _
    · exact Subalgebra.zero_mem _

theorem mapAlgHom_apply (i : K →ₐ[k] K') (F : MvPowerSeries σ K) :
    MvPowerSeries.mapAlgHom i F = MvPowerSeries.map (i : K →+* K') F := rfl

theorem map_mem_nonUnitsIn (i : K →ₐ[k] K') {R : Subalgebra k K} {R' : Subalgebra k K'} (h : Dominates R' (R.map i)) {f : K}
    (hf : f ∈ nonUnitsIn R) : i f ∈ nonUnitsIn R' := by
  refine h.2 ⟨⟨f, hf.1, rfl⟩, fun hu => hf.2 ⟨hf.1, fun h0 => hu.2.1 (by simp [h0]), ?_⟩⟩
  obtain ⟨g, hg, he⟩ := hu.2.2
  rw [← map_inv₀] at he
  rw [← i.toRingHom.injective he]; exact hg

section
variable (A : Subalgebra k K)

theorem coe_mem_mvPowerSeriesCoeffIn {h : MvPolynomial σ K} (hh : ∀ d, h.coeff d ∈ A) : (h : MvPowerSeries σ K) ∈ mvPowerSeriesCoeffIn A σ :=
  fun d => by rw [MvPolynomial.coeff_coe]; exact hh d

theorem coeff_mem_of_coe_mem_mvPowerSeriesCoeffIn {h : MvPolynomial σ K} (hh : (h : MvPowerSeries σ K) ∈ mvPowerSeriesCoeffIn A σ) : ∀ d, h.coeff d ∈ A :=
  fun d => by have := hh d; rwa [MvPolynomial.coeff_coe] at this

theorem coeff_zero_mul_eq_one (h₁ h₂ : MvPolynomial σ K) (e₁ : h₁.coeff 0 = 1) (e₂ : h₂.coeff 0 = 1) : (h₁ * h₂).coeff 0 = 1 := by
  classical
  have h := map_mul (MvPolynomial.constantCoeff (R := K) (σ := σ)) h₁ h₂
  simp only [MvPolynomial.constantCoeff_eq] at h; rw [h, e₁, e₂, one_mul]

theorem isRationalModulo_C {t a : K} (ha : a ∈ A) : IsRationalModulo (A : Set K) t (C a : MvPowerSeries σ K) := by
  classical
  refine ⟨1, MvPolynomial.C a, 0, fun d => ?_, fun d => ?_, by simp, fun d => by simp [A.zero_mem], by simp⟩
  · rw [MvPolynomial.coeff_one]; split_ifs
    · exact A.one_mem
    · exact A.zero_mem
  · rw [MvPolynomial.coeff_C]; split_ifs
    · exact ha
    · exact A.zero_mem

theorem isRationalModulo_add {t : K} {F G : MvPowerSeries σ K} (hF : IsRationalModulo (A : Set K) t F)
    (hG : IsRationalModulo (A : Set K) t G) : IsRationalModulo (A : Set K) t (F + G) := by
  obtain ⟨h1, P1, G1, hh1, hP1, e1, hG1, q1⟩ := hF
  obtain ⟨h2, P2, G2, hh2, hP2, e2, hG2, q2⟩ := hG
  have c1 := coe_mem_mvPowerSeriesCoeffIn A hh1; have c2 := coe_mem_mvPowerSeriesCoeffIn A hh2; have d1 := coe_mem_mvPowerSeriesCoeffIn A hP1; have d2 := coe_mem_mvPowerSeriesCoeffIn A hP2
  refine ⟨h1 * h2, h2 * P1 + h1 * P2, (h2 : MvPowerSeries σ K) * G1 + (h1 : MvPowerSeries σ K) * G2,
    coeff_mem_of_coe_mem_mvPowerSeriesCoeffIn A ?_, coeff_mem_of_coe_mem_mvPowerSeriesCoeffIn A ?_, coeff_zero_mul_eq_one h1 h2 e1 e2, mem_mvPowerSeriesCoeffIn.1 ((mvPowerSeriesCoeffIn A σ).add_mem
      ((mvPowerSeriesCoeffIn A σ).mul_mem c2 (mem_mvPowerSeriesCoeffIn.2 hG1)) ((mvPowerSeriesCoeffIn A σ).mul_mem c1 (mem_mvPowerSeriesCoeffIn.2 hG2))), ?_⟩
  · rw [MvPolynomial.coe_mul]; exact (mvPowerSeriesCoeffIn A σ).mul_mem c1 c2
  · rw [MvPolynomial.coe_add, MvPolynomial.coe_mul, MvPolynomial.coe_mul]
    exact (mvPowerSeriesCoeffIn A σ).add_mem ((mvPowerSeriesCoeffIn A σ).mul_mem c2 d1) ((mvPowerSeriesCoeffIn A σ).mul_mem c1 d2)
  · rw [MvPolynomial.coe_mul, MvPolynomial.coe_add, MvPolynomial.coe_mul, MvPolynomial.coe_mul]
    linear_combination (h2 : MvPowerSeries σ K) * q1 + (h1 : MvPowerSeries σ K) * q2

theorem isRationalModulo_mul {t : K} (ht : t ∈ A) {F G : MvPowerSeries σ K} (hF : IsRationalModulo (A : Set K) t F)
    (hG : IsRationalModulo (A : Set K) t G) : IsRationalModulo (A : Set K) t (F * G) := by
  obtain ⟨h1, P1, G1, hh1, hP1, e1, hG1, q1⟩ := hF
  obtain ⟨h2, P2, G2, hh2, hP2, e2, hG2, q2⟩ := hG
  have c1 := coe_mem_mvPowerSeriesCoeffIn A hh1; have c2 := coe_mem_mvPowerSeriesCoeffIn A hh2; have d1 := coe_mem_mvPowerSeriesCoeffIn A hP1; have d2 := coe_mem_mvPowerSeriesCoeffIn A hP2
  have hCt : (C t : MvPowerSeries σ K) ∈ mvPowerSeriesCoeffIn A σ := by
    classical
    intro d; rw [coeff_C]; split_ifs
    · exact ht
    · exact A.zero_mem
  refine ⟨h1 * h2, P1 * P2, G1 * (P2 : MvPowerSeries σ K) + (P1 : MvPowerSeries σ K) * G2 + C t * G1 * G2,
    coeff_mem_of_coe_mem_mvPowerSeriesCoeffIn A ?_, coeff_mem_of_coe_mem_mvPowerSeriesCoeffIn A ?_, coeff_zero_mul_eq_one h1 h2 e1 e2, mem_mvPowerSeriesCoeffIn.1 ((mvPowerSeriesCoeffIn A σ).add_mem ((mvPowerSeriesCoeffIn A σ).add_mem
      ((mvPowerSeriesCoeffIn A σ).mul_mem (mem_mvPowerSeriesCoeffIn.2 hG1) d2) ((mvPowerSeriesCoeffIn A σ).mul_mem d1 (mem_mvPowerSeriesCoeffIn.2 hG2)))
      ((mvPowerSeriesCoeffIn A σ).mul_mem ((mvPowerSeriesCoeffIn A σ).mul_mem hCt (mem_mvPowerSeriesCoeffIn.2 hG1)) (mem_mvPowerSeriesCoeffIn.2 hG2))), ?_⟩
  · rw [MvPolynomial.coe_mul]; exact (mvPowerSeriesCoeffIn A σ).mul_mem c1 c2
  · rw [MvPolynomial.coe_mul]; exact (mvPowerSeriesCoeffIn A σ).mul_mem d1 d2
  · rw [MvPolynomial.coe_mul, MvPolynomial.coe_mul]
    linear_combination ((h2 : MvPowerSeries σ K) * G) * q1 + ((P1 : MvPowerSeries σ K) + C t * G1) * q2

end

theorem isRationalModulo_mapAlgHom (i : K →ₐ[k] K') {A : Subalgebra k K} {A' : Subalgebra k K'} (hA : ∀ x ∈ A, i x ∈ A') {t : K}
    {F : MvPowerSeries σ K} (hF : IsRationalModulo (A : Set K) t F) :
    IsRationalModulo (A' : Set K') (i t) (MvPowerSeries.mapAlgHom i F) := by
  obtain ⟨h, P, G, hh, hP, e0, hG, q⟩ := hF
  have hc : ∀ Q : MvPolynomial σ K, ((MvPolynomial.map (i : K →+* K') Q : MvPolynomial σ K') : MvPowerSeries σ K') =
      MvPowerSeries.mapAlgHom i (Q : MvPowerSeries σ K) := fun Q => by
    ext d; rw [mapAlgHom_apply, coeff_map, MvPolynomial.coeff_coe, MvPolynomial.coeff_coe, MvPolynomial.coeff_map]
  refine ⟨MvPolynomial.map (i : K →+* K') h, MvPolynomial.map (i : K →+* K') P, MvPowerSeries.mapAlgHom i G,
    fun d => by rw [MvPolynomial.coeff_map]; exact hA _ (hh d),
    fun d => by rw [MvPolynomial.coeff_map]; exact hA _ (hP d),
    by rw [MvPolynomial.coeff_map, e0, map_one],
    fun d => by rw [mapAlgHom_apply, coeff_map]; exact hA _ (hG d), ?_⟩
  have hC' : MvPowerSeries.mapAlgHom (σ := σ) i (C t) = C (i t) := by
    rw [mapAlgHom_apply, map_C]; rfl
  rw [hc, hc, ← map_mul, ← map_sub, q, map_mul, hC']

theorem isCarriedBy_adjoin_of_isExtensionFixing {ι : Type} (i : K →ₐ[k] K') (v : ι → K') (τ : PowerSeriesHom k K σ)
    (τ' : PowerSeriesHom k K' σ) {R S : Subalgebra k K} {R' : Subalgebra k K'} (hR' : IsLocalSubalgebra R') (hE : IsExtensionFixing i v τ τ')
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤)
    (hD : Dominates R' (R.map i)) (hv : ∀ a, v a ∈ R') (hC : IsCarriedBy R S τ) :
    IsCarriedBy R' (Algebra.adjoin k (i '' (S : Set K) ∪ Set.range v)) τ' := by
  set S' := Algebra.adjoin k (i '' (S : Set K) ∪ Set.range v) with hS'def
  obtain ⟨hSR, hK, hT, hsep⟩ := hC
  obtain ⟨t, htS, htR, hrat, hkt⟩ := hT
  obtain ⟨S₀, hS₀, hS₀r⟩ := hsep
  set Φ := MvPowerSeries.mapAlgHom (σ := σ) i with hΦ
  have hS : ∀ s ∈ S, i s ∈ S' := fun s hs => Algebra.subset_adjoin (Or.inl ⟨s, hs, rfl⟩)
  have hva : ∀ a, v a ∈ S' := fun a => Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)
  have hcΦ : ∀ F d, coeff d (Φ F) = i (coeff d F) := fun F d => by rw [hΦ, mapAlgHom_apply, coeff_map]; rfl
  have hτ : ∀ f, τ' (i f) = Φ (τ f) := fun f => by ext d; rw [hE.1, hcΦ]
  have hS'R' : S' ≤ R' := Algebra.adjoin_le (by
    rintro x (⟨s, hs, rfl⟩ | ⟨a, rfl⟩)
    · exact hD.1 ⟨s, hSR hs, rfl⟩
    · exact hv a)
  have hCΦ : ∀ x : K, (C (i x) : MvPowerSeries σ K') = Φ (C x) := fun x => by
    classical
    ext d; rw [hcΦ, coeff_C, coeff_C]; split_ifs <;> simp
  have htS' : i t ∈ S' := hS t htS
  refine ⟨hS'R', fun f hf => ?_, ⟨i t, htS', map_mem_nonUnitsIn i hD htR, fun f hf n => ?_, fun c => ?_⟩, ?_⟩
  · refine mem_mvPowerSeriesCoeffIn.1 ?_
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨s, hs, rfl⟩ | ⟨a, rfl⟩
      · rw [hτ]; intro d; rw [hcΦ]; exact hS _ (hK s hs d)
      · classical
        rw [hE.2]; intro d; rw [coeff_C]; split_ifs
        · exact hva a
        · exact S'.zero_mem
    | algebraMap c =>
      rw [← i.commutes c, hτ]; intro d; rw [hcΦ]; exact hS _ (hK _ (S.algebraMap_mem c) d)
    | add x y _ _ hx hy => rw [map_add]; exact (mvPowerSeriesCoeffIn S' σ).add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact (mvPowerSeriesCoeffIn S' σ).mul_mem hx hy
  · induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨s, hs, rfl⟩ | ⟨a, rfl⟩
      · rw [hτ]; have h := isRationalModulo_mapAlgHom i hS (hrat s hs n); rwa [map_pow] at h
      · rw [hE.2]; exact isRationalModulo_C S' (hva a)
    | algebraMap c =>
      rw [← i.commutes c, hτ]; have h := isRationalModulo_mapAlgHom i hS (hrat _ (S.algebraMap_mem c) n); rwa [map_pow] at h
    | add x y _ _ hx hy => rw [map_add]; exact isRationalModulo_add S' hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact isRationalModulo_mul S' (S'.pow_mem htS' n) hx hy
  · obtain ⟨G, hG, he⟩ := hkt c
    refine ⟨Φ G, fun d => by rw [hcΦ]; exact hS _ (hG d), ?_⟩
    rw [← i.commutes c, hτ, hCΦ, hCΦ, ← map_sub, he, map_mul]
  · have hpK : ringExpChar K' = ringExpChar K := by rw [Desingularization.LogResolution.ringExpChar_eq_of_algebra k K', Desingularization.LogResolution.ringExpChar_eq_of_algebra k K]
    obtain ⟨hp, -, hgenK⟩ := hS₀
    refine ⟨i '' S₀ ∪ Set.range v, ⟨hpK ▸ hp, fun _ _ => Algebra.mem_top, fun f _ => ?_⟩, ?_⟩
    · set T := Subring.closure ({x | ∃ g ∈ (⊤ : Subalgebra k K'), x = g ^ ringExpChar K'} ∪ (i '' S₀ ∪ Set.range v))
        with hTdef
      have hpow : ∀ g : K', g ^ ringExpChar K' ∈ T := fun g => Subring.subset_closure (Or.inl ⟨g, Algebra.mem_top, rfl⟩)
      have hiT : ∀ x : K, i x ∈ T := by
        intro x
        have hx : (i : K →+* K') x ∈ (Subring.closure ({y | ∃ g ∈ (⊤ : Subalgebra k K), y = g ^ ringExpChar K} ∪ S₀)).map
            (i : K →+* K') := ⟨x, hgenK x Algebra.mem_top, rfl⟩
        rw [RingHom.map_closure] at hx
        refine Subring.closure_mono ?_ hx
        rintro _ ⟨y, hy | hy, rfl⟩
        · obtain ⟨g, -, rfl⟩ := hy
          exact Or.inl ⟨i g, Algebra.mem_top, by rw [hpK]; exact map_pow (i : K →+* K') g _⟩
        · exact Or.inr (Or.inl ⟨y, hy, rfl⟩)
      have hvT : ∀ a, v a ∈ T := fun a => Subring.subset_closure (Or.inr (Or.inr ⟨a, rfl⟩))
      obtain ⟨q, hq⟩ : ∃ q, ringExpChar K' = q + 1 := ⟨ringExpChar K' - 1, by omega⟩
      let F : Subfield K' := { T with
        inv_mem' := fun x hx => by
          by_cases h0 : x = 0
          · rw [h0, inv_zero]; exact T.zero_mem
          · have e : x⁻¹ = x ^ q * x⁻¹ ^ ringExpChar K' := by
              rw [hq, pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ h0, one_pow, one_mul]
            rw [e]; exact T.mul_mem (T.pow_mem hx _) (hpow _) }
      let L : IntermediateField k K' := F.toIntermediateField fun c => by
        show algebraMap k K' c ∈ T
        rw [← i.commutes c]; exact hiT _
      have hle : IntermediateField.adjoin k (Set.range i ∪ Set.range v) ≤ L := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ (⟨x, rfl⟩ | ⟨a, rfl⟩)
        · exact hiT x
        · exact hvT a
      rw [hgen] at hle
      exact hle IntermediateField.mem_top
    · have etop : ∀ {M : Type u} [Field M] [Algebra k M], ((⊤ : Subalgebra k M) : Set M) = Set.univ :=
        fun {_ _ _} => Algebra.coe_top
      rintro f (⟨s, hs, rfl⟩ | ⟨a, rfl⟩)
      · rw [hτ]
        have h := isRationalModulo_mapAlgHom i (A := ⊤) (A' := ⊤) (fun _ _ => Algebra.mem_top) (t := 0)
          (by rw [etop]; exact hS₀r s hs)
        rwa [map_zero, etop] at h
      · rw [hE.2]
        have h := isRationalModulo_C (⊤ : Subalgebra k K') (σ := σ) (t := 0) (Algebra.mem_top (x := v a))
        rwa [etop] at h

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.MoveAlgebraicity
