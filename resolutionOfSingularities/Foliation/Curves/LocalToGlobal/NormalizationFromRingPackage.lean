import Foliation.Curves.LocalToGlobal.KummerStageOutput

universe u

namespace Foliation.Curves.LocalToGlobal

open IsLocalRing Local.Derivations LocalToGlobal Statement.CompleteModels GlobalStep

def GradedNormalizationExists : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K), D ≠ 0 →
    ∀ (sX : ℕ) (AX : Fin sX → Subalgebra k K), IsCompleteModel k AX → IsSmoothModel k AX →
    ∀ W : Desingularization.LogRegularModels.Model k K, IsPrincipalizingBlowupModel D (spaceOfAffineCharts AX) W →
    ∀ (hW : Desingularization.LogRegularModels.IsNormalVariety W) (β : Desingularization.LogRegularModels.IdealSheaf k K) (hβ : Desingularization.LogRegularModels.IsCoherentIdeal W β),
      Desingularization.LogRegularModels.IsCosupportedIn W β (Desingularization.LogRegularModels.pullback (spaceOfAffineCharts AX) (nonGoodLocusIdeal D (spaceOfAffineCharts AX))) →
    ∀ w ∈ (GradedVarietyWithBoundary.ofVariety W hW β hβ).normalizedTubePoints, IsVeryGood D (spaceOfAffineCharts AX) W w.R →
    ∀ (A₀ : Subalgebra k K) (fπ l : K),
      Desingularization.LogRegularModels.IsAffineChart A₀ → Desingularization.LogRegularModels.spec A₀ ⊆ W → (∃ R ∈ Desingularization.LogRegularModels.spec A₀, w.HasCenter R) →
      w.R ∈ Desingularization.LogRegularModels.spec A₀ → fπ ∈ A₀ → fπ ≠ 0 →
      (∀ R ∈ Desingularization.LogRegularModels.spec A₀, Desingularization.LogRegularModels.pullback (spaceOfAffineCharts AX) (nonGoodLocusIdeal D (spaceOfAffineCharts AX)) R = Desingularization.LogRegularModels.spanIn R {fπ}) →
      (∀ R ∈ Desingularization.LogRegularModels.spec A₀, ∀ R₀ ∈ spaceOfAffineCharts AX, Desingularization.LogRegularModels.Dominates R R₀ → IsLocalGeneratorAt k D R₀ l) →
    ∀ (Ω E : Type u) [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
      (S : StrictHenselianSetting k Ω E) (ι : K →ₐ[k] E), IsSettingOverPoint w A₀ S ι →
      (∀ a : K, S.foliationDerivation (ι a) = ι (l * D a)) →
      ∃ (r' m : ℕ) (hr : r' ≤ S.dim) (n : Fin S.dim → E) (Osharp : Subalgebra k E) (c0 : Fin S.dim → ℤ) (ρ : E → Ω)
        (api : Fin S.dim → ℕ),
        let S0 : StrictHenselianSetting k Ω E :=
          { S with numRoots := r', rootDegree := m, regularParams := n, kummerNormalization := Osharp, divisorExponent := c0, residueEval := ρ }

        0 < m ∧ (∀ i : Fin S.dim, (i : ℕ) < r' → n i ^ m ∈ S.localRing) ∧ (∀ i : Fin S.dim, (i : ℕ) < r' → n i ≠ 0) ∧
        (Osharp : Set E) =
          {h | h ∈ IntermediateField.adjoin S.functionField {v | ∃ i : Fin S.dim, (i : ℕ) < r' ∧ v = n i} ∧ IsIntegral S.localRing h} ∧
        (∀ l : Fin S.dim, r' ≤ (l : ℕ) → c0 l = 0) ∧

        ∃ (_ : IsRegularLocalRing Osharp), ringKrullDim Osharp = S.dim ∧ IsIntegrallyClosed Osharp ∧
        Module.finrank (ResidueField Osharp) (CotangentSpace Osharp) = S.dim ∧
        ∃ (u : Fin r' → Osharp) (hu : ∀ i, u i ∈ maximalIdeal Osharp),
          (∀ i, (u i : E) = n (Fin.castLE hr i)) ∧
          LinearIndependent (ResidueField Osharp) (fun i => (maximalIdeal Osharp).toCotangent ⟨u i, hu i⟩) ∧

        ∃ (hδ : ∀ x ∈ Osharp, S0.normalizedDerivation x ∈ Osharp), Statement.RankOne.IsLogCanonical k (restrictDerivationToSubalgebra Osharp S0.normalizedDerivation hδ) ∧
          (∃ a : Fin r' → Osharp, ∀ i, restrictDerivationToSubalgebra Osharp S0.normalizedDerivation hδ (u i) = a i * u i) ∧

        ∃ (Ξ : Type u) (_ : AddCommGroup Ξ) (_ : DecidableEq Ξ) (_ : Fintype Ξ) (𝒜 : Ξ → AddSubgroup Osharp)
          (_ : GradedRing 𝒜),
          (∀ χ ≠ 0, ∀ x ∈ 𝒜 χ, x ∈ maximalIdeal Osharp) ∧ (∃ χu : Fin r' → Ξ, ∀ i, u i ∈ 𝒜 (χu i)) ∧
          (∃ ξ : Ξ, ∀ χ, ∀ x ∈ 𝒜 χ, restrictDerivationToSubalgebra Osharp S0.normalizedDerivation hδ x ∈ 𝒜 (χ + ξ)) ∧
          (∀ χ, ∀ x ∈ 𝒜 χ, ∃ c ∈ S.functionField, ∃ b : Fin S.dim → ℤ, (∀ i : Fin S.dim, r' ≤ (i : ℕ) → b i = 0) ∧
            (x : E) = c * ∏ i, n i ^ b i) ∧

        (∀ a ∈ Osharp, ∀ b ∈ Osharp, ρ (a + b) = ρ a + ρ b) ∧
        (∀ a ∈ Osharp, ∀ b ∈ Osharp, ρ (a * b) = ρ a * ρ b) ∧
        (∀ c : k, ρ (algebraMap k E c) = algebraMap k Ω c) ∧
        (∀ h ∈ Osharp, ρ h ∈ S.residueField) ∧ (∀ a ∈ S.residueField, ∃ h ∈ Osharp, ρ h = a) ∧
        (∀ h ∈ Osharp, ρ h = 0 ↔ (h = 0 ∨ h⁻¹ ∉ Osharp)) ∧ (∀ h ∈ S.localRing, ρ h = S.residueMap h) ∧

        (∀ i : Fin S.dim, (i : ℕ) < r' → 0 < api i) ∧ (∀ i : Fin S.dim, r' ≤ (i : ℕ) → api i = 0) ∧
        ι fπ / ∏ i, n i ^ api i ∈ Osharp ∧ ι fπ / ∏ i, n i ^ api i ≠ 0 ∧ (ι fπ / ∏ i, n i ^ api i)⁻¹ ∈ Osharp

theorem mem_maximalIdeal_iff_inv_not_mem {k F : Type*} [Field k] [Field F] [Algebra k F] (A : Subalgebra k F) [IsLocalRing A]
    (x : A) : x ∈ maximalIdeal A ↔ ((x : F) = 0 ∨ (x : F)⁻¹ ∉ A) := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro hx
    by_contra h
    push Not at h
    exact hx ⟨⟨x, ⟨_, h.2⟩, Subtype.ext (mul_inv_cancel₀ h.1), Subtype.ext (inv_mul_cancel₀ h.1)⟩, rfl⟩
  · rintro (h | h) ⟨v, hv⟩
    · have := congrArg (fun z : A => (z : F)) v.mul_inv
      simp only [hv, h, Subalgebra.coe_mul, zero_mul, OneMemClass.coe_one] at this
      exact zero_ne_one this
    · apply h
      have h1 := congrArg (fun z : A => (z : F)) v.mul_inv
      simp only [hv, Subalgebra.coe_mul, OneMemClass.coe_one] at h1
      have : (x : F)⁻¹ = ((v⁻¹ : Aˣ) : A) := by
        rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ (fun h0 => by simp [h0] at h1)]
        rw [mul_comm]; exact h1
      rw [this]; exact ((v⁻¹ : Aˣ) : A).2

theorem existsKummerNormalizedSetting_of_gradedNormalizationExists (hP : GradedNormalizationExists.{u}) : ExistsKummerNormalizedSetting.{u} := by
  intro k K _ _ _ _ D hD sX AX hc hs W hWA hW β hβ hcos w hw hVG A₀ fπ l hA hAW hcen hwR hf hf0 hpull hgen
    Ω E _ _ _ _ _ S ι hB0 hDc
  obtain ⟨r', m, hr, n, Osharp, c0, ρ, api, hm0, hG, hn0, hOeq, hc0, hreg, hdimK, hIC, hdim, u, hu, hu_eq,
    hli, hδ, hgood, ⟨a, hlogA⟩, Ξ, iG, iD, iF, 𝒜, iGr, hm, ⟨χu, hu𝒜⟩, ⟨ξ, hξ⟩, h𝒜, hadd, hmul, halg, hKT,
    honto, hker, hres0, hapi1, hapi2, hv1, hv2, hv3⟩ :=
    hP k K D hD sX AX hc hs W hWA hW β hβ hcos w hw hVG A₀ fπ l hA hAW hcen hwR hf hf0 hpull hgen Ω E S ι hB0 hDc
  haveI := hreg
  have hres : ∀ x : Osharp, x ∈ maximalIdeal Osharp ↔ ρ x = 0 := fun x => by
    rw [mem_maximalIdeal_iff_inv_not_mem, hker x x.2]
  have hev1 : ρ 1 = 1 := by simpa using halg 1
  obtain ⟨n', ps, bl, al, hlt, hOut⟩ :=
    isKummerNormalizedSetting_of_regular_gradedRing (S0 := { S with numRoots := r', rootDegree := m, regularParams := n, kummerNormalization := Osharp, divisorExponent := c0, residueEval := ρ }) 𝒜 hm hr hm0 hG
      hOeq hdimK hc0 hδ ξ hξ u hu_eq χu hu𝒜 hu hli hdim a hlogA hgood hres hadd hev1 hKT
      (fun i => hn0 _ (show ((Fin.castLE hr i : Fin S.dim) : ℕ) < r' from i.2)) h𝒜
  refine ⟨r', m, n', Osharp, c0, ps, bl, al, ρ, api, ?_⟩
  have hprod : ∏ i, n' i ^ api i = ∏ i, n i ^ api i := by
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h : (i : ℕ) < r'
    · rw [hlt i h]
    · rw [hapi2 i (by omega), pow_zero, pow_zero]
  have hO2 := hOut
  obtain ⟨-, -, -, -, hnmem, hregp, -, -, -, -, hδmem, hlog, -⟩ := hO2
  obtain ⟨_, hspan, -⟩ := hregp
  refine ⟨hOut, hIC, hadd, hmul, halg, honto, hker, hres0, hapi1, hapi2, by rw [hprod]; exact hv1,
    by rw [hprod]; exact hv2, by rw [hprod]; exact hv3, fun hB => ?_⟩
  exact exists_residueDerivation_of_normalizedDerivation (updateParameters { S with numRoots := r', rootDegree := m, regularParams := n, kummerNormalization := Osharp, divisorExponent := c0, residueEval := ρ } n' ps bl al)
    hδmem hres hadd hmul halg hKT honto hnmem hspan hlog hB

end Foliation.Curves.LocalToGlobal
