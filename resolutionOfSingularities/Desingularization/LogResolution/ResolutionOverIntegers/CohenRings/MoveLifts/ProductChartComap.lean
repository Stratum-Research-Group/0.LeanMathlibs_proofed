import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.ProductChartAsLocalization
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.WeightedProductChart
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras MvPolynomial

universe u

variable {k Kb K : Type u} [Field k] [Field Kb] [Algebra k Kb] [Field K] [Algebra k K] {N : ℕ}

theorem isUnitIn_comap (ι : Kb →ₐ[k] K) {R' : Subalgebra k K} {x : Kb} (h : IsUnitIn R' (ι x)) : IsUnitIn (R'.comap ι) x := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun hx => h2 (by simp [hx]), ?_⟩
  change ι x⁻¹ ∈ R'
  rwa [map_inv₀]

theorem isLocalSubalgebra_comap (ι : Kb →ₐ[k] K) {R' : Subalgebra k K} (h : IsLocalSubalgebra R') : IsLocalSubalgebra (R'.comap ι) := by
  intro x hx
  rcases h (ι x) hx with h1 | h1
  · exact Or.inl (isUnitIn_comap ι h1)
  · right
    apply isUnitIn_comap ι
    simpa using h1

theorem evalOfSubalgebraCoeffs_mem_spanIn (ι : Kb →ₐ[k] K) (β : Fin N → K) (A : Subalgebra k Kb) {R' : Subalgebra k K}
    (hβ : ∀ b, β b ∈ R') (T : Set K) (Q : MvPolynomial (Fin N) A) (hQ : ∀ d, ι (Q.coeff d).1 ∈ T) :
    evalOfSubalgebraCoeffs ι β A Q ∈ spanIn R' T := by
  rw [evalOfSubalgebraCoeffs, RingHom.comp_apply, evalVars, coe_eval₂Hom, eval₂_eq]
  refine Submodule.sum_mem _ fun d _ => ?_
  have hm : (∏ i ∈ d.support, β i ^ d i) ∈ R' := prod_mem fun i _ => pow_mem (hβ i) _
  have := Submodule.smul_mem (Submodule.span R' T) (⟨_, hm⟩ : R') (Submodule.subset_span (hQ d))
  rw [Subalgebra.smul_def] at this
  simpa [coeff_map, mul_comm] using this

theorem isUnitIn_mul {R : Subalgebra k K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact mul_mem hx.2.2 hy.2.2⟩

theorem isUnitIn_pow {R : Subalgebra k K} {x : K} (hx : IsUnitIn R x) (n : ℕ) : IsUnitIn R (x ^ n) :=
  ⟨pow_mem hx.1 n, pow_ne_zero n hx.2.1, by rw [← inv_pow]; exact pow_mem hx.2.2 n⟩

theorem comap_mem_spec_of_mem_spec_productChart (ι : Kb →ₐ[k] K) (β : Fin N → K) (hind : AlgebraicIndependent ι.fieldRange β)
    (A : Subalgebra k Kb) {h : K} (hh : h ∈ adjoinVars ι β A) (h0 : h ≠ 0) {R' : Subalgebra k K}
    (hR' : R' ∈ spec (productChart ι β A h)) : R'.comap ι ∈ spec A := by
  have hB := subalgebraSpec_properties k
  rw [productChart_eq_localizationAway] at hR'
  obtain ⟨hloc, hle, hfr⟩ := hB.spec_iff.1 hR'
  have hAR : adjoinVars ι β A ≤ R' := fun x hx => hle (Algebra.subset_adjoin (Or.inl hx))
  have hβ : ∀ b, β b ∈ R' := fun b => hAR (Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩))
  have hιA : ∀ a ∈ A, ι a ∈ R' := fun a ha => hAR (Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩))
  have hhU : IsUnitIn R' h := ⟨hAR hh, h0, hle (Algebra.subset_adjoin (Or.inr rfl))⟩
  refine hB.spec_iff.2 ⟨isLocalSubalgebra_comap ι hloc, fun a ha => hιA a ha, ?_⟩
  intro x hx
  obtain ⟨a, ha, b, hb, hbU, hxab⟩ := hfr (ι x) hx
  obtain ⟨n, hn⟩ := (hB.mem_away hh h0).1 ha
  obtain ⟨m, hm⟩ := (hB.mem_away hh h0).1 hb
  have hb' : h ^ n * (h ^ m * b) ∈ adjoinVars ι β A := mul_mem (pow_mem hh n) hm
  have ha' : h ^ m * (h ^ n * a) ∈ adjoinVars ι β A := mul_mem (pow_mem hh m) hn
  obtain ⟨Qb, hQb⟩ := (mem_adjoinVars ι β A _).1 hb'
  obtain ⟨Qa, hQa⟩ := (mem_adjoinVars ι β A _).1 ha'
  have hbne : b ≠ 0 := hbU.2.1
  have heq : ι x * evalOfSubalgebraCoeffs ι β A Qb = evalOfSubalgebraCoeffs ι β A Qa := by
    rw [hQb, hQa, hxab]
    field_simp
  have hb'U : IsUnitIn R' (h ^ n * (h ^ m * b)) := isUnitIn_mul (isUnitIn_pow hhU n) (isUnitIn_mul (isUnitIn_pow hhU m) hbU)
  have hcoef : ∀ d, x * (Qb.coeff d).1 = (Qa.coeff d).1 := by
    have h2 : evalVars ι β (C x * MvPolynomial.map A.val.toRingHom Qb) = evalVars ι β (MvPolynomial.map A.val.toRingHom Qa) := by
      rw [map_mul, evalVars_C]
      exact heq
    have h3 := evalVars_injective ι β hind h2
    intro d
    have h4 := congrArg (MvPolynomial.coeff d) h3
    simpa [coeff_C_mul, coeff_map] using h4
  have hex : ∃ d, IsUnitIn R' (ι (Qb.coeff d).1) := by
    by_contra hcon
    push Not at hcon
    have hmem : evalOfSubalgebraCoeffs ι β A Qb ∈ spanIn R' (nonUnitsIn R') :=
      evalOfSubalgebraCoeffs_mem_spanIn ι β A hβ _ Qb fun d => ⟨hιA _ (Qb.coeff d).2, hcon d⟩
    rw [hB.nonU_add hloc, hQb] at hmem
    exact hmem.2 hb'U
  obtain ⟨d, hdU⟩ := hex
  have hc0 : (Qb.coeff d).1 ≠ 0 := fun h0' => hdU.2.1 (by rw [h0', map_zero])
  exact ⟨(Qa.coeff d).1, (Qa.coeff d).2, (Qb.coeff d).1, (Qb.coeff d).2, isUnitIn_comap ι hdU,
    by rw [← hcoef d]; field_simp⟩

theorem mem_spec_adjoinVars_comap (ι : Kb →ₐ[k] K) (β : Fin N → K) (hind : AlgebraicIndependent ι.fieldRange β)
    (hgen : IntermediateField.adjoin k (Set.range ι ∪ Set.range β) = ⊤) {A : Subalgebra k Kb} (hA : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart A)
    {h : K} (hh : h ∈ adjoinVars ι β A) (h0 : h ≠ 0) {R : Subalgebra k K} (hR : R ∈ spec (productChart ι β A h)) :
    R ∈ spec (adjoinVars ι β (R.comap ι)) := by
  have hB := subalgebraSpec_properties k
  have hRA : R ∈ spec (adjoinVars ι β A) := by
    rw [(isAffineChart_productChart_and_spec_eq ι β hind hgen A hA h hh h0).2] at hR
    exact hR.1
  have hAle : A ≤ R.comap ι := (hB.spec_iff.1 (comap_mem_spec_of_mem_spec_productChart ι β hind A hh h0 hR)).2.1
  have hle : adjoinVars ι β A ≤ R := (hB.spec_iff.1 hRA).2.1
  refine hB.mid hRA (Algebra.adjoin_mono (Set.union_subset_union_left _ (Set.image_mono hAle))) ?_
  rw [adjoinVars, Algebra.adjoin_le_iff]
  rintro _ (⟨y, hy, rfl⟩ | ⟨b, rfl⟩)
  · exact hy
  · exact hle (Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩))

theorem dominates_comap (ι : Kb →ₐ[k] K) {O R : Subalgebra k K} (hd : Dominates O R) :
    Dominates (O.comap ι) (R.comap ι) := by
  refine ⟨fun y hy => hd.1 hy, fun y hy => ?_⟩
  have h1 : ι y ∈ nonUnitsIn R := ⟨hy.1, fun hu => hy.2 (isUnitIn_comap ι hu)⟩
  have h2 := hd.2 h1
  refine ⟨h2.1, fun hu => h2.2 ⟨hu.1, (map_ne_zero ι).2 hu.2.1, ?_⟩⟩
  have := hu.2.2
  change ι y⁻¹ ∈ O at this
  rwa [map_inv₀] at this

theorem eq_of_dominates_of_mem_spec_productChart (ι : Kb →ₐ[k] K) (β : Fin N → K) (hind : AlgebraicIndependent ι.fieldRange β)
    (hgen : IntermediateField.adjoin k (Set.range ι ∪ Set.range β) = ⊤) {j : ℕ} (F : TorusVarietyWithBoundary k Kb j)
    {A₁ A₂ : Subalgebra k Kb} {h₁ h₂ : K} (hA₁ : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart A₁) (hA₂ : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart A₂) (hs₁ : spec A₁ ⊆ F.X)
    (hs₂ : spec A₂ ⊆ F.X) (hh₁ : h₁ ∈ adjoinVars ι β A₁) (hh₂ : h₂ ∈ adjoinVars ι β A₂) (h₁0 : h₁ ≠ 0) (h₂0 : h₂ ≠ 0)
    {R₁ R₂ O : Subalgebra k K} (hR₁ : R₁ ∈ spec (productChart ι β A₁ h₁)) (hR₂ : R₂ ∈ spec (productChart ι β A₂ h₂))
    (hO : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) (d₁ : Dominates O R₁) (d₂ : Dominates O R₂) : R₁ = R₂ := by
  have hB := subalgebraSpec_properties k
  have hc₁ := comap_mem_spec_of_mem_spec_productChart ι β hind A₁ hh₁ h₁0 hR₁
  have hc₂ := comap_mem_spec_of_mem_spec_productChart ι β hind A₂ hh₂ h₂0 hR₂
  have hval : ∀ x : Kb, x ∈ O.comap ι ∨ x⁻¹ ∈ O.comap ι := fun x => by
    rcases hO (ι x) with h | h
    · exact Or.inl h
    · right
      change ι x⁻¹ ∈ O
      rwa [map_inv₀]
  have heqR : R₁.comap ι = R₂.comap ι :=
    F.var.2 _ (hs₁ hc₁) _ (hs₂ hc₂) _ hval (dominates_comap ι d₁) (dominates_comap ι d₂)
  have hS₁ := mem_spec_adjoinVars_comap ι β hind hgen hA₁ hh₁ h₁0 hR₁
  have hS₂ := mem_spec_adjoinVars_comap ι β hind hgen hA₂ hh₂ h₂0 hR₂
  rw [← heqR] at hS₂
  have hCO : adjoinVars ι β (R₁.comap ι) ≤ O := le_trans (hB.spec_iff.1 hS₁).2.1 d₁.1
  obtain ⟨R, -, huniq⟩ := hB.centre (hB.val hO).1 hCO
  exact (huniq R₁ ⟨hS₁, d₁⟩).trans (huniq R₂ ⟨hS₂, d₂⟩).symm

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.WeightedProductChart
