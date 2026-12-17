import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.FractionChartHomogeneity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionGrading

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing

universe u

variable {Λ D : Type u} [CommRing Λ] [CommRing D] [IsDomain D] [Algebra Λ D] {n : ℕ}
  {𝒟 : (Fin n → ℤ) → Submodule Λ D}

theorem exists_homogeneous_chart_spanIn_eq_degree_zero (hB : ChartAxioms Λ) (hG : GradingProperties Λ) [FaithfulSMul Λ (FractionRing D)] [Algebra.FiniteType Λ D]
    [IsIntegrallyClosed D] (h : IsWeakGrading 𝒟) {g : D} {d : Fin n → ℤ} (hg : g ∈ 𝒟 d)
    (hS2 : ∀ Q : Ideal D, Q.IsPrime → ∃ (s t : D) (e : Fin n → ℤ), s ∉ Q ∧ t ∉ Q ∧ s ∈ 𝒟 e ∧ t ∈ 𝒟 (e - d))
    {R : Subalgebra Λ (FractionRing D)} (hR : R ∈ spec (fractionChart Λ D)) :
    ∃ A, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ (fractionGrading 𝒟 h).IsHomogeneous A ∧ R ∈ spec A ∧ spec A ⊆ spec (fractionChart Λ D) ∧
      ∃ S : Set (FractionRing D), S ⊆ A ∧ (∀ f ∈ S, f ∈ (fractionGrading 𝒟 h).pc 0) ∧
        ∀ R' ∈ spec A, spanIn R' {algebraMap D (FractionRing D) g} = spanIn R' S := by
  obtain ⟨Q, hQ, -, -, hU⟩ := exists_localization_equiv_of_mem_spec_fractionChart hB hR
  obtain ⟨s, t, e, hs, ht, hse, hte⟩ := hS2 Q hQ
  have hs0 : s ≠ 0 := fun h0 => hs (h0 ▸ Q.zero_mem)
  have ht0 : t ≠ 0 := fun h0 => ht (h0 ▸ Q.zero_mem)
  have hsK := algebraMap_ne_zero hs0
  have htK := algebraMap_ne_zero ht0
  have hfA : algebraMap D (FractionRing D) (s * t) ∈ fractionChart Λ D := AlgHom.mem_range_self _ _
  have hf0 : algebraMap D (FractionRing D) (s * t) ≠ 0 := algebraMap_ne_zero (mul_ne_zero hs0 ht0)
  obtain ⟨hAc, hspec⟩ := hB.away_chart isNormalAffineChart_fractionChart hfA hf0
  have hfinv : (algebraMap D (FractionRing D) (s * t))⁻¹ ∈
      away (fractionChart Λ D) (algebraMap D (FractionRing D) (s * t)) :=
    Algebra.subset_adjoin (Or.inr rfl)
  have hAle : ∀ a ∈ fractionChart Λ D, a ∈ away (fractionChart Λ D) (algebraMap D (FractionRing D) (s * t)) :=
    fun a ha => Algebra.subset_adjoin (Or.inl ha)
  have hfdeg : (algebraMap D (FractionRing D) (s * t))⁻¹ ∈ (fractionGrading 𝒟 h).pc (-(e + (e - d))) :=
    (fractionGrading 𝒟 h).inv _ _ (algebraMap_mem_fractionGrading_piece h (h.mul hse hte))
  have hmem : ∀ x : D, algebraMap D (FractionRing D) x ∈
      away (fractionChart Λ D) (algebraMap D (FractionRing D) (s * t)) :=
    fun x => hAle _ (AlgHom.mem_range_self _ x)
  have hu : algebraMap D (FractionRing D) t * (algebraMap D (FractionRing D) t *
      (algebraMap D (FractionRing D) (s * t))⁻¹) ∈
        away (fractionChart Λ D) (algebraMap D (FractionRing D) (s * t)) :=
    mul_mem (hmem t) (mul_mem (hmem t) hfinv)
  have hu' : algebraMap D (FractionRing D) s * (algebraMap D (FractionRing D) s *
      (algebraMap D (FractionRing D) (s * t))⁻¹) ∈
        away (fractionChart Λ D) (algebraMap D (FractionRing D) (s * t)) :=
    mul_mem (hmem s) (mul_mem (hmem s) hfinv)
  refine ⟨away (fractionChart Λ D) (algebraMap D (FractionRing D) (s * t)), hAc,
    hG.adjoin (isHomogeneous_fractionChart h) (by rintro _ rfl; exact ⟨_, hfdeg⟩), ?_, ?_,
    {algebraMap D (FractionRing D) g * (algebraMap D (FractionRing D) t *
      (algebraMap D (FractionRing D) t * (algebraMap D (FractionRing D) (s * t))⁻¹))}, ?_, ?_, ?_⟩
  · rw [hspec]
    refine ⟨hR, ?_⟩
    by_contra hc
    rcases hQ.mem_or_mem ((hU (s * t)).2 hc) with h1 | h1
    · exact hs h1
    · exact ht h1
  · rw [hspec]
    exact fun R' hR' => hR'.1
  · rintro _ rfl
    exact mul_mem (hmem g) hu
  · rintro _ rfl
    have h1 := (fractionGrading 𝒟 h).mul _ _ _ _ (algebraMap_mem_fractionGrading_piece h hg)
      ((fractionGrading 𝒟 h).mul _ _ _ _ (algebraMap_mem_fractionGrading_piece h hte)
        ((fractionGrading 𝒟 h).mul _ _ _ _ (algebraMap_mem_fractionGrading_piece h hte) hfdeg))
    have key : d + (e - d + (e - d + -(e + (e - d)))) = 0 := by abel
    rw [key] at h1
    exact h1
  · intro R' hR'
    have hle : away (fractionChart Λ D) (algebraMap D (FractionRing D) (s * t)) ≤ R' :=
      (hB.spec_iff.1 hR').2.1
    have hU' : IsUnitIn R' (algebraMap D (FractionRing D) t * (algebraMap D (FractionRing D) t *
        (algebraMap D (FractionRing D) (s * t))⁻¹)) := by
      refine ⟨hle hu, ?_, ?_⟩
      · rw [map_mul]; field_simp; exact div_ne_zero htK hsK
      · convert hle hu' using 1
        rw [map_mul]; field_simp
    rw [mul_comm, SncPrincipalIffRegularMonomial.spanIn_singleton_unit_mul hU']

theorem exists_equivariantBoundaryVariety [IsNoetherianRing Λ] [Algebra.FiniteType Λ D]
    (hinj : Function.Injective (algebraMap Λ D))
    (h : IsWeakGrading 𝒟) (g : D) (d : Fin n → ℤ) (p : ℕ) (hp : p.Prime) (hpu : ¬ IsUnit (p : Λ))
    (hpg : (p : D) ∈ Ideal.span {g}) (hg : g ∈ 𝒟 d) (hsnc : ∀ (Q : Ideal D) [Q.IsPrime], IsSncAtPrime Q g)
    (hS2 : ∀ Q : Ideal D, Q.IsPrime → ∃ (s t : D) (e : Fin n → ℤ), s ∉ Q ∧ t ∉ Q ∧ s ∈ 𝒟 e ∧ t ∈ 𝒟 (e - d)) :
    ∃ (_ : FaithfulSMul Λ (FractionRing D)) (F : EquivariantBoundaryVariety Λ (FractionRing D) n),
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (fractionChart Λ D) ∧ F.X = spec (fractionChart Λ D) ∧ F.p = p ∧ F.G = fractionGrading 𝒟 h ∧
      (∀ R ∈ F.X, IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R) ∧
      (∀ R ∈ F.X, pullback F.X F.π R = spanIn R {algebraMap D (FractionRing D) g}) := by
  have hfs : FaithfulSMul Λ (FractionRing D) := (faithfulSMul_iff_algebraMap_injective Λ _).2 (by
    rw [IsScalarTower.algebraMap_eq Λ D (FractionRing D)]
    exact (IsFractionRing.injective D (FractionRing D)).comp hinj)
  have hB := chartAxioms_of_isNoetherianRing Λ
  have hG := gradingProperties_of_chartAxioms Λ hB
  have hV := varietyProperties_of_gradingProperties Λ hB hG
  have hIC : IsIntegrallyClosed D := isIntegrallyClosed_of_isRegularLocalRing_localization (fun Q _ => (hsnc Q).1)
  have hAA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (fractionChart Λ D) := isNormalAffineChart_fractionChart
  have hgA : algebraMap D (FractionRing D) g ∈ fractionChart Λ D := AlgHom.mem_range_self _ g
  have hg0 : algebraMap D (FractionRing D) g ≠ 0 := algebraMap_ne_zero (ne_zero_of_isSncAtPrime hsnc)
  let π : IdealSheaf Λ (FractionRing D) := fun R => spanIn R {algebraMap D (FractionRing D) g}
  have hgen : IsGeneratedOn (fractionChart Λ D) π {algebraMap D (FractionRing D) g} :=
    ⟨Set.singleton_subset_iff.2 hgA, fun _ _ => rfl⟩
  let F : EquivariantBoundaryVariety Λ (FractionRing D) n :=
  { X := spec (fractionChart Λ D)
    G := fractionGrading 𝒟 h
    π := π
    var := hV.spec_var hAA
    inv := fun R hR => ⟨_, hAA, isHomogeneous_fractionChart h, hR, subset_rfl⟩
    idl := CoherentIdeal.isCoherentIdeal_of_locally_generated hB hG hV fun R hR => ⟨_, {algebraMap D (FractionRing D) g}, hAA, hR, hgen, _, rfl, hg0⟩
    πinv := CoherentIdeal.isHomogeneousIdeal_of_locally_homogeneous_generators hB hG hV fun R hR => ⟨_, {algebraMap D (FractionRing D) g}, hAA, isHomogeneous_fractionChart h, hR, hgen,
      by rintro _ rfl; exact ⟨d, algebraMap_mem_fractionGrading_piece h hg⟩⟩
    reg := fun R hR _ => by
      obtain ⟨C, -⟩ := (isStrictNormalCrossingsPrincipal_of_isSncAtPrime hB g hsnc π hR rfl).1
      exact ⟨C⟩
    p := p
    p_prime := hp
    p_nonunit := hpu
    pπ := fun R hR => by
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hpg
      have hle : fractionChart Λ D ≤ R := (hB.spec_iff.1 hR).2.1
      refine Submodule.mem_span_singleton.2
        ⟨⟨algebraMap D (FractionRing D) c, hle (AlgHom.mem_range_self _ c)⟩, ?_⟩
      rw [Subalgebra.smul_def]
      change algebraMap D (FractionRing D) c * algebraMap D (FractionRing D) g = _
      rw [← map_mul, hc, map_natCast]
    πdeg0 := fun R hR => exists_homogeneous_chart_spanIn_eq_degree_zero hB hG h hg hS2 hR }
  exact ⟨hfs, F, hAA, rfl, rfl, rfl, fun R hR => isStrictNormalCrossingsPrincipal_of_isSncAtPrime hB g hsnc _ hR (pullback_spanIn_singleton hR _),
    fun R hR => pullback_spanIn_singleton hR _⟩

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionGrading
