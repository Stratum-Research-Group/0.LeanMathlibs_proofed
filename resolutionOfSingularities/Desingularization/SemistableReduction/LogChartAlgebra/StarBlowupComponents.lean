import Desingularization.SemistableReduction.LogChartAlgebra.StarChartNormalizedBlowup
namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.StarCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.CommutativeAlgebraAndCones.RationalCones Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialIdeals
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {X : Desingularization.LogRegularModels.Model k K} {π₀ : Desingularization.LogRegularModels.IdealSheaf k K}
  {V : Desingularization.LogRegularModels.Model k K} {η : Subalgebra k K} {w : components V (Desingularization.LogRegularModels.pullback X π₀) η → ℚ} {A : Subalgebra k K}
  {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K}
  {a₀ : Fin r → ℤ}

theorem components_normalizedBlowup_eq_insert (hB : SubalgebraSpectrumProperties k) (hVar : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hL : LocalToricStructure k) (hCG : LogChartPointHasLogCoord k) (hMonomialDivUnitTimesMonomial : MonomialDivisorUnitTimesMonomial k)
    (hCC : ComponentsEqualChartFacets k) (hCF : LogChartFaceGeneralization k) (hN : NormalizedBlowupChartDescription k) (hNormBlowupChartEqAdjoinSat : NormalizedBlowupChartEqAdjoinSaturation k) (hCS : LogChartSaturatedExtension k)
    (hGS : IsGoodModelOver X π₀ V) {J : Desingularization.LogRegularModels.IdealSheaf k K} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal V J) (hGoodNbl : IsGoodModelOver X π₀ (Desingularization.LogRegularModels.normalizedBlowup V J))
    (hch : IsEtaleLogChart (Desingularization.LogRegularModels.pullback X π₀) A e Q y W a₀) (hAV : Desingularization.LogRegularModels.spec A ⊆ V) {R : Subalgebra k K} (hRA : R ∈ Desingularization.LogRegularModels.spec A)
    (hRη : R ≤ η) (hpt : ∀ a ∈ Q, Desingularization.LogRegularModels.IsUnitIn R (laurentMonomial e a) → a = 0) (D : ChartCombinatorialData V (Desingularization.LogRegularModels.pullback X π₀) η w e Q R)
    {cc : ℕ} (hc : 0 < cc) {ψ₀ : (Fin r → ℤ) →+ ℤ} (hψ : ∀ a, (cc : ℚ) * ψ₀ a = ∑ i, D.wt i * (D.φ i a : ℚ))
    {Γ : Set (Fin r → ℤ)} (hΓfin : Γ.Finite) (hΓQ : Γ ⊆ Q) (hGen : IsGeneratedOn A J (laurentMonomial e '' Γ))
    (hface : ∀ j ∈ Γ, ∀ F' : Set (Fin r → ℤ), IsFace (saturationAddDifferences Q Γ j) F' → (∀ a ∈ Q, a ∈ F' → a = 0) →
      ∃ S' : Set (Fin D.n), ¬ {i | 0 < D.wt i} ⊆ S' ∧ (∃ b ∈ Q, ∀ i, D.φ i b = 0 ↔ i ∈ S') ∧
        (∀ i ∈ S', D.φ i j = 0) ∧ (∃ a ∈ saturationAddDifferences Q Γ j, (∀ i ∈ S', D.φ i a = 0) ∧ 0 < ψ₀ a) ∧
        IsFacetFunctional (saturationAddDifferences Q Γ j) ψ₀ ∧ (∀ a ∈ F', ψ₀ a = 0) ∧
        (∀ i ∈ S', IsFacetFunctional (saturationAddDifferences Q Γ j) (D.φ i) ∧ ∀ a ∈ F', D.φ i a = 0) ∧
        (∀ ψ, IsFacetFunctional (saturationAddDifferences Q Γ j) ψ → (∀ a ∈ F', ψ a = 0) → ψ = ψ₀ ∨ ∃ i ∈ S', ψ = D.φ i) ∧
        ∀ ψ, IsFacetFunctional (saturationAddDifferences Q Γ j) ψ → (∀ a ∈ saturationAddDifferences Q Γ j, (∀ i ∈ S', D.φ i a = 0) → ψ a = 0) →
          ∃ i ∈ S', ψ = D.φ i)
    {R' : Subalgebra k K} (hR'N : R' ∈ Desingularization.LogRegularModels.normalizedBlowup V J) (hdom : Desingularization.LogRegularModels.Dominates R' R) :
    (∀ m' ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R', ∃ m₁ ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R, ∃ m₂ ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R,
        Desingularization.LogRegularModels.IsUnitIn R' (m' * m₂ / m₁)) ∧
      ∃ ρ ∈ V, R ≤ ρ ∧ R' ≤ ρ ∧ ¬ ρ ≤ η ∧ IsStratumPoint (Desingularization.LogRegularModels.pullback X π₀) ρ ∧
        ¬ (components V (Desingularization.LogRegularModels.pullback X π₀) η ⊆ components V (Desingularization.LogRegularModels.pullback X π₀) ρ) ∧
        ∃ (ξ' : Subalgebra k K) (c : ℕ), 0 < c ∧ ξ' ∉ V ∧
          components (Desingularization.LogRegularModels.normalizedBlowup V J) (Desingularization.LogRegularModels.pullback X π₀) R' = insert ξ' (components V (Desingularization.LogRegularModels.pullback X π₀) ρ) ∧
          ∀ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R, (c : ℚ) * (ord (Desingularization.LogRegularModels.pullback X π₀) ξ' m : ℚ) = weightedOrderSum V (Desingularization.LogRegularModels.pullback X π₀) η w m := by
  have hVv := hGS.2.2.1
  have hNv := (hN.var hVv hJ).1
  have hAR : A ≤ R := le_of_mem_spec hRA
  have hAR' : A ≤ R' := hAR.trans hdom.1
  obtain ⟨s, ⟨j, hj, rfl⟩, -, hR'B⟩ := (hN.charts hVv hAV hGen).mp ⟨hR'N, hAR'⟩
  obtain ⟨M, hMs, hQM, hspecN, -, hchB⟩ := exists_isEtaleLogChart_normalizedBlowupChart hB hI hN hNormBlowupChartEqAdjoinSat hCS hGS hch hAV hGen hΓfin hΓQ hj
  have hMm : ∀ a, a ∈ M ↔ a ∈ saturationAddDifferences Q Γ j := fun a => by rw [← hMs]; rfl
  have hBR' := le_of_mem_spec hR'B
  have hmB : ∀ a ∈ M, laurentMonomial e a ∈ normalizedBlowupChart A (laurentMonomial e '' Γ) (laurentMonomial e j) := fun a ha => laurentMonomial_mem hchB ha
  let F' : Set (Fin r → ℤ) := {a | a ∈ saturationAddDifferences Q Γ j ∧ Desingularization.LogRegularModels.IsUnitIn R' (laurentMonomial e a)}
  have hF'face : IsFace (saturationAddDifferences Q Γ j) F' := by
    refine ⟨fun a ha => ha.1, ⟨(hMm 0).mp M.zero_mem, by rw [ConeMonomials.laurentMonomial_zero]; exact Localizations.isUnitIn_one R'⟩, ?_, ?_⟩
    · rintro a ⟨ha, hua⟩ b ⟨hb, hub⟩
      refine ⟨(hMm _).mp (M.add_mem ((hMm a).mpr ha) ((hMm b).mpr hb)), ?_⟩
      rw [ConeMonomials.laurentMonomial_add]; exact Localizations.IsUnitIn.mul hua hub
    · rintro a ha b hb ⟨-, hab⟩
      rw [ConeMonomials.laurentMonomial_add] at hab
      exact ⟨ha, Localizations.IsUnitIn.of_mul_left hab (hBR' (hmB a ((hMm a).mpr ha))) (hBR' (hmB b ((hMm b).mpr hb)))⟩
  have hF'Q : ∀ a ∈ Q, a ∈ F' → a = 0 := by
    rintro a ha ⟨-, hu⟩
    apply hpt a ha
    by_contra hn
    exact (hdom.2 ⟨hAR (laurentMonomial_mem hch ha), hn⟩).2 hu
  obtain ⟨S', hS1, -, hS3, -, hS5, hFaceOfUnit, hS7, hS8, hS9⟩ := hface j hj F' hF'face hF'Q
  let G : AddSubmonoid (Fin r → ℤ) :=
    { carrier := {a | a ∈ M ∧ ∀ i ∈ S', D.φ i a = 0}
      add_mem' := fun {a b} ha hb => ⟨M.add_mem ha.1 hb.1, fun i hi => by
        rw [map_add, ha.2 i hi, hb.2 i hi, add_zero]⟩
      zero_mem' := ⟨M.zero_mem, fun i _ => map_zero _⟩ }
  have hFaceLeMonoid : G ≤ M := fun a ha => ha.1
  have hφnn : ∀ i ∈ S', ∀ a ∈ M, 0 ≤ D.φ i a := fun i hi a ha => (hS7 i hi).1.1 a ((hMm a).mp ha)
  have hGface : ∀ a ∈ M, ∀ b ∈ M, a + b ∈ G → a ∈ G := by
    intro a ha b hb hab
    refine ⟨ha, fun i hi => ?_⟩
    have h0 := hab.2 i hi
    rw [map_add] at h0
    have := hφnn i hi a ha
    have := hφnn i hi b hb
    omega
  have hF'G : ∀ a ∈ M, Desingularization.LogRegularModels.IsUnitIn R' (laurentMonomial e a) → a ∈ G := fun a ha hu =>
    ⟨ha, fun i hi => (hS7 i hi).2 a ⟨(hMm a).mp ha, hu⟩⟩
  obtain ⟨R'', hR''B, hR'R'', hR''G⟩ :=
    hCF K (Desingularization.LogRegularModels.pullback X π₀) _ r c d e M G y W a₀ hchB hFaceLeMonoid hGface R' hR'B hF'G
  have hjM : j ∈ M := hQM (hΓQ hj)
  have huj'' : Desingularization.LogRegularModels.IsUnitIn R'' (laurentMonomial e j) := (hR''G j hjM).mpr ⟨hjM, hS3⟩
  have hAR'' : A ≤ R'' := hAR'.trans hR'R''
  obtain ⟨hR''V, -⟩ := mem_variety_of_mem_normalizedBlowup_of_isU hB hVar hN hVv hJ hAV hGen hj (hspecN hR''B) hAR'' huj''
  have hRR'' : R ≤ R'' := hdom.1.trans hR'R''
  obtain ⟨ρ, hρV, hR''ρ, hρS, -, hρc⟩ := hL.face K X π₀ V hGS R'' hR''V 1 (one_mem_mono (pullback_subset_of_isGoodModelOver hGS _))
  have hcρ : components V (Desingularization.LogRegularModels.pullback X π₀) ρ = components V (Desingularization.LogRegularModels.pullback X π₀) R'' := by
    ext ξ
    constructor
    · intro hξ; exact ⟨hξ.1, hR''ρ.trans hξ.2.1, hξ.2.2⟩
    · intro hξ; exact ⟨hξ.1, (hρc ξ hξ).mpr (ord_one hL hGS hξ.1 hξ.2.2), hξ.2.2⟩
  have hcompN : ∀ ξ ∈ components V (Desingularization.LogRegularModels.pullback X π₀) R'', ξ ∈ Desingularization.LogRegularModels.normalizedBlowup V J := fun ξ hξ =>
    (mem_normalizedBlowup_of_isU_laurentMonomial hB hVar hN hVv hJ hAV hGen hj hξ.1 (hAR''.trans hξ.2.1) (Localizations.IsUnitIn.mono hξ.2.1 huj'')).1
  obtain ⟨c1, c2, -, -⟩ := hCC K X π₀ (Desingularization.LogRegularModels.normalizedBlowup V J) _ r c d e M y W a₀ hGoodNbl hchB hspecN R'' hR''B
  obtain ⟨d1, d2, d3, -⟩ := hCC K X π₀ (Desingularization.LogRegularModels.normalizedBlowup V J) _ r c d e M y W a₀ hGoodNbl hchB hspecN R' hR'B
  have hfacM : ∀ ψ, IsFacetFunctional (M : Set (Fin r → ℤ)) ψ ↔ IsFacetFunctional (saturationAddDifferences Q Γ j) ψ := fun ψ => by rw [hMs]
  have hidx : ∀ ξ ∈ components V (Desingularization.LogRegularModels.pullback X π₀) R, ∀ i, (∀ a, ord (Desingularization.LogRegularModels.pullback X π₀) ξ (laurentMonomial e a) = D.φ i a) → D.f i = ξ := by
    intro ξ hξ i hi
    obtain ⟨i₀, rfl⟩ := D.surj ξ hξ
    have : D.φ i₀ = D.φ i := AddMonoidHom.ext fun a => by rw [← D.ordE, hi]
    rw [D.inj this]
  have hsub1 : ∀ ξ ∈ components V (Desingularization.LogRegularModels.pullback X π₀) R'', ∃ i ∈ S', D.f i = ξ := by
    intro ξ hξ
    obtain ⟨ψ, hψf, hψu, hψo⟩ := c1 ξ ⟨hcompN ξ hξ, hξ.2.1, hξ.2.2⟩
    obtain ⟨i, hi, rfl⟩ := hS9 ψ ((hfacM ψ).mp hψf) (fun a ha h0 =>
      hψu a ((hMm a).mpr ha) ((hR''G a ((hMm a).mpr ha)).mpr ⟨(hMm a).mpr ha, h0⟩))
    exact ⟨i, hi, hidx ξ ⟨hξ.1, hRR''.trans hξ.2.1, hξ.2.2⟩ i hψo⟩
  have hsub2 : ∀ i ∈ S', D.f i ∈ components V (Desingularization.LogRegularModels.pullback X π₀) R'' := by
    intro i hi
    obtain ⟨ξ, hξ, hξo⟩ := c2 (D.φ i) ((hfacM _).mpr (hS7 i hi).1)
      (fun a ha hu => ((hR''G a ha).mp hu).2 i hi)
    obtain ⟨hξV, -⟩ := mem_variety_of_mem_normalizedBlowup_of_isU hB hVar hN hVv hJ hAV hGen hj hξ.1 (hAR''.trans hξ.2.1)
      (Localizations.IsUnitIn.mono hξ.2.1 huj'')
    rw [hidx ξ ⟨hξV, hRR''.trans hξ.2.1, hξ.2.2⟩ i hξo]
    exact ⟨hξV, hξ.2.1, hξ.2.2⟩
  obtain ⟨ξ', hξ'c, hξ'o⟩ := d2 ψ₀ ((hfacM _).mpr hS5) (fun a ha hu => hFaceOfUnit a ⟨(hMm a).mp ha, hu⟩)
  have hnsub : ¬ (components V (Desingularization.LogRegularModels.pullback X π₀) η ⊆ components V (Desingularization.LogRegularModels.pullback X π₀) ρ) := by
    intro hsub
    obtain ⟨i, hipos, hiS⟩ := Set.not_subset.mp hS1
    have hfi := hsub ((D.wpos i).mp hipos)
    rw [hcρ] at hfi
    obtain ⟨i', hi', heq⟩ := hsub1 _ hfi
    have : i' = i := D.inj (AddMonoidHom.ext fun a => by rw [← D.ordE, ← D.ordE, heq])
    exact hiS (this ▸ hi')
  refine ⟨?_, ρ, hρV, hRR''.trans hR''ρ, hR'R''.trans hR''ρ, fun hle => hnsub fun ξ hξ =>
    ⟨hξ.1, hle.trans hξ.2.1, hξ.2.2⟩, hρS, hnsub, ξ', cc, hc, ?_, ?_, ?_⟩
  · intro m' hm'
    obtain ⟨a, -, hu⟩ := exists_isU_div_laurentMonomial hCG hMonomialDivUnitTimesMonomial hchB hR'B hm'
    obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := exists_mem_sub_eq_of_closure_eq_top hch.2.2.2.1 a
    refine ⟨laurentMonomial e a₁, laurentMonomial_mem_monomials_of_isEtaleLogChart hch hRA (pullback_subset_of_isGoodModelOver hGS _) ha₁, laurentMonomial e a₂,
      laurentMonomial_mem_monomials_of_isEtaleLogChart hch hRA (pullback_subset_of_isGoodModelOver hGS _) ha₂, ?_⟩
    have : m' * laurentMonomial e a₂ / laurentMonomial e a₁ = m' / laurentMonomial e (a₁ - a₂) := by
      rw [laurentMonomial_sub]; field_simp [ConeMonomials.laurentMonomial_ne_zero e a₁, ConeMonomials.laurentMonomial_ne_zero e a₂]
    rw [this]; exact hu
  · intro hξ'V
    obtain ⟨i₀, hi₀⟩ := D.surj ξ' ⟨hξ'V, hdom.1.trans hξ'c.2.1, hξ'c.2.2⟩
    exact weightedFunctional_ne_facetFunctional D.inj D.facet D.wnn D.two D.face hc hψ i₀
      (AddMonoidHom.ext fun a => by rw [← hξ'o a, ← D.ordE i₀ a, hi₀])
  · ext ξ
    constructor
    · intro hξ
      obtain ⟨ψ, hψf, hψu, hψo⟩ := d1 ξ hξ
      rcases hS8 ψ ((hfacM ψ).mp hψf) (fun a ha => hψu a ((hMm a).mpr ha.1) ha.2) with rfl | ⟨i, hi, rfl⟩
      · rw [d3 ξ hξ ξ' hξ'c (fun a => by rw [hψo, hξ'o])]
        exact Set.mem_insert _ _
      · have hfi := hsub2 i hi
        have hfiN : D.f i ∈ components (Desingularization.LogRegularModels.normalizedBlowup V J) (Desingularization.LogRegularModels.pullback X π₀) R' :=
          ⟨hcompN _ hfi, hR'R''.trans hfi.2.1, hfi.2.2⟩
        rw [d3 ξ hξ (D.f i) hfiN (fun a => by rw [hψo, D.ordE])]
        exact Set.mem_insert_of_mem _ (hcρ ▸ hfi)
    · rintro (rfl | hξ)
      · exact hξ'c
      · rw [hcρ] at hξ
        exact ⟨hcompN ξ hξ, hR'R''.trans hξ.2.1, hξ.2.2⟩
  · intro m hm
    obtain ⟨a, ha, hu⟩ := exists_isU_div_laurentMonomial hCG hMonomialDivUnitTimesMonomial hch hRA hm
    have hsplit : m = (m / laurentMonomial e a) * laurentMonomial e a := by field_simp [ConeMonomials.laurentMonomial_ne_zero e a]
    have hξ'pt : IsPoint ξ' := isPoint_of_mem hNv hξ'c.1
    have h1 : ord (Desingularization.LogRegularModels.pullback X π₀) ξ' m = ψ₀ a := by
      conv_lhs => rw [hsplit]
      rw [ord_unit_mul hL hξ'pt hξ'c.2.2 (Localizations.IsUnitIn.mono (hdom.1.trans hξ'c.2.1) hu), hξ'o]
    have h2 : weightedOrderSum V (Desingularization.LogRegularModels.pullback X π₀) η w m = weightedOrderSum V (Desingularization.LogRegularModels.pullback X π₀) η w (laurentMonomial e a) := by
      conv_lhs => rw [hsplit]
      exact weightedOrderSum_unit_mul hL hGS hRη hu _
    rw [h1, h2, D.wsumE a ha, hψ a]
end

end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.StarCharts
