import Desingularization.FunctorialResolution.TowerSetupHypotheses
import Desingularization.FunctorialResolution.NormalizedBlowupCharts.DenominatorsOfBlowupSteps
import Desingularization.FunctorialResolution.NormalizedBlowupCharts.ChartGenerators
import Desingularization.FunctorialResolution.NormalizedBlowupCharts.RegularNormalizedChart
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution

open AlgebraicGeometry Desingularization.Functorial Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.NormalizedBlowupCharts

attribute [local instance] globalSectionsAlgebra

set_option synthInstance.maxHeartbeats 400000

lemma algebraMap_localization_mem_nonZeroDivisors {A : Type u} [CommRing A] (T : Subalgebra A (FractionRing A)) (P : Ideal T) [P.IsPrime] {f : A}
    (hf : f ∈ nonZeroDivisors A) : algebraMap A (Localization.AtPrime P) f ∈ nonZeroDivisors (Localization.AtPrime P) := by
  have hunit : IsUnit (algebraMap A (FractionRing A) f) := IsLocalization.map_units (FractionRing A) ⟨f, hf⟩
  have hT : ∀ y : T, y * algebraMap A T f = 0 → y = 0 := by
    intro y hy
    apply Subtype.ext
    have h := congrArg Subtype.val hy
    simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, ZeroMemClass.coe_zero] at h
    simpa using (hunit.mul_left_eq_zero).mp h
  have key : ∀ x : Localization.AtPrime P, x * algebraMap T (Localization.AtPrime P) (algebraMap A T f) = 0 → x = 0 := by
    intro x hx
    obtain ⟨y, s, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl x
    rw [mul_comm, IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_zero_iff] at hx
    obtain ⟨m, hm⟩ := hx
    rw [IsLocalization.mk'_eq_zero_iff]
    refine ⟨m, hT _ ?_⟩
    linear_combination hm
  rw [IsScalarTower.algebraMap_apply A T (Localization.AtPrime P), mem_nonZeroDivisors_iff]
  exact ⟨fun x hx => key x (by rw [mul_comm]; exact hx), key⟩

theorem normalized_blowup_charts_ring (k : Type u) [Field k] (A : Type u) [CommRing A] [Algebra k A] [IsReduced A] [IsNoetherianRing A]
    (𝔞 IS : Ideal A) (ea eb : ℕ) (hea : 1 ≤ ea) (heb : 1 ≤ eb)
    (hsm : NormalizedBlowupSmoothAway k (K := FractionRing A) 𝔞 IS) (h𝔞nz : ∃ s ∈ 𝔞, s ∈ nonZeroDivisors A)
    (hISnz : ∃ s ∈ IS, s ∈ nonZeroDivisors A) :
    ∃ (mc : ℕ) (cc : Fin mc → A),
      Ideal.span (Set.range cc) = (𝔞 ^ ea * IS ^ eb) * ((𝔞 ^ ea * IS ^ eb) * IS) ∧
      (∀ i, cc i ∈ nonZeroDivisors A) ∧
      ∀ (mn : Fin mc → ℕ) (nnG : ∀ i, Fin (mn i) → FractionRing A) (mJ : ∀ i, Fin (mn i) → ℕ)
        (JG : ∀ i l, Fin (mJ i l) → FractionRing A),
        IsChartChainOfCenter (𝔞 ^ ea * IS ^ eb) IS ⟨mc, cc, mn, nnG, mJ, JG⟩ →
        RegularOverSingularIdeal IS ⟨mc, cc, mn, nnG, mJ, JG⟩ →
        IsRegularChartChain 𝔞 (𝔞 ^ ea * IS ^ eb) IS ⟨mc, cc, mn, nnG, mJ, JG⟩ ∧
        (∀ i, ∃ t ∈ (⟨mc, cc, mn, nnG, mJ, JG⟩ : ChartChain _ _).firstChart i, t ∈ nonZeroDivisors (FractionRing A) ∧
          Submodule.span ((⟨mc, cc, mn, nnG, mJ, JG⟩ : ChartChain _ _).firstChart i)
              (algebraMap A (FractionRing A) '' (𝔞 : Set A)) =
            Submodule.span ((⟨mc, cc, mn, nnG, mJ, JG⟩ : ChartChain _ _).firstChart i) {t}) := by
  classical
  obtain ⟨mc, cc, hspan, hcc, hdata⟩ :=
    exists_chart_generators A (FractionRing A) 𝔞 IS ea eb hea heb h𝔞nz hISnz
  refine ⟨mc, cc, hspan, hcc, ?_⟩
  intro mn nnG mJ JG hC hReg
  choose f z hf𝔞 hfnz hfdiv hzadj hzmul M _hM1 hM using hdata
  choose R₀ hratio hint hmin hreg using fun i =>
    exists_regular_normalized_chart k A 𝔞 IS hsm (f i) (hf𝔞 i) (hfnz i)
  set C : ChartChain A (FractionRing A) := ⟨mc, cc, mn, nnG, mJ, JG⟩ with hCdef
  have hunit : ∀ i, IsUnit (algebraMap A (FractionRing A) (f i)) := fun i =>
    isUnit_algebraMap_of_mem_nonZeroDivisors (hfnz i)
  have hfirst : ∀ i, C.firstChart i = blowupChart (FractionRing A) cc i := fun i => rfl
  have hratioX : ∀ i, ratioSet (FractionRing A) 𝔞 (f i) ⊆ (C.firstChart i : Set (FractionRing A)) := by
    intro i y hy
    obtain ⟨a, ha, hya⟩ := hy
    obtain ⟨y', hy', hy'a⟩ := hfdiv i a ha
    have : y = y' := (hunit i).mul_right_cancel (hya.trans hy'a.symm)
    rw [this, hfirst]
    exact hy'
  have hR₀X : ∀ i, R₀ i ≤ C.firstChart i := fun i => hmin i _ (hratioX i)
  have hadj : ∀ i, Algebra.adjoin A (ratioSet (FractionRing A) 𝔞 (f i)) ≤ R₀ i := fun i =>
    Algebra.adjoin_le (hratio i)
  have hsecond_le : ∀ i l, C.firstChart i ≤ C.secondChart i l := fun i l x hx =>
    subset_normalizedBlowup (A := A) hx
  have hthird_le : ∀ i l l', C.secondChart i l ≤ C.thirdChart i l l' := fun i l l' x hx =>
    subset_normalizedBlowup (A := A) hx
  obtain ⟨h1, h2, h3, h4, h5, ⟨e₁, he₁⟩, ⟨e₂, he₂⟩, h8, h9⟩ := hC
  refine ⟨⟨h1, h2, h3, h4, h5, ⟨e₁, he₁⟩, ⟨e₂, he₂⟩, h8, h9, ?_⟩, ?_⟩
  · intro i l l' P _ _
    have h𝔞P : ∃ t ∈ nonZeroDivisors (Localization.AtPrime P),
        𝔞.map (algebraMap A (Localization.AtPrime P)) = Ideal.span {t} := by
      refine ⟨algebraMap A (Localization.AtPrime P) (f i),
        algebraMap_localization_mem_nonZeroDivisors (C.thirdChart i l l') P (hfnz i), le_antisymm ?_ ?_⟩
      · rw [Ideal.map_le_iff_le_comap]
        intro a ha
        obtain ⟨y, hy, hya⟩ := hfdiv i a ha
        have hyT : y ∈ (C.thirdChart i l l') := hthird_le i l l' (hsecond_le i l (by rw [hfirst]; exact hy))
        have hT : algebraMap A (C.thirdChart i l l') a = ⟨y, hyT⟩ * algebraMap A (C.thirdChart i l l') (f i) := by
          apply Subtype.ext
          simp only [Subalgebra.coe_algebraMap, Subalgebra.coe_mul]
          exact hya.symm
        have hL : algebraMap A (Localization.AtPrime P) a =
            algebraMap (C.thirdChart i l l') (Localization.AtPrime P) ⟨y, hyT⟩ * algebraMap A (Localization.AtPrime P) (f i) := by
          rw [IsScalarTower.algebraMap_apply A (C.thirdChart i l l') (Localization.AtPrime P) a, hT, map_mul,
            ← IsScalarTower.algebraMap_apply A (C.thirdChart i l l') (Localization.AtPrime P) (f i)]
        rw [Ideal.mem_comap, hL]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
      · rw [Ideal.span_singleton_le_iff_mem]
        exact Ideal.mem_map_of_mem _ (hf𝔞 i)
    by_cases hIS : IS.map (algebraMap A (C.thirdChart i l l')) ≤ P
    · obtain ⟨hr, t, ht, hteq⟩ := hReg i l l' P hIS
      exact ⟨hr, h𝔞P, t, ht, hteq⟩
    · refine ⟨?_, h𝔞P, 1, one_mem _, ?_⟩
      · exact isRegular_secondChart_away_from_ideal IS cc i (R₀ i) (hint i) (C.firstChart i)
          (C.secondChart i l) (C.thirdChart i l l') (hfirst i) (hR₀X i) (hadj i (hzadj i)) (fun j => hadj i (hzmul i j))
          (hM i) (hreg i) (nnG i) l rfl (fun m => (h3 i m).1) (h3 i l).2 ⟨e₁, fun s hs => he₁ i s hs⟩
          (JG i l) l' rfl (fun m => (h4 i l m).1) (h4 i l l').2 ⟨e₂, fun s hs => he₂ i l s hs⟩ P hIS
      · rw [Ideal.span_singleton_one]
        rw [Ideal.map_le_iff_le_comap] at hIS
        obtain ⟨g, hg, hgP⟩ := Set.not_subset.mp hIS
        apply Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hg)
        rw [IsScalarTower.algebraMap_apply A (C.thirdChart i l l') (Localization.AtPrime P)]
        exact IsLocalization.map_units (Localization.AtPrime P) (⟨algebraMap A (C.thirdChart i l l') g, hgP⟩ : P.primeCompl)
  · intro i
    refine ⟨algebraMap A (FractionRing A) (f i), Subalgebra.algebraMap_mem _ _, (hunit i).mem_nonZeroDivisors, ?_⟩
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨y, hy, hya⟩ := hfdiv i a ha
      rw [← hya]
      exact Submodule.mem_span_singleton.mpr ⟨⟨y, hy⟩, rfl⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.subset_span ⟨f i, hf𝔞 i, rfl⟩

theorem normalized_blowup_charts_of_tower (hTw : TowerSetupHypotheses.{u}) : ChartChainRegularOfCenter.{u} := by
  intro k _ _ p _ _ j R W w G
  obtain ⟨hsm, h𝔞, hIS⟩ := hTw k p j R W w G
  haveI := G.isAffine
  haveI := W.reduced
  have hft : Algebra.FiniteType k Γ(W.scheme, ⊤) := by
    have h₁ : RingHom.FiniteType (Scheme.Hom.appTop W.structureMap).hom :=
      (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).mp W.locally_of_finite_type
    have h₂ : RingHom.FiniteType (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom :=
      RingHom.FiniteType.of_surjective _ fun x => ⟨(Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom x, by simp⟩
    exact h₁.comp h₂
  haveI := hft
  haveI : IsNoetherianRing Γ(W.scheme, ⊤) := Algebra.FiniteType.isNoetherianRing k _
  exact ⟨hft, inferInstance,
    normalized_blowup_charts_ring k Γ(W.scheme, ⊤) G.towerIdeal (singularLocusIdeal R W) G.idealExponent
      G.singularExponent G.one_le_idealExponent G.one_le_singularExponent hsm h𝔞 hIS⟩

end Desingularization.FunctorialResolution
