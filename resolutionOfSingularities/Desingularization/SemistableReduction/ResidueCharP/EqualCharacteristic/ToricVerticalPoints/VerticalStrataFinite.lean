import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FaceIdeals.GeneratedFace
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.LogChartVerticalPoints
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ToricVerticalPoints.VerticalLocalToric
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata
universe u
namespace VerticalUnits
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.GeneratedFaces

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

lemma isUnitIn_monomial_of_isUnitIn_const {π : IdealSheaf vk K} {R : Subalgebra vk.integer K} {c : k}
    (hrad : radical R (π R) = radical R {algebraMap k K c}) (hcU : IsUnitIn R (algebraMap k K c)) {m : K} (hm : m ∈ monomials π R) :
    IsUnitIn R m := by
  have hc : algebraMap k K c ∈ radical R (π R) := by
    rw [hrad]; exact ⟨hcU.1, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
  obtain ⟨-, n, hn⟩ := hc
  have hmR : ({m} : Set K) ⊆ R := by rintro x rfl; exact hm.1
  have h1 : (algebraMap k K c) ^ n ∈ radical R {m} := span_radical_subset_radical hmR (span_mono hm.2.2 hn)
  obtain ⟨-, N, hN⟩ := h1
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hN
  have ha' : (a : K) * m = ((algebraMap k K c) ^ n) ^ N := ha
  have hcN : IsUnitIn R (((algebraMap k K c) ^ n) ^ N) := isUnitIn_pow (isUnitIn_pow hcU n) N
  rw [← ha', mul_comm] at hcN
  exact isUnitIn_of_mul_left hm.1 a.2 hcN

lemma isUnitIn_const_of_not_isVertical {R : Subalgebra vk.integer K} {c : k} (hc0 : c ≠ 0) (hclt : vk c < 1) (hv : ¬ IsVertical R) :
    IsUnitIn R (algebraMap k K c) := by
  by_contra hn
  exact hv ⟨c, hc0, hclt, algebraMap_mem_of_valuation_le_one R hclt.le, hn⟩

lemma isVertical_of_not_isUnitIn_monomial {π : IdealSheaf vk K} {R : Subalgebra vk.integer K} {c : k} (hc0 : c ≠ 0) (hclt : vk c < 1)
    (hrad : radical R (π R) = radical R {algebraMap k K c}) {m : K} (hm : m ∈ monomials π R) (hmU : ¬ IsUnitIn R m) : IsVertical R := by
  by_contra hv
  exact hmU (isUnitIn_monomial_of_isUnitIn_const hrad (isUnitIn_const_of_not_isVertical hc0 hclt hv) hm)

lemma nonunitsIn_eq_zero_of_isStratum {π : IdealSheaf vk K} {R : Subalgebra vk.integer K} {c : k}
    (hrad : radical R (π R) = radical R {algebraMap k K c}) (hcU : IsUnitIn R (algebraMap k K c)) (hst : IsStratum π R) :
    ∀ x ∈ nonunitsIn R, x = 0 := by
  intro x hx
  obtain ⟨-, n, hn⟩ := hst.2 hx
  have hE : nonunitsIn R ∩ monomials π R = ∅ := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun hz hzM => hz.2 (isUnitIn_monomial_of_isUnitIn_const hrad hcU hzM)
  rw [hE] at hn
  have hx0 : x ^ n = 0 := by simpa [span, Submodule.span_empty] using hn
  by_contra h
  exact pow_ne_zero n h hx0

lemma eq_of_nonunitsIn_eq_zero (hB : SpecLocalizationProperties vk) {A η η' : Subalgebra vk.integer K} (hη : η ∈ spec A) (hη' : η' ∈ spec A)
    (h0 : ∀ x ∈ nonunitsIn η, x = 0) (h0' : ∀ x ∈ nonunitsIn η', x = 0) : η = η' := by
  have key : ∀ ζ ζ' : Subalgebra vk.integer K, ζ ∈ spec A → ζ' ∈ spec A → (∀ x ∈ nonunitsIn ζ', x = 0) → ζ ≤ ζ' := by
    intro ζ ζ' hζ hζ' h0' z hz
    obtain ⟨-, -, hloc⟩ := hB.spec_iff.mp hζ
    obtain ⟨-, hAζ', -⟩ := hB.spec_iff.mp hζ'
    obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hloc z hz
    have hbU' : IsUnitIn ζ' b := by
      by_contra hn; exact hbU.2.1 (h0' b ⟨hAζ' hb, hn⟩)
    rw [div_eq_mul_inv]; exact ζ'.mul_mem (hAζ' ha) hbU'.2.2
  exact le_antisymm (key η η' hη hη' h0') (key η' η hη' hη h0)

theorem vertical_strata_finite_of_isLogChart (hB : SpecLocalizationProperties vk) (hCG : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.LogChart.LogChartGoodAtVerticalPoints vk) (hMonomialEqUnitMulTerm : LogCharts.MonomialEqUnitMulTerm vk) (hM1 : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.PolytopeMonoidFinitelyGenerated.{u})
    {ϖ : k} (h0 : ϖ ≠ 0) (hlt : vk ϖ < 1) (hun : ∀ c : k, vk c < 1 → vk (c / ϖ) ≤ 1)
    {π : IdealSheaf vk K} {A : Subalgebra vk.integer K} (hN : IsNoetherianRing A) {r c d : ℕ} {e : Fin r → Kˣ}
    {Q : Set (k × (Fin r → ℤ))}
    {y : Fin c → K} {W : Fin d → K} {a₀ : k × (Fin r → ℤ)} (hL : LogCharts.IsLogChart π A e Q y W a₀) :
    {η | η ∈ spec A ∧ IsStratum π η ∧ IsVertical η}.Finite := by
  classical
  obtain ⟨Gs, hGsQ, hGs⟩ := exists_finset_isUnitIn_or_mem_span (K := K) hM1 h0 hlt hun hL.2.1
  have hmemQ : ∀ a ∈ Q, monomialTerm e a ∈ A := fun a ha => monomialTerm_mem_of_isLogChart hL ha
  let I : Finset (k × (Fin r → ℤ)) → Ideal A := fun T => Ideal.span {x : A | ∃ g ∈ T, (x : K) = monomialTerm e g}
  have hsub : {η | η ∈ spec A ∧ IsStratum π η ∧ IsVertical η} ⊆
      ⋃ T ∈ (↑Gs.powerset : Set (Finset (k × (Fin r → ℤ)))), (localizationAt A) '' (I T).minimalPrimes := by
    rintro η ⟨hη, hst, hv⟩
    obtain ⟨-, hLoc⟩ := hB.spec_iff.mp hη
    have hAη : A ≤ η := hLoc.1
    obtain ⟨p, hp, hpU, hpη, -⟩ := hB.atPrime hAη hη
    have hPt : IsPoint η := ⟨A, hL.1, hη⟩
    obtain ⟨C, φ, -, -, hCQ, -⟩ := hCG K π A r c d e Q y W a₀ hL η hη hv
    let Mset : Set K := {f | ∃ g ∈ Gs, ¬ IsUnitIn η (monomialTerm e g) ∧ f = monomialTerm e g}
    have step1 : ∀ m ∈ nonunitsIn η, m ∈ monomials π η → m ∈ span η Mset := by
      intro m hm hmM
      obtain ⟨b, hb, hb0, hbU⟩ := hMonomialEqUnitMulTerm K π η hPt C m hmM
      obtain ⟨a, ha, f, hf, ha1, hf1, hfU, haU⟩ := hCQ b hb hb0
      have hc0 := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_ne_zero C.e hb0
      have ha0 := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_ne_zero e ha1
      have hf0 := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_ne_zero e hf1
      have hu : IsUnitIn η (m / monomialTerm e a) := by
        have h1 := isUnitIn_div (isUnitIn_mul hbU haU) hfU
        have h2 : m / monomialTerm C.e b * (monomialTerm C.e b * monomialTerm e f / monomialTerm e a) / monomialTerm e f = m / monomialTerm e a := by
          field_simp
        rwa [h2] at h1
      have hea : monomialTerm e a ∈ span η Mset := by
        rcases hGs η e (fun q hq => hAη (hmemQ q hq)) a ha ha1 with h | h
        · exfalso; apply hm.2
          have := isUnitIn_mul hu h
          rwa [div_mul_cancel₀ _ ha0] at this
        · exact h
      have hm' : m = (m / monomialTerm e a) * monomialTerm e a := (div_mul_cancel₀ _ ha0).symm
      rw [hm']
      exact mul_mem_span hu.1 hea
    have step2 : ∀ x ∈ nonunitsIn η, ∃ n : ℕ, x ^ n ∈ span η Mset := by
      intro x hx
      obtain ⟨-, n, hn⟩ := hst.2 hx
      exact ⟨n, (Submodule.span_le.mpr (by intro m hm; exact step1 m hm.1 hm.2)) hn⟩
    let T := Gs.filter (fun g => ¬ IsUnitIn η (monomialTerm e g))
    simp only [Set.mem_iUnion, Set.mem_image]
    refine ⟨T, Finset.mem_coe.mpr (Finset.mem_powerset.mpr (Finset.filter_subset _ _)), p, ?_, hpη.symm⟩
    refine ⟨⟨hp, ?_⟩, fun q hq hqp => ?_⟩
    · rw [Ideal.span_le]
      rintro x ⟨g, hg, hx⟩
      rw [SetLike.mem_coe, hpU, hx]
      exact (Finset.mem_filter.mp hg).2
    · intro x hx
      have hxN : (x : K) ∈ nonunitsIn η := ⟨hAη x.2, (hpU x).mp hx⟩
      obtain ⟨n, hn⟩ := step2 _ hxN
      obtain ⟨b, hbA, hbU, hb⟩ := (hB.span_loc hLoc).mp hn
      have hbI : (⟨b, hbA⟩ : A) * x ^ n ∈ I T := by
        apply mem_ideal_span_of_mem_span
        rw [Subalgebra.coe_mul, Subalgebra.coe_pow]
        refine span_mono ?_ hb
        rintro f ⟨g, hg, hgU, rfl⟩
        exact ⟨⟨monomialTerm e g, hmemQ g (hGsQ g hg)⟩,
          ⟨g, Finset.mem_filter.mpr ⟨hg, hgU⟩, rfl⟩, rfl⟩
      have hbq : (⟨b, hbA⟩ : A) ∉ q := fun h => ((hpU _).mp (hqp h)) hbU
      exact hq.1.mem_of_pow_mem n ((hq.1.mem_or_mem (hq.2 hbI)).resolve_left hbq)
  refine (Set.Finite.biUnion (Gs.powerset.finite_toSet) fun T _ =>
    (Ideal.finite_minimalPrimes_of_isNoetherianRing A (I T)).image _).subset hsub
end
end VerticalUnits

section
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata

theorem strata_finite_of_uniformizer (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hGC : LogCharts.LogChartNearGoodPoint vk) (hCG : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.LogChart.LogChartGoodAtVerticalPoints vk)
    (hMonomialEqUnitMulTerm : LogCharts.MonomialEqUnitMulTerm vk) (hM1 : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.PolytopeMonoidFinitelyGenerated.{u})
    (hN : ∀ (K : Type u) [Field K] [Algebra k K] (A : Subalgebra vk.integer K), IsAffineChart A → IsNoetherianRing A)
    {ϖ : k} (h0 : ϖ ≠ 0) (hlt : vk ϖ < 1) (hun : ∀ c : k, vk c < 1 → vk (c / ϖ) ≤ 1) :
    ∀ (K : Type u) [Field K] [Algebra k K] (X : ModelSpace vk K) (π₀ : IdealSheaf vk K) (V : ModelSpace vk K), IsGoodAtVerticalPoints X π₀ V →
      (strata V (pullback X π₀)).Finite := by
  intro K _ _ X π₀ V hGS
  obtain ⟨hX, hπ₀, hVv, hOv, hgood, c, hc0, hclt, hrad⟩ := hGS
  have hVo : IsOpenSubspace V V := ⟨subset_rfl, fun R hR => hV.pt hVv hR⟩
  have hπ : IsCoherentIdealSheaf V (pullback X π₀) := (hI.pull_idl hX hVo hOv hπ₀).1
  have hfld : ∀ A : Subalgebra vk.integer K, spec A ⊆ V →
      {η | η ∈ spec A ∧ IsStratum (pullback X π₀) η ∧ IsUnitIn η (algebraMap k K c)}.Subsingleton := by
    rintro A hAV η ⟨hη, hst, hcU⟩ η' ⟨hη', hst', hcU'⟩
    exact VerticalUnits.eq_of_nonunitsIn_eq_zero hB hη hη' (VerticalUnits.nonunitsIn_eq_zero_of_isStratum (hrad η (hAV hη)) hcU hst)
      (VerticalUnits.nonunitsIn_eq_zero_of_isStratum (hrad η' (hAV hη')) hcU' hst')
  have key : ∀ R : V, ∃ A : Subalgebra vk.integer K, IsAffineChart A ∧ R.1 ∈ spec A ∧ spec A ⊆ V ∧
      {η | η ∈ spec A ∧ IsStratum (pullback X π₀) η}.Finite := by
    rintro ⟨R, hR⟩
    obtain ⟨A, hA, hRA, hAV⟩ := hV.pt hVv hR
    by_cases hv : IsVertical R
    · obtain ⟨S, hSf, hSA, -, hS⟩ := hπ A hA hAV
      obtain ⟨C⟩ := hgood R hR hv
      obtain ⟨s, hsA, hsU, a₀, hL⟩ := hGC K (pullback X π₀) A R hA hRA ⟨S, hSf, hSA, hS⟩ C
      obtain ⟨hAc, hspec⟩ := hB.away_chart hA hsA hsU.2.1
      have hA'V : spec (away A s) ⊆ V := by rw [hspec]; exact fun R' hR' => hAV hR'.1
      refine ⟨away A s, hAc, ?_, hA'V, ?_⟩
      · rw [hspec]; exact ⟨hRA, hsU⟩
      · refine ((VerticalUnits.vertical_strata_finite_of_isLogChart hB hCG hMonomialEqUnitMulTerm hM1 h0 hlt hun (hN K _ hAc) hL).union (hfld _ hA'V).finite).subset ?_
        rintro η ⟨hη, hst⟩
        by_cases hcη : IsUnitIn η (algebraMap k K c)
        · exact Or.inr ⟨hη, hst, hcη⟩
        · exact Or.inl ⟨hη, hst, c, hc0, hclt, GeneratedFaces.algebraMap_mem_of_valuation_le_one η hclt.le, hcη⟩
    · have hcU := VerticalUnits.isUnitIn_const_of_not_isVertical hc0 hclt hv
      obtain ⟨hAc, hspec⟩ := hB.away_chart hA (GeneratedFaces.algebraMap_mem_of_valuation_le_one A hclt.le) hcU.2.1
      have hA'V : spec (away A (algebraMap k K c)) ⊆ V := by rw [hspec]; exact fun R' hR' => hAV hR'.1
      refine ⟨_, hAc, ?_, hA'V, ((hfld _ hA'V).finite).subset ?_⟩
      · rw [hspec]; exact ⟨hRA, hcU⟩
      · rintro η ⟨hη, hst⟩
        have hη2 := hη
        rw [hspec] at hη2
        exact ⟨hη, hst, hη2.2⟩
  choose Af hAf using key
  obtain ⟨s, hs, hcov⟩ := hV.subcover (fun i : V => spec (Af i)) hVv
    (fun i => ⟨fun R hR => (hAf i).2.2.1 hR, fun R hR => ⟨Af i, (hAf i).1, hR, subset_rfl⟩⟩)
  refine (hs.biUnion fun i _ => (hAf i).2.2.2).subset ?_
  rintro η ⟨hηV, hst⟩
  have h1 : η ∈ ⋃ i : V, spec (Af i) := Set.mem_iUnion.mpr ⟨⟨η, hηV⟩, (hAf _).2.1⟩
  rw [hcov] at h1
  simp only [Set.mem_iUnion] at h1 ⊢
  obtain ⟨i, hi, hηi⟩ := h1
  exact ⟨i, hi, hηi, hst⟩
end
end Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata
