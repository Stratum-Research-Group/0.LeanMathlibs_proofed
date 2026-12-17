import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ToricStrata
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TaylorMapDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.PolytopeMonoidGeneration
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.MonomialTerm
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata
namespace GeneratedFaces
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

lemma isUnitIn_one (R : Subalgebra vk.integer K) : IsUnitIn R 1 := ⟨R.one_mem, one_ne_zero, by simpa using R.one_mem⟩

lemma isUnitIn_mul {R : Subalgebra vk.integer K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

lemma isUnitIn_inv {R : Subalgebra vk.integer K} {x : K} (hx : IsUnitIn R x) : IsUnitIn R x⁻¹ :=
  ⟨hx.2.2, inv_ne_zero hx.2.1, by rw [inv_inv]; exact hx.1⟩

lemma isUnitIn_div {R : Subalgebra vk.integer K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x / y) := by
  rw [div_eq_mul_inv]
  exact isUnitIn_mul hx (isUnitIn_inv hy)

lemma span_mono {R : Subalgebra vk.integer K} {S S' : Set K} (h : S ⊆ S') : span R S ⊆ span R S' :=
  Submodule.span_mono h

lemma mul_mem_span {R : Subalgebra vk.integer K} {S : Set K} {x z : K} (hx : x ∈ R) (hz : z ∈ span R S) :
    x * z ∈ span R S := by
  have h3 := Submodule.smul_mem (Submodule.span R S) (⟨x, hx⟩ : R) hz
  rwa [Subalgebra.smul_def] at h3

lemma mem_ideal_span_of_mem_span {A : Subalgebra vk.integer K} {S : Set A} {z : A}
    (h : (z : K) ∈ span A ((↑) '' S)) : z ∈ Ideal.span S := by
  have e1 : Submodule.span A ((↑) '' S : Set K) = (Submodule.span A S).map (Algebra.linearMap A K) := by
    rw [Submodule.map_span]; congr 1
  have h' : (z : K) ∈ (Submodule.span A S).map (Algebra.linearMap A K) := by rw [← e1]; exact h
  obtain ⟨w, hw, hwz⟩ := Submodule.mem_map.mp h'
  have : w = z := Subtype.val_injective (by simpa using hwz)
  rw [← this]
  exact hw

lemma algebraMap_mem_of_valuation_le_one (R : Subalgebra vk.integer K) {c : k} (hc : vk c ≤ 1) : algebraMap k K c ∈ R :=
  R.algebraMap_mem (⟨c, hc⟩ : vk.integer)

lemma monomialTerm_mem_of_isLogChart {π : IdealSheaf vk K} {A : Subalgebra vk.integer K} {r c d : ℕ} {e : Fin r → Kˣ} {Q : Set (k × (Fin r → ℤ))}
    {y : Fin c → K} {W : Fin d → K} {a₀ : k × (Fin r → ℤ)} (hL : LogCharts.IsLogChart π A e Q y W a₀) {a : k × (Fin r → ℤ)}
    (ha : a ∈ Q) : monomialTerm e a ∈ A := by
  obtain ⟨h, -⟩ := hL.2.2.1
  exact h (Algebra.subset_adjoin (Or.inl (Or.inl ⟨a, ha, rfl⟩)))

def IsUnitOrMemSpan (R : Subalgebra vk.integer K) (M : Set K) (x : K) : Prop := x ∈ R ∧ (IsUnitIn R x ∨ x ∈ span R M)

lemma isUnitOrMemSpan_mul {R : Subalgebra vk.integer K} {M : Set K} {x y : K} (hx : IsUnitOrMemSpan R M x) (hy : IsUnitOrMemSpan R M y) :
    IsUnitOrMemSpan R M (x * y) := by
  refine ⟨R.mul_mem hx.1 hy.1, ?_⟩
  rcases hx.2 with h1 | h1
  · rcases hy.2 with h2 | h2
    · exact Or.inl (isUnitIn_mul h1 h2)
    · exact Or.inr (mul_mem_span hx.1 h2)
  · right
    rw [mul_comm]
    exact mul_mem_span hy.1 h1

lemma isUnitOrMemSpan_one {R : Subalgebra vk.integer K} {M : Set K} : IsUnitOrMemSpan R M 1 := ⟨R.one_mem, Or.inl (isUnitIn_one R)⟩

lemma isUnitOrMemSpan_pow {R : Subalgebra vk.integer K} {M : Set K} {x : K} (hx : IsUnitOrMemSpan R M x) (n : ℕ) : IsUnitOrMemSpan R M (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isUnitOrMemSpan_one
  | succ n ih => rw [pow_succ]; exact isUnitOrMemSpan_mul ih hx

lemma isUnitOrMemSpan_prod {R : Subalgebra vk.integer K} {M : Set K} {ι : Type*} (s : Finset ι) (f : ι → K)
    (h : ∀ i ∈ s, IsUnitOrMemSpan R M (f i)) : IsUnitOrMemSpan R M (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isUnitOrMemSpan_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isUnitOrMemSpan_mul (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma isUnitOrMemSpan_algebraMap_of_uniformizer {R : Subalgebra vk.integer K} {M : Set K} {ϖ : k} (h0 : ϖ ≠ 0) (hlt : vk ϖ < 1)
    (hun : ∀ c : k, vk c < 1 → vk (c / ϖ) ≤ 1) (hϖ : IsUnitOrMemSpan R M (algebraMap k K ϖ)) {c : k} (hc0 : c ≠ 0)
    (hc : vk c ≤ 1) : IsUnitOrMemSpan R M (algebraMap k K c) := by
  have hϖ0 : vk ϖ ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
  have key : ∀ n : ℕ, ∀ c : k, vk ϖ ^ n < vk c → vk c ≤ 1 → IsUnitOrMemSpan R M (algebraMap k K c) := by
    intro n
    induction n with
    | zero => intro c h1 h2; rw [pow_zero] at h1; exact absurd h2 (not_le.mpr h1)
    | succ n ih =>
      intro c h1 h2
      rcases lt_or_eq_of_le h2 with h3 | h3
      · have h4 : vk ϖ ^ n < vk (c / ϖ) := by
          rw [map_div₀, lt_div_iff₀ (pos_iff_ne_zero.mpr hϖ0), ← pow_succ]; exact h1
        have h5 := isUnitOrMemSpan_mul hϖ (ih _ h4 (hun c h3))
        have e : ϖ * (c / ϖ) = c := by field_simp
        rwa [← map_mul, e] at h5
      · have hc0 : c ≠ 0 := by rintro rfl; simp at h3
        refine ⟨algebraMap_mem_of_valuation_le_one R h2, Or.inl ⟨algebraMap_mem_of_valuation_le_one R h2, (map_ne_zero _).mpr hc0, ?_⟩⟩
        rw [← map_inv₀]
        exact algebraMap_mem_of_valuation_le_one R (by rw [map_inv₀, h3, inv_one])
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hc0)) hlt
  exact key n c hn hc

lemma monomialTerm_prod {r : ℕ} (e : Fin r → Kˣ) (S : Finset (k × (Fin r → ℤ))) (n : k × (Fin r → ℤ) → ℕ) :
    monomialTerm e (∏ s ∈ S, s.1 ^ n s, ∑ s ∈ S, n s • s.2) = ∏ s ∈ S, monomialTerm e s ^ n s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_const]
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha, ← ih, ← Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_pow,
      ← Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_mul]

lemma exists_finset_isUnitIn_or_mem_span (hM1 : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.PolytopeMonoidFinitelyGenerated.{u}) {ϖ : k} (h0 : ϖ ≠ 0) (hlt : vk ϖ < 1)
    (hun : ∀ c : k, vk c < 1 → vk (c / ϖ) ≤ 1) {r : ℕ} {Q : Set (k × (Fin r → ℤ))} (hQ : LogCharts.IsPolytopeMonoid vk Q) :
    ∃ Gs : Finset (k × (Fin r → ℤ)), (∀ g ∈ Gs, g ∈ Q) ∧
      ∀ (R : Subalgebra vk.integer K) (e : Fin r → Kˣ), (∀ q ∈ Q, monomialTerm e q ∈ R) → ∀ q ∈ Q, q.1 ≠ 0 →
        IsUnitIn R (monomialTerm e q) ∨ monomialTerm e q ∈ span R {f | ∃ g ∈ Gs, ¬ IsUnitIn R (monomialTerm e g) ∧ f = monomialTerm e g} := by
  classical
  obtain ⟨m, t, hm, rfl⟩ := hQ
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h
    refine ⟨∅, by simp, fun R e hR q hq hq0 => Or.inl ⟨hR q hq, Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_ne_zero e hq0, ?_⟩⟩
    rw [← Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_inv]
    exact hR _ (by rw [Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.polytopeMonoid_eq_univ_of_fin_zero]; trivial)
  · obtain ⟨S, hS, hgen⟩ := hM1 k vk r m t h
    have hmem : ∀ g ∈ insert (ϖ, (0 : Fin r → ℤ)) S, g ∈ polytopeMonoid vk t := by
      intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hg
      · exact Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.const_mem_polytopeMonoid hlt.le
      · exact (hS g hg).1
    refine ⟨insert (ϖ, 0) S, hmem, ?_⟩
    intro R e hR q hq hq0
    have hg : ∀ g ∈ insert (ϖ, (0 : Fin r → ℤ)) S,
        IsUnitOrMemSpan R {f | ∃ g ∈ insert (ϖ, (0 : Fin r → ℤ)) S, ¬ IsUnitIn R (monomialTerm e g) ∧ f = monomialTerm e g} (monomialTerm e g) := by
      intro g hg
      refine ⟨hR g (hmem g hg), ?_⟩
      by_cases hU : IsUnitIn R (monomialTerm e g)
      · exact Or.inl hU
      · exact Or.inr (Submodule.subset_span ⟨g, hg, hU, rfl⟩)
    obtain ⟨n, c, hc, e1, e2⟩ := hgen q hq
    have hc0 : c ≠ 0 := by rintro rfl; rw [zero_mul] at e1; exact hq0 e1
    have e3 : monomialTerm e q = algebraMap k K c * ∏ s ∈ S, monomialTerm e s ^ n s := by
      rw [← monomialTerm_prod, ← Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_const e c, ← Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_mul]
      congr 1
      exact Prod.ext e1 (by simpa using e2)
    have hϖ := hg (ϖ, 0) (Finset.mem_insert_self _ _)
    rw [Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_const] at hϖ
    rw [e3]
    exact (isUnitOrMemSpan_mul (isUnitOrMemSpan_algebraMap_of_uniformizer h0 hlt hun hϖ hc0 hc)
      (isUnitOrMemSpan_prod S _ fun s hs => isUnitOrMemSpan_pow (hg s (Finset.mem_insert_of_mem hs)) _)).2
end
section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem strata_finite_of_isLogChart (hB : SpecLocalizationProperties vk) (hCG : LogCharts.PointsOfLogChartGood vk) (hMF : LogCharts.MonomialEqUnitMulTerm vk) (hM1 : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.PolytopeMonoidFinitelyGenerated.{u})
    {ϖ : k} (h0 : ϖ ≠ 0) (hlt : vk ϖ < 1) (hun : ∀ c : k, vk c < 1 → vk (c / ϖ) ≤ 1)
    {π : IdealSheaf vk K} {A : Subalgebra vk.integer K} (hN : IsNoetherianRing A) {r c d : ℕ} {e : Fin r → Kˣ}
    {Q : Set (k × (Fin r → ℤ))}
    {y : Fin c → K} {W : Fin d → K} {a₀ : k × (Fin r → ℤ)} (hL : LogCharts.IsLogChart π A e Q y W a₀) :
    {η | η ∈ spec A ∧ IsStratum π η}.Finite := by
  classical
  obtain ⟨Gs, hGsQ, hGs⟩ := exists_finset_isUnitIn_or_mem_span (K := K) hM1 h0 hlt hun hL.2.1
  have hmemQ : ∀ a ∈ Q, monomialTerm e a ∈ A := fun a ha => monomialTerm_mem_of_isLogChart hL ha
  let I : Finset (k × (Fin r → ℤ)) → Ideal A := fun T => Ideal.span {x : A | ∃ g ∈ T, (x : K) = monomialTerm e g}
  have hsub : {η | η ∈ spec A ∧ IsStratum π η} ⊆
      ⋃ T ∈ (↑Gs.powerset : Set (Finset (k × (Fin r → ℤ)))), (localizationAt A) '' (I T).minimalPrimes := by
    rintro η ⟨hη, hst⟩
    obtain ⟨-, hLoc⟩ := hB.spec_iff.mp hη
    have hAη : A ≤ η := hLoc.1
    obtain ⟨p, hp, hpU, hpη, -⟩ := hB.atPrime hAη hη
    have hPt : IsPoint η := ⟨A, hL.1, hη⟩
    obtain ⟨C, φ, -, -, hCQ, -⟩ := hCG K π A r c d e Q y W a₀ hL η hη
    let Mset : Set K := {f | ∃ g ∈ Gs, ¬ IsUnitIn η (monomialTerm e g) ∧ f = monomialTerm e g}
    have step1 : ∀ m ∈ nonunitsIn η, m ∈ monomials π η → m ∈ span η Mset := by
      intro m hm hmM
      obtain ⟨b, hb, hb0, hbU⟩ := hMF K π η hPt C m hmM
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
        · exfalso
          apply hm.2
          have := isUnitIn_mul hu h
          rwa [div_mul_cancel₀ _ ha0] at this
        · exact h
      have hm' : m = (m / monomialTerm e a) * monomialTerm e a := (div_mul_cancel₀ _ ha0).symm
      rw [hm']
      exact mul_mem_span hu.1 hea
    have step2 : ∀ x ∈ nonunitsIn η, ∃ n : ℕ, x ^ n ∈ span η Mset := by
      intro x hx
      obtain ⟨-, n, hn⟩ := hst.2 hx
      exact ⟨n, ((Submodule.span_le (s := nonunitsIn η ∩ monomials π η)).mpr (fun m hm => step1 m hm.1 hm.2)) hn⟩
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
end GeneratedFaces

section
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra

theorem strata_finite (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hGC : LogCharts.LogChartNearGoodPoint vk) (hCG : LogCharts.PointsOfLogChartGood vk)
    (hMF : LogCharts.MonomialEqUnitMulTerm vk) (hM1 : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.PolytopeMonoidFinitelyGenerated.{u})
    (hN : ∀ (K : Type u) [Field K] [Algebra k K] (A : Subalgebra vk.integer K), IsAffineChart A → IsNoetherianRing A)
    {ϖ : k} (h0 : ϖ ≠ 0) (hlt : vk ϖ < 1) (hun : ∀ c : k, vk c < 1 → vk (c / ϖ) ≤ 1) :
    ∀ (K : Type u) [Field K] [Algebra k K] (X : ModelSpace vk K) (π₀ : IdealSheaf vk K) (V : ModelSpace vk K), IsGoodModel X π₀ V →
      (strata V (pullback X π₀)).Finite := by
  intro K _ _ X π₀ V hGS
  obtain ⟨hX, hπ₀, hVv, hOv, hgood⟩ := hGS
  have hVo : IsOpenSubspace V V := ⟨subset_rfl, fun R hR => hV.pt hVv hR⟩
  have hπ : IsCoherentIdealSheaf V (pullback X π₀) := (hI.pull_idl hX hVo hOv hπ₀).1
  have key : ∀ R : V, ∃ A : Subalgebra vk.integer K, IsAffineChart A ∧ R.1 ∈ spec A ∧ spec A ⊆ V ∧
      {η | η ∈ spec A ∧ IsStratum (pullback X π₀) η}.Finite := by
    rintro ⟨R, hR⟩
    obtain ⟨A, hA, hRA, hAV⟩ := hV.pt hVv hR
    obtain ⟨S, hSf, hSA, -, hS⟩ := hπ A hA hAV
    obtain ⟨C⟩ := hgood R hR
    obtain ⟨s, hsA, hsU, a₀, hL⟩ := hGC K (pullback X π₀) A R hA hRA ⟨S, hSf, hSA, hS⟩ C
    obtain ⟨hAc, hspec⟩ := hB.away_chart hA hsA hsU.2.1
    refine ⟨away A s, hAc, ?_, ?_, GeneratedFaces.strata_finite_of_isLogChart hB hCG hMF hM1 h0 hlt hun (hN K _ hAc) hL⟩
    · rw [hspec]; exact ⟨hRA, hsU⟩
    · rw [hspec]; exact fun R' hR' => hAV hR'.1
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
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata
