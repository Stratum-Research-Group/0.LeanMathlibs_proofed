import Desingularization.SemistableReduction.LogChartAlgebra.MonomialLatticeUnits
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.CommutativeAlgebraAndCones.RationalCones
universe u
variable {k : Type u} [Field k]

theorem exists_monomial_characterizing_generization (hB : SubalgebraSpectrumProperties k) (hI : CoherentIdealProperties k) (hVr : NormalVarietyProperties k) (hGC : LogCharts.ExistsLogChartNearPoint k) (hCG : LogCharts.LogChartPointHasLogCoord k)
    (hMonomialDivUnitTimesMonomial : LogCharts.MonomialDivisorUnitTimesMonomial k) (hMonoidMonomialsAreMonomial : LogCharts.MonoidMonomialsAreMonomial k) (hFP : RadicalOfFaceComplementIsPrime k) :
    ∀ (K : Type u) [Field K] [Algebra k K] (X : Desingularization.LogRegularModels.Model k K) (π₀ : Desingularization.LogRegularModels.IdealSheaf k K) (V : Desingularization.LogRegularModels.Model k K), IsGoodModelOver X π₀ V →
    ∀ R ∈ V, ∀ R' ∈ V, R ≤ R' →
      (∃ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R, Desingularization.LogRegularModels.IsUnitIn R' m ∧ ∀ ξ ∈ components V (Desingularization.LogRegularModels.pullback X π₀) R, (R' ≤ ξ ↔ ord (Desingularization.LogRegularModels.pullback X π₀) ξ m = 0)) ∧
      ∀ m' ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R', ∃ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R, Desingularization.LogRegularModels.IsUnitIn R' (m' / m) := by
  intro K _ _ X π₀ V h R hR R' hR' hle
  refine ⟨?_, fun m' hm' => exists_monomial_isUnit_div_of_le hB hI hVr hGC hCG hMonomialDivUnitTimesMonomial hMonoidMonomialsAreMonomial h hR hR' hle hm'⟩
  classical
  have hV := h.2.2.1
  have hπ := isIdealSheaf_pullback hI hVr h
  have hpt := isPoint_of_mem_variety hVr hV hR
  have hπR : Desingularization.LogRegularModels.pullback X π₀ R ⊆ R := (hI.at_pt (isOpenIn_self hVr hV) hπ hR).1
  obtain ⟨C⟩ := h.2.2.2.2 R hR
  have hMQ' := fun a (ha : a ∈ C.Q) => hMonoidMonomialsAreMonomial K (Desingularization.LogRegularModels.pullback X π₀) R hpt hπR C a ha
  have hmemR : ∀ a ∈ C.Q, LogCharts.laurentMonomial C.e a ∈ R := fun a ha => (hMQ' a ha).1.1
  obtain ⟨T, hT, -⟩ := C.fg.exists_minimal_closure_eq
  have hTQ : ∀ t ∈ T, t ∈ C.Q := fun t ht => by
    rw [← hT]; exact AddSubmonoid.subset_closure (Finset.mem_coe.2 ht)
  set T' := T.filter (fun t => Desingularization.LogRegularModels.IsUnitIn R' (LogCharts.laurentMonomial C.e t)) with hT'
  have haQ : (∑ t ∈ T', t) ∈ C.Q :=
    AddSubmonoid.sum_mem _ (fun t ht => hTQ t (Finset.mem_filter.1 ht).1)
  have hma : LogCharts.laurentMonomial C.e (∑ t ∈ T', t) = ∏ t ∈ T', LogCharts.laurentMonomial C.e t := laurentMonomial_sum C.e T' (fun t => t)
  have hmu : Desingularization.LogRegularModels.IsUnitIn R' (LogCharts.laurentMonomial C.e (∑ t ∈ T', t)) := by
    rw [hma]; exact isUnit_prod _ _ (fun t ht => (Finset.mem_filter.1 ht).2)
  refine ⟨LogCharts.laurentMonomial C.e (∑ t ∈ T', t), (hMQ' _ haQ).1, hmu, ?_⟩
  rintro ξ ⟨hξV, hRξ, hc⟩
  have hpξ := isPoint_of_mem_variety hVr hV hξV
  have hmξ := mem_monomials_of_le hI hV hπ hR hξV hRξ (hMQ' _ haQ).1
  rw [((ord_properties_of_isBoundaryComponent K _ ξ hpξ hc).1 _ hmξ _ hmξ).2.2.2]
  refine ⟨fun hR'ξ => isUnit_of_le hR'ξ hmu, fun hu => ?_⟩
  have hT'u : ∀ t ∈ T', Desingularization.LogRegularModels.IsUnitIn ξ (LogCharts.laurentMonomial C.e t) := by
    intro t ht
    rw [hma, ← Finset.mul_prod_erase T' _ ht] at hu
    exact isUnit_left_of_isUnit_mul (hRξ (hmemR t (hTQ t (Finset.mem_filter.1 ht).1)))
      (prod_mem fun i hi => hRξ (hmemR i (hTQ i (Finset.mem_filter.1 (Finset.mem_of_mem_erase hi)).1))) hu
  have hup : ∀ b ∈ C.Q, Desingularization.LogRegularModels.IsUnitIn R' (LogCharts.laurentMonomial C.e b) → Desingularization.LogRegularModels.IsUnitIn ξ (LogCharts.laurentMonomial C.e b) := by
    intro b hb
    rw [← hT] at hb
    induction hb using AddSubmonoid.closure_induction with
    | mem t ht => intro hu'; exact hT'u t (Finset.mem_filter.2 ⟨Finset.mem_coe.1 ht, hu'⟩)
    | zero => intro _; rw [LogCharts.EtaleLogCharts.laurentMonomial_zero]; exact isUnit_one ξ
    | add x y hx hy ihx ihy =>
      intro hu'
      rw [LogCharts.EtaleLogCharts.laurentMonomial_add] at hu' ⊢
      have hxR : LogCharts.laurentMonomial C.e x ∈ R' := hle (hmemR x (hT ▸ hx))
      have hyR : LogCharts.laurentMonomial C.e y ∈ R' := hle (hmemR y (hT ▸ hy))
      exact isUnit_mul (ihx (isUnit_left_of_isUnit_mul hxR hyR hu')) (ihy (isUnit_right_of_isUnit_mul hxR hyR hu'))
  let F : AddSubmonoid (Fin C.r → ℤ) :=
    { carrier := {b | b ∈ C.Q ∧ Desingularization.LogRegularModels.IsUnitIn ξ (LogCharts.laurentMonomial C.e b)}
      zero_mem' := ⟨C.Q.zero_mem, by rw [LogCharts.EtaleLogCharts.laurentMonomial_zero]; exact isUnit_one ξ⟩
      add_mem' := fun {x y} hx hy =>
        ⟨C.Q.add_mem hx.1 hy.1, by rw [LogCharts.EtaleLogCharts.laurentMonomial_add]; exact isUnit_mul hx.2 hy.2⟩ }
  have hFQ : F ≤ C.Q := fun b hb => hb.1
  have hface : ∀ x ∈ C.Q, ∀ y ∈ C.Q, x + y ∈ F → x ∈ F := fun x hx y hy hxy =>
    ⟨hx, isUnit_left_of_isUnit_mul (hRξ (hmemR x hx)) (hRξ (hmemR y hy)) (by rw [← LogCharts.EtaleLogCharts.laurentMonomial_add]; exact hxy.2)⟩
  obtain ⟨η, hηR, hη⟩ := hFP K (Desingularization.LogRegularModels.pullback X π₀) R hpt C F hFQ hface
  have hξR : ξ ∈ Desingularization.LogRegularModels.spec R := (hVr.gen hV hR).2 ⟨hξV, hRξ⟩
  have hR'R : R' ∈ Desingularization.LogRegularModels.spec R := (hVr.gen hV hR).2 ⟨hR', hle⟩
  have hξη : ξ ≤ η := (hη ξ hξR).1 (fun b hb hbF hu => hbF ⟨hb, hu⟩)
  have hR'η : R' ≤ η := (hη R' hR'R).1 (fun b hb hbF hu => hbF ⟨hb, hup b hb hu⟩)
  obtain ⟨g, hg⟩ := exists_isMonomialGenerator_of_isBoundaryComponent hc
  have hlocξ := (hB.pt hpξ).1
  have hηξ : η ∈ Desingularization.LogRegularModels.spec ξ := hB.mid hηR hRξ hξη
  obtain ⟨a₀, ha₀Q, _, hrad⟩ := C.bdry
  have hm0R : LogCharts.laurentMonomial C.e a₀ ∈ Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.pullback X π₀ R) := by
    rw [hrad]; exact subset_radical (Set.singleton_subset_iff.2 (hmemR a₀ ha₀Q)) (Set.mem_singleton _)
  obtain ⟨_, N, hN⟩ := hm0R
  have hNξ : LogCharts.laurentMonomial C.e a₀ ^ N ∈ Desingularization.LogRegularModels.nonUnits ξ := by
    apply subset_nonUnits_of_isBoundaryComponent hc
    rw [hI.gen hV hπ hR hξV hRξ]; exact spanIn_subset_of_le hRξ _ hN
  have ha₀F : a₀ ∉ F := fun hF => hNξ.2 (isUnit_pow hF.2 N)
  have hηa₀ : ¬ Desingularization.LogRegularModels.IsUnitIn η (LogCharts.laurentMonomial C.e a₀) := (hη η hηR).2 le_rfl a₀ ha₀Q ha₀F
  have hgη : ¬ Desingularization.LogRegularModels.IsUnitIn η g := fun hgu =>
    hηa₀ (isUnit_monomial_of_le_of_isUnit_generator hg (mem_monomials_of_le hI hV hπ hR hξV hRξ (hMQ' a₀ ha₀Q).1) hξη hgu)
  have := eq_of_mem_spec_of_not_isUnit_generator hB hlocξ hc hg hηξ hgη
  rw [← this]; exact hR'η
end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators

namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones
universe v
variable (k : Type v) [Field k]

theorem ord_properties_of_isBoundaryComponent : ∀ (K : Type v) [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K) (ξ : Subalgebra k K), IsPoint ξ → IsBoundaryComponent π ξ →
    (∀ m ∈ Desingularization.LogRegularModels.monomials π ξ, ∀ m' ∈ Desingularization.LogRegularModels.monomials π ξ, ord π ξ (m * m') = ord π ξ m + ord π ξ m' ∧
      ord π ξ (m / m') = ord π ξ m - ord π ξ m' ∧ 0 ≤ ord π ξ m ∧ (ord π ξ m = 0 ↔ Desingularization.LogRegularModels.IsUnitIn ξ m)) ∧
    ∀ u, Desingularization.LogRegularModels.IsUnitIn ξ u → ∀ x, ord π ξ (u * x) = ord π ξ x :=
  fun K _ _ π ξ hp hc => Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.ord_properties_of_isBoundaryComponent (k := k) K π ξ hp hc

theorem components_finite (hB : SubalgebraSpectrumProperties k) (hI : CoherentIdealProperties k) (hVr : NormalVarietyProperties k) (hK : KrullProperty k) :
    ∀ (K : Type v) [Field K] [Algebra k K] (X : Desingularization.LogRegularModels.Model k K) (π₀ : Desingularization.LogRegularModels.IdealSheaf k K) (V : Desingularization.LogRegularModels.Model k K), IsGoodModelOver X π₀ V →
    ∀ R ∈ V, (components V (Desingularization.LogRegularModels.pullback X π₀) R).Finite :=
  Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.components_finite hB hI hVr hK

theorem div_mem_iff_ord_le (hI : CoherentIdealProperties k) (hVr : NormalVarietyProperties k) (hK : KrullProperty k) :
    ∀ (K : Type v) [Field K] [Algebra k K] (X : Desingularization.LogRegularModels.Model k K) (π₀ : Desingularization.LogRegularModels.IdealSheaf k K) (V : Desingularization.LogRegularModels.Model k K), IsGoodModelOver X π₀ V →
    ∀ R ∈ V, ∀ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R, ∀ m' ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R,
      (m' / m ∈ R ↔ ∀ ξ ∈ components V (Desingularization.LogRegularModels.pullback X π₀) R, ord (Desingularization.LogRegularModels.pullback X π₀) ξ m ≤ ord (Desingularization.LogRegularModels.pullback X π₀) ξ m') :=
  Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.div_mem_iff_ord_le hI hVr hK

theorem exists_monomial_characterizing_generization (hB : SubalgebraSpectrumProperties k) (hI : CoherentIdealProperties k) (hVr : NormalVarietyProperties k) (hGC : LogCharts.ExistsLogChartNearPoint k) (hCG : LogCharts.LogChartPointHasLogCoord k)
    (hMonomialDivUnitTimesMonomial : LogCharts.MonomialDivisorUnitTimesMonomial k) (hMonoidMonomialsAreMonomial : LogCharts.MonoidMonomialsAreMonomial k) (hFP : RadicalOfFaceComplementIsPrime k) :
    ∀ (K : Type v) [Field K] [Algebra k K] (X : Desingularization.LogRegularModels.Model k K) (π₀ : Desingularization.LogRegularModels.IdealSheaf k K) (V : Desingularization.LogRegularModels.Model k K), IsGoodModelOver X π₀ V →
    ∀ R ∈ V, ∀ R' ∈ V, R ≤ R' →
      (∃ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R, Desingularization.LogRegularModels.IsUnitIn R' m ∧ ∀ ξ ∈ components V (Desingularization.LogRegularModels.pullback X π₀) R, (R' ≤ ξ ↔ ord (Desingularization.LogRegularModels.pullback X π₀) ξ m = 0)) ∧
      ∀ m' ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R', ∃ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R, Desingularization.LogRegularModels.IsUnitIn R' (m' / m) :=
  Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.exists_monomial_characterizing_generization hB hI hVr hGC hCG hMonomialDivUnitTimesMonomial hMonoidMonomialsAreMonomial hFP

theorem exists_monomialLattice_apply_eq_one (hB : SubalgebraSpectrumProperties k) (hI : CoherentIdealProperties k) (hVr : NormalVarietyProperties k) (hGC : LogCharts.ExistsLogChartNearPoint k) (hCG : LogCharts.LogChartPointHasLogCoord k)
    (hMonomialDivUnitTimesMonomial : LogCharts.MonomialDivisorUnitTimesMonomial k) (hMonoidMonomialsAreMonomial : LogCharts.MonoidMonomialsAreMonomial k) :
    ∀ (K : Type v) [Field K] [Algebra k K] (X : Desingularization.LogRegularModels.Model k K) (π₀ : Desingularization.LogRegularModels.IdealSheaf k K) (V : Desingularization.LogRegularModels.Model k K), IsGoodModelOver X π₀ V →
    ∀ R ∈ V, ∀ ξ : components V (Desingularization.LogRegularModels.pullback X π₀) R, ∃ l ∈ monomialLattice V (Desingularization.LogRegularModels.pullback X π₀) R, l ξ = 1 :=
  Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.exists_monomialLattice_apply_eq_one hB hI hVr hGC hCG hMonomialDivUnitTimesMonomial hMonoidMonomialsAreMonomial

end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution
