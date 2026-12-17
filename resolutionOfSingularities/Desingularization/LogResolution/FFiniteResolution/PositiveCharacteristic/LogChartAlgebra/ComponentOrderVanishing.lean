import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.MonomialUnitProducts
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.BoundaryComponents
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
universe u
variable {k : Type u} [Field k]

theorem exists_monomial_le_iff_ord_eq_zero_of_le (hB : SubalgebraSpecProperties k) (hI : IdealSheafProperties k) (hVr : VarietyProperties k) (hGC : LogCharts.LogChartOnBasicOpen k) (hCG : LogCharts.LogChartPointHasLogCoord k)
    (hMonomialDivisorUnitMul : LogCharts.MonomialDivisorEqUnitMulMonomial k) (hMonomialsMemMono : LogCharts.MonomialsMemMono k) (hFP : FaceRadicalIsPrime k) :
    ∀ (K : Type u) [Field K] [Algebra k K] (X : BirationalSpace k K) (π₀ : IdealSheaf k K) (V : BirationalSpace k K), IsGoodOver X π₀ V →
    ∀ R ∈ V, ∀ R' ∈ V, R ≤ R' →
      (∃ m ∈ monomials (pullback X π₀) R, IsUnitIn R' m ∧ ∀ ξ ∈ components V (pullback X π₀) R, (R' ≤ ξ ↔ ord (pullback X π₀) ξ m = 0)) ∧
      ∀ m' ∈ monomials (pullback X π₀) R', ∃ m ∈ monomials (pullback X π₀) R, IsUnitIn R' (m' / m) := by
  intro K _ _ X π₀ V h R hR R' hR' hle
  refine ⟨?_, fun m' hm' => exists_monomial_isUnitIn_div_of_le hB hI hVr hGC hCG hMonomialDivisorUnitMul hMonomialsMemMono h hR hR' hle hm'⟩
  classical
  have hV := h.2.2.1
  have hπ := isCoherentIdeal_pullback hI hVr h
  have hpt := isPoint_of_mem hVr hV hR
  have hπR : pullback X π₀ R ⊆ R := (hI.at_pt (isOpenIn_self hVr hV) hπ hR).1
  obtain ⟨C⟩ := h.2.2.2.2 R hR
  have hMQ' := fun a (ha : a ∈ C.Q) => hMonomialsMemMono K (pullback X π₀) R hpt hπR C a ha
  have hmemR : ∀ a ∈ C.Q, LogCharts.laurentMonomial C.e a ∈ R := fun a ha => (hMQ' a ha).1.1
  obtain ⟨T, hT, -⟩ := C.fg.exists_minimal_closure_eq
  have hTQ : ∀ t ∈ T, t ∈ C.Q := fun t ht => by rw [← hT]; exact AddSubmonoid.subset_closure (Finset.mem_coe.2 ht)
  set T' := T.filter (fun t => IsUnitIn R' (LogCharts.laurentMonomial C.e t)) with hT'
  have haQ : (∑ t ∈ T', t) ∈ C.Q := AddSubmonoid.sum_mem _ (fun t ht => hTQ t (Finset.mem_filter.1 ht).1)
  have hma : LogCharts.laurentMonomial C.e (∑ t ∈ T', t) = ∏ t ∈ T', LogCharts.laurentMonomial C.e t := laurentMonomial_sum C.e T' (fun t => t)
  have hmu : IsUnitIn R' (LogCharts.laurentMonomial C.e (∑ t ∈ T', t)) := by
    rw [hma]; exact isUnitIn_prod _ _ (fun t ht => (Finset.mem_filter.1 ht).2)
  refine ⟨LogCharts.laurentMonomial C.e (∑ t ∈ T', t), (hMQ' _ haQ).1, hmu, ?_⟩
  rintro ξ ⟨hξV, hRξ, hc⟩
  have hpξ := isPoint_of_mem hVr hV hξV
  have hmξ := mem_monomials_of_le hI hV hπ hR hξV hRξ (hMQ' _ haQ).1
  rw [((ord_monomials_mul_div_nonneg_eq_zero_iff K _ ξ hpξ hc).1 _ hmξ _ hmξ).2.2.2]
  refine ⟨fun hR'ξ => isUnitIn_of_le hR'ξ hmu, fun hu => ?_⟩
  have hT'u : ∀ t ∈ T', IsUnitIn ξ (LogCharts.laurentMonomial C.e t) := by
    intro t ht
    rw [hma, ← Finset.mul_prod_erase T' _ ht] at hu
    exact isUnitIn_left_of_mul_of_mem (hRξ (hmemR t (hTQ t (Finset.mem_filter.1 ht).1)))
      (prod_mem fun i hi => hRξ (hmemR i (hTQ i (Finset.mem_filter.1 (Finset.mem_of_mem_erase hi)).1))) hu
  have hup : ∀ b ∈ C.Q, IsUnitIn R' (LogCharts.laurentMonomial C.e b) → IsUnitIn ξ (LogCharts.laurentMonomial C.e b) := by
    intro b hb
    rw [← hT] at hb
    induction hb using AddSubmonoid.closure_induction with
    | mem t ht => intro hu'; exact hT'u t (Finset.mem_filter.2 ⟨Finset.mem_coe.1 ht, hu'⟩)
    | zero => intro _; rw [LogCharts.GradedCharts.laurentMonomial_zero]; exact isUnitIn_one ξ
    | add x y hx hy ihx ihy =>
      intro hu'
      rw [LogCharts.GradedCharts.laurentMonomial_add] at hu' ⊢
      have hxR : LogCharts.laurentMonomial C.e x ∈ R' := hle (hmemR x (hT ▸ hx))
      have hyR : LogCharts.laurentMonomial C.e y ∈ R' := hle (hmemR y (hT ▸ hy))
      exact isUnitIn_mul (ihx (isUnitIn_left_of_mul_of_mem hxR hyR hu')) (ihy (isUnitIn_right_of_mul_of_mem hxR hyR hu'))
  let F : AddSubmonoid (Fin C.r → ℤ) :=
    { carrier := {b | b ∈ C.Q ∧ IsUnitIn ξ (LogCharts.laurentMonomial C.e b)}
      zero_mem' := ⟨C.Q.zero_mem, by rw [LogCharts.GradedCharts.laurentMonomial_zero]; exact isUnitIn_one ξ⟩
      add_mem' := fun {x y} hx hy => ⟨C.Q.add_mem hx.1 hy.1, by rw [LogCharts.GradedCharts.laurentMonomial_add]; exact isUnitIn_mul hx.2 hy.2⟩ }
  have hFQ : F ≤ C.Q := fun b hb => hb.1
  have hface : ∀ x ∈ C.Q, ∀ y ∈ C.Q, x + y ∈ F → x ∈ F := fun x hx y hy hxy =>
    ⟨hx, isUnitIn_left_of_mul_of_mem (hRξ (hmemR x hx)) (hRξ (hmemR y hy)) (by rw [← LogCharts.GradedCharts.laurentMonomial_add]; exact hxy.2)⟩
  obtain ⟨η, hηR, hη⟩ := hFP K (pullback X π₀) R hpt C F hFQ hface
  have hξR : ξ ∈ spec R := (hVr.gen hV hR).2 ⟨hξV, hRξ⟩
  have hR'R : R' ∈ spec R := (hVr.gen hV hR).2 ⟨hR', hle⟩
  have hξη : ξ ≤ η := (hη ξ hξR).1 (fun b hb hbF hu => hbF ⟨hb, hu⟩)
  have hR'η : R' ≤ η := (hη R' hR'R).1 (fun b hb hbF hu => hbF ⟨hb, hup b hb hu⟩)
  obtain ⟨g, hg⟩ := exists_isMonomialGenerator_of_isBoundaryComponent hc
  have hlocξ := (hB.pt hpξ).1
  have hηξ : η ∈ spec ξ := hB.mid hηR hRξ hξη
  obtain ⟨a₀, ha₀Q, _, hrad⟩ := C.bdry
  have hm0R : LogCharts.laurentMonomial C.e a₀ ∈ radicalIn R (pullback X π₀ R) := by
    rw [hrad]; exact subset_radicalIn (Set.singleton_subset_iff.2 (hmemR a₀ ha₀Q)) (Set.mem_singleton _)
  obtain ⟨_, N, hN⟩ := hm0R
  have hNξ : LogCharts.laurentMonomial C.e a₀ ^ N ∈ nonUnitsIn ξ := by
    apply subset_nonUnitsIn_of_isBoundaryComponent hc
    rw [hI.gen hV hπ hR hξV hRξ]; exact spanIn_subset_of_le hRξ _ hN
  have ha₀F : a₀ ∉ F := fun hF => hNξ.2 (isUnitIn_pow hF.2 N)
  have hηa₀ : ¬ IsUnitIn η (LogCharts.laurentMonomial C.e a₀) := (hη η hηR).2 le_rfl a₀ ha₀Q ha₀F
  have hgη : ¬ IsUnitIn η g := fun hgu =>
    hηa₀ (isUnitIn_of_le_of_isUnitIn_generator hg (mem_monomials_of_le hI hV hπ hR hξV hRξ (hMQ' a₀ ha₀Q).1) hξη hgu)
  have := eq_of_mem_spec_of_not_isUnitIn_generator hB hlocξ hc hg hηξ hgη
  rw [← this]; exact hR'η
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.BoundaryComponents

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe v
variable (k : Type v) [Field k]

theorem ord_monomials_mul_div_nonneg_eq_zero_iff : ∀ (K : Type v) [Field K] [Algebra k K] (π : IdealSheaf k K) (ξ : Subalgebra k K), IsPoint ξ → IsBoundaryComponent π ξ →
    (∀ m ∈ monomials π ξ, ∀ m' ∈ monomials π ξ, ord π ξ (m * m') = ord π ξ m + ord π ξ m' ∧
      ord π ξ (m / m') = ord π ξ m - ord π ξ m' ∧ 0 ≤ ord π ξ m ∧ (ord π ξ m = 0 ↔ IsUnitIn ξ m)) ∧
    ∀ u, IsUnitIn ξ u → ∀ x, ord π ξ (u * x) = ord π ξ x :=
  fun K _ _ π ξ hp hc => Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.BoundaryComponents.ord_monomials_mul_div_nonneg_eq_zero_iff (k := k) K π ξ hp hc

theorem components_finite (hB : SubalgebraSpecProperties k) (hI : IdealSheafProperties k) (hVr : VarietyProperties k) (hK : KrullProperty k) :
    ∀ (K : Type v) [Field K] [Algebra k K] (X : BirationalSpace k K) (π₀ : IdealSheaf k K) (V : BirationalSpace k K), IsGoodOver X π₀ V →
    ∀ R ∈ V, (components V (pullback X π₀) R).Finite :=
  Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.BoundaryComponents.components_finite hB hI hVr hK

theorem div_mem_iff_ord_le_on_components (hI : IdealSheafProperties k) (hVr : VarietyProperties k) (hK : KrullProperty k) :
    ∀ (K : Type v) [Field K] [Algebra k K] (X : BirationalSpace k K) (π₀ : IdealSheaf k K) (V : BirationalSpace k K), IsGoodOver X π₀ V →
    ∀ R ∈ V, ∀ m ∈ monomials (pullback X π₀) R, ∀ m' ∈ monomials (pullback X π₀) R,
      (m' / m ∈ R ↔ ∀ ξ ∈ components V (pullback X π₀) R, ord (pullback X π₀) ξ m ≤ ord (pullback X π₀) ξ m') :=
  Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.BoundaryComponents.div_mem_iff_ord_le_on_components hI hVr hK

theorem exists_monomial_le_iff_ord_eq_zero_of_le (hB : SubalgebraSpecProperties k) (hI : IdealSheafProperties k) (hVr : VarietyProperties k) (hGC : LogCharts.LogChartOnBasicOpen k) (hCG : LogCharts.LogChartPointHasLogCoord k)
    (hMonomialDivisorUnitMul : LogCharts.MonomialDivisorEqUnitMulMonomial k) (hMonomialsMemMono : LogCharts.MonomialsMemMono k) (hFP : FaceRadicalIsPrime k) :
    ∀ (K : Type v) [Field K] [Algebra k K] (X : BirationalSpace k K) (π₀ : IdealSheaf k K) (V : BirationalSpace k K), IsGoodOver X π₀ V →
    ∀ R ∈ V, ∀ R' ∈ V, R ≤ R' →
      (∃ m ∈ monomials (pullback X π₀) R, IsUnitIn R' m ∧ ∀ ξ ∈ components V (pullback X π₀) R, (R' ≤ ξ ↔ ord (pullback X π₀) ξ m = 0)) ∧
      ∀ m' ∈ monomials (pullback X π₀) R', ∃ m ∈ monomials (pullback X π₀) R, IsUnitIn R' (m' / m) :=
  Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.BoundaryComponents.exists_monomial_le_iff_ord_eq_zero_of_le hB hI hVr hGC hCG hMonomialDivisorUnitMul hMonomialsMemMono hFP

theorem exists_monomialLattice_apply_eq_one (hB : SubalgebraSpecProperties k) (hI : IdealSheafProperties k) (hVr : VarietyProperties k) (hGC : LogCharts.LogChartOnBasicOpen k) (hCG : LogCharts.LogChartPointHasLogCoord k)
    (hMonomialDivisorUnitMul : LogCharts.MonomialDivisorEqUnitMulMonomial k) (hMonomialsMemMono : LogCharts.MonomialsMemMono k) :
    ∀ (K : Type v) [Field K] [Algebra k K] (X : BirationalSpace k K) (π₀ : IdealSheaf k K) (V : BirationalSpace k K), IsGoodOver X π₀ V →
    ∀ R ∈ V, ∀ ξ : components V (pullback X π₀) R, ∃ l ∈ monomialLattice V (pullback X π₀) R, l ξ = 1 :=
  Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.BoundaryComponents.exists_monomialLattice_apply_eq_one hB hI hVr hGC hCG hMonomialDivisorUnitMul hMonomialsMemMono

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
