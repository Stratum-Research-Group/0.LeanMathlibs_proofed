import Desingularization.SemistableReduction.LogChartAlgebra.SimplicialInsertComponent
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones
universe u

namespace ImageLattices
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem finiteIndex_of_subsingleton {C : Type*} [Subsingleton C] (Λ : AddSubgroup (C → ℤ))
    (h : ∀ ξ, ∃ l ∈ Λ, l ξ = 1) : Λ.FiniteIndex := by
  have : Λ = ⊤ := by
    rw [eq_top_iff]; intro μ _
    by_cases hC : Nonempty C
    · obtain ⟨ξ⟩ := hC
      obtain ⟨l, hl, h1⟩ := h ξ
      have : μ = μ ξ • l := by funext x; rw [Subsingleton.elim x ξ]; simp [h1]
      rw [this]; exact AddSubgroup.zsmul_mem _ hl _
    · have : μ = 0 := funext fun x => absurd ⟨x⟩ hC
      rw [this]; exact Λ.zero_mem
  rw [this]; exact ⟨by simp⟩

theorem two_le_ncard_components_of_not_isSimplicial (hL : LocalToricStructure k) {X V : Desingularization.LogRegularModels.Model k K} {π₀ : Desingularization.LogRegularModels.IdealSheaf k K} (hG : IsGoodModelOver X π₀ V) {η : Subalgebra k K}
    (hηV : η ∈ V) (hns : ¬ IsSimplicial V (Desingularization.LogRegularModels.pullback X π₀) η) : 2 ≤ (components V (Desingularization.LogRegularModels.pullback X π₀) η).ncard := by
  by_contra h
  have hfin := hL.fin K X π₀ V hG η hηV
  have : Finite (components V (Desingularization.LogRegularModels.pullback X π₀) η) := hfin.to_subtype
  have hs : (components V (Desingularization.LogRegularModels.pullback X π₀) η).Subsingleton := (Set.ncard_le_one_iff_subsingleton).1 (by omega)
  have : Subsingleton (components V (Desingularization.LogRegularModels.pullback X π₀) η) := hs.coe_sort
  exact hns (finiteIndex_of_subsingleton _ (fun ξ => hL.prim K X π₀ V hG η hηV ξ))

theorem exists_int_weightedOrderSum_eq (hL : LocalToricStructure k) {X V : Desingularization.LogRegularModels.Model k K} {π₀ : Desingularization.LogRegularModels.IdealSheaf k K} (hG : IsGoodModelOver X π₀ V) {η : Subalgebra k K}
    (hηV : η ∈ V) (m : K) : ∃ z : ℤ, weightedOrderSum V (Desingularization.LogRegularModels.pullback X π₀) η (fun _ => 1) m = z := by
  have hfin := hL.fin K X π₀ V hG η hηV
  letI := hfin.fintype
  refine ⟨∑ ξ : components V (Desingularization.LogRegularModels.pullback X π₀) η, ord (Desingularization.LogRegularModels.pullback X π₀) ξ.1 m, ?_⟩
  rw [weightedOrderSum, finsum_eq_sum_of_fintype]; push_cast; simp

theorem isSimplicial_of_monomialLattice_eq_top (hI : CoherentIdealProperties k) {V : Desingularization.LogRegularModels.Model k K} {π : Desingularization.LogRegularModels.IdealSheaf k K} (hV : Desingularization.LogRegularModels.IsNormalVariety V) (hπ : Desingularization.LogRegularModels.IsCoherentIdeal V π)
    {R η : Subalgebra k K} (hR : R ∈ V) (hη : η ∈ V) (hle : R ≤ η) (htop : monomialLattice V π R = ⊤) :
    IsSimplicial V π η := by
  classical
  have hsub : components V π η ⊆ components V π R := fun x hx => ⟨hx.1, hle.trans hx.2.1, hx.2.2⟩
  let res : (components V π R → ℤ) →+ (components V π η → ℤ) :=
    { toFun := fun l x => l ⟨x.1, hsub x.2⟩, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hle' : (monomialLattice V π R).map res ≤ monomialLattice V π η := by
    show (AddSubgroup.closure (tropicalization V π R '' Desingularization.LogRegularModels.monomials π R)).map res ≤ _
    rw [AddMonoidHom.map_closure, AddSubgroup.closure_le]
    rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    exact AddSubgroup.subset_closure ⟨m, monomials_subset_of_le hI hV hπ hR hη hle hm, rfl⟩
  have : monomialLattice V π η = ⊤ := by
    rw [eq_top_iff]; intro μ _
    apply hle'
    refine AddSubgroup.mem_map.2 ⟨fun x => if h : x.1 ∈ components V π η then μ ⟨x.1, h⟩ else 0,
      by rw [htop]; trivial, ?_⟩
    funext x; simp [res, x.2]
  unfold IsSimplicial; rw [this]; exact ⟨by simp⟩

end ImageLattices

open Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ImageLattices in
theorem starSubdivisionRemovesMinimalNonSimplicial (k : Type u) [Field k] (hB : SubalgebraSpectrumProperties k) (hVr : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k)
    (hL : LocalToricStructure k) (hD : StarSubdivisionCharts k) (hR : Desingularization.CommutativeAlgebraAndCones.RationalCones.StarSubdivisionFiniteIndexIff) : StarSubdivisionRemovesMinimalNonSimplicial k := by
  intro K _ _ X π₀ V hG ⟨η, hη⟩
  classical
  have hηmem := hη
  obtain ⟨⟨hηV, hηst⟩, hηns, hηmin⟩ := hη
  have hX : Desingularization.LogRegularModels.IsNormalVariety X := hG.1
  have hπ₀ : Desingularization.LogRegularModels.IsCoherentIdeal X π₀ := hG.2.1
  have hV : Desingularization.LogRegularModels.IsNormalVariety V := hG.2.2.1
  have hVX : LiesOver V X := hG.2.2.2.1
  have hπV : Desingularization.LogRegularModels.IsCoherentIdeal V (Desingularization.LogRegularModels.pullback X π₀) := isIdealSheaf_pullback hI hX hV hVX hπ₀
  obtain ⟨N₀, hN₀, hDN⟩ := hD K X π₀ V hG η hηV hηst (fun _ => 1) (fun _ => zero_lt_one)
    (fun m _ => exists_int_weightedOrderSum_eq hL hG hηV m) (two_le_ncard_components_of_not_isSimplicial hL hG hηV hηns)
  obtain ⟨hJ, hJm, hDt⟩ := hDN N₀ hN₀ (dvd_refl _)
  have hGW : IsGoodModelOver X π₀ (Desingularization.LogRegularModels.normalizedBlowup V (starIdeal V (Desingularization.LogRegularModels.pullback X π₀) η (fun _ => 1) N₀)) := hL.isGoodModelOver_normalizedBlowup K X π₀ V _ hG hJ hJm
  have hW : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup V (starIdeal V (Desingularization.LogRegularModels.pullback X π₀) η (fun _ => 1) N₀)) := hGW.2.2.1
  have hoff : ∀ R ∈ V, ¬ R ≤ η → R ∈ Desingularization.LogRegularModels.normalizedBlowup V (starIdeal V (Desingularization.LogRegularModels.pullback X π₀) η (fun _ => 1) N₀) := fun R hR hRη =>
    (hN.of_princ hV hJ hR).2 ⟨1, starIdeal_eq_spanIn_one_of_not_le hRη (apply_subset_of_mem hI hV hπV hR)⟩
  have hnoold : ∀ R ∈ V, R ∈ Desingularization.LogRegularModels.normalizedBlowup V (starIdeal V (Desingularization.LogRegularModels.pullback X π₀) η (fun _ => 1) N₀) → ¬ R ≤ η := by
    intro R hRV hRW hle
    obtain ⟨-, -, ρ, -, -, -, -, -, -, ζ, c, -, hζ, hcomps, -⟩ := hDt R hRV hle R hRW (NormalVarietyProperties.dominates_refl R)
    have hm : ζ ∈ components (Desingularization.LogRegularModels.normalizedBlowup V (starIdeal V (Desingularization.LogRegularModels.pullback X π₀) η (fun _ => 1) N₀)) (Desingularization.LogRegularModels.pullback X π₀) R := by
      rw [hcomps]; exact Set.mem_insert _ _
    exact hζ (mem_of_le_of_mem_of_mem hVr hV hW hRV hRW hm.1 hm.2.1)
  have hover : LiesOver (Desingularization.LogRegularModels.normalizedBlowup V (starIdeal V (Desingularization.LogRegularModels.pullback X π₀) η (fun _ => 1) N₀)) V := (hN.var hV hJ).2.1.1
  have hsub : minimalNonSimplicialStrata (Desingularization.LogRegularModels.normalizedBlowup V (starIdeal V (Desingularization.LogRegularModels.pullback X π₀) η (fun _ => 1) N₀)) (Desingularization.LogRegularModels.pullback X π₀) ⊆ minimalNonSimplicialStrata V (Desingularization.LogRegularModels.pullback X π₀) := by
    rintro R' ⟨⟨hR'W, hR'st⟩, hR'ns, hR'min⟩
    by_cases hR'V : R' ∈ V
    · have hR'η := hnoold R' hR'V hR'W
      have heq := components_eq_of_not_le (π := Desingularization.LogRegularModels.pullback X π₀) hVr hV hW hoff hR'V hR'W hR'η
      refine ⟨⟨hR'V, hR'st⟩, fun h => hR'ns ((isSimplicial_congr heq).2 h), fun ρ hρ hle hne => ?_⟩
      obtain ⟨hρV, hρst⟩ := hρ
      have hρη : ¬ ρ ≤ η := fun h => hR'η (hle.trans h)
      have hρW := hoff ρ hρV hρη
      exact (isSimplicial_congr (components_eq_of_not_le hVr hV hW hoff hρV hρW hρη)).1 (hR'min ρ ⟨hρW, hρst⟩ hle hne)
    · exfalso
      obtain ⟨R, hRV, hd⟩ := hover R' hR'W
      have hRη : R ≤ η := by
        by_contra hRη
        have hRW := hoff R hRV hRη
        have := hVr.dom_eq hW hRW hR'W (NormalVarietyProperties.isLocalSubalgebra_of_mem_variety hB hW hR'W) hd (NormalVarietyProperties.dominates_refl R')
        exact hR'V (this ▸ hRV)
      obtain ⟨-, hmono, ρ, hρV, hRρ, hR'ρ, hρη, hρst, hηρ, ζ, c, hc, hζ, hcomps, hord⟩ :=
        hDt R hRV hRη R' hR'W hd
      have hρW := hoff ρ hρV hρη
      have hne : ρ ≠ R' := fun h => hR'V (h ▸ hρV)
      have hsimp := hR'min ρ ⟨hρW, hρst⟩ hR'ρ hne
      exact hR'ns (isSimplicial_of_dominates_of_components_eq_insert hB hVr hI hL hR hG hGW hoff hRV hR'W hd hρV hRρ hρη hηρ hRη hc hζ hcomps hord
        hmono hsimp)
  refine ⟨_, hJ, hJm, hGW, Set.ssubset_iff_subset_ne.2 ⟨hsub, fun h => ?_⟩, ?_⟩
  · have : η ∈ minimalNonSimplicialStrata (Desingularization.LogRegularModels.normalizedBlowup V (starIdeal V (Desingularization.LogRegularModels.pullback X π₀) η (fun _ => 1) N₀)) (Desingularization.LogRegularModels.pullback X π₀) := h ▸ hηmem
    exact hnoold η hηV this.1.1 le_rfl
  · intro R hRV hsnc
    by_cases hRη : R ≤ η
    · exfalso
      have htop := (hL.snc K X π₀ V hG R hRV).1 hsnc
      exact hηns (isSimplicial_of_monomialLattice_eq_top hI hV hπV hRV hηV hRη htop)
    · exact one_mem_starIdeal_of_not_le hRη (apply_subset_of_mem hI hV hπV hRV)

end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution
