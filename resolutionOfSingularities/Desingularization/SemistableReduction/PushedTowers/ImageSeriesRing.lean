import Desingularization.SemistableReduction.PushedTowers.NearlyInvariantElements
open IntermediateField
open scoped NNReal
universe u

namespace Desingularization.SemistableReduction.FormalFlows.PushedInductionDatum
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions
namespace NearlyInvariantElements
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

theorem norm_eq_one_of_normValuation_eq_one {x : Ω} (h : normValuation Ω x = 1) : ‖x‖ = 1 := by
  have hx : ‖x‖₊ = 1 := h
  rw [← coe_nnnorm, hx, NNReal.coe_one]

theorem normValuation_eq_one_of_norm_eq_one {x : Ω} (h : ‖x‖ = 1) : normValuation Ω x = 1 := by
  show ‖x‖₊ = 1
  ext
  simpa using h

theorem coe_div (Y : PushedValuation X) (g h : adjoinTuple K ![Y.u]) : ((g / h : adjoinTuple K ![Y.u]) : Ω) = (g : Ω) / h :=
  map_div₀ (adjoinTuple K ![Y.u]).val g h

theorem embedding_mem_localizationAtCenter_map (Y : PushedValuation X) (B : Subalgebra k Ω) (hBK : ∀ x ∈ B, x ∈ adjoinTuple K ![Y.u])
    (hBg : ∀ x ∈ B, ‖x‖ = 1 → IsIntegralNearlyInvariant Y x) (f : adjoinTuple K ![Y.u]) (hf : (f : Ω) ∈ localizationSetAtCenter (normValuation Ω) B) :
    Y.Q f ∈ localizationSetAtCenter (normValuation Ω) ((B.comap (adjoinTuple K ![Y.u]).val).map Y.Q) := by
  obtain ⟨g, hg, h, hh, h1, hfe⟩ := hf
  have h1' : ‖h‖ = 1 := norm_eq_one_of_normValuation_eq_one h1
  let g' : adjoinTuple K ![Y.u] := ⟨g, hBK g hg⟩
  let h' : adjoinTuple K ![Y.u] := ⟨h, hBK h hh⟩
  have hF : f = g' / h' := Subtype.ext (by rw [hfe, coe_div])
  obtain ⟨f₀, hf₀, -, hq⟩ := hBg h hh h1'
  have hf₀' : f₀ = h' := Subtype.ext hf₀
  have hQh : ‖Y.Q h'‖ = 1 := by
    rw [← hf₀', norm_eq_of_norm_sub_lt_norm (x := h) (by rw [h1']; exact hq), h1']
  exact ⟨Y.Q g', ⟨g', hg, rfl⟩, Y.Q h', ⟨h', hh, rfl⟩, normValuation_eq_one_of_norm_eq_one hQh, by rw [hF, map_div₀]⟩

abbrev imageSeriesRingAdjoinU (Y : PushedValuation X) (A : FormalFlow K) : Subalgebra k Ω :=
  Algebra.adjoin k ((fun f : adjoinTuple K ![Y.u] => Y.Q f) '' {f | (f : Ω) ∈ A.Sg}) ⊔ Algebra.adjoin k {Y.u}

def comapImageSeriesRingAdjoinU (Y : PushedValuation X) (A : FormalFlow K) : Subalgebra k Ω where
  carrier := {x | ∃ f : adjoinTuple K ![Y.u], (f : Ω) = x ∧ Y.Q f ∈ imageSeriesRingAdjoinU Y A}
  mul_mem' := by
    rintro _ _ ⟨f, rfl, hf⟩ ⟨g, rfl, hg⟩
    exact ⟨f * g, rfl, by rw [map_mul]; exact mul_mem hf hg⟩
  add_mem' := by
    rintro _ _ ⟨f, rfl, hf⟩ ⟨g, rfl, hg⟩
    exact ⟨f + g, rfl, by rw [map_add]; exact add_mem hf hg⟩
  algebraMap_mem' c := ⟨algebraMap k (adjoinTuple K ![Y.u]) c, rfl, by rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ c⟩

theorem exists_embedding_mem_imageSeriesRingAdjoinU (Y : PushedValuation X) (A : FormalFlow K) (hSg : (A.Sg : Set Ω) ⊆ X.C₁.R) {x : Ω}
    (hx : x ∈ A.Sg ⊔ Algebra.adjoin k (Set.range ![Y.u])) : ∃ f : adjoinTuple K ![Y.u], (f : Ω) = x ∧ Y.Q f ∈ imageSeriesRingAdjoinU Y A := by
  have hle : A.Sg ⊔ Algebra.adjoin k (Set.range ![Y.u]) ≤ comapImageSeriesRingAdjoinU Y A := by
    refine sup_le (fun z hz => ?_) (Algebra.adjoin_le ?_)
    · have hK : z ∈ K := MonomialElements.mem_of_mem_localRing X.C₁ (hSg hz)
      exact ⟨⟨z, (le_sup_left : K ≤ adjoinTuple K ![Y.u]) hK⟩, rfl,
        (le_sup_left : _ ≤ imageSeriesRingAdjoinU Y A) (Algebra.subset_adjoin ⟨⟨z, (le_sup_left : K ≤ adjoinTuple K ![Y.u]) hK⟩, hz, rfl⟩)⟩
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      refine ⟨⟨Y.u, parameter_mem_adjoinTuple Y⟩, rfl, ?_⟩
      rw [Y.Q_u _ rfl]
      exact (le_sup_right : _ ≤ imageSeriesRingAdjoinU Y A) (Algebra.subset_adjoin rfl)
  exact hle hx

end NearlyInvariantElements
end Desingularization.SemistableReduction.FormalFlows.PushedInductionDatum

namespace Desingularization.SemistableReduction.FormalFlows.PushedInductionDatum
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions
namespace NearlyInvariantElements
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

theorem localizationAtCenter_map_embedding_eq [CompleteSpace Ω] (Y : PushedValuation X) (A : FormalFlow K) (hSg : (A.Sg : Set Ω) ⊆ X.C₁.R)
    (B : Subalgebra k Ω) (hBaff : IsAffineModel (normValuation Ω) (adjoinTuple K ![Y.u]) B)
    (hB : localizationSetAtCenter (normValuation Ω) B = (localizationAtCenterSubalgebra (normValuation Ω) (A.Sg ⊔ Algebra.adjoin k (Set.range ![Y.u])) : Set Ω)) :
    localizationSetAtCenter (normValuation Ω) ((B.comap (adjoinTuple K ![Y.u]).val).map Y.Q) = (localizationAtCenterSubalgebra (normValuation Ω) (imageSeriesRingAdjoinU Y A) : Set Ω) := by
  have hBK : ∀ x ∈ B, x ∈ adjoinTuple K ![Y.u] := fun x hx => (hBaff.2.2 x).2 ⟨x, hx, 1, one_mem _, (div_one x).symm⟩
  have hBc : ∀ x ∈ B, x ∈ (localizationAtCenterSubalgebra (normValuation Ω) (A.Sg ⊔ Algebra.adjoin k (Set.range ![Y.u])) : Set Ω) := fun x hx => by
    rw [← hB]; exact MonomialElements.le_centerSubalgebra B hx
  have hBg : ∀ x ∈ B, ‖x‖ = 1 → IsIntegralNearlyInvariant Y x := fun x hx _ => isIntegralNearlyInvariant_of_mem_localizationAtCenter Y A hSg (hBc x hx)
  have aux : ∀ g' : adjoinTuple K ![Y.u], (g' : Ω) ∈ B → Y.Q g' ∈ localizationAtCenterSubalgebra (normValuation Ω) (imageSeriesRingAdjoinU Y A) := by
    intro g' hg'
    obtain ⟨x, hx, y, hy, hy1, hge⟩ := hBc _ hg'
    obtain ⟨fx, hfx, hQx⟩ := exists_embedding_mem_imageSeriesRingAdjoinU Y A hSg hx
    obtain ⟨fy, hfy, hQy⟩ := exists_embedding_mem_imageSeriesRingAdjoinU Y A hSg hy
    obtain ⟨f₀, hf₀, -, hq⟩ := isIntegralNearlyInvariant_of_mem_localizationAtCenter Y A hSg (MonomialElements.le_centerSubalgebra _ hy)
    have hf₀' : f₀ = fy := Subtype.ext (hf₀.trans hfy.symm)
    have hy1' : ‖y‖ = 1 := norm_eq_one_of_normValuation_eq_one hy1
    have hQy1 : ‖Y.Q fy‖ = 1 := by
      rw [← hf₀', norm_eq_of_norm_sub_lt_norm (x := y) (by rw [hy1']; exact hq), hy1']
    have hG : g' = fx / fy := Subtype.ext (by rw [hge, coe_div, hfx, hfy])
    exact ⟨Y.Q fx, hQx, Y.Q fy, hQy, normValuation_eq_one_of_norm_eq_one hQy1, by rw [hG, map_div₀]⟩
  ext z
  constructor
  · rintro ⟨g₁, hg₁, h₁, hh₁, hw, rfl⟩
    obtain ⟨g', hg', rfl⟩ := Subalgebra.mem_map.mp hg₁
    obtain ⟨h', hh', rfl⟩ := Subalgebra.mem_map.mp hh₁
    exact ProductChartPushforward.localizationAtCenter_centerSubalgebra_subset _ ⟨_, aux g' hg', _, aux h' hh', hw, rfl⟩
  · intro hz
    have hle : imageSeriesRingAdjoinU Y A ≤ localizationAtCenterSubalgebra (normValuation Ω) ((B.comap (adjoinTuple K ![Y.u]).val).map Y.Q) := by
      refine sup_le (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
      · rintro _ ⟨f, hf, rfl⟩
        refine embedding_mem_localizationAtCenter_map Y B hBK hBg f ?_
        rw [hB]
        exact MonomialElements.le_centerSubalgebra _ ((le_sup_left : A.Sg ≤ A.Sg ⊔ Algebra.adjoin k (Set.range ![Y.u])) hf)
      · rintro _ rfl
        have h := embedding_mem_localizationAtCenter_map Y B hBK hBg ⟨Y.u, parameter_mem_adjoinTuple Y⟩ (by
          rw [hB]
          exact MonomialElements.le_centerSubalgebra _ ((le_sup_right : Algebra.adjoin k (Set.range ![Y.u]) ≤ A.Sg ⊔ _)
            (Algebra.subset_adjoin ⟨0, rfl⟩)))
        rwa [Y.Q_u _ rfl] at h
    obtain ⟨g, hg, h, hh, hw, rfl⟩ := hz
    exact ProductChartPushforward.localizationAtCenter_centerSubalgebra_subset _ ⟨g, hle hg, h, hle hh, hw, rfl⟩

end NearlyInvariantElements
end Desingularization.SemistableReduction.FormalFlows.PushedInductionDatum
