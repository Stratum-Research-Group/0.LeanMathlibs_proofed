import Desingularization.SemistableReduction.PolydiscInvariance.CubeChartGenerators
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.CubeDecompositionDefs
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.CubeLiftDefs
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.CubeGaussPoints
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

end

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

def _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.cubeChartGenerators (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} (i : A.K →ₐ[k] B.K) {ι : Type} (v : ι → B.K) (N : ι → ℕ) (R : Subalgebra k A.K) :
    Set B.K :=
  (R.map i : Set B.K) ∪ Set.range v ∪ ⋃ a, (fun f => i f / v a) '' powIdeal A.F.π (N a) R

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.isGaussExtension_mem_tube_and_center (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hGE : GaussExtensionProperties k) (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι]
    (v : ι → B.K) (N : ι → ℕ) (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N) (η : A.Point) (ζ : B.Point) (c : ι → ℝ)
    (hη : η ∈ A.F.tube A.space) (hcb : ∀ a, A.idealNorm A.F.π η ^ N a ≤ c a ∧ c a ≤ 1) (hG : IsGaussExtension i v c η ζ) :
    ζ ∈ B.F.tube B.space ∧ ∀ R0 ∈ A.space, η.HasCenter R0 → ∃ R' ∈ B.space, ζ.HasCenter R' ∧ Desingularization.LogRegularModels.Dominates R' (R0.map i) ∧
      R' ∈ Desingularization.LogRegularModels.spec (cubeChart i R0 A.F.π v N) := by
  have hX : Desingularization.LogRegularModels.IsNormalVariety A.space := A.F.var
  have hXo : Desingularization.LogRegularModels.IsOpenSubspace A.space A.space := isOpenSubspace_self hL.var hX
  have hV : IsPureTranscendentalExtension i v := ⟨hc.indep, hc.gen⟩
  have hM : A.F.IsNormalizedBlowupModel A.space := (hL.model.self A.F).1
  have hqπ : A.F.IsAdmissibleIdeal A.space A.F.π := (hL.model.self A.F).2
  have hpos : 0 < A.idealNorm A.F.π η := hL.model.pos hM hXo hqπ.1 hqπ.2.2 hη
  have hc0 : ∀ a, 0 < c a := fun a => lt_of_lt_of_le (pow_pos hpos _) (hcb a).1
  have hvU : ∀ a, Desingularization.LogRegularModels.IsUnitIn ζ.R (v a) := (hGE.top hV hG fun a => hc0 a).2
  have hres : IsRestriction i ζ η := hG.1
  have hηR : η.R ∈ A.space := hη.1
  have hηpt : IsPoint η.R := by
    obtain ⟨chart, hA0, hRA0, -⟩ := hL.var.pt hX hηR
    exact ⟨chart, hA0, hRA0⟩
  have hζpt : IsPoint ζ.R := isPoint_of_isLocalizationOf_adjoin i v hL.base hV hηpt (hL.valuation_point.loc ζ) hG.2.1
  have hζn : IsNormal ζ.R := (hL.base.pt hζpt).2.1
  have hiR : ∀ f ∈ η.R, i f ∈ ζ.R := fun f hf => by rw [hres.1] at hf; exact hf
  have hvinv : ∀ a, (v a)⁻¹ ∈ ζ.R := fun a => (hvU a).2.2
  have hpowsub : ∀ R : Subalgebra k A.K, R ∈ A.space → ∀ n, powIdeal A.F.π n R ⊆ R := fun R hR n =>
    (hL.idls.at_pt hXo ((hL.idls.ops hqπ.1 hqπ.1).2.2.1 n) hR).1
  have hgens : ∀ R0 ∈ A.space, R0 ≤ η.R → _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.cubeChartGenerators A i v N R0 ⊆ ζ.R := by
    intro R0 hR0 hle x hx
    rcases hx with (hx | ⟨a, rfl⟩) | hx
    · obtain ⟨f, hf, rfl⟩ := Subalgebra.mem_map.1 hx
      exact hiR f (hle hf)
    · exact (hvU a).1
    · obtain ⟨a, hx⟩ := Set.mem_iUnion.1 hx
      obtain ⟨f, hf, rfl⟩ := hx
      show i f / v a ∈ ζ.R
      rw [div_eq_mul_inv]
      exact ζ.R.mul_mem (hiR f (hle (hpowsub R0 hR0 _ hf))) (hvinv a)
  have hqle : ∀ R0 ∈ A.space, R0 ≤ η.R → cubeChart i R0 A.F.π v N ≤ ζ.R := fun R0 hR0 hle =>
    normalization_le hζn (Algebra.adjoin_le (hgens R0 hR0 hle))
  have hadjle : Algebra.adjoin k (i '' (η.R : Set A.K) ∪ Set.range v) ≤
      Algebra.adjoin k (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.cubeChartGenerators A i v N η.R) := by
    apply Algebra.adjoin_mono
    rintro x (h | h)
    · exact Or.inl (Or.inl (by rw [Subalgebra.coe_map]; exact h))
    · exact Or.inl (Or.inr h)
  have hζspecP : ζ.R ∈ Desingularization.LogRegularModels.spec (Algebra.adjoin k (i '' (η.R : Set A.K) ∪ Set.range v)) :=
    hL.base.spec_iff.2 ⟨hL.valuation_point.loc ζ, hG.2.1⟩
  have hζX : ζ.R ∈ Desingularization.LogRegularModels.spec (cubeChart i η.R A.F.π v N) :=
    hL.base.mid hζspecP (hadjle.trans (le_normalization _)) (hqle η.R hηR le_rfl)
  have hdomη : Desingularization.LogRegularModels.Dominates ζ.R (η.R.map i) := by
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨f, hf, rfl⟩ := Subalgebra.mem_map.1 hx
      exact hiR f hf
    · obtain ⟨hx1, hx2⟩ := hx
      obtain ⟨f, hf, rfl⟩ := Subalgebra.mem_map.1 hx1
      refine ⟨hiR f hf, fun hu => hx2 ⟨hx1, hu.2.1, ?_⟩⟩
      have hfi : f⁻¹ ∈ η.R := by
        rw [hres.1]
        show i f⁻¹ ∈ ζ.R
        rw [map_inv₀]
        exact hu.2.2
      rw [← map_inv₀]
      exact Subalgebra.mem_map.2 ⟨f⁻¹, hfi, rfl⟩
  have hζBX : ζ.R ∈ B.F.X := by
    rw [hc.X_eq]
    exact ⟨η.R, hηR, hdomη, hζX⟩
  have hπ1 : (1 : B.K) ∈ B.F.π ζ.R := by
    rw [hc.π_eq _ hζBX]
    exact subset_spanIn _ _ ⟨η.R, hηR, hdomη, 1, hη.2.1, (map_one i).symm⟩
  have hcen : ∀ R0 ∈ A.space, η.HasCenter R0 → ∃ R' ∈ B.F.X, ζ.HasCenter R' ∧ Desingularization.LogRegularModels.Dominates R' (R0.map i) ∧
      R' ∈ Desingularization.LogRegularModels.spec (cubeChart i R0 A.F.π v N) := by
    intro R0 hR0 hηc
    have hgb : ∀ x ∈ _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.cubeChartGenerators A i v N R0, x ∈ ζ.R ∧ ζ.v x ≤ 1 := by
      intro x hx
      refine ⟨hgens R0 hR0 hηc.1 hx, ?_⟩
      rcases hx with (hx | ⟨a, rfl⟩) | hx
      · obtain ⟨f, hf, rfl⟩ := Subalgebra.mem_map.1 hx
        rw [← hres.2 f]
        exact (hηc.2 f hf).1
      · rw [hG.2.2.1 a]
        exact (hcb a).2
      · obtain ⟨a, hx⟩ := Set.mem_iUnion.1 hx
        obtain ⟨f, hf, rfl⟩ := hx
        have hfb : η.v f ≤ A.idealNorm A.F.π η ^ N a := by
          obtain ⟨-, -, T, hT, hTne, hTe⟩ :=
            hL.idls.at_pt hXo ((hL.idls.ops hqπ.1 hqπ.1).2.2.1 (N a)) hR0
          have hTsub : T ⊆ R0 := fun t ht => hpowsub R0 hR0 _ (hTe ▸ subset_spanIn R0 T ht)
          have h1 := (hL.valuation_point.norm hX hR0 hηc hT (by obtain ⟨x, hx, -⟩ := hTne; exact ⟨x, hx⟩)
            hTsub hTe).2 f hf
          rwa [(hL.valuation_point.norm_ops (I := A.F.π) (J := A.F.π) hX hqπ.1 hqπ.1
            ⟨R0, hR0, hηc⟩).2.2.1 (N a)] at h1
        have hvi : ζ.v (v a)⁻¹ = (c a)⁻¹ := by
          have h2 := toFun_inv_mul_self (hvU a)
          rw [hG.2.2.1 a] at h2
          exact eq_inv_of_mul_eq_one_left h2
        show ζ.v (i f / v a) ≤ 1
        rw [div_eq_mul_inv, ζ.mul _ (hiR f (hηc.1 (hpowsub R0 hR0 _ hf))) _ (hvinv a), hvi,
          ← hres.2 f, mul_inv_le_iff₀ (hc0 a), one_mul]
        exact hfb.trans (hcb a).1
    have hB0 := toFun_le_one_of_mem_adjoin ζ hgb
    obtain ⟨R'', hR''spec, hR''c⟩ := hL.valuation_point.cen_ex (A := Algebra.adjoin k (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.cubeChartGenerators A i v N R0))
      (fun x hx => (hB0 x hx).1) (fun x hx => (hB0 x hx).2)
    have hqb : ∀ x ∈ cubeChart i R0 A.F.π v N, ζ.v x ≤ 1 := by
      intro x hx
      exact toFun_le_one_of_isIntegral hL.base hL.icl hR''c (hqle R0 hR0 hηc.1 hx)
        (isIntegral_of_le (hL.base.spec_iff.1 hR''spec).2.1 (mem_normalization_iff.1 hx))
    obtain ⟨R', hR'spec, hR'c⟩ := hL.valuation_point.cen_ex (A := cubeChart i R0 A.F.π v N) (hqle R0 hR0 hηc.1) hqb
    have hle : R0.map i ≤ R' := fun x hx => (hL.base.spec_iff.1 hR'spec).2.1
      (le_normalization _ (Algebra.subset_adjoin (Or.inl (Or.inl hx))))
    have hdom : Desingularization.LogRegularModels.Dominates R' (R0.map i) := by
      refine ⟨hle, fun x hx => ?_⟩
      obtain ⟨hx1, hx2⟩ := hx
      obtain ⟨f, hf, rfl⟩ := Subalgebra.mem_map.1 hx1
      refine ⟨hle hx1, fun hu => ?_⟩
      have hfU : ¬ Desingularization.LogRegularModels.IsUnitIn R0 f := fun hu' => hx2 ⟨hx1, (map_ne_zero i).2 hu'.2.1,
        by rw [← map_inv₀]; exact Subalgebra.mem_map.2 ⟨_, hu'.2.2, rfl⟩⟩
      have h1 : ζ.v (i f) < 1 := by
        rw [← hres.2 f]
        exact ((hηc.2 f hf).2).2 hfU
      exact (((hR'c.2 _ (hle hx1)).2).1 h1) hu
    refine ⟨R', ?_, hR'c, hdom, hR'spec⟩
    rw [hc.X_eq]
    exact ⟨R0, hR0, hdom, hR'spec⟩
  obtain ⟨R0, hR0, hηc⟩ := hη.2.2
  obtain ⟨R', hR', hR'c, -⟩ := hcen R0 hR0 hηc
  exact ⟨⟨hζBX, hπ1, R', hR', hR'c⟩, hcen⟩

end Desingularization.SemistableReduction.CubeTranslations.CubeGaussPoints
