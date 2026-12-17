import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.BallPresentation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FractionIntermediateField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeTorusCompat
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}

lemma hasCoeffsIn_mul {z : Subalgebra vk.integer K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F)
    (hG : HasCoeffsIn (z : Set K) G) : HasCoeffsIn (z : Set K) (F * G) := fun d => by
  classical
  rw [coeff_mul]
  exact z.sum_mem fun p _ => z.mul_mem (hF _) (hG _)

lemma hasCoeffsIn_pow {z : Subalgebra vk.integer K} {F : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) (n : ℕ) :
    HasCoeffsIn (z : Set K) (F ^ n) := by
  classical
  induction n with
  | zero =>
    intro d
    rw [pow_zero, coeff_one]
    split_ifs
    · exact z.one_mem
    · exact z.zero_mem
  | succ n ih =>
    rw [pow_succ]
    exact hasCoeffsIn_mul ih hF

lemma hasCoeffsIn_C {z : Subalgebra vk.integer K} {c : K} (hc : c ∈ z) : HasCoeffsIn (z : Set K) (C c : MvPowerSeries σ K) :=
  fun d => by
    classical
    rw [coeff_C]
    split_ifs
    · exact hc
    · exact z.zero_mem

lemma isFractionSubalgebra_mono {A A' : Subalgebra vk.integer K} (h : IsFractionSubalgebra A) (hle : A ≤ A') : IsFractionSubalgebra A' := fun x => by
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := h x
  exact ⟨a, hle ha, b, hle hb, hb0, rfl⟩

def fractionField (A : Subalgebra vk.integer K) : IntermediateField k K := fractionIntermediateField A

lemma isFractionSubalgebra_of_adjoin_eq_top {K' : Type u} [Field K'] [Algebra k K'] (i : K →ₐ[k] K') {ι : Type} (v : ι → K')
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) (x : Subalgebra vk.integer K) (hx : IsFractionSubalgebra x)
    (A : Subalgebra vk.integer K') (hxA : ∀ f ∈ x, i f ∈ A) (hv : ∀ a, v a ∈ A) : IsFractionSubalgebra A := by
  intro y
  have hle : IntermediateField.adjoin k (Set.range i ∪ Set.range v) ≤ fractionField A := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
    · obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hx f
      exact ⟨i a, hxA a ha, i b, hxA b hb, (map_ne_zero i).mpr hb0, by rw [map_div₀]⟩
    · exact ⟨v a, hv a, 1, A.one_mem, one_ne_zero, by rw [div_one]⟩
  rw [hgen] at hle
  exact hle (IntermediateField.mem_top (x := y))

lemma isPoint_of_mem_of_isSeparatedVariety {W : ModelSpace vk K} (hW : IsSeparatedVariety W) {R : Subalgebra vk.integer K} (hR : R ∈ W) : IsPoint R := by
  obtain ⟨⟨s, -, -, hs, hWs⟩, -⟩ := hW
  rw [hWs] at hR
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, hA, hRA⟩ := hR
  exact ⟨A, hs A hA, hRA⟩

lemma isOpenSubspace_self {W : ModelSpace vk K} (hW : IsSeparatedVariety W) : IsOpenSubspace W W := by
  refine ⟨subset_rfl, fun R hR => ?_⟩
  obtain ⟨⟨s, -, -, hs, hWs⟩, -⟩ := hW
  have hR' := hR
  rw [hWs] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  refine ⟨A, hs A hA, hRA, ?_⟩
  rw [hWs]
  exact Set.subset_biUnion_of_mem (u := fun A => spec A) hA

lemma hasCenter_of_dominates {w : SeminormPoint vk K} {z R : Subalgebra vk.integer K} (hw : w.HasCenter z) (hd : Dominates z R) : w.HasCenter R := by
  refine ⟨hd.1.trans hw.1, fun f hf => ⟨(hw.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(hw.2 f (hd.1 hf)).2]
  constructor
  · intro h hu
    exact h ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
  · intro h hu
    exact (hd.2 ⟨hf, h⟩).2 hu

end

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K')

lemma isUnitIn_comap {z : Subalgebra vk.integer K'} {f : K} (h : IsUnitIn z (i f)) : IsUnitIn (z.comap (i.restrictScalars vk.integer)) f := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun hf => h2 (by rw [hf, map_zero]), ?_⟩
  change i f⁻¹ ∈ z
  rwa [map_inv₀]

lemma isLocalSubalgebra_comap {z : Subalgebra vk.integer K'} (hz : IsLocalSubalgebra z) : IsLocalSubalgebra (z.comap (i.restrictScalars vk.integer)) := by
  intro f hf
  rcases hz (i f) hf with h | h
  · exact Or.inl (isUnitIn_comap i h)
  · right
    apply isUnitIn_comap i
    rwa [map_sub, map_one]

lemma dominates_comap_of_dominates_map {z : Subalgebra vk.integer K'} {x : Subalgebra vk.integer K} (hd : Dominates z (x.map (i.restrictScalars vk.integer))) :
    Dominates (z.comap (i.restrictScalars vk.integer)) x := by
  refine ⟨fun f hf => hd.1 (Subalgebra.mem_map.mpr ⟨f, hf, rfl⟩), fun f ⟨hfx, hfu⟩ => ⟨hd.1 (Subalgebra.mem_map.mpr ⟨f, hfx, rfl⟩), ?_⟩⟩
  intro ⟨h1, h2, h3⟩
  have hmap : ¬ IsUnitIn (x.map (i.restrictScalars vk.integer)) (i f) := by
    rintro ⟨-, h0, hinv⟩
    obtain ⟨g, hg, hgi⟩ := Subalgebra.mem_map.mp hinv
    rw [← map_inv₀] at hgi
    have := i.toRingHom.injective hgi
    subst this
    exact hfu ⟨hfx, fun hf0 => h0 (by rw [hf0, map_zero]), hg⟩
  have := hd.2 ⟨Subalgebra.mem_map.mpr ⟨f, hfx, rfl⟩, hmap⟩
  exact this.2 ⟨h1, (map_ne_zero i).mpr h2, by rw [← map_inv₀]; exact h3⟩

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeTorusCompat
