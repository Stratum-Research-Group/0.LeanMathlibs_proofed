import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.TranslationBallOfPureTranscendental
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TranslationBalls
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem hasCoeffsIn_C_of_mem {σ : Type} {S : Subalgebra k K} {c : K} (hc : c ∈ S) : HasCoeffsIn (S : Set K) (C c : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_C]
  split_ifs
  · exact hc
  · exact S.zero_mem

theorem hasCoeffsIn_one {σ : Type} (S : Subalgebra k K) : HasCoeffsIn (S : Set K) (1 : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_one]
  split_ifs
  · exact S.one_mem
  · exact S.zero_mem

theorem hasCoeffsIn_pow {σ : Type} {S : Subalgebra k K} {F : MvPowerSeries σ K} (hF : HasCoeffsIn (S : Set K) F) (n : ℕ) :
    HasCoeffsIn (S : Set K) (F ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact hasCoeffsIn_one S
  | succ n ih => rw [pow_succ]; exact hasCoeffsIn_mul ih hF

def unitDenominatorFractions (A B : Subalgebra k K) : Subalgebra k K where
  carrier := {x | ∃ a ∈ A, ∃ b ∈ A, IsUnitIn B b ∧ x = a / b}
  mul_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hbU, rfl⟩ ⟨c, hc, d, hd, hdU, rfl⟩
    exact ⟨a * c, A.mul_mem ha hc, b * d, A.mul_mem hb hd, BallPushProperties.isUnitIn_mul hbU hdU, by rw [div_mul_div_comm]⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hbU, rfl⟩ ⟨c, hc, d, hd, hdU, rfl⟩
    exact ⟨a * d + b * c, A.add_mem (A.mul_mem ha hd) (A.mul_mem hb hc), b * d, A.mul_mem hb hd,
      BallPushProperties.isUnitIn_mul hbU hdU, by rw [div_add_div _ _ hbU.2.1 hdU.2.1]⟩
  algebraMap_mem' := fun r => ⟨algebraMap k K r, A.algebraMap_mem r, 1, A.one_mem, BallPushProperties.isUnitIn_one B, by rw [div_one]⟩

variable (i : K →ₐ[k] K')

theorem isLocalizationOf_map_sup_adjoin {R A₂ : Subalgebra k K} (hloc : IsLocalizationOf A₂ R) (T : Set K') :
    IsLocalizationOf (A₂.map i ⊔ Algebra.adjoin k T) (Algebra.adjoin k (i '' (R : Set K) ∪ T)) := by
  set B' := Algebra.adjoin k (i '' (R : Set K) ∪ T)
  set A := A₂.map i ⊔ Algebra.adjoin k T
  have hmap : ∀ a ∈ A₂, i a ∈ A := fun a ha => (le_sup_left : A₂.map i ≤ A) ⟨a, ha, rfl⟩
  refine ⟨sup_le ?_ (Algebra.adjoin_mono Set.subset_union_right), ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact Algebra.subset_adjoin (Or.inl ⟨a, hloc.1 ha, rfl⟩)
  · intro x hx
    have hle : B' ≤ unitDenominatorFractions A B' := by
      refine Algebra.adjoin_le ?_
      rintro _ (⟨f, hf, rfl⟩ | ht)
      · obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hloc.2 f hf
        refine ⟨i a, hmap a ha, i b, hmap b hb, ⟨Algebra.subset_adjoin (Or.inl ⟨b, hloc.1 hb, rfl⟩),
          (map_ne_zero i).2 hbU.2.1, ?_⟩, by rw [map_div₀]⟩
        rw [← map_inv₀]
        exact Algebra.subset_adjoin (Or.inl ⟨b⁻¹, hbU.2.2, rfl⟩)
      · exact ⟨_, (le_sup_right : Algebra.adjoin k T ≤ A) (Algebra.subset_adjoin ht), 1, A.one_mem,
          BallPushProperties.isUnitIn_one B', (div_one _).symm⟩
    exact hle hx

theorem isFractionSubalgebra_map_sup_adjoin (R : Subalgebra k K) (hR : IsFractionSubalgebra R) {ι : Type} (v : ι → K')
    (htop : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) (T : Set K') (hT : Set.range v ⊆ T) :
    IsFractionSubalgebra (R.map i ⊔ Algebra.adjoin k T) := by
  intro z
  set D := R.map i ⊔ Algebra.adjoin k T
  let F : Subfield K' := Subfield.closure (D : Set K')
  have hDF : ∀ y ∈ D, y ∈ F := fun y hy => Subfield.subset_closure hy
  have hSD : ∀ y ∈ R.map i, y ∈ D := fun y hy => (le_sup_left : R.map i ≤ D) hy
  have hk : ∀ c : k, algebraMap k K' c ∈ F := fun c => hDF _ (Subalgebra.algebraMap_mem D c)
  have hle : IntermediateField.adjoin k (Set.range i ∪ Set.range v) ≤ F.toIntermediateField hk := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
    · obtain ⟨a, ha, b, hb, -, rfl⟩ := hR f
      show i (a / b) ∈ F
      rw [map_div₀]
      exact div_mem (hDF _ (hSD _ ⟨a, ha, rfl⟩)) (hDF _ (hSD _ ⟨b, hb, rfl⟩))
    · exact hDF _ ((le_sup_right : Algebra.adjoin k T ≤ D) (Algebra.subset_adjoin (hT ⟨a, rfl⟩)))
  have hz : z ∈ F := hle (by rw [htop]; exact IntermediateField.mem_top)
  obtain ⟨y, hy, w, hw, rfl⟩ := Subfield.mem_closure_iff.1 hz
  have hcl : Subring.closure (D : Set K') ≤ D.toSubring := Subring.closure_le.2 fun x hx => hx
  by_cases hw0 : w = 0
  · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by rw [hw0, div_zero, zero_div]⟩
  · exact ⟨y, hcl hy, w, hcl hw, hw0, rfl⟩

theorem fg_map_sup_adjoin {A₂ : Subalgebra k K} (hA : A₂.FG) {T : Set K'} (hT : T.Finite) :
    (A₂.map i ⊔ Algebra.adjoin k T).FG :=
  (hA.map i).sup (Subalgebra.fg_def.2 ⟨T, hT, rfl⟩)

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TranslationBalls
