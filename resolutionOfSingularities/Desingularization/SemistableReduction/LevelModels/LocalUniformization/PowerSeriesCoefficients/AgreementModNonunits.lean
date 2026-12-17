import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.RankConditionExtensions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.AgreementModNonunits
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]

section
variable (hb : CommutativeAlgebra.SpecLocalizationProperties vk) {z : Subalgebra vk.integer K} (hz : CommutativeAlgebra.IsLocalSubalgebra z)
include hb hz

theorem mem_span_nonunitsIn_iff {x : K} : x ∈ Submodule.span z (nonunitsIn z) ↔ x ∈ nonunitsIn z := by
  have h := hb.nonU_add hz
  constructor
  · intro hx
    rw [← h]
    exact hx
  · intro hx
    exact Submodule.subset_span hx

theorem add_mem_nonunitsIn {x y : K} (hx : x ∈ nonunitsIn z) (hy : y ∈ nonunitsIn z) : x + y ∈ nonunitsIn z :=
  (mem_span_nonunitsIn_iff hb hz).1
    (Submodule.add_mem _ ((mem_span_nonunitsIn_iff hb hz).2 hx) ((mem_span_nonunitsIn_iff hb hz).2 hy))

theorem sub_mem_nonunitsIn {x y : K} (hx : x ∈ nonunitsIn z) (hy : y ∈ nonunitsIn z) : x - y ∈ nonunitsIn z :=
  (mem_span_nonunitsIn_iff hb hz).1
    (Submodule.sub_mem _ ((mem_span_nonunitsIn_iff hb hz).2 hx) ((mem_span_nonunitsIn_iff hb hz).2 hy))

theorem mul_mem_nonunitsIn {a x : K} (ha : a ∈ z) (hx : x ∈ nonunitsIn z) : a * x ∈ nonunitsIn z := by
  have := Submodule.smul_mem (Submodule.span z (nonunitsIn z)) (⟨a, ha⟩ : z)
    ((mem_span_nonunitsIn_iff hb hz).2 hx)
  exact (mem_span_nonunitsIn_iff hb hz).1 (by simpa [Subalgebra.smul_def] using this)

theorem sum_mem_nonunitsIn {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ nonunitsIn z) :
    ∑ i ∈ s, f i ∈ nonunitsIn z :=
  (mem_span_nonunitsIn_iff hb hz).1 (Submodule.sum_mem _ fun i hi => (mem_span_nonunitsIn_iff hb hz).2 (h i hi))

theorem isUnitIn_add_of_mem_nonunitsIn {a x : K} (ha : IsUnitIn z a) (hx : x ∈ nonunitsIn z) : IsUnitIn z (a + x) := by
  by_contra hn
  have hmem : a + x ∈ nonunitsIn z := ⟨z.add_mem ha.1 hx.1, hn⟩
  have : a + x - x ∈ nonunitsIn z := sub_mem_nonunitsIn hb hz hmem hx
  simp at this
  exact this.2 ha
end

def AgreeModNonunits {σ : Type} (z : Subalgebra vk.integer K) (F F' : MvPowerSeries σ K) : Prop :=
  HasCoeffsIn z F ∧ HasCoeffsIn z F' ∧ ∀ d, coeff d (F' - F) ∈ nonunitsIn z

section
variable {σ : Type} (hb : CommutativeAlgebra.SpecLocalizationProperties vk) {z : Subalgebra vk.integer K} (hz : CommutativeAlgebra.IsLocalSubalgebra z)
include hb hz

theorem hasCoeffsIn_mul {F G : MvPowerSeries σ K} (hF : HasCoeffsIn z F) (hG : HasCoeffsIn z G) :
    HasCoeffsIn z (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact z.sum_mem fun p _ => z.mul_mem (hF _) (hG _)

theorem coeff_mul_mem_nonunitsIn {F G : MvPowerSeries σ K} (hF : HasCoeffsIn z F) (hG : ∀ d, coeff d G ∈ nonunitsIn z) :
    ∀ d, coeff d (F * G) ∈ nonunitsIn z := by
  classical
  intro d
  rw [coeff_mul]
  exact sum_mem_nonunitsIn hb hz _ _ fun p _ => mul_mem_nonunitsIn hb hz (hF _) (hG _)

theorem agreeModNonunits_refl {F : MvPowerSeries σ K} (hF : HasCoeffsIn z F) : AgreeModNonunits z F F :=
  ⟨hF, hF, fun d => by
    simp only [sub_self, map_zero]
    exact ⟨z.zero_mem, fun h => h.2.1 rfl⟩⟩

theorem agreeModNonunits_mul {F F' G G' : MvPowerSeries σ K} (hF : AgreeModNonunits z F F') (hG : AgreeModNonunits z G G') :
    AgreeModNonunits z (F * G) (F' * G') := by
  classical
  refine ⟨hasCoeffsIn_mul hb hz hF.1 hG.1, hasCoeffsIn_mul hb hz hF.2.1 hG.2.1, fun d => ?_⟩
  have : F' * G' - F * G = F' * (G' - G) + G * (F' - F) := by ring
  rw [this, map_add]
  exact add_mem_nonunitsIn hb hz (coeff_mul_mem_nonunitsIn hb hz hF.2.1 hG.2.2 d) (coeff_mul_mem_nonunitsIn hb hz hG.1 hF.2.2 d)

theorem agreeModNonunits_add {F F' G G' : MvPowerSeries σ K} (hF : AgreeModNonunits z F F') (hG : AgreeModNonunits z G G') :
    AgreeModNonunits z (F + G) (F' + G') := by
  refine ⟨fun d => by rw [map_add]; exact z.add_mem (hF.1 d) (hG.1 d),
    fun d => by rw [map_add]; exact z.add_mem (hF.2.1 d) (hG.2.1 d), fun d => ?_⟩
  have : F' + G' - (F + G) = (F' - F) + (G' - G) := by ring
  rw [this, map_add]
  exact add_mem_nonunitsIn hb hz (hF.2.2 d) (hG.2.2 d)

theorem agreeModNonunits_pow {F F' : MvPowerSeries σ K} (hF : AgreeModNonunits z F F') (n : ℕ) :
    AgreeModNonunits z (F ^ n) (F' ^ n) := by
  classical
  induction n with
  | zero =>
    simp only [pow_zero]
    exact agreeModNonunits_refl hb hz fun d => by
      rw [coeff_one]
      split_ifs
      · exact z.one_mem
      · exact z.zero_mem
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact agreeModNonunits_mul hb hz ih hF

theorem agreeModNonunits_prod {ι : Type*} (s : Finset ι) (F F' : ι → MvPowerSeries σ K)
    (h : ∀ i ∈ s, AgreeModNonunits z (F i) (F' i)) :
    AgreeModNonunits z (∏ i ∈ s, F i) (∏ i ∈ s, F' i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact agreeModNonunits_refl hb hz fun d => by
      rw [coeff_one]
      split_ifs
      · exact z.one_mem
      · exact z.zero_mem
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact agreeModNonunits_mul hb hz (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem agreeModNonunits_sum {ι : Type*} (s : Finset ι) (F F' : ι → MvPowerSeries σ K)
    (h : ∀ i ∈ s, AgreeModNonunits z (F i) (F' i)) :
    AgreeModNonunits z (∑ i ∈ s, F i) (∑ i ∈ s, F' i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact agreeModNonunits_refl hb hz fun d => by
      simp only [map_zero]
      exact z.zero_mem
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact agreeModNonunits_add hb hz (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem hasCoeffsIn_C {c : K} (hc : c ∈ z) : HasCoeffsIn z (C c : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_C]
  split_ifs
  · exact hc
  · exact z.zero_mem

theorem hasUnitCoeff_of_agreeModNonunits {F F' : MvPowerSeries σ K} (h : AgreeModNonunits z F F') (hU : HasUnitCoeff z F) :
    HasUnitCoeff z F' := by
  obtain ⟨d, hd⟩ := hU
  refine ⟨d, ?_⟩
  have : coeff d F' = coeff d F + coeff d (F' - F) := by rw [map_sub]; ring
  rw [this]
  exact isUnitIn_add_of_mem_nonunitsIn hb hz hd (h.2.2 d)

theorem agreeModNonunits_homogenization {ρ : ℕ} (q : MvPolynomial (Fin ρ) K) (hq : ∀ α, q.coeff α ∈ z) (D : ℕ)
    (F G F' G' : Fin ρ → MvPowerSeries σ K) (hF : ∀ i, AgreeModNonunits z (F i) (F' i))
    (hG : ∀ i, AgreeModNonunits z (G i) (G' i)) :
    AgreeModNonunits z (homogenization q D F G) (homogenization q D F' G') := by
  unfold homogenization
  refine agreeModNonunits_sum hb hz _ _ _ fun α _ =>
    agreeModNonunits_mul hb hz (agreeModNonunits_refl hb hz (hasCoeffsIn_C hb hz (hq α))) ?_
  exact agreeModNonunits_prod hb hz _ _ _ fun i _ =>
    agreeModNonunits_mul hb hz (agreeModNonunits_pow hb hz (hF i) _) (agreeModNonunits_pow hb hz (hG i) _)

theorem reductionsAlgebraicallyIndependent_of_sub_mem_nonunitsIn {ρ : ℕ} (F G F' G' : Fin ρ → MvPowerSeries σ K) (h : ReductionsAlgebraicallyIndependent z F G)
    (hF : ∀ i d, coeff d (F' i - F i) ∈ nonunitsIn z) (hG : ∀ i d, coeff d (G' i - G i) ∈ nonunitsIn z) :
    ReductionsAlgebraicallyIndependent z F' G' := by
  have nF : ∀ i, AgreeModNonunits z (F i) (F' i) := fun i => ⟨(h.1 i).1, fun d => by
    have : coeff d (F' i) = coeff d (F i) + coeff d (F' i - F i) := by rw [map_sub]; ring
    rw [this]
    exact z.add_mem ((h.1 i).1 d) (hF i d).1, hF i⟩
  have nG : ∀ i, AgreeModNonunits z (G i) (G' i) := fun i => ⟨(h.1 i).2.1, fun d => by
    have : coeff d (G' i) = coeff d (G i) + coeff d (G' i - G i) := by rw [map_sub]; ring
    rw [this]
    exact z.add_mem ((h.1 i).2.1 d) (hG i d).1, hG i⟩
  refine ⟨fun i => ⟨(nF i).2.1, (nG i).2.1, hasUnitCoeff_of_agreeModNonunits hb hz (nG i) (h.1 i).2.2⟩, ?_⟩
  intro D q hq hu hdeg
  exact hasUnitCoeff_of_agreeModNonunits hb hz (agreeModNonunits_homogenization hb hz q hq D F G F' G' nF nG) (h.2 D q hq hu hdeg)
end

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.AgreementModNonunits
