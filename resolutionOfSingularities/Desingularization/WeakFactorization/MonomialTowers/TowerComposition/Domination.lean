import Desingularization.WeakFactorization.MonomialTowers.BlowupTowers
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialTowers.TowerComposition
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem dominates_refl (R : Subalgebra k K) : _root_.Desingularization.LogRegularModels.Dominates R R := by
  unfold _root_.Desingularization.LogRegularModels.Dominates
  exact ⟨le_rfl, subset_rfl⟩

theorem dominates_trans {S R' R : Subalgebra k K} (h1 : _root_.Desingularization.LogRegularModels.Dominates S R') (h2 : _root_.Desingularization.LogRegularModels.Dominates R' R) : _root_.Desingularization.LogRegularModels.Dominates S R := by
  unfold _root_.Desingularization.LogRegularModels.Dominates at *
  exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

def logMonomialPresentationOfEq {π II II' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : II R = II' R) (P : LogMonomialPresentation π II R) : LogMonomialPresentation π II' R where
  coordinates := P.coordinates
  snc := P.snc
  coefficient' := P.coefficient'
  unit := P.unit
  unit_injective := P.unit_injective
  initialSize := P.initialSize
  size := P.size
  presentation_eq := by rw [← h]; exact P.presentation_eq
  nondegenerate := P.nondegenerate

theorem monomialHull_congr {π II II' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : II R = II' R) :
    monomialHull π II R = monomialHull π II' R := by
  unfold monomialHull
  rw [h]

theorem mulIdeal_congr {D J J' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : J R = J' R) : Desingularization.SemistableReduction.BallPresentations.mulIdeal D J R = Desingularization.SemistableReduction.BallPresentations.mulIdeal D J' R := by
  unfold Desingularization.SemistableReduction.BallPresentations.mulIdeal
  rw [h]

theorem rhoLowerBound_congr {π II II' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {n : ℕ} (h : II R = II' R)
    (hC : OrderAtLeast π II R n) : OrderAtLeast π II' R n := by
  intro P
  have hP := hC (logMonomialPresentationOfEq h.symm P)
  rw [monomialHull_congr h] at hP
  exact hP

theorem logMonomial_congr {π II II' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {X : _root_.Desingularization.LogRegularModels.Model k K} (h : ∀ R ∈ X, II R = II' R) (hL : IsLogMonomial π II X) :
    IsLogMonomial π II' X := by
  intro R hR
  obtain ⟨P⟩ := hL R hR
  exact ⟨logMonomialPresentationOfEq (h R hR) P⟩

theorem exists_finset_of_coordinateCentre {π II C : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (P : LogMonomialPresentation π II R) (h : CoordinatesFor π II C R) :
    ∃ (S : Finset (Fin P.coordinates.r)) (T : Finset (Fin P.coefficient')), C R = _root_.Desingularization.LogRegularModels.spanIn R ((fun i => ((P.coordinates.e i : Kˣ) : K)) ''
      (S : Set (Fin P.coordinates.r)) ∪ (fun j => P.coordinates.y (P.unit j)) '' (T : Set (Fin P.coefficient'))) := by
  classical
  rcases h P with ⟨i, i', -, hCR⟩ | ⟨hCR | ⟨i, hCR⟩, -⟩
  · refine ⟨{i, i'}, ∅, ?_⟩
    rw [hCR]
    congr 1
    simp [Set.image_insert_eq]
  · refine ⟨∅, Finset.univ.filter (fun j => _root_.Desingularization.LogRegularModels.spanIn R
      (monomial P.coordinates '' P.size j) = monomialHull π II R), ?_⟩
    rw [hCR]
    congr 1
    ext x
    simp
  · refine ⟨{i}, Finset.univ.filter (fun j => _root_.Desingularization.LogRegularModels.spanIn R
      (monomial P.coordinates '' P.size j) = monomialHull π II R), ?_⟩
    rw [hCR]
    congr 1
    ext x
    simp

end

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
variable {K : Type u} [Field K] [Algebra k K]

theorem isLocal_and_dominates_of_mem_normalizedBlowup {W : _root_.Desingularization.LogRegularModels.Model k K} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R' : Subalgebra k K} (h : R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup W J) :
    Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R' ∧ ∃ R ∈ W, _root_.Desingularization.LogRegularModels.Dominates R' R := by
  unfold _root_.Desingularization.LogRegularModels.normalizedBlowup at h
  obtain ⟨R, hR, j, -, -, A, -, hsp, hd⟩ := h
  exact ⟨IdealSheaves.isLocalSubalgebra_of_mem_spec (subalgebraSpectrumProperties k) hsp, R, hR, hd⟩

theorem isLocal_of_mem {W : _root_.Desingularization.LogRegularModels.Model k K} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) {P : Subalgebra k K} (hP : P ∈ W) : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra P := by
  exact NormalVarietyProperties.isLocalSubalgebra_of_mem_variety (subalgebraSpectrumProperties k) hW hP

theorem isOpenSubspace_self {W : _root_.Desingularization.LogRegularModels.Model k K} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) : _root_.Desingularization.LogRegularModels.IsOpenSubspace W W := by
  unfold _root_.Desingularization.LogRegularModels.IsNormalVariety at hW
  unfold _root_.Desingularization.LogRegularModels.IsOpenSubspace
  obtain ⟨⟨s, -, -, hcharts, hWeq⟩, -⟩ := hW
  refine ⟨subset_rfl, fun R hR => ?_⟩
  have hR' : R ∈ ⋃ A ∈ s, _root_.Desingularization.LogRegularModels.spec A := by rw [← hWeq]; exact hR
  rw [Set.mem_iUnion₂] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  refine ⟨A, hcharts A hA, hRA, fun R₂ h₂ => ?_⟩
  rw [hWeq]
  exact Set.mem_biUnion hA h₂

theorem spanIn_subset (R : Subalgebra k K) {G : Set K} (hG : G ⊆ R) : _root_.Desingularization.LogRegularModels.spanIn R G ⊆ R := by
  intro x hx
  have hx' : x ∈ Submodule.span R G := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact hG hy
  | zero => exact R.zero_mem
  | add y z _ _ hy hz => exact R.add_mem hy hz
  | smul r y _ hy =>
    rw [Algebra.smul_def]
    exact R.mul_mem r.2 hy

private theorem exists_spanIn_eq_of_isCoherentIdeal {W : _root_.Desingularization.LogRegularModels.Model k K} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal W J) {R : Subalgebra k K} (hR : R ∈ W) :
    ∃ S : Set K, S ⊆ R ∧ J R = _root_.Desingularization.LogRegularModels.spanIn R S := by
  obtain ⟨A, hA, hRA, hAW⟩ := (isOpenSubspace_self hW).2 R hR
  obtain ⟨S, -, hSA, -, hJS⟩ := hJ A hA hAW
  exact ⟨S, fun y hy => Localizations.le_of_mem_spec hRA (hSA hy), hJS R hRA⟩

theorem pullback_subset {W : _root_.Desingularization.LogRegularModels.Model k K} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal W J) (R : Subalgebra k K) :
    _root_.Desingularization.LogRegularModels.pullback W J R ⊆ R := by
  intro x hx
  refine spanIn_subset R ?_ hx
  rintro f ⟨R₁, hR₁, hd, hf⟩
  obtain ⟨hle, -⟩ := hd
  obtain ⟨S, hSR, hJS⟩ := exists_spanIn_eq_of_isCoherentIdeal hW hJ hR₁
  rw [hJS] at hf
  exact hle (spanIn_subset R₁ hSR hf)

theorem tower_steps_snc_over_logMonomial (hP : PermissibleBlowup k) (hL : LogMonomialPersists k) {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : BlowupTower X π)
    (hX : SncSpace X π) (hII : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X II) (hLM : IsLogMonomial π II X) (hC : T.Coordinates II) :
    ∀ i : Fin (T.length + 1), SncSpace (T.spaces i) (T.divisors i) ∧ Desingularization.SemistableReduction.BirationalAlgebra.LiesOver (T.spaces i) X ∧ IsLogMonomial (T.divisors i) (_root_.Desingularization.LogRegularModels.pullback X II) (T.spaces i) := by
  have hCP := ChartProperties.idealSheafAxioms k
  intro i
  induction i using Fin.induction with
  | zero =>
    rw [T.space_zero, T.divisor_zero]
    refine ⟨hX, fun R hR => ⟨R, hR, dominates_refl R⟩, ?_⟩
    exact logMonomial_congr (fun R hR => (hCP.pull_self hX.is_variety hII hR).symm) hLM
  | succ i ih =>
    obtain ⟨hsnc, hover, hlog⟩ := ih
    have hperm := T.permissible i
    rw [T.blowup i, T.boundary i]
    refine ⟨(hP K (T.spaces i.castSucc) (T.divisors i.castSucc) (T.centers i) hsnc hperm).1, ?_, ?_⟩
    · intro R' hR'
      obtain ⟨-, R, hR, hd⟩ := isLocal_and_dominates_of_mem_normalizedBlowup hR'
      obtain ⟨R₀, hR₀, hd₀⟩ := hover R hR
      exact ⟨R₀, hR₀, dominates_trans hd hd₀⟩
    · have hcoh : _root_.Desingularization.LogRegularModels.IsCoherentIdeal (T.spaces i.castSucc)
          (_root_.Desingularization.LogRegularModels.pullback X II) :=
        (hCP.pull_idl hX.is_variety (isOpenSubspace_self hsnc.is_variety) hover hII).1
      have hstep := hL K (T.spaces i.castSucc) (T.divisors i.castSucc) (T.centers i)
        (_root_.Desingularization.LogRegularModels.pullback X II) hsnc hperm hcoh hlog (by
          intro R hR h1
          obtain ⟨P⟩ := hlog R hR
          obtain ⟨S, T', hST⟩ := exists_finset_of_coordinateCentre P (hC i R hR h1)
          exact ⟨P, S, T', hST⟩)
      refine logMonomial_congr (fun R' hR' => ?_) hstep
      obtain ⟨hloc, R, hR, hd⟩ := isLocal_and_dominates_of_mem_normalizedBlowup hR'
      exact hCP.pull_pull hX.is_variety hsnc.is_variety hover hloc ⟨R, hR, hd⟩

theorem coordinated_of_alpha {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : BlowupTower X π) (h : T.ConditionAlpha) : T.Coordinates II := by
  intro i R hR h1 P
  exact Or.inl (h i R hR h1 P.coordinates P.snc)

theorem tower_offIdeal_of_centres_off {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : BlowupTower X π) (hX : SncSpace X π) (hII : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X II)
    (hW : ∀ i, SncSpace (T.spaces i) (T.divisors i))
    (hO : ∀ i : Fin T.length, Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem (T.spaces i.castSucc) (T.divisors i.castSucc) (T.centers i)) : T.CentersOffIdeal II := by
  intro i R hR h1
  apply hO i R hR
  obtain ⟨S, hSR, hDS⟩ := exists_spanIn_eq_of_isCoherentIdeal (hW i.castSucc).is_variety
    (hW i.castSucc).is_ideal hR
  have hsub := pullback_subset hX.is_variety hII R
  revert h1
  unfold Desingularization.SemistableReduction.BallPresentations.mulIdeal
  rw [hDS]
  intro h1
  have hle : Submodule.span R {f | ∃ a ∈ _root_.Desingularization.LogRegularModels.spanIn R S,
      ∃ b ∈ _root_.Desingularization.LogRegularModels.pullback X II R, f = a * b} ≤ Submodule.span R S := by
    rw [Submodule.span_le]
    rintro f ⟨a, ha, b, hb, rfl⟩
    have hmem := Submodule.smul_mem (Submodule.span R S) (⟨b, hsub hb⟩ : R) ha
    rw [Algebra.smul_def] at hmem
    simpa [mul_comm] using hmem
  exact hle h1

end Desingularization.WeakFactorization.MonomialTowers.TowerComposition
