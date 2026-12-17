import Desingularization.MathlibCompat.RingHom
import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.FunctorialResolution.JetTubes.JetSetup.Defs
import Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.HomogeneousOfWeight
import Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.ReesCoaction
import Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.SubalgebraCoaction
import Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.TwistPoints
import Desingularization.FunctorialResolution.NormalizedChartConditions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.TwistPointCoordinates
universe u

section

open AddMonoidAlgebra

noncomputable section

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ} (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (hQ : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsGradedModuleFamily Q)
variable {κ : Type u} [Field κ]

section

variable {X : Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)} (hX : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsGraded X) {P : Q.FibrePoint (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)} {P₀ : X →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ}

include hQ in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.exists_homogeneous_fraction_of_homogeneous (hO : _root_.Desingularization.FunctorialResolution.PointLiesOver P P₀) (f : X) {m : Fin r → ℤ} (hf : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight (f : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) m) :
    ∃ (ν : ℕ × ℕ) (ya yb : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (ha : ya ∈ Q.piece ν) (hb : yb ∈ Q.piece ν) (b : Fin r → ℤ),
      _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight yb b ∧ (f : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) * yb = ya ∧ P.eval (Q.generator hb) ≠ 0 := by
  refine (hO.2 f).elim fun ν h => h.elim fun xa h => h.elim fun xb h => h.elim fun ha h =>
    h.elim fun hb h => ?_
  have hs : P.eval (Q.generator hb) = ∑ c ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.weights xb, P.eval (Q.generator ((hQ ν xb hb).2 c)) := by
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.reesElement_eq_sum_components Q hQ hb, RingHom.map_finsetSum]
  rw [hs] at h
  refine (Finset.exists_ne_zero_of_sum_ne_zero h.2).elim fun c hc => ?_
  have hm : (f : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) * _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component c xb = _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component (c + m) xa := by
    rw [← h.1, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component_mul_homogeneous hf (hQ ν xb hb).1, mul_comm]
  exact ⟨ν, _, _, hm ▸ (hQ ν xa ha).2 (c + m), (hQ ν xb hb).2 c, c, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneousOfWeight_component c xb, rfl, hc.2⟩

include hQ in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.exists_common_denominator (hO : _root_.Desingularization.FunctorialResolution.PointLiesOver P P₀) (s : Finset (Fin r → ℤ)) (g : (Fin r → ℤ) → X)
    (hg : ∀ m ∈ s, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight (g m : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) m) :
    ∃ (ν : ℕ × ℕ) (Z : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (hZ : Z ∈ Q.piece ν) (b : Fin r → ℤ), _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight Z b ∧ P.eval (Q.generator hZ) ≠ 0 ∧
      ∀ m ∈ s, (g m : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) * Z ∈ Q.piece ν := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, 1, Q.one_mem_piece, 0, ⟨1, by rw [← one_def, map_one]⟩, ?_,
      fun m hm => absurd hm (Finset.notMem_empty m)⟩
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.reesElement_one, map_one]; exact one_ne_zero
  | insert m s hms ih =>
    refine (ih fun m' hm' => hg m' (Finset.mem_insert_of_mem hm')).elim fun ν h =>
      h.elim fun Z h => h.elim fun hZ h => h.elim fun b h => ?_
    refine (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.exists_homogeneous_fraction_of_homogeneous Q hQ hO (g m) (hg m (Finset.mem_insert_self m s))).elim fun ν' h' =>
      h'.elim fun ya h' => h'.elim fun yb h' => h'.elim fun ha h' => h'.elim fun hb h' =>
        h'.elim fun b' h' => ?_
    refine ⟨ν + ν', Z * yb, Q.mul_mem_piece _ _ _ _ hZ hb, b + b', _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneousOfWeight_mul h.1 h'.1, ?_,
      fun m' hm' => ?_⟩
    · rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.reesElement_mul Q hZ hb, map_mul]; exact mul_ne_zero h.2.1 h'.2.2
    · rcases Finset.mem_insert.1 hm' with e | e
      · subst e
        have : (g m' : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) * (Z * yb) = Z * ya := by rw [← h'.2.1]; ring
        rw [this]; exact Q.mul_mem_piece _ _ _ _ hZ ha
      · rw [← mul_assoc]; exact Q.mul_mem_piece _ _ _ _ (h.2.2 m' e) hb

include hQ in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.pointLiesOver_twistPoint (hO : _root_.Desingularization.FunctorialResolution.PointLiesOver P P₀) (l : Fin r → (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)ˣ) :
    _root_.Desingularization.FunctorialResolution.PointLiesOver (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistPoint Q hQ P l) (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistSubalgebraHom X hX P₀ (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.unitCharacter l)) := by
  classical
  have hsplit : ∀ f : X, ∃ (ν : ℕ × ℕ) (Z : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (hZ : Z ∈ Q.piece ν) (b : Fin r → ℤ), _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight Z b ∧
      P.eval (Q.generator hZ) ≠ 0 ∧ ∃ hfZ : (f : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) * Z ∈ Q.piece ν,
        (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistPoint Q hQ P l).eval (Q.generator hfZ) = _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistSubalgebraHom X hX P₀ (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.unitCharacter l) f * (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistPoint Q hQ P l).eval (Q.generator hZ) := by
    intro f
    refine (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.exists_common_denominator Q hQ hO (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.weights (f : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (fun m => ⟨_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component m f, (hX f f.2).2 m⟩)
      fun m _ => _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneousOfWeight_component m _).elim fun ν h => h.elim fun Z h => h.elim fun hZ h =>
        h.elim fun b h => ?_
    have hsum : (f : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) * Z = ∑ m ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.weights (f : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r), _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component m f * Z := by
      conv_lhs => rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.sum_component (hX f f.2).1]
      rw [Finset.sum_mul]
    have hmem : ∀ m, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component m (f : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) * Z ∈ Q.piece ν := by
      intro m
      by_cases hm : m ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.weights (f : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)
      · exact h.2.2 m hm
      · rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component_eq_zero_of_not_mem hm, zero_mul]; exact zero_mem _
    have hS : ∑ m ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.weights (f : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r), _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component m (f : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) * Z ∈ Q.piece ν :=
      Submodule.sum_mem _ fun m _ => hmem m
    have hfZ : (f : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) * Z ∈ Q.piece ν := hsum ▸ hS
    refine ⟨ν, Z, hZ, b, h.1, h.2.1, hfZ, ?_⟩
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.reesElement_congr Q hfZ hS hsum, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.reesElement_sum Q _ _ hmem, RingHom.map_finsetSum, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistSubalgebraHom_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hW : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component m (f : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) * Z) (m + b) := _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneousOfWeight_mul (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneousOfWeight_component m _) h.1
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistPoint_eval_of_homogeneous Q hQ P l _ hW, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistPoint_eval_of_homogeneous Q hQ P l hZ h.1]
    have hP := hO.1 ⟨_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component m f, (hX f f.2).2 m⟩ ν (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component m (f : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) * Z) Z (hmem m) hZ rfl h.2.1
    rw [hP, ofAdd_add, map_mul]
    ring
  refine ⟨fun f ν xa xb ha hb hab _ => ?_, fun f => ?_⟩
  · refine (hsplit f).elim fun ν' h => h.elim fun Z h => h.elim fun hZ h => h.elim fun b h => ?_
    refine h.2.2.elim fun hfZ hE => ?_
    have hZ0 : (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistPoint Q hQ P l).eval (Q.generator hZ) ≠ 0 := by
      rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistPoint_eval_of_homogeneous Q hQ P l hZ h.1]; exact mul_ne_zero h.2.1 (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isUnit_unitCharacter l _).ne_zero
    refine mul_right_cancel₀ hZ0 ?_
    have he : Q.generator ha * Q.generator hZ = Q.generator hb * Q.generator hfZ := by
      rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.reesElement_mul, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.reesElement_mul]
      exact _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.reesElement_congr Q _ _ (by rw [← hab]; ring)
    rw [← map_mul, he, map_mul, hE]
    ring
  · refine (hsplit f).elim fun ν' h => h.elim fun Z h => h.elim fun hZ h => h.elim fun b h => ?_
    refine h.2.2.elim fun hfZ _ => ⟨ν', _, Z, hfZ, hZ, rfl, ?_⟩
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistPoint_eval_of_homogeneous Q hQ P l hZ h.1]; exact mul_ne_zero h.2.1 (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isUnit_unitCharacter l _).ne_zero

end

section

variable {k : Type u} [Field k] [Algebra k A] {q m : ℕ} [IsDomain (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q)]
  (S : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup k A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) Q q m)
variable [Algebra k κ]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.sigmaCoordinate_twistPoint (P : Q.FibrePoint (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)) (l : Fin r → (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)ˣ) :
    S.sectionAt (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistPoint Q hQ P l) = S.sectionAt P := by
  exact RingHom.ext fun c => _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistPoint_eval_algebraMap Q hQ P l (S.jetLift c)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isGoodPoint_twistPoint (P : Q.FibrePoint (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)) (l : Fin r → (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)ˣ) {t : _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ} (hP : S.IsGoodPoint P t) :
    S.IsGoodPoint (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistPoint Q hQ P l) t := by
  refine ⟨fun c => (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistPoint_eval_algebraMap Q hQ P l _).trans (hP.1 c), _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isT_twistPoint Q hQ P l hP.2.1, ?_, hP.2.2.2⟩
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.sigmaCoordinate_twistPoint]; exact hP.2.2.1

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.weightCoordinate_twistPoint (P : Q.FibrePoint (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)) (l : Fin r → (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)ˣ) (wt : Fin S.jetData.rank → Fin r →₀ ℕ)
    (hw : ∀ i, S.jetElements i ∈ _root_.Desingularization.FunctorialResolution.GoodSetups.weightSubmodule A r (wt i)) (j : Fin S.jetData.rank) :
    S.jetVectorAt (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistPoint Q hQ P l) j = ((∏ D, (l D)⁻¹ ^ (wt j D) : (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)ˣ) : _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) * S.jetVectorAt P j := by
  show (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistPoint Q hQ P l).eval (Q.generator (S.isJetOf.1 j)) = _ * P.eval (Q.generator (S.isJetOf.1 j))
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistPoint_eval_of_homogeneous Q hQ P l _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneousOfWeight_of_mem_weightSpace (hw j)), _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.character_negExponent, mul_comm]

end

end

end

end Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.TwistPointCoordinates
