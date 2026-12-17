import Desingularization.MathlibCompat.RingHom
import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.FormalTubes.HahnNorm.Basic
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.PolynomialEmbedding
import Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.HomogeneousOfWeight
import Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.ReesCoaction
import Desingularization.FunctorialResolution.NormalizedChartConditions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.TwistPoints
universe u

section

open AddMonoidAlgebra

noncomputable section

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ} (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (hQ : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsGradedModuleFamily Q)
variable {κ : Type u} [Field κ]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isLocalRing_hahnRing : IsLocalRing (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) :=
  IsLocalRing.of_nonunits_add fun a b ha hb => by
    rw [mem_nonunits_iff, _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.isUnit_iff_hahnNorm_eq_one] at *
    have h1 := _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_le_one a
    have h2 := _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_le_one b
    have h3 := _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_add_le_max a b
    intro h
    rcases le_total (_root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm a) (_root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm b) with h4 | h4
    · rw [max_eq_right h4] at h3; exact hb (le_antisymm h2 (h ▸ h3))
    · rw [max_eq_left h4] at h3; exact ha (le_antisymm h1 (h ▸ h3))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.exists_isUnit_of_isUnit_sum {ι : Type*} (s : Finset ι) (g : ι → _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) (h : IsUnit (∑ i ∈ s, g i)) :
    ∃ i ∈ s, IsUnit (g i) := by
  have : IsLocalRing (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) := _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isLocalRing_hahnRing
  by_contra hc
  push Not at hc
  refine (IsLocalRing.mem_maximalIdeal _).1 (Ideal.sum_mem _ fun i hi => ?_) h
  exact (IsLocalRing.mem_maximalIdeal _).2 (hc i hi)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.reesElement_one : Q.generator Q.one_mem_piece = 1 := Subtype.ext rfl

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.reesElement_mul {ν ν' : ℕ × ℕ} {x y : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (hx : x ∈ Q.piece ν) (hy : y ∈ Q.piece ν') :
    Q.generator hx * Q.generator hy = Q.generator (Q.mul_mem_piece ν ν' x y hx hy) :=
  Subtype.ext (single_mul_single ν ν' x y)

include hQ in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.exists_isUnit_eval_component (P : Q.FibrePoint (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)) {ν : ℕ × ℕ} {x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (hx : x ∈ Q.piece ν) (hu : IsUnit (P.eval (Q.generator hx))) :
    ∃ n, IsUnit (P.eval (Q.generator ((hQ ν x hx).2 n))) := by
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.reesElement_eq_sum_components Q hQ hx, RingHom.map_finsetSum] at hu
  refine (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.exists_isUnit_of_isUnit_sum _ _ hu).elim fun n hn => ⟨n, hn.2⟩

def _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistPoint (P : Q.FibrePoint (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)) (l : Fin r → (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)ˣ) : Q.FibrePoint (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) where
  eval := _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistReesAlgebraHom Q hQ P.eval (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.unitCharacter l)
  eval_spec := by
    refine P.eval_spec.elim fun n h => h.elim fun n' h => h.elim fun m₁ h => h.elim fun m₂ h => h.elim fun h₁ h =>
      h.elim fun h₂ hu => ?_
    have hu₁ := isUnit_of_mul_isUnit_left hu
    have hu₂ := isUnit_of_mul_isUnit_right hu
    refine (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.exists_isUnit_eval_component Q hQ P h₁ hu₁).elim fun c₁ hc₁ => (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.exists_isUnit_eval_component Q hQ P h₂ hu₂).elim fun c₂ hc₂ => ?_
    refine ⟨n, n', _, _, (hQ _ m₁ h₁).2 c₁, (hQ _ m₂ h₂).2 c₂, ?_⟩
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistReesAlgebraHom_el_of_homogeneous Q hQ _ _ _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneousOfWeight_component c₁ m₁), _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistReesAlgebraHom_el_of_homogeneous Q hQ _ _ _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneousOfWeight_component c₂ m₂)]
    exact (hc₁.mul (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isUnit_unitCharacter l _)).mul (hc₂.mul (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isUnit_unitCharacter l _))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistPoint_eval_of_homogeneous (P : Q.FibrePoint (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)) (l : Fin r → (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)ˣ) {ν : ℕ × ℕ} {x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (hx : x ∈ Q.piece ν)
    {n : Fin r → ℤ} (h : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight x n) : (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistPoint Q hQ P l).eval (Q.generator hx) = P.eval (Q.generator hx) * _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.unitCharacter l (Multiplicative.ofAdd n) :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistReesAlgebraHom_el_of_homogeneous Q hQ _ _ hx h

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistPoint_eval (P : Q.FibrePoint (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)) (l : Fin r → (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)ˣ) {ν : ℕ × ℕ} {x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (hx : x ∈ Q.piece ν) :
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistPoint Q hQ P l).eval (Q.generator hx) = ∑ n ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.weights x, P.eval (Q.generator ((hQ ν x hx).2 n)) * _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.unitCharacter l (Multiplicative.ofAdd n) :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistReesAlgebraHom_el Q hQ _ _ hx

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.algebraMap_reesAlgebra_eq (a : A) : algebraMap A Q.bigradedAlgebra a = Q.generator (Submodule.smul_mem _ a Q.one_mem_piece) :=
  Subtype.ext (by
    show single (0 : ℕ × ℕ) (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) a) = single 0 (a • (1 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))
    rw [Algebra.smul_def, mul_one])

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistPoint_eval_algebraMap (P : Q.FibrePoint (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)) (l : Fin r → (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)ˣ) (a : A) :
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistPoint Q hQ P l).eval (algebraMap A Q.bigradedAlgebra a) = P.eval (algebraMap A Q.bigradedAlgebra a) := by
  have h1 : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight (a • (1 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) 0 := by
    rw [Algebra.smul_def, mul_one]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneousOfWeight_algebraMap a
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.algebraMap_reesAlgebra_eq, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistPoint_eval_of_homogeneous Q hQ P l _ h1, ofAdd_zero, map_one, mul_one]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isT_twistPoint (P : Q.FibrePoint (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)) (l : Fin r → (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)ˣ) {t : _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ} (ht : P.HasParameter t) : (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistPoint Q hQ P l).HasParameter t := by
  intro n n' x h
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistPoint_eval, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistPoint_eval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← mul_assoc]
  exact congrArg (· * _) (ht n n' _ ((hQ _ x h).2 c))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.character_negExponent {R : Type*} [CommRing R] (l : Fin r → Rˣ) (a : Fin r →₀ ℕ) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.unitCharacter l (Multiplicative.ofAdd (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.negExponent r a)) = ((∏ D, (l D)⁻¹ ^ (a D) : Rˣ) : R) := by
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.unitCharacter_apply]
  congr 1
  refine Finset.prod_congr rfl fun D _ => ?_
  show l D ^ (-((a D : ℕ) : ℤ)) = _
  rw [zpow_neg, zpow_natCast, inv_pow]

end

end

end Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.TwistPoints
