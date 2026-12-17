import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.TorsorGenericPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.ChartLocalizationAtPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialSubalgebraResidue
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Polynomial
universe u

section
variable {Λ : Type u} [CommRing Λ] {K K' : Type u} [Field K] [Field K'] [Algebra Λ K] [Algebra Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] (η : Subalgebra Λ K) (T : K')

noncomputable def evalAtT : η[X] →+* K' := eval₂RingHom ((algebraMap K K').comp η.val.toRingHom) T

theorem evalAtT_eq_aeval (g : η[X]) : evalAtT η T g = aeval T (g.map η.val.toRingHom) := by
  rw [aeval_def, eval₂_map]; rfl

theorem evalAtT_C (a : η) : evalAtT η T (C a) = algebraMap K K' a := by simp [evalAtT]

theorem evalAtT_X : evalAtT η T X = T := by simp [evalAtT]

theorem evalAtT_injective (hT : Transcendental K T) : Function.Injective (evalAtT η T) := by
  intro a b h
  rw [evalAtT_eq_aeval, evalAtT_eq_aeval] at h
  exact Polynomial.map_injective _ (fun x y e => Subtype.ext e) ((transcendental_iff_injective.1 hT) h)

noncomputable def polynomialSubalgebra : Subalgebra Λ K' :=
  { (evalAtT η T).rangeS with
    algebraMap_mem' := fun c => ⟨C (algebraMap Λ η c), by
      rw [evalAtT_C]; simp only [Subalgebra.coe_algebraMap]; exact (IsScalarTower.algebraMap_apply Λ K K' c).symm⟩ }

theorem evalAtT_mem (g : η[X]) : evalAtT η T g ∈ polynomialSubalgebra η T := ⟨g, rfl⟩

theorem T_mem_polynomialSubalgebra : T ∈ polynomialSubalgebra η T := ⟨X, evalAtT_X η T⟩

theorem algebraMap_mem_polynomialSubalgebra (a : η) : algebraMap K K' a ∈ polynomialSubalgebra η T := ⟨C a, evalAtT_C η T a⟩

theorem polynomialSubalgebra_le {S : Subalgebra Λ K'} (hη : ∀ a : η, algebraMap K K' a ∈ S) (hT : T ∈ S) : polynomialSubalgebra η T ≤ S := by
  rintro _ ⟨g, rfl⟩
  induction g using Polynomial.induction_on with
  | C a => rw [evalAtT_C]; exact hη a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul, evalAtT_X]; exact mul_mem h hT

theorem evalAtT_ne_zero (hT : Transcendental K T) {b : η[X]} (hb : b ≠ 0) : evalAtT η T b ≠ 0 :=
  (map_ne_zero_iff _ (evalAtT_injective η T hT)).2 hb

theorem exists_eq_evalAtT_div_evalAtT (hfr : ∀ x : K, ∃ a ∈ η, ∃ b ∈ η, b ≠ 0 ∧ x = a / b) (hT : Transcendental K T)
    (hK' : IntermediateField.adjoin K {T} = ⊤) (z : K') :
    ∃ a b : η[X], b ≠ 0 ∧ z = evalAtT η T a / evalAtT η T b := by
  classical
  let S : Subfield K' :=
    { carrier := {z | ∃ a b : η[X], b ≠ 0 ∧ z = evalAtT η T a / evalAtT η T b}
      mul_mem' := by
        rintro _ _ ⟨a, b, hb, rfl⟩ ⟨c, d, hd, rfl⟩
        exact ⟨a * c, b * d, mul_ne_zero hb hd, by rw [map_mul, map_mul, div_mul_div_comm]⟩
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a, b, hb, rfl⟩ ⟨c, d, hd, rfl⟩
        exact ⟨a * d + b * c, b * d, mul_ne_zero hb hd, by
          rw [div_add_div _ _ (evalAtT_ne_zero η T hT hb) (evalAtT_ne_zero η T hT hd)]; simp [map_add, map_mul]⟩
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      neg_mem' := by
        rintro _ ⟨a, b, hb, rfl⟩
        exact ⟨-a, b, hb, by rw [map_neg, neg_div]⟩
      inv_mem' := by
        rintro _ ⟨a, b, hb, rfl⟩
        by_cases ha : a = 0
        · exact ⟨0, 1, one_ne_zero, by simp [ha]⟩
        · exact ⟨b, a, ha, by rw [inv_div]⟩ }
  let F : IntermediateField K K' := S.toIntermediateField (fun x => by
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfr x
    refine ⟨C ⟨a, ha⟩, C ⟨b, hb⟩, ?_, ?_⟩
    · intro h; apply hb0; have := congrArg (fun p => ((p.coeff 0 : η) : K)) h; simpa using this
    · rw [evalAtT_C, evalAtT_C, map_div₀])
  have hTMemField : T ∈ F := ⟨X, 1, one_ne_zero, by rw [evalAtT_X, map_one, div_one]⟩
  have : IntermediateField.adjoin K {T} ≤ F := IntermediateField.adjoin_le_iff.2 (by simpa using hTMemField)
  rw [hK'] at this
  exact this (IntermediateField.mem_top (x := z))

theorem mem_polynomialSubalgebra_of_isIntegral [IsIntegrallyClosed η] (hfr : ∀ x : K, ∃ a ∈ η, ∃ b ∈ η, b ≠ 0 ∧ x = a / b)
    (hT : Transcendental K T) (hK' : IntermediateField.adjoin K {T} = ⊤) (x : K')
    (hx : IsIntegral (polynomialSubalgebra η T) x) : x ∈ polynomialSubalgebra η T := by
  letI : Algebra η[X] K' := (evalAtT η T).toAlgebra
  haveI : IsFractionRing η[X] K' := by
    refine ⟨⟨fun y => ?_, fun z => ?_, fun {a b} h => ⟨1, ?_⟩⟩⟩
    · exact isUnit_iff_ne_zero.2 (evalAtT_ne_zero η T hT (nonZeroDivisors.ne_zero y.2))
    · obtain ⟨a, b, hb, e⟩ := exists_eq_evalAtT_div_evalAtT η T hfr hT hK' z
      refine ⟨(a, ⟨b, mem_nonZeroDivisors_of_ne_zero hb⟩), ?_⟩
      show z * evalAtT η T b = evalAtT η T a
      rw [e, div_mul_cancel₀ _ (evalAtT_ne_zero η T hT hb)]
    · exact congrArg (fun t => _ * t) (evalAtT_injective η T hT h)
  letI : Algebra η[X] (polynomialSubalgebra η T) := ((evalAtT η T).codRestrict (polynomialSubalgebra η T) (evalAtT_mem η T)).toAlgebra
  haveI : IsScalarTower η[X] (polynomialSubalgebra η T) K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.IsIntegral η[X] (polynomialSubalgebra η T) := Algebra.isIntegral_of_surjective (by
    rintro ⟨_, g, rfl⟩; exact ⟨g, rfl⟩)
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_trans (R := η[X]) x hx)
  exact ⟨y, hy⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialSubalgebraResidue
