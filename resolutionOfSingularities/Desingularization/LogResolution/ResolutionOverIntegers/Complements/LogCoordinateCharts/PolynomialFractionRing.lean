import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.GaussPointRingChart
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialFractionRing
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GaussNorm Polynomial
universe u

variable {k K K' L' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K'] [Field L'] [Algebra k L']

section
variable {w : LocalSeminorm k K} {T : K'} {ψ : (w.R)[X] →+* L'} {W : Subalgebra k L'}

theorem evalAtT_ne_zero (hT : Transcendental K T) {Q : (w.R)[X]} (h : IsUnitIn W (ψ Q)) : evalAtT w T Q ≠ 0 := by
  intro h0
  have : Q = 0 := eval_injective hT (h0.trans (map_zero _).symm)
  exact h.2.1 (by rw [this, map_zero])

theorem isUnitIn_apply_mul {Q Q' : (w.R)[X]} (h : IsUnitIn W (ψ Q)) (h' : IsUnitIn W (ψ Q')) : IsUnitIn W (ψ (Q * Q')) := by
  rw [map_mul]; exact isUnitIn_mul h h'

theorem isUnitIn_apply_one : IsUnitIn W (ψ 1) := by
  rw [map_one]; exact ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

variable (w T ψ W)

noncomputable def polynomialFractionRing (hT : Transcendental K T) : Subalgebra k K' where
  carrier := {x | ∃ P Q : (w.R)[X], IsUnitIn W (ψ Q) ∧ x = evalAtT w T P / evalAtT w T Q}
  mul_mem' := by
    rintro _ _ ⟨P, Q, hQ, rfl⟩ ⟨P', Q', hQ', rfl⟩
    refine ⟨P * P', Q * Q', isUnitIn_apply_mul hQ hQ', ?_⟩
    rw [map_mul, map_mul, div_mul_div_comm]
  add_mem' := by
    rintro _ _ ⟨P, Q, hQ, rfl⟩ ⟨P', Q', hQ', rfl⟩
    refine ⟨P * Q' + P' * Q, Q * Q', isUnitIn_apply_mul hQ hQ', ?_⟩
    rw [div_add_div _ _ (evalAtT_ne_zero hT hQ) (evalAtT_ne_zero hT hQ')]
    simp only [map_add, map_mul]; ring
  algebraMap_mem' c := by
    refine ⟨C (algebraMap k w.R c), 1, isUnitIn_apply_one, ?_⟩
    rw [map_one, div_one, Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GaussNorm.eval_C]
    simp [IsScalarTower.algebraMap_apply k K K']

variable {w T ψ W}

theorem evalAtT_mem_polynomialFractionRing {hT : Transcendental K T} (P : (w.R)[X]) : evalAtT w T P ∈ polynomialFractionRing w T ψ W hT :=
  ⟨P, 1, isUnitIn_apply_one, by rw [map_one, div_one]⟩

theorem evalAtT_inv_mem_polynomialFractionRing {hT : Transcendental K T} {Q : (w.R)[X]} (h : IsUnitIn W (ψ Q)) : (evalAtT w T Q)⁻¹ ∈ polynomialFractionRing w T ψ W hT :=
  ⟨1, Q, h, by rw [map_one, one_div]⟩

theorem isUnitIn_evalAtT {hT : Transcendental K T} {Q : (w.R)[X]} (h : IsUnitIn W (ψ Q)) : IsUnitIn (polynomialFractionRing w T ψ W hT) (evalAtT w T Q) :=
  ⟨evalAtT_mem_polynomialFractionRing Q, evalAtT_ne_zero hT h, evalAtT_inv_mem_polynomialFractionRing h⟩

theorem T_mem_polynomialFractionRing {hT : Transcendental K T} : T ∈ polynomialFractionRing w T ψ W hT := by
  have h := evalAtT_mem_polynomialFractionRing (hT := hT) (ψ := ψ) (W := W) (X : (w.R)[X]); rwa [Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GaussNorm.eval_X] at h

theorem T_inv_mem_polynomialFractionRing {hT : Transcendental K T} (h : IsUnitIn W (ψ X)) : T⁻¹ ∈ polynomialFractionRing w T ψ W hT := by
  have := evalAtT_inv_mem_polynomialFractionRing (hT := hT) h; rwa [Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GaussNorm.eval_X] at this

theorem algebraMap_mem_polynomialFractionRing {hT : Transcendental K T} {a : K} (ha : a ∈ w.R) : algebraMap K K' a ∈ polynomialFractionRing w T ψ W hT := by
  have := evalAtT_mem_polynomialFractionRing (hT := hT) (ψ := ψ) (W := W) (C ⟨a, ha⟩); rwa [Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GaussNorm.eval_C] at this

theorem isLocalSubalgebra_polynomialFractionRing {hT : Transcendental K T} (hψ : ∀ P, ψ P ∈ W) (hW : IsLocalSubalgebra W) : IsLocalSubalgebra (polynomialFractionRing w T ψ W hT) := by
  rintro _ ⟨P, Q, hQ, rfl⟩
  have hQ0 := evalAtT_ne_zero hT hQ
  by_cases hP : IsUnitIn W (ψ P)
  · left
    refine ⟨⟨P, Q, hQ, rfl⟩, div_ne_zero (evalAtT_ne_zero hT hP) hQ0, ⟨Q, P, hP, by rw [inv_div]⟩⟩
  · right
    have hy : ψ P * (ψ Q)⁻¹ ∈ W := mul_mem (hψ P) hQ.2.2
    rcases hW _ hy with h | h
    · exfalso; apply hP
      have e : ψ P = ψ P * (ψ Q)⁻¹ * ψ Q := by field_simp [hQ.2.1]
      rw [e]; exact isUnitIn_mul h hQ
    · have hu : IsUnitIn W (ψ (Q - P)) := by
        have e : ψ (Q - P) = (1 - ψ P * (ψ Q)⁻¹) * ψ Q := by
          rw [map_sub]; field_simp [hQ.2.1]
        rw [e]; exact isUnitIn_mul h hQ
      have e2 : 1 - evalAtT w T P / evalAtT w T Q = evalAtT w T (Q - P) / evalAtT w T Q := by
        rw [map_sub]; field_simp
      rw [e2]
      exact ⟨⟨Q - P, Q, hQ, rfl⟩, div_ne_zero (evalAtT_ne_zero hT hu) hQ0, ⟨Q, Q - P, hu, by rw [inv_div]⟩⟩

variable (w ψ W) in
def unitDenominators : Submonoid (w.R)[X] where
  carrier := {Q | IsUnitIn W (ψ Q)}
  one_mem' := isUnitIn_apply_one
  mul_mem' ha hb := isUnitIn_apply_mul ha hb

variable (w T ψ W) in
noncomputable def evalToPolynomialFractionRing (hT : Transcendental K T) : (w.R)[X] →+* polynomialFractionRing w T ψ W hT :=
  (evalAtT w T).codRestrict (polynomialFractionRing w T ψ W hT) (fun P => evalAtT_mem_polynomialFractionRing P)

theorem isLocalization_polynomialFractionRing {hT : Transcendental K T} :
    @IsLocalization _ _ (unitDenominators w ψ W) (polynomialFractionRing w T ψ W hT) _ (evalToPolynomialFractionRing w T ψ W hT).toAlgebra := by
  let _ := (evalToPolynomialFractionRing w T ψ W hT).toAlgebra
  refine ⟨fun y => ?_, fun z => ?_, fun {x y} h => ?_⟩
  · obtain ⟨Q, hQ⟩ := y
    refine isUnit_iff_exists_inv.2 ⟨⟨(evalAtT w T Q)⁻¹, evalAtT_inv_mem_polynomialFractionRing hQ⟩, ?_⟩
    apply Subtype.ext
    show evalAtT w T Q * (evalAtT w T Q)⁻¹ = 1
    exact mul_inv_cancel₀ (evalAtT_ne_zero hT hQ)
  · obtain ⟨x, P, Q, hQ, hx⟩ := z
    refine ⟨(P, ⟨Q, hQ⟩), ?_⟩
    apply Subtype.ext
    show x * evalAtT w T Q = evalAtT w T P
    rw [hx, div_mul_cancel₀ _ (evalAtT_ne_zero hT hQ)]
  · have h' : evalAtT w T x = evalAtT w T y := congrArg Subtype.val h
    rw [eval_injective hT h']
    exact ⟨1, rfl⟩

theorem isIntegrallyClosed_polynomialFractionRing {hT : Transcendental K T} [IsIntegrallyClosed w.R] :
    IsIntegrallyClosed (polynomialFractionRing w T ψ W hT) := by
  let _ := (evalToPolynomialFractionRing w T ψ W hT).toAlgebra
  have _ := isLocalization_polynomialFractionRing (w := w) (T := T) (ψ := ψ) (W := W) (hT := hT)
  exact isIntegrallyClosed_of_isLocalization (R := (w.R)[X]) (polynomialFractionRing w T ψ W hT) (unitDenominators w ψ W)
    (fun Q hQ => mem_nonZeroDivisors_of_ne_zero (fun h0 => hQ.2.1 (by rw [h0, map_zero])))

theorem isFractionRing_polynomialFractionRing {hT : Transcendental K T} [IsLocalRing w.R] [IsFractionRing w.R K] (hTK : IntermediateField.adjoin K {T} = ⊤) :
    IsFractionRing (polynomialFractionRing w T ψ W hT) K' := by
  haveI : FaithfulSMul (polynomialFractionRing w T ψ W hT) K' := ⟨fun {a b} h => Subtype.ext (by simpa using h 1)⟩
  refine IsFractionRing.of_field _ _ (fun z => ?_)
  have hz : z ∈ IntermediateField.adjoin K {T} := by rw [hTK]; exact IntermediateField.mem_top
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K z).1 hz
  obtain ⟨P₁, b₁, -, h₁⟩ := exists_aeval_eq_evalAtT_div (w := w) (T := T) r
  obtain ⟨P₂, b₂, -, h₂⟩ := exists_aeval_eq_evalAtT_div (w := w) (T := T) s
  refine ⟨⟨evalAtT w T (P₁ * C b₂), evalAtT_mem_polynomialFractionRing _⟩, ⟨evalAtT w T (C b₁ * P₂), evalAtT_mem_polynomialFractionRing _⟩, ?_⟩
  show aeval T r / aeval T s = evalAtT w T (P₁ * C b₂) / evalAtT w T (C b₁ * P₂)
  rw [h₁, h₂, div_div_div_eq, map_mul, map_mul]

theorem mem_polynomialFractionRing_of_isIntegral {hT : Transcendental K T} [IsLocalRing w.R] [IsIntegrallyClosed w.R] [IsFractionRing w.R K]
    (hTK : IntermediateField.adjoin K {T} = ⊤) : ∀ x : K', IsIntegral (polynomialFractionRing w T ψ W hT) x → x ∈ polynomialFractionRing w T ψ W hT := by
  intro x hx
  have _ := isIntegrallyClosed_polynomialFractionRing (w := w) (T := T) (ψ := ψ) (W := W) (hT := hT)
  have _ := isFractionRing_polynomialFractionRing (w := w) (T := T) (ψ := ψ) (W := W) (hT := hT) hTK
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hx
  exact y.2

end
end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialFractionRing
