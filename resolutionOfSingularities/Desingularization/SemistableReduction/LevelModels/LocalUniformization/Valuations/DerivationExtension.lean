import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.ValuedFieldPropositions
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.DerivationValuationBound

section
variable {R S T M : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
  [Algebra S T] [IsScalarTower R S T] [AddCommGroup M] [Module T M] [Module S M] [Module R M]
  [IsScalarTower S T M] [IsScalarTower R T M] [IsScalarTower R S M]

theorem exists_derivation_extension_of_formallyEtale [Algebra.FormallyEtale S T] (D : Derivation R S M) :
    ∃ D' : Derivation R T M, ∀ s, D' (algebraMap S T s) = D s := by
  let L₀ : KaehlerDifferential R S →ₗ[S] M := D.liftKaehlerDifferential
  let L₁ : TensorProduct S T (KaehlerDifferential R S) →ₗ[T] M := L₀.liftBaseChange T
  let L₂ : KaehlerDifferential R T →ₗ[T] M := L₁ ∘ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R S T).symm.toLinearMap
  refine ⟨L₂.compDer (KaehlerDifferential.D R T), fun s => ?_⟩
  simp [L₂, L₁, L₀, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

theorem derivation_ext_of_formallyUnramified [Algebra.FormallyUnramified S T] (D₁ D₂ : Derivation R T M)
    (h : ∀ s, D₁ (algebraMap S T s) = D₂ (algebraMap S T s)) : D₁ = D₂ := by
  let E := D₁ - D₂
  have hE : ∀ s, E (algebraMap S T s) = 0 := fun s => by simp [E, h]
  let E' : Derivation S T M :=
    { toFun := E
      map_add' := E.map_add
      map_smul' := fun s t => by
        simp only [RingHom.id_apply]
        rw [Algebra.smul_def, E.leibniz, hE, smul_zero, add_zero, algebraMap_smul]
      map_one_eq_zero' := E.map_one_eq_zero
      leibniz' := E.leibniz }
  have h0 : E'.liftKaehlerDifferential = 0 :=
    LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]
  ext t
  have h1 := E'.liftKaehlerDifferential_comp_D t
  rw [h0] at h1
  have h2 : E t = 0 := (by simpa using h1.symm : E' t = 0)
  simpa [E, sub_eq_zero] using h2

end

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

noncomputable def derivationMapCoeff {F : IntermediateField k Ω} (D : Derivation k F Ω) (p : Polynomial F) :
    Polynomial Ω :=
  p.sum fun n c => monomial n (D c)

theorem derivationMapCoeff_add {F : IntermediateField k Ω} (D : Derivation k F Ω) (p q : Polynomial F) :
    derivationMapCoeff D (p + q) = derivationMapCoeff D p + derivationMapCoeff D q := by
  unfold derivationMapCoeff; exact sum_add_index p q _ (fun n => by simp) (fun n a b => by simp [map_add])

theorem derivationMapCoeff_monomial {F : IntermediateField k Ω} (D : Derivation k F Ω) (n : ℕ) (c : F) :
    derivationMapCoeff D (monomial n c) = monomial n (D c) := by
  unfold derivationMapCoeff; exact sum_monomial_index _ _ (by simp)

theorem derivation_eval {F : IntermediateField k Ω} (D : Derivation k F Ω) (p : Polynomial F) (x : F) :
    D (eval x p) = eval (x : Ω) (derivationMapCoeff D p) + ((eval x (derivative p) : F) : Ω) * D x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval_add, map_add, hp, hq, derivationMapCoeff_add, eval_add, derivative_add, eval_add]; push_cast; ring
  | monomial n c =>
    rw [eval_monomial, derivationMapCoeff_monomial, eval_monomial, derivative_monomial, eval_monomial, D.leibniz,
      D.leibniz_pow]
    rcases n with _ | n
    · simp [Algebra.smul_def]
    · simp only [nsmul_eq_mul]
      simp only [Algebra.smul_def, IntermediateField.algebraMap_apply]
      push_cast
      ring

theorem coe_eval_map_inclusion {K F : IntermediateField k Ω} (h : K ≤ F) (f : Polynomial K) (x : F) :
    ((eval x (f.map (inclusion h).toRingHom) : F) : Ω) = aeval (x : Ω) f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, eval_add, map_add]; push_cast; rw [hp, hq]
  | monomial n c => simp [map_monomial, eval_monomial, aeval_monomial]

end

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

theorem exists_extension_and_unique_derivation_of_isSeparable {K F : IntermediateField k Ω} (h : K ≤ F) (hs : ∀ a ∈ F, IsSeparable K a) :
    (∀ D : Derivation k K Ω, ∃ D' : Derivation k F Ω, ∀ a : K, D' ⟨a, h a.2⟩ = D a) ∧
    (∀ D₁ D₂ : Derivation k F Ω, (∀ a : K, D₁ ⟨a, h a.2⟩ = D₂ ⟨a, h a.2⟩) → D₁ = D₂) := by
  letI : Algebra K F := (inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower k K F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower K F Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.IsSeparable K F := ⟨fun x =>
    IsSeparable.of_algHom _ (IsScalarTower.toAlgHom K F Ω) (hs x x.2)⟩
  haveI : Algebra.FormallyEtale K F := Algebra.FormallyEtale.of_isSeparable K F
  refine ⟨fun D => ?_, fun D₁ D₂ hD => ?_⟩
  · obtain ⟨D', hD'⟩ := exists_derivation_extension_of_formallyEtale (R := k) (S := K) (T := F) (M := Ω) D
    exact ⟨D', fun a => hD' a⟩
  · exact derivation_ext_of_formallyUnramified (R := k) (S := K) (T := F) (M := Ω) D₁ D₂ fun a => hD a

theorem eval_derivationMapCoeff_mem {F : IntermediateField k Ω} (D : Derivation k F Ω) (p : Polynomial F) (x : Ω)
    (E : IntermediateField k Ω) (hx : x ∈ E) (hc : ∀ n, D (p.coeff n) ∈ E) :
    eval x (derivationMapCoeff D p) ∈ E := by
  unfold derivationMapCoeff
  rw [Polynomial.sum_def, eval_finsetSum]
  exact sum_mem fun n _ => by rw [eval_monomial]; exact mul_mem (hc n) (pow_mem hx n)

theorem derivation_mem_of_isSeparable {K F : IntermediateField k Ω} (h : K ≤ F) (D : Derivation k F Ω) (a : F)
    (hsep : IsSeparable K (a : Ω)) (E : IntermediateField k Ω) (hFE : F ≤ E)
    (hc : ∀ b : K, D ⟨b, h b.2⟩ ∈ E) : D a ∈ E := by
  set f := minpoly K (a : Ω)
  set φ : K →+* F := (inclusion h).toRingHom
  set p : Polynomial F := f.map φ
  have hpa : eval a p = 0 := Subtype.ext (by rw [coe_eval_map_inclusion]; simp [f])
  have hevd : ((eval a (derivative p) : F) : Ω) = aeval (a : Ω) (derivative f) := by
    rw [show derivative p = (derivative f).map φ from derivative_map f φ]
    exact coe_eval_map_inclusion h _ a
  have hu : ((eval a (derivative p) : F) : Ω) ≠ 0 := by
    rw [hevd]; exact hsep.aeval_derivative_ne_zero (minpoly.aeval K _)
  have hida := derivation_eval D p a
  rw [hpa, map_zero] at hida
  have e : D a = -eval (a : Ω) (derivationMapCoeff D p) / ((eval a (derivative p) : F) : Ω) := by
    rw [eq_div_iff hu]; linear_combination (-1 : Ω) * hida
  rw [e]
  refine div_mem (neg_mem (eval_derivationMapCoeff_mem D p a E (hFE a.2) fun n => ?_)) (hFE (eval a _).2)
  rw [show p.coeff n = φ (f.coeff n) from coeff_map φ n]
  exact hc _

end

end Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.DerivationValuationBound
