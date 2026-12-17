import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussExtensionAtlas
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ChartStandardPresentationProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ChartRefinementMonomial
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.AdjoinedChartRings
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

def ringEquivOfMemIff {S T : Type*} [SetLike S Ω] [SubringClass S Ω] [SetLike T Ω] [SubringClass T Ω] (P : S) (Q : T)
    (h : ∀ x, x ∈ P ↔ x ∈ Q) : P ≃+* Q where
  toFun x := ⟨x, (h x).1 x.2⟩
  invFun x := ⟨x, (h x).2 x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem isIntegrallyClosed_ring_of_isIntegral_mem {K : IntermediateField k Ω} (C : ValuationChart w K)
    (hN : ∀ f ∈ K, IsIntegral C.R f → f ∈ C.R) : IsIntegrallyClosed C.R := by
  have hle : C.R ≤ K.toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) := fun f hf => C.mem_field_of_mem_ring hf
  letI : Algebra C.R K := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  haveI : FaithfulSMul C.R K :=
    (faithfulSMul_iff_algebraMap_injective C.R K).2 (Subalgebra.inclusion_injective hle)
  haveI : IsFractionRing C.R K := IsFractionRing.of_field C.R K fun z => by
    obtain ⟨g, hg, h, hh, -, hz⟩ := C.exists_eq_div z.2
    refine ⟨⟨g, hg⟩, ⟨h, hh⟩, Subtype.ext ?_⟩
    rw [hz]; rfl
  refine (isIntegrallyClosed_iff K).2 fun {x} hx => ?_
  let φ : K →ₐ[C.R] Ω := { K.val.toRingHom with commutes' := fun _ => rfl }
  exact ⟨⟨x, hN x x.2 (hx.map φ)⟩, rfl⟩

theorem eq_zero_of_eval₂_eq_zero_of_isGaussTuple {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} (hG : IsGaussTuple w K.val a 1)
    (p : MvPolynomial (Fin N) K) (hp : MvPolynomial.eval₂ (K.val : K →+* Ω) a p = 0) : p = 0 := by
  ext d
  have h := hG.2 p d
  simp only [hp, map_zero, Pi.one_apply, one_pow, Finset.prod_const_one, mul_one, nonpos_iff_eq_zero,
    Valuation.zero_iff] at h
  simpa using h

theorem algebraicIndependent_of_isGaussTuple {K : IntermediateField k Ω} (C : ValuationChart w K) {N : ℕ} {a : Fin N → Ω}
    (hG : IsGaussTuple w K.val a 1) : AlgebraicIndependent C.R a := by
  let ι : C.R →+* K :=
    { toFun := fun f => ⟨f, C.mem_field_of_mem_ring f.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hι : Function.Injective ι := fun x y h => Subtype.ext (congrArg (fun z : K => (z : Ω)) h)
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
  intro p hp
  have h2 := eq_zero_of_eval₂_eq_zero_of_isGaussTuple hG (p.map ι) (by
    rw [MvPolynomial.eval₂_map]; rw [MvPolynomial.aeval_def] at hp; exact hp)
  ext d
  have := congrArg (MvPolynomial.coeff d) h2
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero_apply] at this
  simpa using hι (this.trans (map_zero _).symm)

theorem mem_adjoin_range_iff_mem_sup_adjoin (R : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω) {N : ℕ} (a : Fin N → Ω) (x : Ω) :
    x ∈ Algebra.adjoin R (Set.range a) ↔ x ∈ R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (Set.range a) := by
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact (le_sup_right : _ ≤ R ⊔ _) (Algebra.subset_adjoin hx)
    | algebraMap r => exact (le_sup_left : R ≤ _) r.2
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  · intro hx
    refine (sup_le (fun y hy => ?_) ?_ : R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (Set.range a) ≤
      (Algebra.adjoin R (Set.range a)).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w)) hx
    · exact Subalgebra.algebraMap_mem _ (⟨y, hy⟩ : R)
    · refine Algebra.adjoin_le fun y hy => ?_
      rw [SetLike.mem_coe, Subalgebra.mem_restrictScalars]
      exact Algebra.subset_adjoin (R := R) hy

theorem isIntegrallyClosed_sup_adjoin_of_isGaussTuple {K : IntermediateField k Ω} (C : ValuationChart w K)
    (hN : ∀ f ∈ K, IsIntegral C.R f → f ∈ C.R) {N : ℕ} {a : Fin N → Ω} (hG : IsGaussTuple w K.val a 1) :
    IsIntegrallyClosed (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (Set.range a) : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω) := by
  haveI := isIntegrallyClosed_ring_of_isIntegral_mem C hN
  have hmv : ∀ e : ℕ, IsIntegrallyClosed (MvPolynomial (Fin e) C.R) := by
    intro e
    induction e with
    | zero => exact IsIntegrallyClosed.of_equiv (MvPolynomial.isEmptyAlgEquiv C.R (Fin 0)).symm.toRingEquiv
    | succ e ih => haveI := ih; exact IsIntegrallyClosed.of_equiv (MvPolynomial.finSuccEquiv C.R e).symm.toRingEquiv
  haveI := hmv N
  haveI : IsIntegrallyClosed (Algebra.adjoin C.R (Set.range a)) :=
    IsIntegrallyClosed.of_equiv (algebraicIndependent_of_isGaussTuple C hG).aevalEquiv.toRingEquiv
  exact IsIntegrallyClosed.of_equiv (ringEquivOfMemIff _ _ (mem_adjoin_range_iff_mem_sup_adjoin C.R a))

theorem centerSubalgebra_isIntegrallyClosed (P : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω) [IsIntegrallyClosed P] :
    IsIntegrallyClosed (localizationAtCenterSubalgebra w P) := by
  letI : Algebra P (localizationAtCenterSubalgebra w P) := (Subalgebra.inclusion (le_centerSubalgebra P)).toRingHom.toAlgebra
  let M : Submonoid P :=
    { carrier := {h | w (h : Ω) = 1}
      mul_mem' := fun {x y} hx hy => by simp only [Set.mem_ofPred_eq, Subalgebra.coe_mul, map_mul] at *; rw [hx, hy, one_mul]
      one_mem' := by simp }
  have hM : M ≤ nonZeroDivisors P := fun h hh => mem_nonZeroDivisors_of_ne_zero (by
    rintro rfl; simp [M] at hh)
  haveI : IsLocalization M (localizationAtCenterSubalgebra w P) := by
    rw [isLocalization_iff]
    refine ⟨fun y => ?_, fun z => ?_, @fun x y hxy => ⟨1, ?_⟩⟩
    · have hy : w ((y : P) : Ω) = 1 := y.2
      have h0 : ((y : P) : Ω) ≠ 0 := by intro h; rw [h, map_zero] at hy; exact zero_ne_one hy
      refine isUnit_iff_exists_inv.2 ⟨⟨((y : P) : Ω)⁻¹, 1, P.one_mem, (y : P), (y : P).2, hy, by simp⟩, ?_⟩
      exact Subtype.ext (mul_inv_cancel₀ h0)
    · obtain ⟨g, hg, h, hh, h1, hz⟩ := mem_centerSubalgebra.1 z.2
      have h0 : h ≠ 0 := by intro h'; rw [h', map_zero] at h1; exact zero_ne_one h1
      refine ⟨(⟨g, hg⟩, ⟨⟨h, hh⟩, h1⟩), Subtype.ext ?_⟩
      change (z : Ω) * h = g
      rw [hz, div_mul_cancel₀ _ h0]
    · have : (x : Ω) = y := congrArg (fun t : localizationAtCenterSubalgebra w P => (t : Ω)) hxy
      rw [Subtype.ext this]
  exact isIntegrallyClosed_of_isLocalization (localizationAtCenterSubalgebra w P) M hM

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.AdjoinedChartRings
