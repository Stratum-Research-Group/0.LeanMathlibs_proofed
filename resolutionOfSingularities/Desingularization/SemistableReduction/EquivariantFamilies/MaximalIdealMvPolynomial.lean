import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.StableCharts.HenselianIdentityPrinciple
import Desingularization.HenselianFunctions.HenselianFunctionAxioms
import Desingularization.HenselianFunctions.OverconvergentEvaluation
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions.HenselianExtensionFunction
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.HenselianFunctions.HenselLemma Desingularization.SemistableReduction.FormalFlows.HenselEtaleLift Desingularization.HenselianFunctions.Overconvergence

variable {L : Type u} [Field L] (v : Valuation L ℝ≥0)

theorem integerMaximalIdeal_isPrime : (Desingularization.HenselianFunctions.HenselLemma.integerMaximalIdeal v).IsPrime := by
  refine ⟨fun ht => ?_, fun {x y} hxy => ?_⟩
  · have : (1 : v.integer) ∈ Desingularization.HenselianFunctions.HenselLemma.integerMaximalIdeal v := ht ▸ Submodule.mem_top
    have : v ((1 : v.integer) : L) < 1 := this
    simp at this
  · by_contra hn
    have hx : v (x : L) = 1 := le_antisymm x.2 (not_lt.1 fun h => hn (Or.inl h))
    have hy : v (y : L) = 1 := le_antisymm y.2 (not_lt.1 fun h => hn (Or.inr h))
    have : v ((x * y : v.integer) : L) < 1 := hxy
    simp [hx, hy] at this

theorem maximalIdealMvPolynomial_eq_ker (e : ℕ) :
    Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer e = RingHom.ker (MvPolynomial.map (Ideal.Quotient.mk (Desingularization.HenselianFunctions.HenselLemma.integerMaximalIdeal v)) :
      MvPolynomial (Fin e) v.integer →+* MvPolynomial (Fin e) (v.integer ⧸ Desingularization.HenselianFunctions.HenselLemma.integerMaximalIdeal v)) := by
  apply le_antisymm
  · refine Ideal.span_le.2 ?_
    rintro _ ⟨r, hr, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_C, Ideal.Quotient.eq_zero_iff_mem.2 hr, map_zero]
  · intro p hp
    rw [RingHom.mem_ker] at hp
    refine Desingularization.HenselianFunctions.Overconvergence.mem_maximalIdealMvPolynomial_of_coeff v _ p fun d => ?_
    have := congrArg (coeff d) hp
    rw [coeff_map, MvPolynomial.coeff_zero_apply, Ideal.Quotient.eq_zero_iff_mem] at this
    exact this

theorem maximalIdealMvPolynomial_isPrime (e : ℕ) : (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer e).IsPrime := by
  have := integerMaximalIdeal_isPrime v
  rw [maximalIdealMvPolynomial_eq_ker]
  exact RingHom.ker_isPrime _

theorem isIntegrallyClosed_mvPolynomial_fin (R : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] :
    ∀ n : ℕ, IsIntegrallyClosed (MvPolynomial (Fin n) R)
  | 0 => IsIntegrallyClosed.of_equiv (MvPolynomial.isEmptyRingEquiv R (Fin 0)).symm
  | n + 1 => by
    haveI := isIntegrallyClosed_mvPolynomial_fin R n
    exact IsIntegrallyClosed.of_equiv (MvPolynomial.finSuccEquiv R n).toRingEquiv.symm

variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]

theorem isHenselianFunction_ext_of_injective (hB : Desingularization.HenselianFunctions.HenselianFunctionClosureProperties.{u}) {e : ℕ} (f g : (MvPolynomial (Fin e) v.integer →+* F) → F)
    (hf : Desingularization.HenselianFunctions.IsHenselianFunction (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer e) f) (hg : Desingularization.HenselianFunctions.IsHenselianFunction (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer e) g)
    (π₀ : MvPolynomial (Fin e) v.integer →+* F) (hπ₀ : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer e) π₀)
    (hinj : Function.Injective π₀) (h0 : f π₀ = g π₀) :
    ∀ π, Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer e) π → f π = g π := by
  intro π hπ
  have hR := hB.2.1 (MvPolynomial (Fin e) v.integer) F (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer e)
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  have hd : Desingularization.HenselianFunctions.IsHenselianFunction (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer e) (fun π => f π + -g π) :=
    ⟨_, (hR.2.1 _ _ _ _ ha (hR.2.1 _ _ _ _ hb hb).2.2).1⟩
  haveI := isIntegrallyClosed_mvPolynomial_fin v.integer e
  have := henselianFunctionIdentityPrinciple_of_closureProperties hB (MvPolynomial (Fin e) v.integer) F (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer e) inferInstance
    inferInstance (maximalIdealMvPolynomial_isPrime v e) _ hd π₀ hπ₀ hinj (by rw [h0, add_neg_cancel]) π hπ
  exact (add_neg_eq_zero.1 this)

end Desingularization.SemistableReduction.EquivariantActions.HenselianExtensionFunction
