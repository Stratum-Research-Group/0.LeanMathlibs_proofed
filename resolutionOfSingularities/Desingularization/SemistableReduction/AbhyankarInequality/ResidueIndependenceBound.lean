import Desingularization.SemistableReduction.AbhyankarInequality.ResidueLift
open IntermediateField
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.ImmediateExtensions.AbhyankarIndependenceBound

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

open Desingularization.SemistableReduction.ImmediateExtensions.ValuationSubalgebraRanks Polynomial

theorem mem_henselization_of_mem {K : IntermediateField k Ω} {a : Ω} (ha : a ∈ K) : a ∈ Desingularization.henselization w K := by
  refine ⟨?_, fun ε hε => ⟨a, ha, by simpa using hε⟩⟩
  have h : a = algebraMap K Ω ⟨a, ha⟩ := rfl
  rw [h]
  exact isSeparable_algebraMap _

section
variable (hw : IsTrivialOnBase k Ω w) {K : IntermediateField k Ω}

theorem liftsResidually_map_of_ringEquiv {F' : IntermediateField k Ω} {E : IntermediateField k (residueSubfield hw K)} (ψ : F' ≃+* E)
    (hψ : ∀ f : F', residue hw (f : Ω) = (((ψ f : E) : residueSubfield hw K) : ResidueField hw))
    (hle : ∀ f : F', w (f : Ω) ≤ 1) (hF : Polynomial F') :
    LiftsResidually hw K (hF.map (algebraMap F' Ω))
      ((hF.map (ψ : F' →+* E)).map (algebraMap E (residueSubfield hw K))) := by
  intro j
  simp only [Polynomial.coeff_map]
  exact ⟨hle _, hψ _⟩

theorem card_le_of_algebraicIndependentResidues {s : ℕ} (Wb : Fin s → residueSubfield hw K)
    (halg : ∀ y : residueSubfield hw K, IsAlgebraic (adjoin k (Set.range Wb)) y)
    {m : ℕ} (W' : Fin m → Ω) (hW'K : ∀ l, W' l ∈ K) (hW' : Desingularization.AlgebraicIndependentResidues k w W') : m ≤ s := by
  have hW1 : ∀ l, w (W' l) ≤ 1 := fun l => (valuation_eq_one_of_algebraicIndependentResidues hW' l).le
  let T : Fin m → residueSubfield hw K := fun l => ⟨residue hw (W' l), residue_mem_residueSubfield hw (hW'K l) (hW1 l)⟩
  have hT : AlgebraicIndependent k T := by
    rw [algebraicIndependent_iff]
    intro P hP
    by_contra hP0
    have h1 := residue_ne_zero hw (hW' P hP0)
    apply h1
    rw [(residue_aeval hw W' hW1 P).2]
    have e : (fun i => residue hw (W' i)) = fun i => (residueSubfield hw K).val (T i) := rfl
    rw [e, ← DFunLike.congr_fun (MvPolynomial.comp_aeval T (residueSubfield hw K).val) P]
    simp [hP]
  haveI : FaithfulSMul k (residueSubfield hw K) :=
    (faithfulSMul_iff_algebraMap_injective k _).2 (algebraMap k _).injective
  obtain ⟨f, hf, hfi⟩ := exists_algebraicIndependent_of_isAlgebraic_adjoin (Set.range Wb) T hT
    (fun i => isAlgebraic_adjoin_iff.1 (halg (T i)))
  choose g hg using hf
  have hginj : Function.Injective g := fun i j hij =>
    hfi.injective (by rw [← hg i, ← hg j, hij])
  simpa using Fintype.card_le_of_injective g hginj

end

end Desingularization.SemistableReduction.ImmediateExtensions.AbhyankarIndependenceBound
