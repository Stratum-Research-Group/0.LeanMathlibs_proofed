import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PthRootSeries.SeparatingBasisExtension
import Desingularization.SemistableReduction.PthRootSeries.RadicialFiberPredicates
universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.UniversalPolydiscs

namespace SeparatingTranscendenceBasis

section
variable {k : Type u} [Field k] {L : Type u} [Field L] [Algebra k L]

theorem algebraicIndependent_bot {σ : Type} (y : σ → L) (h : AlgebraicIndependent k y) :
    AlgebraicIndependent (⊥ : IntermediateField k L) y := by
  rw [AlgebraicIndependent]
  intro p₁ p₂ hp
  let e : (⊥ : IntermediateField k L) →+* k := (IntermediateField.botEquiv k L).toRingHom
  have key : ∀ q : MvPolynomial σ (⊥ : IntermediateField k L),
      MvPolynomial.aeval y q = MvPolynomial.aeval y (MvPolynomial.map e q) := by
    intro q
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    congr 1
    ext c
    simp only [RingHom.coe_comp, Function.comp_apply]
    obtain ⟨c', hc'⟩ := IntermediateField.mem_bot.1 c.2
    have : c = algebraMap k _ c' := Subtype.ext hc'.symm
    rw [this]
    simp [e]
  rw [key, key] at hp
  have h2 := h hp
  have hinj : Function.Injective (MvPolynomial.map (σ := σ) e) :=
    MvPolynomial.map_injective _ (IntermediateField.botEquiv k L).injective
  exact hinj h2

theorem isSeparable_of_le {B : IntermediateField k L} (F : IntermediateField k L)
    (F' : IntermediateField B L) (hle : F ≤ F'.restrictScalars k) {g : L} (h : IsSeparable F g) :
    IsSeparable F' g := by
  letI : Algebra F F' := RingHom.toAlgebra
    { toFun := fun x => ⟨x.1, (IntermediateField.mem_restrictScalars k).1 (hle x.2)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  haveI : IsScalarTower F F' L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact IsSeparable.tower_top F' h

theorem algebraicIndependent_adjoin_of_sum_elim {ι ι' : Type} (b : ι → L) (y : ι' → L)
    (h : AlgebraicIndependent k (Sum.elim b y)) :
    AlgebraicIndependent (IntermediateField.adjoin k (Set.range b)) y := by
  have h2 : AlgebraicIndependent k (Sum.elim y b) := by
    have := h.comp (Equiv.sumComm ι' ι) (Equiv.injective _)
    convert this using 1
    funext z; cases z <;> rfl
  have h3 := (AlgebraicIndependent.sumElim_iff.1 h2).2
  set F := IntermediateField.adjoin k (Set.range b)
  set R := Algebra.adjoin k (Set.range b)
  have hle : R ≤ F.toSubalgebra := IntermediateField.algebra_adjoin_le_adjoin k _
  letI : Algebra R F := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  haveI : IsScalarTower R F L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.IsAlgebraic R F := by
    refine ⟨fun y => ?_⟩
    obtain ⟨r, hr, s, hs, hrs⟩ := IntermediateField.mem_adjoin_iff_div.1 y.2
    by_cases hs0 : s = 0
    · have : y = 0 := by ext; rw [hrs, hs0, div_zero]; rfl
      rw [this]; exact isAlgebraic_zero
    · refine ⟨Polynomial.C (⟨s, hs⟩ : R) * Polynomial.X - Polynomial.C ⟨r, hr⟩, ?_, ?_⟩
      · intro h0
        have := congrArg (fun q => Polynomial.coeff q 1) h0
        simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
          Polynomial.coeff_zero] at this
        simp at this
        exact hs0 (by simpa using congrArg Subtype.val this)
      · rw [map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_C]
        ext
        show s * (y : L) - r = 0
        rw [hrs, mul_div_cancel₀ _ hs0, sub_self]
  exact h3.extendScalars F

end
end SeparatingTranscendenceBasis

open Desingularization.SemistableReduction.ArtinSchreierDiscs.SeparatingTranscendenceBasis in
theorem existsSeparatingBasisOfIntermediate_of_perfectBaseField {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p] :
    ExistsSeparatingBasisOfIntermediate k p := by
  intro K _ _ n j a t M hb ht hK hpow
  classical
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  refine ⟨essFiniteType_of_pow_mem ht M a hpow, ?_⟩
  have hj0 : min j n ≤ n := min_le_right _ _
  have hb0 : ∀ m : Fin (min j n), t (Fin.castLE hj0 m) ∈ M := fun m =>
    hb ⟨Fin.castLE hj0 m, lt_of_lt_of_le m.2 (min_le_left _ _)⟩
  obtain ⟨x, hx, hxt⟩ := exists_separatingBasis_extending (p := p) hj0 ht M a hpow hb0
  set b : Desingularization.NonarchimedeanAnalysis.FinBelow n j → M := fun m => ⟨t m.1, hb m⟩ with hbdef
  set y : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → M := fun m => x m.1 with hydef
  refine ⟨y, ?_⟩
  have hbx : ∀ m : Desingularization.NonarchimedeanAnalysis.FinBelow n j, b m = x m.1 := by
    intro m
    have hm : (m.1 : ℕ) < min j n := lt_min m.2 m.1.2
    have h1 := hxt ⟨m.1, hm⟩
    have h2 : Fin.castLE hj0 ⟨(m.1 : ℕ), hm⟩ = m.1 := Fin.ext rfl
    rw [h2] at h1
    exact Subtype.ext h1.symm
  let f : Desingularization.NonarchimedeanAnalysis.FinBelow n j ⊕ Desingularization.NonarchimedeanAnalysis.FrameIndex n j → Fin n := Sum.elim Subtype.val Subtype.val
  have hfun : Sum.elim b y = x ∘ f := by
    funext z; cases z with
    | inl m => exact hbx m
    | inr m => rfl
  have hinj : Function.Injective f := by
    rintro (m | m) (m' | m') h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exfalso; have h1 := m.2; have h2 := m'.2; simp only [f, Sum.elim_inl, Sum.elim_inr] at h; omega
    · exfalso; have h1 := m.2; have h2 := m'.2; simp only [f, Sum.elim_inl, Sum.elim_inr] at h; omega
    · exact congrArg Sum.inr (Subtype.ext h)
  have hsurj : Function.Surjective f := by
    intro i
    by_cases hi : (i : ℕ) < j
    · exact ⟨Sum.inl ⟨i, hi⟩, rfl⟩
    · exact ⟨Sum.inr ⟨i, not_lt.1 hi⟩, rfl⟩
  have hrange : Set.range (Sum.elim b y) = Set.range x := by
    rw [hfun, Set.range_comp, hsurj.range_eq, Set.image_univ]
  have hind : AlgebraicIndependent k (Sum.elim b y) := by
    rw [hfun]; exact hx.1.comp f hinj
  constructor
  · refine ⟨algebraicIndependent_bot _ hind, fun g => ?_⟩
    refine isSeparable_of_le (IntermediateField.adjoin k (Set.range x)) _ ?_ (hx.2 g)
    rw [IntermediateField.adjoin_le_iff]
    intro z hz
    rw [← hrange] at hz
    exact (IntermediateField.mem_restrictScalars k).2 (IntermediateField.subset_adjoin _ _ hz)
  · refine ⟨algebraicIndependent_adjoin_of_sum_elim b y hind, fun g => ?_⟩
    refine isSeparable_of_le (IntermediateField.adjoin k (Set.range x)) _ ?_ (hx.2 g)
    rw [IntermediateField.adjoin_le_iff]
    intro z hz
    rw [← hrange] at hz
    obtain ⟨w, rfl⟩ := hz
    refine (IntermediateField.mem_restrictScalars k).2 ?_
    cases w with
    | inl m =>
      exact IntermediateField.algebraMap_mem _
        (⟨b m, IntermediateField.subset_adjoin k _ ⟨m, rfl⟩⟩ : IntermediateField.adjoin k (Set.range b))
    | inr m => exact IntermediateField.subset_adjoin _ _ ⟨m, rfl⟩

end Desingularization.SemistableReduction.ArtinSchreierDiscs
