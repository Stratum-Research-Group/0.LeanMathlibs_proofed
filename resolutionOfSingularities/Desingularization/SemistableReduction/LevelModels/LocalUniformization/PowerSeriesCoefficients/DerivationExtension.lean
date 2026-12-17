import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.PowerSeriesRelation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.WallDescentConditions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodOfHorizontalPoint
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodnessDescendsFromGenericTranslate
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

section
variable (i : K →ₐ[k] K') (μ : K') (R₀ : Subalgebra vk.integer K)

def polynomialEvalAlgHom : Polynomial R₀ →ₐ[vk.integer] K' :=
  { Polynomial.eval₂RingHom ((i : K →+* K').comp (algebraMap R₀ K)) μ with
    commutes' := fun c => by
      show Polynomial.eval₂ _ μ (algebraMap vk.integer (Polynomial R₀) c) = _
      rw [Polynomial.algebraMap_apply, Polynomial.eval₂_C]
      exact i.commutes (c : k) }

theorem polynomialEvalAlgHom_apply (p : Polynomial R₀) :
    polynomialEvalAlgHom i μ R₀ p = Polynomial.eval₂ ((i : K →+* K').comp (algebraMap R₀ K)) μ p := rfl

theorem polynomialEvalAlgHom_C (a : R₀) : polynomialEvalAlgHom i μ R₀ (Polynomial.C a) = i (a : K) := by
  rw [polynomialEvalAlgHom_apply, Polynomial.eval₂_C]; rfl

theorem polynomialEvalAlgHom_X : polynomialEvalAlgHom i μ R₀ Polynomial.X = μ := by
  rw [polynomialEvalAlgHom_apply, Polynomial.eval₂_X]

variable {i μ}

theorem polynomialEvalAlgHom_injective (ht : Transcendental i.fieldRange μ) : Function.Injective (polynomialEvalAlgHom i μ R₀) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  let j : R₀ →+* i.fieldRange := ((i : K →+* K').comp (algebraMap R₀ K)).codRestrict i.fieldRange
    (fun a => AlgHom.mem_fieldRange.2 ⟨(a : K), rfl⟩)
  have hj : Function.Injective j := fun a b hab => by
    have h1 : i (a : K) = i (b : K) := congrArg Subtype.val hab
    exact Subtype.ext (i.toRingHom.injective h1)
  have h1 : Polynomial.aeval μ (p.map j) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hp
  have h2 := (transcendental_iff.1 ht) _ h1
  exact Polynomial.map_injective j hj (by rw [h2, Polynomial.map_zero])

theorem polynomialEvalAlgHom_mem {R' : Subalgebra vk.integer K'} (hle : ∀ a ∈ R₀, i a ∈ R') (hμ : μ ∈ R') (p : Polynomial R₀) :
    polynomialEvalAlgHom i μ R₀ p ∈ R' := by
  rw [polynomialEvalAlgHom_apply, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  exact R'.sum_mem fun n _ => R'.mul_mem (hle _ (p.coeff n).2) (R'.pow_mem hμ n)

def inclusionAlgHom {R' : Subalgebra vk.integer K'} (hle : ∀ a ∈ R₀, i a ∈ R') : R₀ →ₐ[vk.integer] R' where
  toFun a := ⟨i (a : K), hle a a.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)
  commutes' c := Subtype.ext (i.commutes (c : k))

def dualNumberFstRingHom (L : Type u) [Field L] : DualNumbers L →+* L where
  toFun := DualNumbers.fst
  map_one' := rfl
  map_mul' := DualNumbers.fst_mul
  map_zero' := rfl
  map_add' := DualNumbers.fst_add

theorem exists_isDerivationAlong_extension_of_transcendental (ht : Transcendental i.fieldRange μ) {R' : Subalgebra vk.integer K'} (hle : ∀ a ∈ R₀, i a ∈ R') (hμ : μ ∈ R')
    (hloc : ∀ x ∈ R', ∃ p q : Polynomial R₀, IsUnitIn R' (polynomialEvalAlgHom i μ R₀ q) ∧ x = polynomialEvalAlgHom i μ R₀ p / polynomialEvalAlgHom i μ R₀ q)
    {L : Type u} [Field L] [Algebra vk.integer L] (res' : R' →ₐ[vk.integer] L) (hresU : ∀ x : R', IsUnitIn R' (x : K') → res' x ≠ 0)
    (δ : R₀ → L) (hδ : IsDerivationAlong (res'.comp (inclusionAlgHom R₀ hle)) δ) (cc : L) :
    ∃ Δ : R' → L, IsDerivationAlong res' Δ ∧ (∀ a : R₀, Δ (inclusionAlgHom R₀ hle a) = δ a) ∧ Δ ⟨μ, hμ⟩ = cc := by
  classical
  have hBR : (polynomialEvalAlgHom i μ R₀).range ≤ R' := by
    rintro _ ⟨p, rfl⟩; exact polynomialEvalAlgHom_mem R₀ hle hμ p
  have hl : IsLocalizationOf (polynomialEvalAlgHom i μ R₀).range R' := ⟨hBR, fun x hx => by
    obtain ⟨p, q, hu, he⟩ := hloc x hx
    exact ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, hu, he⟩⟩
  let e : Polynomial R₀ ≃ₐ[vk.integer] (polynomialEvalAlgHom i μ R₀).range := AlgEquiv.ofInjective (polynomialEvalAlgHom i μ R₀) (polynomialEvalAlgHom_injective R₀ ht)
  have he : ∀ p, ((e p : (polynomialEvalAlgHom i μ R₀).range) : K') = polynomialEvalAlgHom i μ R₀ p := fun p => AlgEquiv.ofInjective_apply _ _ p
  let Φ : (polynomialEvalAlgHom i μ R₀).range →ₐ[vk.integer] L := res'.comp (Subalgebra.inclusion hBR)
  obtain ⟨Ψ, hrep, hext⟩ := exists_extension_to_localization_with_derivations hl Φ (fun b hb => hresU _ hb)
  have hΨ : Ψ = res' := by
    apply AlgHom.ext
    intro x
    obtain ⟨a, ha, b, hb, hbu, hab⟩ := hl.2 x x.2
    rw [hrep x ⟨a, ha⟩ ⟨b, hb⟩ hbu hab]
    have h1 : x * Subalgebra.inclusion hBR ⟨b, hb⟩ = Subalgebra.inclusion hBR ⟨a, ha⟩ := by
      apply Subtype.ext
      show (x : K') * b = a
      rw [hab, div_mul_cancel₀ _ hbu.2.1]
    have h2 := congrArg res' h1
    rw [map_mul] at h2
    exact (eq_div_of_mul_eq (hresU _ hbu) h2).symm
  have hInclAdd (a b : R₀) : inclusionAlgHom R₀ hle (a + b) =
      inclusionAlgHom R₀ hle a + inclusionAlgHom R₀ hle b :=
    (inclusionAlgHom R₀ hle).toRingHom.map_add a b
  let hδR : R₀ →+* DualNumbers L :=
    { toFun := fun a => DualNumbers.mk (res' (inclusionAlgHom R₀ hle a)) (δ a)
      map_one' := DualNumbers.ext_fst_snd (by rw [DualNumbers.fst_mk, map_one, map_one]; rfl) (by rw [DualNumbers.snd_mk, hδ.map_one]; rfl)
      map_mul' := fun a b => DualNumbers.ext_fst_snd (by simp only [DualNumbers.fst_mk, DualNumbers.fst_mul, map_mul])
        (by simp only [DualNumbers.snd_mk, DualNumbers.snd_mul, DualNumbers.fst_mk, hδ.leib]; rfl)
      map_zero' := DualNumbers.ext_fst_snd (by rw [DualNumbers.fst_mk, map_zero, map_zero]; rfl) (by rw [DualNumbers.snd_mk, hδ.map_zero]; rfl)
      map_add' := fun a b => DualNumbers.ext_fst_snd (by
        simp only [DualNumbers.fst_mk, DualNumbers.fst_add, hInclAdd]
        exact res'.toRingHom.map_add _ _)
        (by simp only [DualNumbers.snd_mk, DualNumbers.snd_add, hδ.add]) }
  let H : Polynomial R₀ →+* DualNumbers L := Polynomial.eval₂RingHom hδR (DualNumbers.mk (res' ⟨μ, hμ⟩) cc)
  have hHC : ∀ a, H (Polynomial.C a) = DualNumbers.mk (res' (inclusionAlgHom R₀ hle a)) (δ a) := fun a => Polynomial.eval₂_C _ _
  have hHX : H Polynomial.X = DualNumbers.mk (res' ⟨μ, hμ⟩) cc := Polynomial.eval₂_X _ _
  have hfst : ∀ p, DualNumbers.fst (H p) = res' ⟨polynomialEvalAlgHom i μ R₀ p, polynomialEvalAlgHom_mem R₀ hle hμ p⟩ := by
    have h1 := Polynomial.ringHom_ext (f := (dualNumberFstRingHom L).comp H)
      (g := (res' : R' →+* L).comp (((polynomialEvalAlgHom i μ R₀ : Polynomial R₀ →ₐ[vk.integer] K') : Polynomial R₀ →+* K').codRestrict R'
        (fun p => polynomialEvalAlgHom_mem R₀ hle hμ p)))
      (fun a => by
        show DualNumbers.fst (H (Polynomial.C a)) = res' ⟨polynomialEvalAlgHom i μ R₀ (Polynomial.C a), _⟩
        rw [hHC, DualNumbers.fst_mk]
        exact congrArg res' (Subtype.ext (polynomialEvalAlgHom_C i μ R₀ a).symm))
      (by
        show DualNumbers.fst (H Polynomial.X) = res' ⟨polynomialEvalAlgHom i μ R₀ Polynomial.X, _⟩
        rw [hHX, DualNumbers.fst_mk]
        exact congrArg res' (Subtype.ext (polynomialEvalAlgHom_X i μ R₀).symm))
    exact fun p => congrArg (fun f => f p) h1
  have hfstB : ∀ b : (polynomialEvalAlgHom i μ R₀).range, DualNumbers.fst (H (e.symm b)) = Φ b := fun b => by
    rw [hfst]
    refine congrArg res' (Subtype.ext ?_)
    show polynomialEvalAlgHom i μ R₀ (e.symm b) = (b : K')
    rw [← he, AlgEquiv.apply_symm_apply]
  have hPB : IsDerivationAlong Φ (fun b => DualNumbers.snd (H (e.symm b))) := by
    refine ⟨fun a b => ?_, fun a b => ?_, fun c => ?_⟩
    · have hAdd : e.symm (a + b) = e.symm a + e.symm b := e.symm.toRingEquiv.map_add a b
      rw [hAdd, RingHom.map_add, DualNumbers.snd_add]
    · simp only [map_mul, DualNumbers.snd_mul, hfstB]
    · show DualNumbers.snd (H (e.symm (algebraMap vk.integer _ c))) = 0
      rw [AlgEquiv.commutes, Polynomial.algebraMap_apply, hHC, DualNumbers.snd_mk]
      exact hδ.const c
  obtain ⟨Δ, hΔ, hΔi⟩ := hext _ hPB
  refine ⟨Δ, hΨ ▸ hΔ, fun a => ?_, ?_⟩
  · have h1 : inclusionAlgHom R₀ hle a = Subalgebra.inclusion hBR (e (Polynomial.C a)) :=
      Subtype.ext (by show i (a : K) = ((e (Polynomial.C a) : (polynomialEvalAlgHom i μ R₀).range) : K'); rw [he, polynomialEvalAlgHom_C])
    rw [h1, hΔi, AlgEquiv.symm_apply_apply, hHC, DualNumbers.snd_mk]
  · have h1 : (⟨μ, hμ⟩ : R') = Subalgebra.inclusion hBR (e Polynomial.X) :=
      Subtype.ext (by show μ = ((e Polynomial.X : (polynomialEvalAlgHom i μ R₀).range) : K'); rw [he, polynomialEvalAlgHom_X])
    rw [h1, hΔi, AlgEquiv.symm_apply_apply, hHX, DualNumbers.snd_mk]
end

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodOfHorizontalPoint
