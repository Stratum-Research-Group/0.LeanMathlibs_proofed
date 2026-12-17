import Desingularization.SemistableReduction.ImmediateRadicialExtensions.DerivationValuationBound
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.BoundedDerivations
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.ImmediateExtensions

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

def restrictDerivation {A B : IntermediateField k Ω} (h : A ≤ B) (D : Derivation k B Ω) : Derivation k A Ω where
  toLinearMap := D.toLinearMap.comp (inclusion h).toLinearMap
  map_one_eq_zero' := by simp
  leibniz' a b := by
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply, map_mul]
    show D (_ * _) = _
    rw [D.leibniz]
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply]
    rfl

@[simp] theorem restrictDerivation_apply {A B : IntermediateField k Ω} (h : A ≤ B) (D : Derivation k B Ω) (a : A) :
    restrictDerivation h D a = D ⟨a, h a.2⟩ := rfl

theorem isIntegral_of_mem_sup_adjoin {F : IntermediateField k Ω} {G : Set Ω} (hG : ∀ g ∈ G, IsIntegral F g) :
    ∀ a ∈ F ⊔ adjoin k G, IsIntegral F a := by
  intro a ha
  have hle : F ⊔ adjoin k G ≤ (algebraicClosure F Ω).restrictScalars k := by
    refine sup_le (fun x hx => ?_) (adjoin_le_iff.2 fun x hx => ?_)
    · exact (mem_algebraicClosure_iff').2 (isIntegral_algebraMap (x := (⟨x, hx⟩ : F)))
    · exact (mem_algebraicClosure_iff').2 (hG x hx)
  exact (mem_algebraicClosure_iff').1 (hle ha)

theorem exists_derivation_bound_on_sup_adjoin [IsAlgClosed Ω] (hIsoUp : ConjugateIsometricHenselianAndGoesUp k Ω w) {F N : IntermediateField k Ω}
    (hF : IsConjugateIsometric w F) (hFN : F ≤ N) (D : Derivation k N Ω) (C : ℝ≥0)
    (hC : ∀ a (ha : a ∈ F), w (D ⟨a, hFN ha⟩) ≤ C * w a) (G : Finset Ω)
    (hGs : ∀ g ∈ G, IsSeparable F g) (hGN : ∀ g ∈ G, g ∈ N) :
    ∃ C' : ℝ≥0, ∀ a (ha : a ∈ F ⊔ adjoin k (G : Set Ω)) (haN : a ∈ N), w (D ⟨a, haN⟩) ≤ C' * w a := by
  classical
  induction G using Finset.induction_on with
  | empty =>
    refine ⟨C, fun a ha haN => ?_⟩
    have : a ∈ F := by simpa using ha
    exact hC a this
  | insert g G hg ih =>
    obtain ⟨C1, hC1⟩ := ih (fun x hx => hGs x (Finset.mem_insert_of_mem hx))
      (fun x hx => hGN x (Finset.mem_insert_of_mem hx))
    set F' := F ⊔ adjoin k (G : Set Ω)
    have hF'N : F' ≤ N := sup_le hFN (adjoin_le_iff.2 fun x hx => hGN x (Finset.mem_insert_of_mem hx))
    have hF'int : ∀ a ∈ F', IsIntegral F a :=
      isIntegral_of_mem_sup_adjoin fun x hx => (hGs x (Finset.mem_insert_of_mem hx)).isIntegral
    have hF' : IsConjugateIsometric w F' := (hIsoUp F hF).2 F' le_sup_left hF'int
    have hgs : IsSeparable F' g :=
      Desingularization.SemistableReduction.ImmediateExtensions.TypeFourPoint.isSeparable_mono le_sup_left (hGs g (Finset.mem_insert_self g G))
    obtain ⟨C2, hC2⟩ := exists_valuation_derivation_le_sup_adjoin hF' hgs hF'N (hGN g (Finset.mem_insert_self g G)) D C1
      (fun a ha => hC1 a ha (hF'N ha))
    refine ⟨C2, fun a ha haN => hC2 a ?_ haN⟩
    have hle : F ⊔ adjoin k ((insert g G : Finset Ω) : Set Ω) ≤ F' ⊔ k⟮g⟯ := by
      refine sup_le (le_sup_left.trans le_sup_left) (adjoin_le_iff.2 fun x hx => ?_)
      rw [Finset.coe_insert, Set.mem_insert_iff] at hx
      rcases hx with rfl | hx
      · exact (le_sup_right : k⟮x⟯ ≤ F' ⊔ k⟮x⟯) (mem_adjoin_simple_self k x)
      · exact (le_sup_left : F' ≤ F' ⊔ k⟮g⟯) ((le_sup_right : adjoin k (G : Set Ω) ≤ F')
          (subset_adjoin k _ hx))
    exact hle ha

theorem derivation_map_inv {L : IntermediateField k Ω} (D : Derivation k L Ω) (x : L) (hx : x ≠ 0) :
    D x⁻¹ = -(((x : Ω))⁻¹ * (x : Ω)⁻¹) * D x := by
  have h := D.leibniz x x⁻¹
  rw [mul_inv_cancel₀ hx, D.map_one_eq_zero, Algebra.smul_def, Algebra.smul_def] at h
  simp only [IntermediateField.algebraMap_apply, IntermediateField.coe_inv] at h
  have hx' : (x : Ω) ≠ 0 := by exact_mod_cast hx
  have : D x⁻¹ = (x : Ω)⁻¹ * ((x : Ω) * D x⁻¹) := by field_simp
  rw [this, show (x : Ω) * D x⁻¹ = -((x : Ω)⁻¹ * D x) by linear_combination -h]
  ring

theorem derivation_eq_on_adjoin_of_eq_on {L : IntermediateField k Ω} (D₁ D₂ : Derivation k L Ω) (S : Set Ω)
    (hSL : adjoin k S ≤ L) (hS : ∀ x (hx : x ∈ L), x ∈ S → D₁ ⟨x, hx⟩ = D₂ ⟨x, hx⟩) :
    ∀ x (hx : x ∈ adjoin k S), D₁ ⟨x, hSL hx⟩ = D₂ ⟨x, hSL hx⟩ := by
  let Z : IntermediateField k Ω :=
    { carrier := {x | ∃ h : x ∈ L, D₁ ⟨x, h⟩ = D₂ ⟨x, h⟩}
      mul_mem' := by
        rintro a b ⟨ha, ea⟩ ⟨hb, eb⟩
        refine ⟨L.mul_mem ha hb, ?_⟩
        have : (⟨a * b, L.mul_mem ha hb⟩ : L) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
        rw [this, D₁.leibniz, D₂.leibniz, ea, eb]
      one_mem' := ⟨L.one_mem, by
        have : (⟨1, L.one_mem⟩ : L) = 1 := rfl
        rw [this, D₁.map_one_eq_zero, D₂.map_one_eq_zero]⟩
      add_mem' := by
        rintro a b ⟨ha, ea⟩ ⟨hb, eb⟩
        refine ⟨L.add_mem ha hb, ?_⟩
        have : (⟨a + b, L.add_mem ha hb⟩ : L) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
        rw [this, map_add, map_add, ea, eb]
      zero_mem' := ⟨L.zero_mem, by
        have : (⟨0, L.zero_mem⟩ : L) = 0 := rfl
        rw [this, map_zero, map_zero]⟩
      algebraMap_mem' := fun c => ⟨L.algebraMap_mem c, by
        have : (⟨algebraMap k Ω c, L.algebraMap_mem c⟩ : L) = algebraMap k L c := rfl
        rw [this, D₁.map_algebraMap, D₂.map_algebraMap]⟩
      inv_mem' := by
        rintro a ⟨ha, ea⟩
        refine ⟨L.inv_mem ha, ?_⟩
        have : (⟨a⁻¹, L.inv_mem ha⟩ : L) = (⟨a, ha⟩ : L)⁻¹ := rfl
        rw [this]
        by_cases a0 : (⟨a, ha⟩ : L) = 0
        · rw [a0, inv_zero, map_zero, map_zero]
        · rw [derivation_map_inv D₁ _ a0, derivation_map_inv D₂ _ a0, ea] }
  have hle : adjoin k S ≤ Z := adjoin_le_iff.2 fun x hx => ⟨hSL (subset_adjoin k S hx), hS x _ hx⟩
  intro x hx
  obtain ⟨h, e⟩ := hle hx
  exact e

theorem restrict_apply (L : IntermediateField k Ω) (a : L) : Desingularization.restrict w L a = w (a : Ω) := rfl

open Classical in
theorem hasBoundedDerivations_of_dual_basis (hDerExt : DerivationExtendsToSeparable k Ω w) {L : IntermediateField k Ω} (T : Finset L)
    (hsep : ∀ a ∈ L, IsSeparable (adjoin k ((↑) '' (T : Set L) : Set Ω)) a)
    (dd : L → Derivation k L Ω)
    (hdd : ∀ x ∈ T, ∀ y ∈ T, dd x y = if y = x then 1 else 0)
    (hb : ∀ x ∈ T, ∃ C : ℝ≥0, ∀ a : L, w (dd x a) ≤ C * w a) :
    HasBoundedDerivations k (Desingularization.restrict w L) := by
  classical
  set K0 := adjoin k ((↑) '' (T : Set L) : Set Ω)
  have hK0L : K0 ≤ L := adjoin_le_iff.2 (by rintro _ ⟨y, -, rfl⟩; exact y.2)
  choose! C hC using hb
  intro D
  let D' : Derivation k L Ω := (Algebra.linearMap L Ω).compDer D
  have hD' : ∀ a, D' a = (D a : Ω) := fun a => rfl
  let E : Derivation k L Ω := ∑ x ∈ T, D x • dd x
  have hE : ∀ a, E a = ∑ x ∈ T, (D x : Ω) * dd x a := by
    intro a
    rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, Algebra.smul_def]
    rfl
  have heq : D' = E := by
    apply (hDerExt K0 L hK0L hsep).2.1
    intro a
    apply derivation_eq_on_adjoin_of_eq_on D' E _ hK0L _ a a.2
    rintro _ hx ⟨y, hy, rfl⟩
    have : (⟨(y : Ω), hx⟩ : L) = y := rfl
    rw [this, hD', hE, Finset.sum_eq_single y]
    · rw [hdd y hy y hy, if_pos rfl, mul_one]
    · intro z hz hzy; rw [hdd z hz y hy, if_neg (Ne.symm hzy), mul_zero]
    · intro h; exact absurd hy h
  refine ⟨∑ x ∈ T, w (D x : Ω) * C x, fun g => ?_⟩
  rw [restrict_apply, restrict_apply, ← hD', heq, hE]
  apply Valuation.map_sum_le
  intro x hx
  rw [map_mul]
  calc w (D x : Ω) * w (dd x g) ≤ w (D x : Ω) * (C x * w (g : Ω)) := by gcongr; exact hC x hx g
    _ = (w (D x : Ω) * C x) * w (g : Ω) := by ring
    _ ≤ _ := by
      gcongr
      exact Finset.single_le_sum (f := fun x => w (D x : Ω) * C x) (fun _ _ => zero_le) hx

end Desingularization.SemistableReduction.AlgClosedValuedFields.BoundedDerivations
