import Foliation.Curves.GlobalStep.ValuativeCriterionNorm

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Polynomial Pointwise GlobalStep

universe u

section

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L]

theorem mem_of_mem_span_of_subset {At : Subalgebra k L} {G : Set L} (hGA : G ⊆ At) {x : L}
    (hx : x ∈ Submodule.span At G) : x ∈ At := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact hGA hy
  | zero => exact zero_mem _
  | add y z _ _ hy hz => exact add_mem hy hz
  | smul a y _ hy => rw [Subalgebra.smul_def, smul_eq_mul]; exact mul_mem a.2 hy

theorem algebraMap_mem_spanIn_image {A : Subalgebra k K} {O : Subalgebra k L} (hAO : ∀ a ∈ A, algebraMap K L a ∈ O) {S : Set K}
    {x : K} (hx : x ∈ spanIn A S) : algebraMap K L x ∈ spanIn O (algebraMap K L '' S) := by
  change x ∈ Submodule.span A S at hx
  change algebraMap K L x ∈ Submodule.span O (algebraMap K L '' S)
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => rw [_root_.map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [_root_.map_add]; exact add_mem hy hz
  | smul a y _ hy =>
    rw [Subalgebra.smul_def, smul_eq_mul, _root_.map_mul]
    have : algebraMap K L (a : K) * algebraMap K L y = (⟨_, hAO a a.2⟩ : O) • algebraMap K L y := by
      rw [Subalgebra.smul_def, smul_eq_mul]
    rw [this]; exact Submodule.smul_mem _ _ hy

end

theorem galoisStableBlowupEqBaseIdealBlowup : GaloisStableBlowupEqBaseIdealBlowup := by
  intro k K _ _ _ _ A hA L _ _ _ _ _ _ At hAt G hGf hGA hG0 hG
  classical
  have := perfectBaseField_of_charZero' k
  set n := Fintype.card (L ≃ₐ[K] L) with hn
  have hnpos : 0 < n := Fintype.card_pos
  let Jt : Submodule At L := Submodule.span At G
  let SA0 : Set K := {x | x ∈ A ∧ algebraMap K L x ∈ (Jt ^ n : Submodule At L)}
  obtain ⟨hAn, -, -, -⟩ := Localizations.isNoetherian_isNormal_finiteType_of_isChart hA
  obtain ⟨SA, hSA0, hSAf, hSAspan⟩ := Localizations.exists_finite_subset_spanIn_eq k (A := A) (S := SA0) hAn (fun x hx => hx.1)
  have hSAA : SA ⊆ A := fun x hx => (hSA0 hx).1
  have hAAt : ∀ a ∈ A, algebraMap K L a ∈ At := fun a ha => by
    rw [← SetLike.mem_coe, hAt]; exact algebraMap_mem_integralClosureInField' A ha
  have hSA0span : ∀ x ∈ SA0, x ∈ spanIn A SA := fun x hx => by
    rw [hSAspan]; exact Submodule.subset_span hx

  have hnorm : ∀ t ∈ Jt, Algebra.norm K t ∈ SA0 := fun t ht =>
    ⟨norm_mem_of_coe_eq_integralClosureInField hA hAt (mem_of_mem_span_of_subset hGA ht), algebraMap_norm_mem_span_pow_card hAt hG ht⟩
  refine ⟨SA, n, hSAf, hSAA, ?_, ?_, ?_⟩
  ·
    obtain ⟨g, hgG, hg0⟩ := hG0
    have hN := hSA0span _ (hnorm g (Submodule.subset_span hgG))
    have hN0 : Algebra.norm K g ≠ 0 := Algebra.norm_ne_zero_iff.2 hg0
    by_contra hcon
    push_neg at hcon
    have hle : Submodule.span A SA ≤ ⊥ := by
      rw [Submodule.span_le]; intro x hx; rw [SetLike.mem_coe, Submodule.mem_bot]; exact hcon x hx
    exact hN0 (by have := hle hN; rwa [Submodule.mem_bot] at this)
  ·
    have hAtc : IsAffineChart At := isChart_of_coe_eq_integralClosureInField hA At hAt
    set W : Model k L := spec At
    have hWv : IsNormalVariety W := (ChartProperties.normalVarietyProperties k).spec_var hAtc
    let I : IdealSheaf k L := fun R => spanIn R G
    let I' : IdealSheaf k L := fun R => spanIn R (algebraMap K L '' SA)
    have hSAtAt : algebraMap K L '' SA ⊆ At := by rintro _ ⟨x, hx, rfl⟩; exact hAAt x (hSAA hx)
    have hI : IsCoherentIdeal W I := (ChartProperties.idealSheafAxioms k).loc fun R hR =>
      ⟨At, G, hAtc, hR, ⟨hGA, fun _ _ => rfl⟩, hG0⟩
    obtain ⟨f0, hf0SA, hf00⟩ : ∃ f ∈ SA, f ≠ 0 := by
      obtain ⟨g, hgG, hg0⟩ := hG0
      have hN := hSA0span _ (hnorm g (Submodule.subset_span hgG))
      have hN0 : Algebra.norm K g ≠ 0 := Algebra.norm_ne_zero_iff.2 hg0
      by_contra hcon
      push_neg at hcon
      have hle : Submodule.span A SA ≤ ⊥ := by
        rw [Submodule.span_le]; intro x hx; rw [SetLike.mem_coe, Submodule.mem_bot]; exact hcon x hx
      exact hN0 (by have := hle hN; rwa [Submodule.mem_bot] at this)
    have hI' : IsCoherentIdeal W I' := (ChartProperties.idealSheafAxioms k).loc fun R hR =>
      ⟨At, algebraMap K L '' SA, hAtc, hR, ⟨hSAtAt, fun _ _ => rfl⟩,
        ⟨algebraMap K L f0, ⟨f0, hf0SA, rfl⟩, (_root_.map_ne_zero _).2 hf00⟩⟩
    have hIn : IsCoherentIdeal W (powIdeal I n) := ((ChartProperties.idealSheafAxioms k).ops hI hI).2.2.1 n
    have hpow : normalizedBlowup W (powIdeal I n) = normalizedBlowup W I := (ChartProperties.normalizedBlowupProperties k).pow hWv hI hnpos
    rw [← hpow]
    refine (ChartProperties.normalizedBlowupProperties k).icl hWv hI' hIn fun R hR => ?_
    have hAtR : At ≤ R := Localizations.le_of_mem_spec hR
    have hX : (powIdeal I n R : Set L) = (Submodule.span R (G ^ n) : Set L) := by
      show ((Submodule.span R (spanIn R G) ^ n : Submodule R L) : Set L) = _
      rw [spanIn, Submodule.span_eq, Submodule.span_pow]
    have hic := (ChartProperties.integralClosureAxioms k)

    have h1 : algebraMap K L '' SA ⊆ powIdeal I n R := by
      rintro _ ⟨x, hx, rfl⟩
      have hx0 := (hSA0 hx).2
      rw [hX]
      change algebraMap K L x ∈ (Jt ^ n : Submodule At L) at hx0
      rw [Submodule.span_pow] at hx0
      exact Localizations.mem_span_of_le hAtR hx0

    have h2 : powIdeal I n R ⊆ Desingularization.LogRegularModels.integralClosureIdeal R (algebraMap K L '' SA) := by
      intro y hy
      rw [hX] at hy
      refine (hic.val).2 fun O hO hRO => ?_
      obtain ⟨t, ht, hG'⟩ := exists_mem_span_pow_card_mem_spanIn_norm (K := K) At hGf hG0 hG O hO
      have hNO : algebraMap K L (Algebra.norm K t) ∈ spanIn O (algebraMap K L '' SA) :=
        algebraMap_mem_spanIn_image (fun a ha => hRO (hAtR (hAAt a ha))) (hSA0span _ (hnorm t ht))
      have hyO := Localizations.mem_span_of_le hRO hy
      change y ∈ Submodule.span O (algebraMap K L '' SA)
      refine (Submodule.span_le.2 fun x hx => ?_) hyO
      have := hG' x hx
      change x ∈ Submodule.span O {algebraMap K L (Algebra.norm K t)} at this
      exact (Submodule.span_le.2 (Set.singleton_subset_iff.2 hNO)) this
    have e1 : Desingularization.LogRegularModels.integralClosureIdeal R (I' R) = Desingularization.LogRegularModels.integralClosureIdeal R (algebraMap K L '' SA) := (hic.span).2.1
    rw [e1]
    refine Set.Subset.antisymm (hic.mono le_rfl (fun y hy => ?_)) (hic.mono le_rfl h2)
    exact (hic.span).2.2.1 (Submodule.subset_span (h1 hy))
  ·
    intro f hf
    apply hSA0span
    refine ⟨Subalgebra.prod_mem A fun i _ => (hf i).1, ?_⟩
    rw [_root_.map_prod]
    have := prod_mem_submodule_pow_card Jt Finset.univ (fun i => algebraMap K L (f i)) fun i _ => (hf i).2
    rwa [Finset.card_univ, Fintype.card_fin] at this

end Foliation.Curves.GlobalStep
