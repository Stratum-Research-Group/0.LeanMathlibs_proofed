import Desingularization.LogResolution.PurelyInseparableApproximation.OrthonormalFlagBasis
import Desingularization.LogResolution.PurelyInseparableApproximation.DeckTransformation
open scoped NNReal
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.DeckTransformations.ClosedGeneratedSubring
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}

lemma span_subset_ambientField (T : UltrametricSetting p η n n' j) {M : ℕ} (h : Fin M → K) :
    (Submodule.span T.K' (Set.range fun a => η (h a)) : Set P) ⊆ (T.KK : Set P) := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem x hx => obtain ⟨a, rfl⟩ := hx; exact T.L_le _
  | zero => exact T.KK.zero_mem
  | add x z _ _ hx hz => exact T.KK.add_mem hx hz
  | smul c x _ hx => exact T.KK.mul_mem (T.le₂ c.2) hx

lemma expansion_mem_span_of_mem_span (T : SettingWithHull p η n n' j m)
    (hR : (∀ x y, T.restrictTaylor (x + y) = T.restrictTaylor x + T.restrictTaylor y ∧ T.restrictTaylor (x * y) = T.restrictTaylor x * T.restrictTaylor y) ∧
      (∀ x : T.KK, x.1 ∈ T.K' → T.restrictTaylor x = C x.1))
    {M : ℕ} (h : Fin M → K) (g : K)
    (hg : η g ∈ Submodule.span T.K' (Set.range fun a => η (h a))) :
    T.H.ex ⟨g, trivial⟩ ∈ Submodule.span T.K' (Set.range fun a => T.H.ex ⟨h a, trivial⟩) := by
  have key : ∀ y (hy : y ∈ Submodule.span T.K' (Set.range fun a => η (h a))),
      T.restrictTaylor ⟨y, span_subset_ambientField T.toUltrametricSetting h hy⟩ ∈
        Submodule.span T.K' (Set.range fun a => T.H.ex ⟨h a, trivial⟩) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      apply Submodule.subset_span
      exact ⟨a, (T.lift_L (h a)).symm⟩
    | zero =>
      have h0 := (hR.1 (0 : T.KK) 0).1
      simp only [add_zero] at h0
      have : T.restrictTaylor (0 : T.KK) = 0 := by
        have := congrArg (fun z => z - T.restrictTaylor 0) h0; simpa using this.symm
      rw [show (⟨0, _⟩ : T.KK) = 0 from rfl, this]; exact Submodule.zero_mem _
    | add x z hx hz ihx ihz =>
      have := (hR.1 ⟨x, span_subset_ambientField T.toUltrametricSetting h hx⟩ ⟨z, span_subset_ambientField T.toUltrametricSetting h hz⟩).1
      rw [show (⟨x + z, _⟩ : T.KK) = ⟨x, span_subset_ambientField T.toUltrametricSetting h hx⟩ + ⟨z, span_subset_ambientField T.toUltrametricSetting h hz⟩ from rfl,
        this]
      exact Submodule.add_mem _ ihx ihz
    | smul c x hx ihx =>
      have hc : ((c : P)) ∈ T.KK := T.le₂ c.2
      have := (hR.1 ⟨c, hc⟩ ⟨x, span_subset_ambientField T.toUltrametricSetting h hx⟩).2
      rw [show (⟨c • x, _⟩ : T.KK) = ⟨c, hc⟩ * ⟨x, span_subset_ambientField T.toUltrametricSetting h hx⟩ from rfl, this,
        hR.2 ⟨c, hc⟩ c.2]
      have e : (C (c : P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) * T.restrictTaylor ⟨x, span_subset_ambientField T.toUltrametricSetting h hx⟩ =
          c • T.restrictTaylor ⟨x, span_subset_ambientField T.toUltrametricSetting h hx⟩ := by
        rw [Subfield.smul_def, MvPowerSeries.smul_eq_C_mul]
      rw [e]; exact Submodule.smul_mem _ c ihx
  have := key _ hg
  rwa [show (⟨η g, _⟩ : T.KK) = ⟨η g, T.L_le g⟩ from rfl, SettingWithHull.restrictTaylor, T.lift_L] at this

end

variable {k : Type u} [Field k] {p : ℕ}

theorem orthonormalFrameExtension (hO : ForallOrthonormal k p) (hW : ExistsOrthonormalFlagBasis k p) (h4 : FiniteOverHullOfLarge k p) (hA : TateSpanOfFlagBasis k p)
    (hF : FrameExtendsIndependent k p) (hR : RestrictionIsometricRingHom k p) : OrthonormalFrameExtension k p := by
  intro K P _ _ _ _ _ v G η _ _ _ _ n n' j m T
  have hOr := hO K P η n n' j m T
  refine ⟨hOr, ?_⟩
  apply hF K P η n n' j m T
  intro S
  have hR' := hR K P η n n' j m T
  obtain ⟨y, hy1, hy2⟩ := T.indep
  have hc : ∀ l, ∃ c : (⊤ : IntermediateField k K) →₀ P, (c.sum fun i a => a • T.H.ex i) = X l :=
    fun l => Finsupp.mem_span_range_iff_exists_finsupp.1 (T.H.coord l)
  have hd : ∀ l, ∃ d : (⊤ : IntermediateField k K) →₀ T.K', (d.sum fun i a => a • T.H.ex i) = y l :=
    fun l => Finsupp.mem_span_range_iff_exists_finsupp.1 (hy1 l).1
  choose c hc using hc
  choose d hd using hd
  classical
  let S' : Finset K := S ∪ Finset.univ.biUnion
    (fun l => ((c l).support ∪ (d l).support).image Subtype.val)
  have memS : ∀ l (i : (⊤ : IntermediateField k K)), i ∈ (c l).support ∨ i ∈ (d l).support →
      i.1 ∈ S' := by
    intro l i hi
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, Finset.mem_image.2 ⟨i, Finset.mem_union.2 hi, rfl⟩⟩
  obtain ⟨M, -, h, A, hOrthonormalFlag, -, hspan⟩ :=
    hW K P η n n' j T.toUltrametricSetting T.big 0 Fin.elim0 S' (linearIndependent_empty_type)
  have hex : ∀ g ∈ S', T.H.ex ⟨g, trivial⟩ ∈
      Submodule.span T.K' (Set.range fun a => T.H.ex ⟨h a, trivial⟩) :=
    fun g hg => expansion_mem_span_of_mem_span T ⟨hR'.1, hR'.2.2.1⟩ h g (hspan g hg)
  have hL : T.IsLarge h := by
    refine ⟨fun l => ?_, y, fun l => ⟨?_, (hy1 l).2⟩, hy2⟩
    · rw [← hc l]
      apply Submodule.sum_mem; intro i hi
      apply Submodule.smul_mem
      exact Submodule.span_subset_span T.K' P _ (hex i.1 (memS l i (Or.inl hi)))
    · rw [← hd l]; apply Submodule.sum_mem; intro i hi
      apply Submodule.smul_mem
      exact hex i.1 (memS l i (Or.inr hi))
  have hf4 := h4 K P η n n' j m T hOr M h A hOrthonormalFlag hL
  exact ⟨M, h, A, hOrthonormalFlag, hA K P η n n' j m T M h A hOrthonormalFlag hf4, hL,
    fun g hg => hspan g (Finset.mem_union_left _ hg)⟩

end Desingularization.LogResolution.DeckTransformations.ClosedGeneratedSubring
