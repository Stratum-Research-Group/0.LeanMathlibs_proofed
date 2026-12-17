import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras
import Desingularization.FunctorialResolution.ArtinianChainConstruction.JetBounds
import Desingularization.FunctorialResolution.ChainConstruction.Definitions
import Desingularization.FunctorialResolution.ValuativeIdealOverlaps.BlowupChartClosure
namespace Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.GeneratedAlgebraOverlaps
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

section

noncomputable section

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

lemma _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.generatedAlgebra_eq {mc : ℕ} (cc : Fin mc → K) (b : K) :
    _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc b = _root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra (A := A) (Set.range (algebraMap A K)) (Set.range cc) b := rfl

lemma _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.refinedGeneratedAlgebra_eq {mc : ℕ} (cc : Fin mc → K) {mn : Fin mc → ℕ} (nnG : ∀ i, Fin (mn i) → K) (i : Fin mc) (l : Fin (mn i)) :
    _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l = _root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra (A := A) (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i) : Set K) (Set.range (nnG i)) (nnG i l) := rfl

end

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.generated_algebras_overlap : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.SecondChartOverlapIsLocalization.{u} := by
  intro A K _ _ _ _ IS mc cc hcu mn nnG hN i l i' l'
  have hgu : ∀ j m, IsUnit (nnG j m) := fun j m => IsArtinianRing.isUnit_of_mem_nonZeroDivisors (hN.1 j m).2
  have hX0X : (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i) : Set K) ⊆ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l := fun x hx => by
    rw [_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.refinedGeneratedAlgebra_eq]; exact _root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.generator_mem_blowupChart (Or.inl hx)
  have hX0X'' : (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i') : Set K) ⊆ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i' l' := fun x hx => by
    rw [_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.refinedGeneratedAlgebra_eq]; exact _root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.generator_mem_blowupChart (Or.inl hx)
  have hXgen : ∀ m, nnG i m * Ring.inverse (nnG i l) ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l := fun m => by
    rw [_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.refinedGeneratedAlgebra_eq]; exact _root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.generator_mem_blowupChart (Or.inr ⟨_, ⟨m, rfl⟩, rfl⟩)
  have hX''gen : ∀ m, nnG i' m * Ring.inverse (nnG i' l') ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i' l' := fun m => by
    rw [_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.refinedGeneratedAlgebra_eq]; exact _root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.generator_mem_blowupChart (Or.inr ⟨_, ⟨m, rfl⟩, rfl⟩)
  have hX0gen : ∀ j j', cc j * Ring.inverse (cc j') ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc j') :=
    fun j j' => by rw [_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.generatedAlgebra_eq]; exact _root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.generator_mem_blowupChart (Or.inr ⟨_, ⟨j, rfl⟩, rfl⟩)
  have hX0icl : ∀ z : K, IsIntegral (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) z → z ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i) := by
    rw [_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.generatedAlgebra_eq]; exact _root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.blowupChart_integrallyClosed _ _ _
  have hXicl : ∀ z : K, IsIntegral (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) z → z ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l := by
    rw [_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.refinedGeneratedAlgebra_eq]; exact _root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.blowupChart_integrallyClosed _ _ _
  set u := cc i' * Ring.inverse (cc i) with hu_def
  have huu : IsUnit u := (hcu i').mul (_root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.isUnit_ringInverse (hcu i))
  have huX0 : u ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i) := hX0gen i' i
  have hinvu : Ring.inverse u = cc i * Ring.inverse (cc i') := by
    rw [hu_def, Ring.mul_inverse_rev, Ring.inverse_inverse (hcu i), mul_comm]
  have hinvuX0' : Ring.inverse u ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i') := by rw [hinvu]; exact hX0gen i i'
  have hA : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i') ≤ _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) u := by
    rw [_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.generatedAlgebra_eq (A := A) cc (cc i')]
    refine _root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.blowupChart_le (_root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.localization_integrallyClosed hX0icl huX0 huu) (Set.union_subset ?_ ?_)
    · rintro _ ⟨r, rfl⟩; exact Subalgebra.algebraMap_mem _ r
    · rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      show cc j * Ring.inverse (cc i') ∈ _
      have e : cc j * Ring.inverse (cc i') = (cc j * Ring.inverse (cc i)) * Ring.inverse u := by
        rw [hinvu, show cc j * Ring.inverse (cc i) * (cc i * Ring.inverse (cc i')) =
            cc j * Ring.inverse (cc i') * (Ring.inverse (cc i) * cc i) by ring,
          Ring.inverse_mul_cancel _ (hcu i), mul_one]
      rw [e]; exact Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.mem_localization_of_mem (hX0gen j i)) (_root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.inverse_mem_localization _ _)
  have hC1 : Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i) : Set K) ∪ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i')) ≤
      _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) u :=
    Algebra.adjoin_le (Set.union_subset (fun x hx => _root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.mem_localization_of_mem (hX0X hx))
      (hA.trans (_root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.localization_le (fun x hx => _root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.mem_localization_of_mem (hX0X hx)) (_root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.inverse_mem_localization _ _))))
  have hg''span : nnG i' l' ∈ Submodule.span
      (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i) : Set K) ∪ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i'))) (Set.range (nnG i)) := by
    rw [hN.2.2.2 i i']; exact Submodule.subset_span ⟨l', rfl⟩
  have hgspan : nnG i l ∈ Submodule.span
      (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i) : Set K) ∪ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i'))) (Set.range (nnG i')) := by
    rw [← hN.2.2.2 i i']; exact Submodule.subset_span ⟨l, rfl⟩
  set v := nnG i' l' * Ring.inverse (nnG i l) with hv_def
  have hv : v ∈ _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) u :=
    _root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.mul_mem_of_mem_span hC1 (nnG i) _ (fun m => _root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.mem_localization_of_mem (hXgen m)) hg''span
  obtain ⟨a', ha'⟩ := _root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.exists_pow_mul_mem_of_mem_localization (hX0X huX0) huu hv
  have hvu : IsUnit v := (hgu i' l').mul (_root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.isUnit_ringInverse (hgu i l))
  have hwu : IsUnit (u ^ a' * v) := (huu.pow a').mul hvu
  have hhu : IsUnit (u * (u ^ a' * v)) := huu.mul hwu
  have hhX : u * (u ^ a' * v) ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l := Subalgebra.mul_mem _ (hX0X huX0) ha'
  refine ⟨u * (u ^ a' * v), hhX, hhu.mem_nonZeroDivisors, ?_⟩
  have hpow : u * (u ^ a' * v) = u ^ (a' + 1) * v := by ring
  have e1 : Ring.inverse u = (u ^ a' * v) * Ring.inverse (u * (u ^ a' * v)) := by
    rw [Ring.mul_inverse_rev u (u ^ a' * v), Ring.mul_inverse_cancel_left _ _ hwu]
  have e2 : Ring.inverse v = u ^ (a' + 1) * Ring.inverse (u * (u ^ a' * v)) := by
    rw [hpow, Ring.mul_inverse_rev (u ^ (a' + 1)) v, mul_left_comm (u ^ (a' + 1)) (Ring.inverse v),
      Ring.mul_inverse_cancel _ (huu.pow _), mul_one]
  have e3 : Ring.inverse v = nnG i l * Ring.inverse (nnG i' l') := by
    rw [hv_def, Ring.mul_inverse_rev (nnG i' l') (Ring.inverse (nnG i l)), Ring.inverse_inverse (hgu i l)]
  have e4 : Ring.inverse (u * (u ^ a' * v)) = Ring.inverse v * Ring.inverse u ^ (a' + 1) := by
    rw [hpow, Ring.mul_inverse_rev (u ^ (a' + 1)) v, ← Ring.inverse_pow]
  apply le_antisymm
  · have hXhicl := _root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.localization_integrallyClosed hXicl hhX hhu
    have hinvuXh : Ring.inverse u ∈ _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) (u * (u ^ a' * v)) := by
      rw [e1]; exact Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.mem_localization_of_mem ha') (_root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.inverse_mem_localization _ _)
    have hLL : _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) u ≤ _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) (u * (u ^ a' * v)) :=
      _root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.localization_le (_root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.le_localization _ _) hinvuXh
    have hX0'le : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i') ≤ _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) (u * (u ^ a' * v)) :=
      hA.trans (_root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.localization_le (fun x hx => _root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.mem_localization_of_mem (hX0X hx)) hinvuXh)
    have hinvv : Ring.inverse v ∈ _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) (u * (u ^ a' * v)) := by
      rw [e2]
      exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (_root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.mem_localization_of_mem (hX0X huX0)) _) (_root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.inverse_mem_localization _ _)
    have hX''le : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i' l' ≤ _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) (u * (u ^ a' * v)) := by
      rw [_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.refinedGeneratedAlgebra_eq (A := A) cc nnG i' l']
      refine _root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.blowupChart_le hXhicl (Set.union_subset hX0'le ?_)
      rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
      show nnG i' m * Ring.inverse (nnG i' l') ∈ _
      refine _root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.mul_mem_of_mem_span (hC1.trans hLL) (nnG i) _ (fun m' => ?_) (by
        rw [hN.2.2.2 i i']; exact Submodule.subset_span ⟨m, rfl⟩)
      have e : nnG i m' * Ring.inverse (nnG i' l') = (nnG i m' * Ring.inverse (nnG i l)) * Ring.inverse v := by
        rw [e3, show nnG i m' * Ring.inverse (nnG i l) * (nnG i l * Ring.inverse (nnG i' l')) =
          nnG i m' * Ring.inverse (nnG i' l') * (Ring.inverse (nnG i l) * nnG i l) by ring,
          Ring.inverse_mul_cancel _ (hgu i l), mul_one]
      rw [e]; exact Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.mem_localization_of_mem (hXgen m')) hinvv
    exact Algebra.adjoin_le (Set.union_subset (fun x hx => _root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.mem_localization_of_mem hx) hX''le)
  · have hCR : Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i) : Set K) ∪ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i')) ≤
        Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l : Set K) ∪ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i' l') :=
      Algebra.adjoin_mono (Set.union_subset_union hX0X hX0X'')
    refine _root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.localization_le (fun x hx => Algebra.subset_adjoin (Or.inl hx)) ?_
    rw [e4, e3]
    refine Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.mul_mem_of_mem_span hCR (nnG i') _
      (fun m => Algebra.subset_adjoin (Or.inr (hX''gen m))) hgspan) (Subalgebra.pow_mem _ ?_ _)
    exact Algebra.subset_adjoin (Or.inr (hX0X'' hinvuX0'))

end

end

end Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.GeneratedAlgebraOverlaps
