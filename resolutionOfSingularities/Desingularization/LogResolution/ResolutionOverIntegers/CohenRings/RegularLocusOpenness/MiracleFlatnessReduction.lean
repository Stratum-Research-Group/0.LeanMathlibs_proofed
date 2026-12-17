import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.FlatnessOfRegularSequence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricRecognition
import Desingularization.LogResolution.ResolutionOverIntegers.RegularSequences.WeaklyRegularOfHeightEqLength
import Desingularization.LogResolution.ResolutionOverIntegers.RegularSequences.HeightAddKrullDimQuotient
open IsLocalRing TensorProduct RingTheory.Sequence

universe u v

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity
namespace MiracleFlatness

theorem natCast_le_of_add_eq_of_le (a : ℕ∞) (b c : WithBot ℕ∞) (n d : ℕ) (h1 : (a : WithBot ℕ∞) + b = d) (h2 : b ≤ c)
    (h3 : (d : WithBot ℕ∞) = n + c) (hb : 0 ≤ b) : (n : ℕ∞) ≤ a := by
  induction b using WithBot.recBotCoe with
  | bot => exact absurd hb (by simp)
  | coe b =>
  induction c using WithBot.recBotCoe with
  | bot => simp at h2
  | coe c =>
  induction a using ENat.recTopCoe with
  | top => exact le_top
  | coe a =>
  induction b using ENat.recTopCoe with
  | top =>
    exfalso
    have : ((a : ℕ∞) : WithBot ℕ∞) + ((⊤ : ℕ∞) : WithBot ℕ∞) = (((a : ℕ∞) + ⊤ : ℕ∞) : WithBot ℕ∞) := rfl
    rw [this, add_top] at h1
    exact absurd h1 (by exact ne_of_beq_false rfl)
  | coe b =>
  induction c using ENat.recTopCoe with
  | top =>
    exfalso
    have : ((n : ℕ) : WithBot ℕ∞) + ((⊤ : ℕ∞) : WithBot ℕ∞) = ((((n : ℕ) : ℕ∞) + ⊤ : ℕ∞) : WithBot ℕ∞) := rfl
    rw [this, add_top] at h3
    exact absurd h3 (by exact ne_of_beq_false rfl)
  | coe c =>
    have e1 : a + b = d := by exact_mod_cast h1
    have e2 : b ≤ c := by exact_mod_cast h2
    have e3 : d = n + c := by exact_mod_cast h3
    exact_mod_cast (by omega : n ≤ a)

theorem miracleFlatness_of_localFlatnessCriterion (hLC : LocalFlatnessCriterion.{u,v,v}) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FlatRelativelyPerfectRecognition.MiracleFlatness.{u,v} := by
  intro A B _ _ _ _ _ _ hdim
  set n := (maximalIdeal A).spanFinrank with hn
  have hAd : ringKrullDim A = n := IsRegularLocalRing.spanFinrank_maximalIdeal.symm
  set dB := (maximalIdeal B).spanFinrank with hdB
  have hBd : ringKrullDim B = dB := IsRegularLocalRing.spanFinrank_maximalIdeal.symm
  obtain ⟨s, hs_card, hs_span⟩ :=
    Submodule.FG.exists_span_finset_card_eq_spanFinrank (IsNoetherian.noetherian (maximalIdeal A))
  set xs := s.toList with hxs
  have hlen : xs.length = n := by rw [hxs, Finset.length_toList, hs_card]
  have hmax : maximalIdeal A = Ideal.ofList xs := by
    rw [← hs_span]
    show Submodule.span A (s : Set A) = Submodule.span A {r | r ∈ s.toList}
    congr 1
    ext r
    simp
  have hmemA : ∀ x ∈ xs, x ∈ maximalIdeal A := fun x hx => hmax ▸ Ideal.subset_span hx
  have hwA : IsWeaklyRegular A xs := by
    refine Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.isWeaklyRegularOfHeightOfListEqLength A xs hmemA ?_
    rw [← hmax, hlen]
    have := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := A)
    rw [hAd] at this
    exact_mod_cast this
  set ys := xs.map (algebraMap A B) with hys
  have hJ : Ideal.ofList ys = (maximalIdeal A).map (algebraMap A B) := by rw [hmax, Ideal.map_ofList]
  have hmemB : ∀ y ∈ ys, y ∈ maximalIdeal B := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact map_nonunit _ x (hmemA x hx)
  have hJne : Ideal.ofList ys ≠ ⊤ :=
    ne_top_of_le_ne_top (maximalIdeal.isMaximal B).ne_top (Ideal.span_le.2 fun y hy => hmemB y hy)
  have hup : (Ideal.ofList ys).height ≤ ys.length := by
    classical
    refine (Ideal.height_le_spanFinrank _ hJne).trans ?_
    have : Ideal.ofList ys = Ideal.span (ys.toFinset : Set B) := by simp [Ideal.ofList]
    rw [this]
    refine Nat.cast_le.2 ((Submodule.spanFinrank_span_le_ncard_of_finite (Finset.finite_toSet _)).trans ?_)
    rw [Set.ncard_coe_finset]
    exact List.toFinset_card_le _
  have hlow : (n : ℕ∞) ≤ (Ideal.ofList ys).height := by
    rw [Ideal.height_eq_inf_minimalPrimes]
    refine le_iInf₂ fun P hP => ?_
    haveI : P.IsPrime := hP.1.1
    have hJP : Ideal.ofList ys ≤ P := hP.1.2
    have h1 := Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.height_add_krullDim_quotient_eq_krullDim.{v} (LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.isWeaklyRegularOfHeightOfListEqLength.{v}) B ⟨P, inferInstance⟩
    have h2 : ringKrullDim (B ⧸ P) ≤ ringKrullDim (B ⧸ Ideal.ofList ys) :=
      ringKrullDim_le_of_surjective (Ideal.Quotient.factor hJP) (Ideal.Quotient.factor_surjective hJP)
    rw [hJ] at h2
    have h3 : ((dB : ℕ) : WithBot ℕ∞) = (n : ℕ) + ringKrullDim (B ⧸ (maximalIdeal A).map (algebraMap A B)) := by
      rw [← hBd, hdim, hAd]
    have hb : 0 ≤ ringKrullDim (B ⧸ P) := ringKrullDim_nonneg_of_nontrivial
    exact natCast_le_of_add_eq_of_le _ _ _ n dB (h1.trans hBd) h2 h3 hb
  have hwB : IsWeaklyRegular B ys :=
    Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.isWeaklyRegularOfHeightOfListEqLength B ys hmemB (le_antisymm hup (by rw [hys, List.length_map, hlen]; exact hlow))
  have hwB' : IsWeaklyRegular B xs := (isWeaklyRegular_map_algebraMap_iff B B xs).1 hwB
  exact flat_of_maximalIdeal_eq_ofList_of_isWeaklyRegular hLC n A B xs hlen hmax hwA hwB'

end MiracleFlatness
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity
