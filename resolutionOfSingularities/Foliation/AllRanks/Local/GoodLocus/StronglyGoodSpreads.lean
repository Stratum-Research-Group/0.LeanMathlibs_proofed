import Mathlib
import Foliation.AllRanks.Local.GoodLocus.IndependenceModSquareSpreads
import Foliation.AllRanks.Local.GoodLocus.StronglyGoodLocusOpenReduction

universe u

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing Statement.RationalCharts Foliation.Statement

theorem sum_smul_derivation_apply {k O : Type*} [Field k] [CommRing O] [Algebra k O] {ι : Type*} [Fintype ι] (e : ι → O)
    (W : ι → Derivation k O O) (y : O) : (∑ v, e v • W v) y = ∑ v, e v * W v y := by
  rw [CodimOne.PowerSeries.derivation_sum_apply]; rfl

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem stronglyGoodSpreadsAlongClosure : StronglyGoodSpreadsAlongClosure.{u} := by
  intro k _ _ _ B _ _ _ _ hreg TT hF hFin hI P hPi hP
  classical
  haveI := hF
  haveI := hFin

  obtain ⟨N, g, hg⟩ : ∃ (N : ℕ) (g : Fin N → B), Algebra.adjoin k (Set.range g) = ⊤ := by
    obtain ⟨t, ht⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra k B).FG)
    exact ⟨t.card, fun l => t.equivFin.symm l, by
      rw [← ht]; congr 1; ext z
      exact ⟨by rintro ⟨l, rfl⟩; exact (t.equivFin.symm l).2, fun hz => ⟨t.equivFin ⟨z, hz⟩, by simp⟩⟩⟩

  let δ := Module.Free.chooseBasis B TT
  let ιB := Module.Free.ChooseBasisIndex B TT

  haveI : IsRegularLocalRing (Localization.AtPrime P) := hreg P
  haveI hFP : Module.Free (Localization.AtPrime P) (localizeDerivationModule TT P) := by
    rw [localizeDerivationModule_eq_span_localizeDerivation P δ]; exact Module.Free.of_basis (Module.Basis.span (linearIndependent_localizeDerivation P δ))
  haveI hFinP : Module.Finite (Localization.AtPrime P) (localizeDerivationModule TT P) :=
    Module.Finite.iff_fg.2 (localizeDerivationModule_fg TT hFin)
  obtain ⟨s, c, X, f, a, hXi, hfc, ha, hNN⟩ := hP
  obtain ⟨t, Y, b, X', hY, hb, hYb, hX', hX'b, ha', hspan, hind⟩ := Uniformization.exists_adapted_basis (TT := localizeDerivationModule TT P)
    (Set.range fun l => algebraMap B (Localization.AtPrime P) (g l))
    (fun Z hZ z => derivation_mem_maximalIdeal_of_generators P g hg Z (fun l => hZ _ ⟨l, rfl⟩) z) ⟨hXi, hfc, ha⟩
  choose bl hbl using hb
  set W : Fin t ⊕ Fin s → Derivation k (Localization.AtPrime P) (Localization.AtPrime P) := Sum.elim Y X' with hWdef
  have hW : ∀ v, W v ∈ localizeDerivationModule TT P := by
    rintro (i | j)
    exacts [hY i, (hX' j).1]
  have hδP : ∀ j, localizeDerivation P (δ j : Derivation k B B) ∈ localizeDerivationModule TT P := fun j => by
    rw [localizeDerivationModule_eq_span_localizeDerivation P δ]; exact Submodule.subset_span ⟨j, rfl⟩
  choose C hC using fun v => (Submodule.mem_span_range_iff_exists_fun _).1
    ((localizeDerivationModule_eq_span_localizeDerivation P δ) ▸ hW v)
  choose D hD using fun j => hspan _ (hδP j)

  have hfm : ∀ i, f i ∈ maximalIdeal (Localization.AtPrime P) := fun i => (hfc.1 i).1
  have hWf : ∀ v i, W v (f i) ∈ maximalIdeal (Localization.AtPrime P) := fun v i => (hfc.1 i).2 _ (hW v)

  obtain ⟨f0, hf0, hEv⟩ := EventuallyAlongClosure.and inferInstance
    (EventuallyAlongClosure.all inferInstance fun p : (Fin t ⊕ Fin s) × ιB => eventuallyAlongClosure_exists_preimage (C p.1 p.2)) <| EventuallyAlongClosure.and inferInstance
    (EventuallyAlongClosure.all inferInstance fun p : ιB × (Fin t ⊕ Fin s) => eventuallyAlongClosure_exists_preimage (D p.1 p.2)) <| EventuallyAlongClosure.and inferInstance
    (EventuallyAlongClosure.all inferInstance fun i : Fin c => eventuallyAlongClosure_exists_preimage (f i)) <| EventuallyAlongClosure.and inferInstance
    (EventuallyAlongClosure.all inferInstance fun p : Fin s × Fin c × Fin c => eventuallyAlongClosure_exists_preimage (a p.1 p.2.1 p.2.2)) <| EventuallyAlongClosure.and inferInstance
    (EventuallyAlongClosure.all inferInstance fun p : Fin s × Fin c => eventuallyAlongClosure_mem_sq (ha' p.1 p.2)) <| EventuallyAlongClosure.and inferInstance
    (eventuallyAlongClosure_nonNilpotent a hNN) (eventuallyAlongClosure_independent_mod_sq k hreg P f hfm hfc.2.2)
  refine ⟨f0, hf0, fun Q hQ hPQ hn => ?_⟩
  obtain ⟨eC, eD, ef, ea, esq, enn, ereg⟩ := hEv Q hQ hPQ hn
  choose C' hC' using eC
  choose D' hD' using eD
  choose f' hf' using ef
  choose a' ha'' using ea
  let W' : Fin t ⊕ Fin s → Derivation k (Localization.AtPrime Q) (Localization.AtPrime Q) :=
    fun v => ∑ j, C' (v, j) • localizeDerivation Q (δ j : Derivation k B B)
  have hcomp : ∀ v y, localizationMapOfLE P Q hPQ (W' v y) = W v (localizationMapOfLE P Q hPQ y) := fun v y => by
    simp only [W', sum_smul_derivation_apply, map_sum, map_mul, localizationMapOfLE_localizeDerivation, hC']
    rw [← hC v, sum_smul_derivation_apply]
  have hinj := localizationMapOfLE_injective hPQ

  have hsp : localizeDerivationModule TT Q = Submodule.span (Localization.AtPrime Q) (Set.range W') := by
    apply le_antisymm
    · rw [localizeDerivationModule_eq_span_localizeDerivation Q δ, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      show localizeDerivation Q (δ j : Derivation k B B) ∈ Submodule.span (Localization.AtPrime Q) (Set.range W')
      have e : localizeDerivation Q (δ j : Derivation k B B) = ∑ v, D' (j, v) • W' v := by
        refine derivation_localization_ext Q _ _ fun x => hinj ?_
        rw [sum_smul_derivation_apply, map_sum, localizeDerivation_algebraMap, localizationMapOfLE_algebraMap]
        simp only [map_mul, hD', hcomp, localizationMapOfLE_algebraMap]
        rw [← sum_smul_derivation_apply, ← hD j, localizeDerivation_algebraMap]
      rw [e]
      exact Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨v, rfl⟩
      rw [SetLike.mem_coe, localizeDerivationModule_eq_span_localizeDerivation Q δ]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hli : LinearIndependent (Localization.AtPrime Q) W' := by
    rw [Fintype.linearIndependent_iff]
    intro e he v
    have h0 : ∑ v, localizationMapOfLE P Q hPQ (e v) • W v = 0 := by
      refine derivation_localization_ext P _ _ fun x => ?_
      rw [sum_smul_derivation_apply, Derivation.zero_apply]
      have := congrArg (fun Z : Derivation k _ _ => localizationMapOfLE P Q hPQ (Z (algebraMap B _ x))) he
      simp only [sum_smul_derivation_apply, map_sum, map_mul, hcomp, localizationMapOfLE_algebraMap, Derivation.zero_apply, map_zero] at this
      exact this
    have := Fintype.linearIndependent_iff.1 hind (fun v => localizationMapOfLE P Q hPQ (e v)) (by simpa [W, hWdef] using h0) v
    exact hinj (by rw [this, map_zero])
  have hWb : ∀ v l, localizationMapOfLE P Q hPQ (W' v (algebraMap B _ (g (bl l)))) = W v (b l) := fun v l => by
    rw [hcomp, localizationMapOfLE_algebraMap]; exact congrArg _ (hbl l)
  have hb1 : ∀ i l, W' (.inl i) (algebraMap B _ (g (bl l))) = if i = l then 1 else 0 := fun i l => hinj (by
    rw [hWb]; simp only [W, hWdef, Sum.elim_inl, hYb]; split_ifs <;> simp)
  have hb2 : ∀ j l, W' (.inr j) (algebraMap B _ (g (bl l))) = 0 := fun j l => hinj (by
    rw [hWb]; simp only [W, hWdef, Sum.elim_inr, hX'b, map_zero])
  have hXQ : ∀ j z, W' (.inr j) z ∈ maximalIdeal (Localization.AtPrime Q) := fun j =>
    derivation_mem_maximalIdeal_of_generators Q g hg _ fun l => mem_maximalIdeal_of_localizationMapOfLE_mem hPQ (by rw [hcomp, localizationMapOfLE_algebraMap]; exact (hX' j).2 _)
  have he5 : ∀ i, f' i ∈ maximalIdeal (Localization.AtPrime Q) := fun i =>
    mem_maximalIdeal_of_localizationMapOfLE_mem hPQ (by rw [hf']; exact hfm i)
  have he6 : ∀ v i, W' v (f' i) ∈ maximalIdeal (Localization.AtPrime Q) := fun v i =>
    mem_maximalIdeal_of_localizationMapOfLE_mem hPQ (by rw [hcomp, hf']; exact hWf v i)
  have he7 : ∀ j i, W' (.inr j) (f' i) - ∑ l, a' (j, i, l) * f' l ∈ maximalIdeal (Localization.AtPrime Q) ^ 2 :=
    fun j i => esq (j, i) _ (by
      simp only [map_sub, map_sum, map_mul, hcomp, hf', ha'']
      rfl)
  have hNQ : NoNilpotentIsotropyMatrix (fun j i l => a' (j, i, l)) := enn _ fun j i l => ha'' (j, i, l)
  exact (Uniformization.free_finite_isStronglyGood_of_adapted_basis (isInvolutive_localizeDerivationModule TT hI) W' hsp hli
    (fun l => algebraMap B _ (g (bl l))) hb1 hb2 hXQ f' he5 he6 (ereg f' hf') (fun j i l => a' (j, i, l)) he7
    hNQ).2.2

end Foliation.AllRanks.Local.GoodLocus
