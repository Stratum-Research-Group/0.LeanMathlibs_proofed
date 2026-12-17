import Foliation.AllRanks.Global.InvariantIdeals.GeneratorChange
import Foliation.AllRanks.Global.InvariantIdeals.StableEveryCoverStatements
import Foliation.AllRanks.Global.InvariantIdeals.EtaleBaseChangeGoodCoverClosure
import Foliation.AllRanks.Global.InvariantIdeals.InvariantIdealSumsProducts
import Foliation.AllRanks.Global.InvariantIdeals.NormalizedBlowupChartAlgebra
import Foliation.AllRanks.Global.FieldCriterion.FieldCriterionFromInputs
import Foliation.AllRanks.Global.FieldCriterion.TransportOfGoodCovers

universe u

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 8000000
set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.InvariantIdeals

open Desingularization.LogRegularModels Compat.Torification
open Statement.RationalCharts

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem sectionsOnPiece_fixed {K : IntermediateField k E} (σ : E ≃ₐ[K] E) (J : IdealSheaf k K) (B : Subalgebra k K) :
    ∀ x ∈ sectionsOnPiece K J B, σ x = x := by
  rintro _ ⟨f, -, -, rfl⟩
  exact σ.commutes f

theorem image_eq_of_fixes {K : IntermediateField k E} (σ : E ≃ₐ[K] E) (S : Set E) (h : ∀ x ∈ S, σ x = x) :
    (σ.toAlgHom.restrictScalars k) '' S = S := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    show σ p ∈ S
    rw [h p hp]; exact hp
  · intro hz; exact ⟨z, hz, h z hz⟩

theorem subalgebra_map_eq_of_fixes {K : IntermediateField k E} (σ : E ≃ₐ[K] E) (C : Subalgebra k E) (h : ∀ x ∈ C, σ x = x) :
    C.map (σ.toAlgHom.restrictScalars k) = C := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    show σ p ∈ C
    rw [h p hp]; exact hp
  · intro hz; exact ⟨z, hz, h z hz⟩

theorem invariantIdealStableOnEveryCover_of_fibreProducts (hfib : EtaleNeighbourhoodFibreProducts.{u}) (hcomp : AdmissibleCoverCompositum.{u}) (htr : GoodCoverAutomorphismTransport.{u}) (hconv : IntegralClosureStableDescent.{u})
    (hc6 : IntegralClosureStableIffFinerCover.{u}) : InvariantIdealStableOnEveryCover.{u} := by
  intro k E _ _ _ _ _ _ K hK F W πW V c hset hpre hcI hinv N A₁ hgood
  classical
  haveI : Nonempty (EtaleNeighborhood K V) := ⟨N⟩
  have hVW : V ⊆ W := hset.2.2.2.1
  have hπV : IsCoherentIdeal V πW := fun B hB hBV => hset.2.1 B hB (hBV.trans hVW)

  have hKofN : ∀ M : EtaleNeighborhood K V, K ≤ fractionFieldIn M.etaleRing := fun M => FieldCriterion.le_fracE_of_isChart K M.isChart_piece M.piece_le_etaleRing
  have hP0of : ∀ M : EtaleNeighborhood K V, ∃ f ∈ sectionsOnPiece K πW M.piece, f ≠ 0 := by
    intro M
    obtain ⟨S, -, hSB, hS0, hS⟩ := hπV M.piece M.isChart_piece M.spec_piece_subset
    obtain ⟨f, hfS, hf0⟩ := hS0
    exact ⟨(f : E), mem_sectionsOnPiece_of_generators M πW S hSB hS f hfS, fun h => hf0 (Subtype.ext h)⟩
  have hcosof : ∀ M : EtaleNeighborhood K V, ∀ f ∈ sectionsOnPiece K πW M.piece, ∃ n : ℕ, f ^ n ∈ spanIn M.etaleRing (sectionsOnPiece K c M.piece) :=
    fun M => pow_mem_spanIn_of_isCosupportedIn hcI hinv.1 M

  have hw : ∀ R ∈ V, ∃ NR : EtaleNeighborhood K V, NR.LiesOver R ∧ ∃ A' : Subalgebra k E,
      IsGoodAdmissibleCover K F NR.etaleRing A' (sectionsOnPiece K πW NR.piece) ∧ IsIntegralClosureStable K F A' (sectionsOnPiece K πW NR.piece) (sectionsOnPiece K c NR.piece) :=
    hinv.2
  choose! NR hNRL AR hARg hARs using hw
  obtain ⟨ι, A', Rb, σ, hRV, hA'et, hspan, hsurj⟩ := hfib k E K hK W πW V hset N NR hNRL
  set P := sectionsOnPiece K πW N.piece with hPdef
  set cN := sectionsOnPiece K c N.piece with hcNdef
  have hAfg : N.etaleRing.FG := etaleNeighborhood_fg N
  have hKA : K ≤ fractionFieldIn N.etaleRing := hKofN N
  have hPA : P ⊆ N.etaleRing := sectionsOnPiece_subset_etaleRing N πW
  have hcA : cN ⊆ N.etaleRing := sectionsOnPiece_subset_etaleRing N c
  refine hconv k E K hK F N.etaleRing A₁ P hAfg hKA hPA (hP0of N) hgood cN hcA (hcosof N) ι A'
    (fun b => ⟨(hA'et b).1, (hA'et b).2.1⟩) hsurj ?_
  intro b τ
  obtain ⟨hAbet, hAbn, hAbet2⟩ := hA'et b
  have hRbV := hRV b
  have hAbfg : (A' b).FG := fg_of_isEtaleOver hAfg hAbet
  have hKAb : K ≤ fractionFieldIn (A' b) := hKA.trans (fractionFieldIn_le_of_le hAbet.1)
  have hPAb : P ⊆ A' b := fun x hx => hAbet.1 (hPA hx)
  have hcAb : cN ⊆ A' b := fun x hx => hAbet.1 (hcA hx)
  have hcosAb : ∀ f ∈ P, ∃ n : ℕ, f ^ n ∈ spanIn (A' b) cN :=
    fun f hf => (hcosof N f hf).imp (fun n hn => spanIn_mono_ring hAbet.1 hn)

  set Nb := NR (Rb b) with hNbdef
  set Pb := sectionsOnPiece K πW Nb.piece with hPbdef
  set cb := sectionsOnPiece K c Nb.piece with hcbdef
  set σk : E →ₐ[k] E := (σ b).toAlgHom.restrictScalars k with hσkdef
  have hPbfix := sectionsOnPiece_fixed (σ b) πW Nb.piece
  have hcbfix := sectionsOnPiece_fixed (σ b) c Nb.piece
  obtain ⟨hgσ, hsσ⟩ := htr k E K hK F (σ b) Nb.etaleRing (AR (Rb b)) Pb cb (etaleNeighborhood_fg Nb) (hKofN Nb)
    (sectionsOnPiece_subset_etaleRing Nb πW) (hARg _ hRbV)
  rw [image_eq_of_fixes (σ b) Pb hPbfix] at hgσ
  have hsσ' := hsσ (hARs _ hRbV)
  rw [image_eq_of_fixes (σ b) Pb hPbfix, image_eq_of_fixes (σ b) cb hcbfix] at hsσ'
  have hNbAfg : (Nb.etaleRing.map σk).FG := (etaleNeighborhood_fg Nb).map σk
  have hfrσ : fractionFieldIn (Nb.etaleRing.map σk) = (fractionFieldIn Nb.etaleRing).map σk := by
    unfold fractionFieldIn; rw [IntermediateField.adjoin_map]; rfl
  have hKNbA : K ≤ fractionFieldIn (Nb.etaleRing.map σk) := by
    intro a ha
    rw [hfrσ]
    exact (IntermediateField.mem_map (fractionFieldIn Nb.etaleRing)).2 ⟨a, hKofN Nb ha, (σ b).commutes ⟨a, ha⟩⟩
  have hPbNbA : Pb ⊆ Nb.etaleRing.map σk := fun x hx => ⟨x, sectionsOnPiece_subset_etaleRing Nb πW hx, hPbfix x hx⟩
  have hcbNbA : cb ⊆ Nb.etaleRing.map σk := fun x hx => ⟨x, sectionsOnPiece_subset_etaleRing Nb c hx, hcbfix x hx⟩
  have hcosb : ∀ f ∈ Pb, ∃ n : ℕ, f ^ n ∈ spanIn (Nb.etaleRing.map σk) cb := by
    intro f hf
    obtain ⟨n, hn⟩ := hcosof Nb f hf
    refine ⟨n, ?_⟩
    have h1 := map_mem_spanIn_map ((σ b).restrictScalars k) Nb.etaleRing cb hn
    have e1 : ((σ b).restrictScalars k).toAlgHom = σk := AlgHom.ext (fun _ => rfl)
    have e2 : ((σ b).restrictScalars k) '' cb = cb := image_eq_of_fixes (σ b) cb hcbfix
    rw [e1, e2] at h1
    have e3 : ((σ b).restrictScalars k) (f ^ n) = f ^ n := by
      rw [map_pow]; congr 1; exact hPbfix f hf
    rw [e3] at h1
    exact h1
  obtain ⟨-, hgal, -, hsal⟩ := etaleBaseChangeGoodCoverStable k E K hK F (Nb.etaleRing.map σk) ((AR (Rb b)).map σk) Pb hNbAfg hKNbA
    hPbNbA (hP0of Nb) hgσ cb hcbNbA hcosb (A' b) hAbet2 hAbn
  have hsal' := hsal hsσ'
  set Aal := normalizationIn (A' b) (fractionFieldIn (A' b) ⊔ fractionFieldIn ((AR (Rb b)).map σk)) with hAaldef
  have hspP : spanIn (A' b) Pb = spanIn (A' b) P := (hspan b πW hπV).symm
  have hspc : spanIn (A' b) cb = spanIn (A' b) cN := (hspan b c hcI).symm
  have hAbAal : A' b ≤ Aal := base_le_of_isAdmissibleCover hgal.1
  have hPbAb : Pb ⊆ A' b := fun x hx => hAbet2.1 (hPbNbA hx)
  have hgal' : IsGoodAdmissibleCover K F (A' b) Aal P :=
    FieldCriterion.isGoodAdmissibleCover_congr_spanIn (K := K) (F := F) hPbAb hPAb hspP (spanIn_congr_of_le hspP hAbAal) hgal
  have hsal'' : IsIntegralClosureStable K F Aal P cN :=
    isIntegralClosureStable_congr K F (spanIn_congr_of_le hspP hAbAal) (spanIn_congr_of_le hspc hAbAal) hsal'

  let τK : E ≃ₐ[K] E := AlgEquiv.ofRingEquiv (f := τ.toRingEquiv) (fun a => τ.commutes ⟨(a : E), hKA a.2⟩)
  have hτA : ∀ x ∈ N.etaleRing, τK x = x := fun x hx => τ.commutes ⟨x, mem_fractionFieldIn_of_mem N.etaleRing hx⟩
  have hτP : ∀ x ∈ P, τK x = x := fun x hx => hτA x (hPA hx)
  obtain ⟨hgτ, -⟩ := htr k E K hK F τK N.etaleRing A₁ P cN hAfg hKA hPA hgood
  rw [subalgebra_map_eq_of_fixes τK N.etaleRing hτA, image_eq_of_fixes τK P hτP] at hgτ
  obtain ⟨-, hgτ', -, -⟩ := etaleBaseChangeGoodCoverStable k E K hK F N.etaleRing (A₁.map (τK.toAlgHom.restrictScalars k)) P hAfg hKA hPA
    (hP0of N) hgτ cN hcA (hcosof N) (A' b) hAbet hAbn
  set Aτ := normalizationIn (A' b) (fractionFieldIn (A' b) ⊔ fractionFieldIn (A₁.map (τK.toAlgHom.restrictScalars k))) with hAτdef
  have hfr : fractionFieldIn (A₁.map (τK.toAlgHom.restrictScalars k)) = (fractionFieldIn A₁).map (τ.toAlgHom.restrictScalars k) := by
    unfold fractionFieldIn; rw [IntermediateField.adjoin_map]; rfl

  have hA'' := hcomp k E (A' b) Aal Aτ P hAbfg hPAb hgal'.1 hgτ'.1
  have hAbL : fractionFieldIn (A' b) ≤ fractionFieldIn Aal ⊔ fractionFieldIn Aτ := (fractionFieldIn_le_of_le hAbAal).trans le_sup_left
  have hLe := FieldCriterion.le_fracE_normalizationIn K hK (A' b) hKAb (fractionFieldIn Aal ⊔ fractionFieldIn Aτ) hAbL
  have hAal_le : fractionFieldIn Aal ≤ fractionFieldIn (normalizationIn (A' b) (fractionFieldIn Aal ⊔ fractionFieldIn Aτ)) := le_sup_left.trans hLe
  have hAτ_le : fractionFieldIn Aτ ≤ fractionFieldIn (normalizationIn (A' b) (fractionFieldIn Aal ⊔ fractionFieldIn Aτ)) := le_sup_right.trans hLe

  have h1 := (hc6 k E K hK F (A' b) Aal P hAbfg hKAb hPAb (hP0of N) hgal' cN hcAb hcosAb _ hA'' hAal_le).1 hsal''
  have h2 := (hc6 k E K hK F (A' b) Aτ P hAbfg hKAb hPAb (hP0of N) hgτ' cN hcAb hcosAb _ hA'' hAτ_le).2 h1
  rw [hAτdef, hfr] at h2
  exact h2

end Foliation.AllRanks.Global.InvariantIdeals
