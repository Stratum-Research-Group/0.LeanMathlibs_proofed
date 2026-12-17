import Foliation.AllRanks.Global.Assembly.TangentModuleSpanLemmas
import Foliation.AllRanks.Global.InvariantIdeals.FinerCoverLemmas

open AlgebraicGeometry CategoryTheory Foliation.Statement CompleteModels RationalCharts Desingularization.LogRegularModels Foliation.Compat.Torification Foliation.Curves.GlobalStep Foliation.CodimOne.PowerSeries

universe u

set_option synthInstance.maxHeartbeats 400000

namespace Foliation.AllRanks.Global.Assembly

open Assembly

set_option maxHeartbeats 4000000 in

theorem tangentModuleSpannedByForms_holds : TangentModuleSpannedByForms.{u} := by
  intro R P k E _ _ _ _ _ _ K F L D hD f Bq r x H V hV
  classical
  have hnorm := affinePiece_isIntegrallyClosed R P k E K F L D hD f Bq r x H
  have H0 := H
  obtain ⟨hR, hP, hK, -, hKL, hDi, -, hLf, hDK, hf0, hσ, -, hG, -, hDB, hBfg, -, hloc, hT1, -⟩ := H0
  have hKD : K ≤ InvariantIdeals.fractionFieldIn D := by
    intro z hz
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hLf z (hKL hz)
    exact div_mem (IntermediateField.subset_adjoin k _ ha) (IntermediateField.subset_adjoin k _ hb)
  have hBfr : ∀ z ∈ Bq, ∃ a ∈ D, ∃ b ∈ D, b ≠ 0 ∧ z = a / b := by
    intro z hz
    obtain ⟨m, hm⟩ := Ideal.exists_maximal Bq
    haveI := hm.isPrime
    have hO : Curves.GaloisCharts.IsLocalRingOfPiece k Bq (RationalCharts.localizationAt Bq m) := ⟨m, hm.isPrime, Local.GoodLocus.coe_localizationAt_subalgebra_eq_locSet Bq m⟩
    have hzO : z ∈ RationalCharts.localizationAt Bq m := Algebra.subset_adjoin ⟨⟨z, hz⟩, 1, fun h1 => hm.ne_top
      ((Ideal.eq_top_iff_one _).2 h1), by simp⟩
    exact resolvedLocalRingsInFractionField R hR P hP k E K hK D hD hDi hDK f hf0 hσ _ (hloc _ hO) z hzO
  have hfrEq : InvariantIdeals.fractionFieldIn Bq = InvariantIdeals.fractionFieldIn D := by
    apply le_antisymm
    · apply IntermediateField.adjoin_le_iff.2
      intro z hz
      obtain ⟨a, ha, b, hb, -, rfl⟩ := hBfr z hz
      exact div_mem (InvariantIdeals.mem_fractionFieldIn_of_mem D ha) (InvariantIdeals.mem_fractionFieldIn_of_mem D hb)
    · apply IntermediateField.adjoin_le_iff.2
      intro z hz
      exact InvariantIdeals.mem_fractionFieldIn_of_mem Bq (hDB hz)

  haveI : Module.Free D (InvariantIdeals.foliationLogDerivations K F D {(f : E)}) := hG.1.1
  haveI : Module.Finite D (InvariantIdeals.foliationLogDerivations K F D {(f : E)}) := hG.1.2.1
  let bT := Module.finBasisOfFinrankEq D (InvariantIdeals.foliationLogDerivations K F D {(f : E)}) hG.1.2.2
  let bE : Module.Basis (Fin (Module.finrank K F)) D (LocalGoodness.logDerivationExtensionSubmodule K F D {(f : E)}) :=
    bT.map (LocalGoodness.restrictLinearEquiv K hK F D {(f : E)} hKD).symm
  let θb : Fin (Module.finrank K F) → Derivation k E E := fun i => (bE i : Derivation k E E)
  have hθbT : ∀ i, θb i ∈ InvariantIdeals.foliationLogDerivationExtensions K F D {(f : E)} := fun i => (bE i).2

  obtain ⟨θ, hθF, hθV⟩ := (Submodule.mem_inf.1 hV).2
  have hlogV := (Submodule.mem_inf.1 hV).1
  have hθB : ∀ b ∈ Bq, θ b ∈ Bq := by
    intro b hb
    show θ ((⟨b, hb⟩ : Bq) : E) ∈ Bq
    rw [hθV]
    exact (V ⟨b, hb⟩).2
  have hθVL : θ ∈ LocalGoodness.fracPreservingSubmodule K F D := by
    refine ⟨hθF, fun z hz => ?_⟩
    have hz' : z ∈ InvariantIdeals.fractionFieldIn Bq := by rw [hfrEq]; exact hz
    have := InvariantIdeals.der_mem_fractionFieldIn Bq θ hθB hz'
    rw [hfrEq] at this
    exact this
  have hfD : ({(f : E)} : Set E) ⊆ D := by
    rintro z hz
    rw [Set.mem_singleton_iff] at hz
    rw [hz]; exact f.2
  obtain ⟨d, hdD, hd0, hdT⟩ := LocalGoodness.exists_smul_mem_foliationLogDerivationExtensions K F D hD hfD hθVL
  let c : Fin (Module.finrank K F) → E := fun i => ((bE.repr ⟨d • θ, hdT⟩ i : D) : E) / d
  have hcF : ∀ i, c i ∈ InvariantIdeals.fractionFieldIn D := fun i =>
    div_mem (InvariantIdeals.mem_fractionFieldIn_of_mem D (bE.repr ⟨d • θ, hdT⟩ i).2) (InvariantIdeals.mem_fractionFieldIn_of_mem D hdD)
  have hθc : ∀ z, θ z = ∑ i, c i * θb i z := by
    intro z
    have h1 := sharpBasis_expand_apply K F D {(f : E)} bE (d • θ) hdT z
    rw [Derivation.smul_apply, smul_eq_mul] at h1
    have e : θ z = d⁻¹ * (d * θ z) := by field_simp
    rw [e, h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [c, θb]; ring

  have hcB : ∀ i, c i ∈ Bq := by
    intro i
    by_contra hci
    have hciF : c i ∈ InvariantIdeals.fractionFieldIn Bq := by rw [hfrEq]; exact hcF i
    obtain ⟨Q, hQ, -, ν, hdiv, hO, hcQ⟩ := InvariantIdeals.exists_heightOne_divisorial_not_mem Bq hBfg hnorm hciF hci
    haveI := hQ
    by_cases hfQ : ∃ a ∈ Q, (a : E) = (f : E)
    ·
      obtain ⟨l, hlQ⟩ := (hT1 Q hQ).1 hfQ
      have hxl0 := boundaryElement_ne_zero D Bq f hf0 x hT1 l
      obtain ⟨bl, hbl⟩ := Ideal.mem_span_singleton'.1 (hlogV l)
      have hθxl : θ ((x l : Bq) : E) = (bl : E) * ((x l : Bq) : E) := by
        rw [hθV (x l), ← hbl]; rfl
      have hlam : θ ∈ InvariantIdeals.valuationLogDerivations (InvariantIdeals.fractionFieldIn Bq) ν := by
        refine InvariantIdeals.mem_valuationLogDerivations_of_heightOne Bq {((x l : Bq) : E)} ?_ ν hdiv Q hQ ?_ hO
          ⟨_, Set.mem_singleton _, hxl0⟩ θ hθB ?_
        · intro z hz
          rw [Set.mem_singleton_iff] at hz
          rw [hz]; exact (x l).2
        · intro z hz hzP
          rw [Set.mem_singleton_iff] at hzP
          subst hzP
          exact hlQ
        · intro y hy hys
          rw [LocalGoodness.mem_span_iff_spanIn] at hys ⊢
          obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hys
          refine Submodule.mem_span_singleton.2 ⟨a * bl + ⟨θ a, hθB _ a.2⟩, ?_⟩
          show (((a * bl + ⟨θ a, hθB _ a.2⟩ : Bq) : E)) * ((x l : Bq) : E) = θ ((a : E) * ((x l : Bq) : E))
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hθxl]
          push_cast
          ring
      have hLmu : θ ∈ InvariantIdeals.foliationValuationLattice K F (InvariantIdeals.fractionFieldIn Bq) ν := ⟨hθF, hlam⟩
      have hpg2 : ∀ μ : AddValuation (InvariantIdeals.fractionFieldIn D) (WithTop ℤ),
          InvariantIdeals.IsDivisorialCenteredOver (InvariantIdeals.fractionFieldIn D) D {(f : E)} μ →
          InvariantIdeals.foliationValuationLattice K F (InvariantIdeals.fractionFieldIn D) μ ⊆
            InvariantIdeals.derivationSpan (InvariantIdeals.valuationRingIn (InvariantIdeals.fractionFieldIn D) μ) (InvariantIdeals.foliationLogDerivationExtensions K F D {(f : E)}) := hG.2
      rw [← hfrEq] at hpg2
      have hcent : InvariantIdeals.IsDivisorialCenteredOver (InvariantIdeals.fractionFieldIn Bq) D {(f : E)} ν := by
        refine ⟨hdiv, fun z hz => ?_, fun z hz => ?_⟩
        · rw [hO]; exact InvariantIdeals.self_le_localizationAt Bq Q (hDB hz)
        · rw [Set.mem_singleton_iff] at hz
          subst hz
          obtain ⟨⟨a, haB⟩, haQ, hae⟩ := hfQ
          have hpos := InvariantIdeals.pos_of_mem_prime Bq Q hQ ν hO ⟨a, haB⟩ haQ
          simp only at hae
          subst hae
          exact ⟨_, hpos⟩
      obtain ⟨m, e, δ, he, hδ, hθe⟩ := hpg2 ν hcent hLmu
      have hmem := sharpBasis_coeff_mem_of_span K F D {(f : E)} bE (Desingularization.LogRegularModels.localizationAt Bq Q)
        (fun z hz => InvariantIdeals.self_le_localizationAt Bq Q (hDB hz))
        (fun z hz => by
          obtain ⟨a, b, -, rfl⟩ := (InvariantIdeals.mem_localizationAt_iff_div hQ).1 hz
          rw [← hfrEq]
          exact div_mem (InvariantIdeals.mem_fractionFieldIn_of_mem Bq a.2) (InvariantIdeals.mem_fractionFieldIn_of_mem Bq b.2))
        θ c hcF hθc e δ (fun j => by have := he j; rw [hO] at this; exact this) hδ
        (fun z => by rw [hθe, derivation_finsetSum_apply]; rfl)
      exact hcQ (hmem i)
    ·
      obtain ⟨Pr, hPr, hfPr, -, heq⟩ := chart_localization_eq_of_boundary_not_mem R P k E K F L D hD f Bq r x H Q hfQ
      haveI := hPr
      have heq' : Desingularization.LogRegularModels.localizationAt Bq Q = Desingularization.LogRegularModels.localizationAt D Pr := by
        rw [← InvariantIdeals.localizationAt_ideal_eq_localizationAt hQ, ← InvariantIdeals.localizationAt_ideal_eq_localizationAt hPr]; exact heq
      obtain ⟨G, hGD⟩ := id hD
      have hsC : ∀ y ∈ G, y ∈ D := fun y hy => hGD ▸ Algebra.subset_adjoin hy
      have hden : ∀ y ∈ G, ∃ a b : D, b ∉ Pr ∧ θ y = (a : E) / b := by
        intro y hy
        have h1 : θ y ∈ Desingularization.LogRegularModels.localizationAt Bq Q := InvariantIdeals.self_le_localizationAt Bq Q (hθB y (hDB (hsC y hy)))
        rw [heq'] at h1
        exact (InvariantIdeals.mem_localizationAt_iff_div hPr).1 h1
      choose! a b hb he using hden
      let s : D := ∏ y ∈ G, b y
      have hsPr : s ∉ Pr := by
        intro h
        obtain ⟨y, hy, hyP⟩ := (hPr.prod_mem_iff).1 h
        exact hb y hy hyP
      have hsE : ((s : D) : E) = ∏ y ∈ G, ((b y : D) : E) := by simp [s]
      have hgen : ∀ y ∈ G, ((s : D) : E) * θ y ∈ D := by
        intro y hy
        have hb0 : ((b y : D) : E) ≠ 0 := fun h0 =>
          hb y hy (by rw [show b y = 0 from Subtype.ext h0]; exact Pr.zero_mem)
        rw [hsE, ← Finset.mul_prod_erase G (fun y => ((b y : D) : E)) hy, he y hy]
        have e : ((b y : D) : E) * (∏ z ∈ G.erase y, ((b z : D) : E)) * (((a y : D) : E) / ((b y : D) : E)) =
            (∏ z ∈ G.erase y, ((b z : D) : E)) * ((a y : D) : E) := by
          field_simp
        rw [e]
        exact mul_mem (prod_mem fun z _ => (b z).2) (a y).2
      have hspres : ∀ w ∈ D, ((s : D) : E) * θ w ∈ D := by
        intro w hw
        rw [← hGD] at hw
        induction hw using Algebra.adjoin_induction with
        | mem y hy => exact hgen y hy
        | algebraMap q => rw [Derivation.map_algebraMap, mul_zero]; exact zero_mem _
        | add y z _ _ hy hz => rw [map_add, mul_add]; exact add_mem hy hz
        | mul y z hy' hz' hy hz =>
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add]
          have e1 : ((s : D) : E) * (y * θ z) = y * (((s : D) : E) * θ z) := by ring
          have e2 : ((s : D) : E) * (z * θ y) = z * (((s : D) : E) * θ y) := by ring
          rw [e1, e2]
          exact add_mem (mul_mem (hGD ▸ hy') hz) (mul_mem (hGD ▸ hz') hy)
      have hT : (((f : D) : E) * ((s : D) : E)) • θ ∈ InvariantIdeals.foliationLogDerivationExtensions K F D {(f : E)} := by
        rw [InvariantIdeals.mem_foliationLogDerivationExtensions_iff]
        refine ⟨Submodule.smul_mem _ _ hθF, fun w hw => ?_, fun w hw _ => ?_⟩
        · rw [Derivation.smul_apply, smul_eq_mul, mul_assoc]; exact mul_mem f.2 (hspres w hw)
        · rw [Derivation.smul_apply, smul_eq_mul, mul_assoc, mul_comm]
          have hf' : ((f : D) : E) ∈ spanIn D {((f : D) : E)} :=
            LocalGoodness.mem_span_iff_spanIn.2 (Submodule.subset_span rfl)
          have := Submodule.smul_mem (Submodule.span D ({((f : D) : E)} : Set E))
            (⟨((s : D) : E) * θ w, hspres w hw⟩ : D) hf'
          rwa [Subalgebra.smul_def, smul_eq_mul] at this
      have hfs : f * s ∉ Pr := fun h => (hPr.mem_or_mem h).elim hfPr hsPr
      have hinv : (((f : D) : E) * ((s : D) : E))⁻¹ ∈ Desingularization.LogRegularModels.localizationAt D Pr := by
        have := InvariantIdeals.inv_mem_localizationAt_of_not_mem (p := Pr) (f * s) hfs
        simpa using this
      have hf0E : ((f : D) : E) ≠ 0 := fun h => hf0 (Subtype.ext h)
      have hs0E : ((s : D) : E) ≠ 0 := fun h =>
        hsPr (by rw [show s = 0 from Subtype.ext h]; exact Pr.zero_mem)
      have hmem := sharpBasis_coeff_mem_of_span K F D {(f : E)} bE (Desingularization.LogRegularModels.localizationAt D Pr) (fun z hz => InvariantIdeals.self_le_localizationAt D Pr hz)
        (fun z hz => by
          obtain ⟨a, b, -, rfl⟩ := (InvariantIdeals.mem_localizationAt_iff_div hPr).1 hz
          exact div_mem (InvariantIdeals.mem_fractionFieldIn_of_mem D a.2) (InvariantIdeals.mem_fractionFieldIn_of_mem D b.2))
        θ c hcF hθc (m := 1) (fun _ => (((f : D) : E) * ((s : D) : E))⁻¹)
        (fun _ => (((f : D) : E) * ((s : D) : E)) • θ) (fun _ => hinv) (fun _ => hT)
        (fun z => by
          rw [Fin.sum_univ_one, Derivation.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ (mul_ne_zero hf0E hs0E)])
      have := hmem i
      rw [← heq'] at this
      exact hcQ this
  refine ⟨Module.finrank K F, c, θb, hcB, hθbT, fun b => ?_⟩
  rw [← hθV b]
  exact hθc b

end Foliation.AllRanks.Global.Assembly
