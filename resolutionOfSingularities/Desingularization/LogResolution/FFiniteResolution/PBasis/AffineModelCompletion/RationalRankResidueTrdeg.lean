import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.CompletionChartPropositions
import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.AlgebraicIndependentSubalgebra
import Desingularization.LogResolution.ValuationCharts.ResidueTranscendence
import Desingularization.LogResolution.AbhyankarInequality.AbhyankarInequality
import Desingularization.LogResolution.FFiniteResolution.GroundChange.PBasisMonomial
open scoped NNReal
open IntermediateField

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

open Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.LocalMonomialization

universe u

theorem isAlgebraic_of_injective_comp_eq {K R₁ R₂ : Type*} [Field K] [CommRing R₁] [CommRing R₂] [Algebra R₁ K] [Algebra R₂ K]
    (f : R₁ →+* R₂) (hf : Function.Injective f) (hc : (algebraMap R₂ K).comp f = algebraMap R₁ K) {x : K}
    (hx : IsAlgebraic R₁ x) : IsAlgebraic R₂ x := by
  obtain ⟨q, hq0, hq⟩ := hx
  refine ⟨q.map f, (Polynomial.map_ne_zero_iff hf).2 hq0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hc, ← Polynomial.aeval_def]
  exact hq

section
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {k₁ : Type u} [Field k₁] [Algebra k₁ Ω]
  (hw : ∀ c : k₁, c ≠ 0 → w (algebraMap k₁ Ω c) = 1) {κr : Type u} [Field κr] [Algebra k₁ κr]
  (ρ : valuationSubalgebra hw →ₐ[k₁] κr) (hρ : ∀ f : valuationSubalgebra hw, ρ f = 0 ↔ w f < 1)

include hρ in
theorem residue_eq_of_valuation_sub_lt_one (a b : valuationSubalgebra hw) (h : w ((a : Ω) - b) < 1) : ρ a = ρ b := by
  rw [← sub_eq_zero, ← map_sub, hρ]; exact h

def residueMapOfNormOne {κ₂ : Subfield Ω} (hw2 : ∀ c : κ₂, c ≠ 0 → w (c : Ω) = 1) : κ₂ →+* κr :=
  ρ.toRingHom.comp
    { toFun := fun c => ⟨(c : Ω), by
        show w (c : Ω) ≤ 1
        by_cases hc : c = 0
        · simp [hc]
        · exact (hw2 c hc).le⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

include hρ in
theorem algebraicIndependentResidues_iff_residueMapOfNormOne {κ₂ : Subfield Ω} (hw2 : ∀ c : κ₂, c ≠ 0 → w (c : Ω) = 1) {m : ℕ} (W : Fin m → valuationSubalgebra hw) :
    letI := (residueMapOfNormOne hw ρ hw2).toAlgebra
    Desingularization.AlgebraicIndependentResidues κ₂ w (fun l => (W l : Ω)) ↔ AlgebraicIndependent κ₂ (fun l => ρ (W l)) := by
  letI := (residueMapOfNormOne hw ρ hw2).toAlgebra
  let ι₂ : κ₂ →+* valuationSubalgebra hw :=
    { toFun := fun c => ⟨(c : Ω), by
        show w (c : Ω) ≤ 1
        by_cases hc : c = 0
        · simp [hc]
        · exact (hw2 c hc).le⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have key : ∀ P : MvPolynomial (Fin m) κ₂, MvPolynomial.aeval (fun l => (W l : Ω)) P =
      ((MvPolynomial.eval₂Hom ι₂ W P : valuationSubalgebra hw) : Ω) := by
    intro P
    rw [MvPolynomial.aeval_def, MvPolynomial.coe_eval₂Hom]
    have := MvPolynomial.hom_eval₂ (p := P) ι₂ (valuationSubalgebra hw).val.toRingHom W
    rw [show ((MvPolynomial.eval₂ ι₂ W P : valuationSubalgebra hw) : Ω) = (valuationSubalgebra hw).val.toRingHom (MvPolynomial.eval₂ ι₂ W P)
      from rfl, this]
    rfl
  have key2 : ∀ P : MvPolynomial (Fin m) κ₂, MvPolynomial.aeval (fun l => ρ (W l)) P =
      ρ (MvPolynomial.eval₂Hom ι₂ W P) := by
    intro P
    rw [MvPolynomial.aeval_def, MvPolynomial.coe_eval₂Hom]
    have := MvPolynomial.hom_eval₂ (p := P) ι₂ ρ.toRingHom W
    rw [show ρ (MvPolynomial.eval₂ ι₂ W P) = ρ.toRingHom (MvPolynomial.eval₂ ι₂ W P) from rfl, this]
    rfl
  rw [algebraicIndependent_iff]
  constructor
  · intro h P hP
    by_contra hne
    have h1 := h P hne
    rw [key2, hρ, ← key, h1] at hP
    exact lt_irrefl _ hP
  · intro h P hne
    rw [key]
    rcases (show w (MvPolynomial.eval₂Hom ι₂ W P : Ω) ≤ 1 from (MvPolynomial.eval₂Hom ι₂ W P).2).lt_or_eq
      with hlt | heq
    · exact absurd (h P (by rw [key2, hρ]; exact hlt)) hne
    · exact heq

end

variable (p : ℕ) [Fact p.Prime]

theorem ratRankEqAndResTrdeg : RatRankEqAndResTrdeg.{u} p := by
  intro Ω _ _ _ w _ κ₁ L₁ κ₂ L₂ hL1 hL2 h12 h21
  refine ⟨Desingularization.LogResolution.FFiniteRings.GroundFieldChange.rationalRank_eq_of_inValuationClosure w h12 h21, ?_⟩
  intro R W₂ hW₂ hR1 hRW hRk
  classical
  have hw₁ : ∀ c : κ₁, c ≠ 0 → w (algebraMap κ₁ Ω c) = 1 := fun c hc => hL1.2.1 c hc
  have hw₂ : ∀ c : κ₂, c ≠ 0 → w (c : Ω) = 1 := fun c hc => hL2.2.1 c hc
  have hw₂' : ∀ c : κ₂, c ≠ 0 → w (algebraMap κ₂ Ω c) = 1 := hw₂
  haveI : Algebra.EssFiniteType κ₁ L₁ := hL1.1
  haveI : Algebra.EssFiniteType κ₂ L₂ := hL2.1
  obtain ⟨W₁, hW₁⟩ := Desingularization.LogResolution.Henselization.AbhyankarIndependence.exists_algebraicIndependentResidues_residueTrdeg_restrict (w := w) hw₁ L₁
  have hbd₂ := (Desingularization.LogResolution.Henselization.AbhyankarIndependence.bddAbove_card_independent_values_residues (w := w) hw₂' L₂).2
  obtain ⟨κr, _, _, ρ, -, hρ⟩ := Desingularization.LogResolution.LocalMonomialization.exists_surjective_residue_algHom hw₁
  letI alg2 : Algebra κ₂ κr := (residueMapOfNormOne hw₁ ρ hw₂).toAlgebra
  have hW₂Ω := (Desingularization.LogResolution.Henselization.AbhyankarIndependence.algebraicIndependentResidues_restrict_iff W₂).1 hW₂
  have hW₂1 := Desingularization.LogResolution.LocalMonomialization.ResidueIndependence.valuation_eq_one hW₂Ω
  let V₂ : Fin (Desingularization.residueTrdeg κ₂ (Desingularization.restrict w L₂)) → valuationSubalgebra hw₁ := fun i => ⟨((W₂ i : L₂) : Ω), (hW₂1 i).le⟩
  have hV₂ : AlgebraicIndependent κ₂ (fun i => ρ (V₂ i)) := (algebraicIndependentResidues_iff_residueMapOfNormOne hw₁ ρ hρ hw₂ V₂).1 hW₂Ω
  have hmax : ∀ (y : Ω) (hy : y ∈ L₂) (hy1 : w y ≤ 1),
      IsAlgebraic (Algebra.adjoin κ₂ (Set.range fun i => ρ (V₂ i))) (ρ ⟨y, hy1⟩) := by
    intro y hy hy1
    by_contra htr
    have hopt := (AlgebraicIndependent.option_iff (a := ρ ⟨y, hy1⟩)).2 ⟨hV₂, htr⟩
    let Y : Fin ((Desingularization.residueTrdeg κ₂ (Desingularization.restrict w L₂)) + 1) → L₂ := Fin.cons (⟨y, hy⟩ : L₂) W₂
    have hY1 : ∀ i, w ((Y i : L₂) : Ω) ≤ 1 := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hy1
      · simpa [Y] using (hW₂1 j).le
    let V' : Fin ((Desingularization.residueTrdeg κ₂ (Desingularization.restrict w L₂)) + 1) → valuationSubalgebra hw₁ := fun i => ⟨((Y i : L₂) : Ω), hY1 i⟩
    have hV' : AlgebraicIndependent κ₂ (fun i => ρ (V' i)) := by
      have h3 := hopt.comp (finSuccEquiv (Desingularization.residueTrdeg κ₂ (Desingularization.restrict w L₂))) (finSuccEquiv (Desingularization.residueTrdeg κ₂ (Desingularization.restrict w L₂))).injective
      convert h3 using 1
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Function.comp_apply, finSuccEquiv_zero, Option.elim_none]
        congr 1
      · simp only [Function.comp_apply, finSuccEquiv_succ, Option.elim_some]
        congr 1
    have hR' := (algebraicIndependentResidues_iff_residueMapOfNormOne hw₁ ρ hρ hw₂ V').2 hV'
    have hmem : (Desingularization.residueTrdeg κ₂ (Desingularization.restrict w L₂)) + 1 ∈ {m | ∃ W : Fin m → L₂, Desingularization.AlgebraicIndependentResidues κ₂ (Desingularization.restrict w L₂) W} :=
      ⟨Y, (Desingularization.LogResolution.Henselization.AbhyankarIndependence.algebraicIndependentResidues_restrict_iff Y).2 hR'⟩
    have := le_csSup hbd₂ hmem
    have h4 : (Desingularization.residueTrdeg κ₂ (Desingularization.restrict w L₂)) = sSup {m | ∃ W : Fin m → L₂, Desingularization.AlgebraicIndependentResidues κ₂ (Desingularization.restrict w L₂) W} := rfl
    omega
  let Rv : Subalgebra κ₁ (valuationSubalgebra hw₁) := (R.map L₁.val).comap (valuationSubalgebra hw₁).val
  let B : Subalgebra κ₁ κr := Rv.map ρ
  have hBmem : ∀ r : R, ρ ⟨((r : L₁) : Ω), hR1 r⟩ ∈ B := fun r =>
    Subalgebra.mem_map.2 ⟨⟨_, hR1 r⟩, Subalgebra.mem_map.2 ⟨r, r.2, rfl⟩, rfl⟩
  have hsub : ∀ x ∈ Algebra.adjoin κ₂ (Set.range fun i => ρ (V₂ i)), x ∈ B := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      obtain ⟨r, hr⟩ := hRW i
      show ρ (V₂ i) ∈ B
      rw [← residue_eq_of_valuation_sub_lt_one hw₁ ρ hρ ⟨_, hR1 r⟩ (V₂ i) hr]
      exact hBmem r
    | algebraMap c =>
      obtain ⟨r, hr⟩ := hRk c
      have hc1 : w (c : Ω) ≤ 1 := by
        by_cases hc : c = 0
        · simp [hc]
        · exact (hw₂ c hc).le
      have : algebraMap κ₂ κr c = ρ ⟨(c : Ω), hc1⟩ := rfl
      rw [this, ← residue_eq_of_valuation_sub_lt_one hw₁ ρ hρ ⟨_, hR1 r⟩ ⟨(c : Ω), hc1⟩ hr]
      exact hBmem r
    | add x y _ _ hx hy => exact B.add_mem hx hy
    | mul x y _ _ hx hy => exact B.mul_mem hx hy
  let f : Algebra.adjoin κ₂ (Set.range fun i => ρ (V₂ i)) →+* B :=
    { toFun := fun a => ⟨a, hsub a a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hfinj : Function.Injective f := fun a b h => Subtype.ext (congrArg (fun z : B => (z : κr)) h)
  have hfc : (algebraMap B κr).comp f = algebraMap (Algebra.adjoin κ₂ (Set.range fun i => ρ (V₂ i))) κr := by
    ext a; rfl
  have hW₁Ω := (Desingularization.LogResolution.Henselization.AbhyankarIndependence.algebraicIndependentResidues_restrict_iff W₁).1 hW₁
  have hW₁1 := Desingularization.LogResolution.LocalMonomialization.ResidueIndependence.valuation_eq_one hW₁Ω
  let V₁ : Fin (Desingularization.residueTrdeg κ₁ (Desingularization.restrict w L₁)) → valuationSubalgebra hw₁ := fun j => ⟨((W₁ j : L₁) : Ω), (hW₁1 j).le⟩
  have hV₁ : AlgebraicIndependent κ₁ (fun j => ρ (V₁ j)) := (Desingularization.LogResolution.LocalMonomialization.algebraicIndependentResidues_iff hw₁ ρ hρ V₁).1 hW₁Ω
  have halg : ∀ j, IsAlgebraic B (ρ (V₁ j)) := by
    intro j
    obtain ⟨y, hy, hyc⟩ := h12 ((W₁ j : L₁) : Ω) (W₁ j).2 1 one_pos
    have hy1 : w y ≤ 1 := by
      have e : y = ((W₁ j : L₁) : Ω) - (((W₁ j : L₁) : Ω) - y) := by ring
      rw [e]
      exact le_trans (w.map_sub _ _) (max_le (hW₁1 j).le hyc.le)
    rw [residue_eq_of_valuation_sub_lt_one hw₁ ρ hρ (V₁ j) ⟨y, hy1⟩ hyc]
    exact isAlgebraic_of_injective_comp_eq f hfinj hfc (hmax y hy hy1)
  obtain ⟨b, hb⟩ := exists_algebraicIndependent_subalgebra B (fun j => ρ (V₁ j)) hV₁ halg
  choose r hrR hrb using fun j => Subalgebra.mem_map.1 (b j).2
  choose s hsR hsr using fun j => Subalgebra.mem_map.1 ((Subalgebra.mem_comap _ _ _).1 (hrR j))
  refine ⟨fun j => ⟨s j, hsR j⟩, ?_⟩
  rw [Desingularization.LogResolution.Henselization.AbhyankarIndependence.algebraicIndependentResidues_restrict_iff]
  have h5 : Desingularization.AlgebraicIndependentResidues κ₁ w (fun j => (r j : Ω)) := by
    refine (Desingularization.LogResolution.LocalMonomialization.algebraicIndependentResidues_iff hw₁ ρ hρ r).2 ?_
    have : (fun j => ρ (r j)) = fun j => ((b j : B) : κr) := funext hrb
    rw [this]; exact hb
  convert h5 using 2 with j
  exact hsr j

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion
