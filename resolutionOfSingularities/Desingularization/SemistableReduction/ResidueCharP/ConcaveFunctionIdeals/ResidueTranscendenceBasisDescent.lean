import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.NonunitsSpanVertices
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.GroundReduction
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.TranscendenceDegreeFormField
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem valuation_coeff_pderiv_lt_one {σ : Type} (p : MvPolynomial σ g.Eb) (hp : ∀ m, g.vE (p.coeff m) < 1) (i : σ) (m : σ →₀ ℕ) :
    g.vE ((MvPolynomial.pderiv i p).coeff m) < 1 := by
  classical
  rw [p.as_sum, map_sum, MvPolynomial.coeff_sum]
  refine g.vE.map_sum_lt one_ne_zero fun n _ => ?_
  rw [MvPolynomial.pderiv_monomial, MvPolynomial.coeff_monomial]
  split_ifs
  · rw [map_mul]
    have h1 : g.vE (((n i : ℕ) : g.vE.integer) : g.Eb) ≤ 1 := ((n i : ℕ) : g.vE.integer).2
    have h2 : g.vE ((n i : ℕ) : g.Eb) ≤ 1 := by simpa using h1
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h2) (hp n)
  · simp

variable {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K}

theorem isUnitIn_sub_of_mem_nonunitsIn (hM : ∃ M : Submodule R K, (M : Set K) = nonunitsIn R) {x n : K} (hx : IsUnitIn R x) (hn : n ∈ nonunitsIn R) : IsUnitIn R (x - n) := by
  refine isUnitIn_of_not_mem_nonunitsIn (R.sub_mem hx.1 hn.1) fun h => ?_
  have := add_mem_nonunitsIn hM h hn
  rw [sub_add_cancel] at this
  exact this.2 hx

variable (hM : ∃ M : Submodule R K, (M : Set K) = nonunitsIn R) (hV : IsVertical g R) {d : ℕ} {W : Fin d → K} {W' : Fin d → L.FormField} (hW : ∀ i, L.incl (W' i) = W i)
include hM hV hW

theorem optionElim_inclusion (f : L.FormField) : (fun o : Option (Fin d) => L.incl (Option.elim o f W')) = fun o => Option.elim o (L.incl f) W := by
  funext o; cases o
  · rfl
  · exact hW _

theorem isResidueTranscendenceBasis_restrictSubalgebra (h : IsResidueTranscendenceBasis R W) : IsResidueTranscendenceBasis (L.restrictSubalgebra R) W' := by
  have hWf : (fun i => L.incl (W' i)) = W := funext hW
  have hWR : ∀ i, W' i ∈ L.restrictSubalgebra R := fun i => by
    have := (h.1 (MvPolynomial.X i) ⟨fun m => ?_, Finsupp.single i 1, ?_⟩).1
    · rw [MvPolynomial.aeval_X, ← hW] at this; exact this
    · classical
      rw [MvPolynomial.coeff_X']; split_ifs <;> simp
    · simp
  refine ⟨fun p hp => isUnitIn_restrictSubalgebra_of_inclusion_isUnitIn L R ?_, fun f hf => ?_⟩
  · rw [inclusion_aeval, hWf]; exact h.1 _ (L.toDiscreteSubfieldOver.isPrimitive_mapToGround hp)
  · obtain ⟨q, hq, hN⟩ := h.2 (L.incl f) hf
    obtain ⟨q₀, -, hd, hprim⟩ := L.toDiscreteSubfieldOver.exists_coeff_sub_lt_one_of_coeff_le_one q hq.1
    refine ⟨q₀, hprim hq, mem_nonunitsIn_restrictSubalgebra_of_inclusion_mem_nonunitsIn L R ?_⟩
    have hdiff := aeval_sub_inclusion_aeval_mem_nonunitsIn L R hV hM (fun o : Option (Fin d) => Option.elim o f W') (fun o => by cases o; exacts [hf, hWR _]) q q₀ hd
    rw [optionElim_inclusion L hM hV hW] at hdiff
    have := sub_mem_nonunitsIn hM hN hdiff
    rwa [sub_sub_cancel] at this

theorem exists_simpleRoot_poly_restrictSubalgebra (hWR : ∀ i, W' i ∈ L.restrictSubalgebra R)
    (h : ∀ f ∈ R, ∃ q : MvPolynomial (Option (Fin d)) g.Eb, (∀ n, g.vE (q.coeff n) ≤ 1) ∧
      MvPolynomial.aeval (fun o => Option.elim o f W) q ∈ nonunitsIn R ∧
      IsUnitIn R (MvPolynomial.aeval (fun o => Option.elim o f W) (MvPolynomial.pderiv none q))) :
    ∀ f ∈ L.restrictSubalgebra R, ∃ q : MvPolynomial (Option (Fin d)) L.E, (∀ n, L.valuation (q.coeff n) ≤ 1) ∧
      MvPolynomial.aeval (fun o => Option.elim o f W') q ∈ nonunitsIn (L.restrictSubalgebra R) ∧
      IsUnitIn (L.restrictSubalgebra R) (MvPolynomial.aeval (fun o => Option.elim o f W') (MvPolynomial.pderiv none q)) := by
  intro f hf
  obtain ⟨q, hq, hN, hU⟩ := h (L.incl f) hf
  obtain ⟨q₀, hq₀, hd, -⟩ := L.toDiscreteSubfieldOver.exists_coeff_sub_lt_one_of_coeff_le_one q hq
  have hx : ∀ o : Option (Fin d), Option.elim o f W' ∈ L.restrictSubalgebra R := fun o => by cases o; exacts [hf, hWR _]
  refine ⟨q₀, hq₀, mem_nonunitsIn_restrictSubalgebra_of_inclusion_mem_nonunitsIn L R ?_, isUnitIn_restrictSubalgebra_of_inclusion_isUnitIn L R ?_⟩
  · have hdiff := aeval_sub_inclusion_aeval_mem_nonunitsIn L R hV hM (fun o : Option (Fin d) => Option.elim o f W') hx q q₀ hd
    rw [optionElim_inclusion L hM hV hW] at hdiff
    have := sub_mem_nonunitsIn hM hN hdiff
    rwa [sub_sub_cancel] at this
  · rw [inclusion_aeval, optionElim_inclusion L hM hV hW]
    have hmap : L.toDiscreteSubfieldOver.mapToGround (MvPolynomial.pderiv none q₀) = MvPolynomial.pderiv none (L.toDiscreteSubfieldOver.mapToGround q₀) := by
      unfold DiscreteSubfieldOver.mapToGround; rw [MvPolynomial.pderiv_map]
    have hsm := aeval_mem_nonunitsIn_of_coeff_lt_one R hV hM (fun o => Option.elim o (L.incl f) W)
      (fun o => by have := hx o; rw [← congrFun (optionElim_inclusion L hM hV hW f) o]; exact this)
      (MvPolynomial.pderiv none (q - L.toDiscreteSubfieldOver.mapToGround q₀))
      (valuation_coeff_pderiv_lt_one _ (fun m => by rw [MvPolynomial.coeff_sub, DiscreteSubfieldOver.coeff_mapToGround]; exact hd m) none)
    have := isUnitIn_sub_of_mem_nonunitsIn hM hU hsm
    rw [map_sub, map_sub, sub_sub_cancel] at this
    rw [hmap]; exact this

end

end Desingularization.SemistableReduction.LevelIdeals
