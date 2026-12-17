import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.ParameterCount
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.SpecialFiberResidueCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.ResidueBasisAndParameters
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.PolytopeMonoid
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries IsLocalRing
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodnessDescendsFromGenericTranslate
universe u

section
variable {k : Type u} [Field k] (vk : Valuation k NNReal)

def integerMaximalIdeal : Ideal vk.integer where
  carrier := {a | vk (a : k) < 1}
  add_mem' := fun {a b} ha hb => vk.map_add_lt ha hb
  zero_mem' := by show vk ((0 : vk.integer) : k) < 1; simp
  smul_mem' := fun c x hx => by
    show vk ((c * x : vk.integer) : k) < 1
    rw [Subring.coe_mul, map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right c.2 zero_le hx

theorem valuation_eq_one_of_notMem_integerMaximalIdeal {a : vk.integer} (h : a ∉ integerMaximalIdeal vk) : vk (a : k) = 1 :=
  le_antisymm a.2 (not_lt.1 h)

instance instIsMaximalIntegerMaximalIdeal : (integerMaximalIdeal vk).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => ?_, fun J x _ hx hxJ => ?_⟩
  · have h1 : vk ((1 : vk.integer) : k) < 1 := h
    simp at h1
  · have h1 := valuation_eq_one_of_notMem_integerMaximalIdeal vk hx
    have hx0 : (x : k) ≠ 0 := fun h0 => by rw [h0, map_zero] at h1; exact zero_ne_one h1
    have h2 : (⟨(x : k)⁻¹, by show vk _ ≤ 1; rw [map_inv₀, h1, inv_one]⟩ : vk.integer) * x = 1 :=
      Subtype.ext (inv_mul_cancel₀ hx0)
    rw [← h2]; exact J.mul_mem_left _ hxJ

theorem perfectField_quotient_integerMaximalIdeal [IsAlgClosed k] : @PerfectField (vk.integer ⧸ integerMaximalIdeal vk) (Ideal.Quotient.field (integerMaximalIdeal vk)) := by
  letI : Field (vk.integer ⧸ integerMaximalIdeal vk) := Ideal.Quotient.field (integerMaximalIdeal vk)
  obtain ⟨p, hp⟩ := ExpChar.exists (vk.integer ⧸ integerMaximalIdeal vk)
  haveI := hp
  haveI : PerfectRing (vk.integer ⧸ integerMaximalIdeal vk) p := PerfectRing.ofSurjective _ p fun x => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (a : k) (expChar_pos (vk.integer ⧸ integerMaximalIdeal vk) p)
    have hvb : vk b ≤ 1 := by
      rw [← pow_le_one_iff_of_nonneg zero_le (expChar_pos (vk.integer ⧸ integerMaximalIdeal vk) p).ne', ← map_pow, hb]
      exact a.2
    refine ⟨Ideal.Quotient.mk _ ⟨b, hvb⟩, ?_⟩
    rw [frobenius_def, ← map_pow]
    exact congrArg _ (Subtype.ext hb)
  exact PerfectRing.toPerfectField _ p
end

variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem existsResidueBasisAndParametersAtPoint_of_isAlgClosed [IsAlgClosed k] (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (hK : CoeffPreservationProperties vk) : ExistsResidueBasisAndParametersAtPoint vk := by
  intro K _ _ σ _ τ z ξ π hmove hlev hpt hkeep hgen hsub hne hext hrad hvert hprin hpkeep hrξ c e' he'
  classical
  have H : Hypotheses τ z ξ π := ⟨hmove, hlev, hpt, hkeep, hgen, hsub, hne, hext, hrad, hvert, hprin, hpkeep, hrξ⟩
  obtain ⟨hloc, -, -, -, -, -, hess⟩ := hB.pt hpt
  haveI : IsLocalRing z := hB.loc_iff.mp hloc
  haveI : Algebra.EssFiniteType vk.integer z := hess
  have hmax : ∀ f : z, (f : K) ∈ nonunitsIn z ↔ f ∈ maximalIdeal z := fun f => by
    rw [mem_maximalIdeal, mem_nonunits_iff, ← hB.isU_iff]
    exact ⟨fun h => h.2, fun h => ⟨f.2, h⟩⟩
  have hϖ0 : (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ≠ 0 := Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne
  have hkz : ¬ ∀ a : k, algebraMap k K a ∈ z := fun hall =>
    hvert.2 ⟨hvert.1, (_root_.map_ne_zero _).2 hϖ0, by rw [← map_inv₀]; exact hall _⟩
  have hϖξ : ¬ IsUnitIn ξ (algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk)) := by
    intro hU
    obtain ⟨d, hd⟩ := (hgen.2 _ hvert.1).1 hU
    have h1 : τ (algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk)) = C (algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk)) := by
      rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply]
    rw [h1, coeff_C] at hd
    split_ifs at hd
    · exact hvert.2 hd
    · exact hd.2.1 rfl
  have hm0 : 0 < c.m := by
    by_contra h0
    have h1 := (c.hor (by omega)).2
    exact hϖξ ⟨h1 _, (_root_.map_ne_zero _).2 hϖ0, by rw [← map_inv₀]; exact h1 _⟩
  set E : Set K := {f | ∃ q ∈ polytopeMonoid vk c.t, q.1 ≠ 0 ∧ (q.1⁻¹, -q.2) ∉ polytopeMonoid vk c.t ∧ f = monomialTerm e' q} with hEdef
  have hnuξ : ∀ q ∈ polytopeMonoid vk c.t, q.1 ≠ 0 → (q.1⁻¹, -q.2) ∉ polytopeMonoid vk c.t → monomialTerm c.e q ∈ nonunitsIn ξ := fun q hq h0 hi => by
    rw [c.maxl]; exact Submodule.subset_span (Or.inl ⟨q, hq, h0, hi, rfl⟩)
  have hEz : E ⊆ nonunitsIn z := by
    rintro _ ⟨q, hq, h0, hi, rfl⟩
    obtain ⟨h1, -, h3⟩ := he' q hq h0
    exact ⟨h1.1, fun hU => (hnuξ q hq h0 hi).2 (h3.2 hU)⟩
  have hEs : ∀ f ∈ E, ScalesByUnit z τ f := by
    rintro _ ⟨q, hq, h0, -, rfl⟩
    exact H.scalesByUnit_of_mem_monomials hK (he' q hq h0).1
  have hEξ : ∀ q ∈ polytopeMonoid vk c.t, q.1 ≠ 0 → (q.1⁻¹, -q.2) ∉ polytopeMonoid vk c.t → monomialTerm c.e q ∈ span ξ E := by
    intro q hq h0 hi
    obtain ⟨h1, h2, -⟩ := he' q hq h0
    have h3 : monomialTerm c.e q = monomialTerm c.e q / monomialTerm e' q * monomialTerm e' q := (div_mul_cancel₀ _ h1.2.1).symm
    rw [h3]
    exact Submodule.smul_mem _ (⟨_, h2.1⟩ : ξ) (Submodule.subset_span ⟨q, hq, h0, hi, rfl⟩)
  let E' : Set z := {f | (f : K) ∈ E}
  have hE' : E' ⊆ maximalIdeal z := fun f hf => (hmax f).mp (hEz hf)
  have h𝔪Z : ∀ a ∈ integerMaximalIdeal vk, algebraMap vk.integer z a ∈ maximalIdeal z := fun a ha =>
    (hmax _).1 (RegularityOfSemistableCharts.algebraMap_mem_nonunitsIn_of_valuation_lt_one z hkz ha)
  have h𝔪E : ∀ a ∈ integerMaximalIdeal vk, algebraMap vk.integer z a ∈ Ideal.span E' := by
    intro a ha
    by_cases ha0 : (a : k) = 0
    · have : algebraMap vk.integer z a = 0 := by
        rw [show a = 0 from Subtype.ext ha0, map_zero]
      rw [this]; exact Ideal.zero_mem _
    · refine Ideal.subset_span ?_
      show ((algebraMap vk.integer z a : z) : K) ∈ E
      refine ⟨((a : k), 0), Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.const_mem_polytopeMonoid a.2, ha0, fun hcon => ?_, ?_⟩
      · have h1 := hcon ⟨0, hm0⟩
        simp only [neg_zero, Pi.zero_apply, zpow_zero, Finset.prod_const_one, Units.val_one, mul_one, map_inv₀] at h1
        have h2 : vk (a : k) < 1 := ha
        have h3 : vk (a : k) ≠ 0 := (Valuation.ne_zero_iff _).2 ha0
        exact absurd h1 (not_le.2 ((one_lt_inv₀ (pos_iff_ne_zero.2 h3)).2 h2))
      · show algebraMap k K (a : k) = monomialTerm e' ((a : k), 0)
        simp [monomialTerm]
  obtain ⟨κ, iF, iA, r, hker, -, d', w, hi, hii, t, D, hP, hkill, hind, y, hy⟩ :=
    exists_residue_coords_derivations_of_essFiniteType (O := vk.integer) (Z := z) (integerMaximalIdeal vk) (perfectField_quotient_integerMaximalIdeal vk) h𝔪Z E' hE' h𝔪E
  have hres0 : ∀ x : z, (x : K) ∈ nonunitsIn z → r x = 0 := fun x hx => (hker x).2 ((hmax x).1 hx)
  have hresU : ∀ x : z, IsUnitIn z (x : K) → r x ≠ 0 := fun x hx h0 => ((hmax x).2 ((hker x).1 h0)).2 hx
  have hUr : ∀ x : z, r x ≠ 0 → IsUnitIn z (x : K) := fun x hx => by
    by_contra hU; exact hx (hres0 x ⟨x.2, hU⟩)
  have hbound := H.le_numFreeParameters_add_numResidueLifts hB r hres0 hresU c E hEs hEz hEξ D hP (fun j f hf => hkill j f hf) hind
  have hcoe : ∀ {ι : Type} (v : ι → z) (q : MvPolynomial ι vk.integer),
      MvPolynomial.aeval (fun i => (v i : K)) (MvPolynomial.map (algebraMap vk.integer k) q) =
        ((MvPolynomial.aeval v q : z) : K) := fun v q => by
    rw [MvPolynomial.aeval_map_algebraMap]; exact aeval_coe_eq_coe_aeval z v q
  have helim : ∀ f : z, (fun o : Option (Fin d') => Option.elim o (f : K) fun i => (w i : K)) =
      fun o => ((Option.elim o f w : z) : K) := fun f => by
    funext o; cases o <;> rfl
  have hsepz : ∀ f ∈ z, ∃ q : MvPolynomial (Option (Fin d')) k, IsPrimitive vk q ∧
      MvPolynomial.aeval (fun o => Option.elim o f fun i => (w i : K)) q ∈ nonunitsIn z ∧
      IsUnitIn z (MvPolynomial.aeval (fun o => Option.elim o f fun i => (w i : K)) (MvPolynomial.pderiv none q)) := by
    intro f hf
    obtain ⟨q, ⟨n, hn⟩, hq0, hq1⟩ := hii ⟨f, hf⟩
    refine ⟨MvPolynomial.map (algebraMap vk.integer k) q,
      ⟨fun m => by rw [MvPolynomial.coeff_map]; exact (q.coeff m).2,
        n, by rw [MvPolynomial.coeff_map]; exact valuation_eq_one_of_notMem_integerMaximalIdeal vk hn⟩, ?_, ?_⟩
    · rw [helim ⟨f, hf⟩, hcoe]
      exact (hmax _).2 ((hker _).1 hq0)
    · rw [MvPolynomial.pderiv_map, helim ⟨f, hf⟩, hcoe]
      exact hUr _ hq1
  let y' : Fin (c.c + c.d - d') → K := fun i => if h : (i : ℕ) < t then (y ⟨i, h⟩ : K) else 0
  refine ⟨d', fun i => (w i : K), ⟨fun p hp => ?_, fun f hf => ?_⟩, fun f hf => ?_, by omega, y',
    Set.Subset.antisymm ?_ ?_⟩
  · obtain ⟨p₀, rfl⟩ := RegularityOfSemistableCharts.exists_map_eq_of_valuation_coeff_le_one p hp.1
    obtain ⟨n, hn⟩ := hp.2
    rw [hcoe]
    refine hUr _ (hi p₀ ⟨n, fun hmem => ?_⟩)
    rw [MvPolynomial.coeff_map] at hn
    exact absurd hn (ne_of_lt hmem)
  · obtain ⟨q, hq, h1, -⟩ := hsepz f hf
    exact ⟨q, hq, h1⟩
  · obtain ⟨q, hq, h1, h2⟩ := hsepz f hf
    exact ⟨q, hq.1, h1, h2⟩
  · intro x hx
    have hxm : (⟨x, hx.1⟩ : z) ∈ Ideal.span (E' ∪ Set.range y) := by rw [hy]; exact (hmax _).mp hx
    change (⟨x, hx.1⟩ : z) ∈ Submodule.span z (E' ∪ Set.range y) at hxm
    suffices h : ∀ u ∈ Submodule.span z (E' ∪ Set.range y), (u : K) ∈ span z (E ∪ Set.range y') from h _ hxm
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      rcases hu with hu | ⟨j, rfl⟩
      · exact Submodule.subset_span (Or.inl hu)
      · refine Submodule.subset_span (Or.inr ⟨⟨j, by omega⟩, ?_⟩)
        simp [y', j.2]
    | zero => exact Submodule.zero_mem _
    | add u v _ _ hu hv => exact Submodule.add_mem _ hu hv
    | smul a u _ hu => exact Submodule.smul_mem _ a hu
  · have hsub' : E ∪ Set.range y' ⊆ nonunitsIn z := by
      rintro f (hf | ⟨i, rfl⟩)
      · exact hEz hf
      · simp only [y']
        split_ifs with h
        · refine (hmax _).mpr ?_
          rw [← hy]; exact Ideal.subset_span (Or.inr ⟨_, rfl⟩)
        · exact ⟨zero_mem z, fun h => h.2.1 rfl⟩
    calc span z (E ∪ Set.range y') ⊆ span z (nonunitsIn z) := Submodule.span_mono hsub'
      _ = nonunitsIn z := hB.nonU_add hloc

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
