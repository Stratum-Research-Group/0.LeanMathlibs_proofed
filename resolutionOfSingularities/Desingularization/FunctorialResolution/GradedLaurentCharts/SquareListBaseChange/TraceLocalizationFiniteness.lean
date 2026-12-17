import Desingularization.FunctorialResolution.GradedLaurentCharts.BaseChangeProperties
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.LocalizationAndBaseChange
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.EvenPowers
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.IdealDescent
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.OddElementDescent
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.TraceLocalizationFiniteness
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {c : K} {m : Fin r → ℤ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.colon_descends_of_fg (hc : c ≠ 0) (hs : (single m c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (D : Fin r) (hfg : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R).FG)
    (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (hh : ∀ g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R c m), h * (g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R c m) :
    ∃ M : ℕ, ∀ g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D R, h * (single m c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ M * (g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R := by
  refine hfg.elim fun T hT => ?_
  have ht : ∀ t ∈ T, ∃ N : ℕ, ∀ M, N ≤ M → h * (t : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * (single m c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ M ∈ R := by
    intro t htT
    have htI : t ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R := hT ▸ Ideal.subset_span htT
    have h1 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.mul_mem_of_mem_span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.le_monomialInverted (R := R) (c := c) (m := m)) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D R) h
      (fun g hg => hh ⟨g, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.le_monomialInverted (R := R) (c := c) (m := m) g.2⟩
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.oddElements_mono (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.le_monomialInverted (R := R) (c := c) (m := m)) hg)) t htI
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.exists_mul_pow_mem hc hs h1
  choose! Nf hNf using ht
  refine ⟨∑ t ∈ T, Nf t, fun g hg => ?_⟩
  have hgI : g ∈ Ideal.span (T : Set R) := hT.symm ▸ Ideal.subset_span hg
  refine _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.mul_mem_of_mem_span le_rfl (T : Set R) _ (fun t htT => ?_) g hgI
  rw [mul_right_comm]
  exact hNf t htT _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) htT)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.generator_descends_of_fg (hc : c ≠ 0) (hs : (single m c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (D : Fin r) (hfg : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R).FG)
    (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R c m)
    (hx : ∃ f ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R c m), ∃ h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r, (∀ g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R c m), h * (g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R c m) ∧
      (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * h) :
    ∃ (N : ℕ) (y : R), y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R ∧ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * AddMonoidAlgebra.single m c ^ N = y := by
  refine hx.elim fun f hf => hf.2.elim fun h hh => ?_
  have hd := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.oddElements_descend hc hs hf.1
  refine hd.elim fun N1 hN1 => hN1.elim fun hm ho => ?_
  have hcol := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.colon_descends_of_fg hc hs D hfg h hh.1
  refine hcol.elim fun M2 hM2 => ?_
  have hy : (single m c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ M2 * h * ((f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * (single m c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ (2 * N1)) ∈ R := by
    rw [mul_comm ((single m c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ M2) h]; exact hM2 ⟨_, hm⟩ ho
  refine ⟨2 * N1 + M2, ⟨_, hy⟩, Ideal.subset_span ⟨⟨_, hm⟩, ho, h * (single m c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ M2,
    fun g hg => hM2 g hg, ?_⟩, ?_⟩
  · show _ = _; ring
  · show _ = _; rw [hh.2, pow_add]; ring

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.traceIdeal_descends_of_fg (hc : c ≠ 0) (hs : (single m c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (D : Fin r) (hfg : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R).FG) :
    ∀ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R c m, x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R c m) → ∃ (N : ℕ) (y : R), y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R ∧
      (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * AddMonoidAlgebra.single m c ^ N = y := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.generator_descends_of_fg hc hs D hfg x hx
  | zero => exact ⟨0, 0, (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R).zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    refine hx.elim fun N hN => hN.elim fun a ha => hy.elim fun N' hN' => hN'.elim fun b hb => ?_
    let sR : R := ⟨single m c, hs⟩
    refine ⟨N + N', a * sR ^ N' + b * sR ^ N,
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R).add_mem ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R).mul_mem_right _ ha.1) ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R).mul_mem_right _ hb.1), ?_⟩
    have e1 := ha.2
    have e2 := hb.2
    simp only [Subalgebra.coe_add, Subalgebra.coe_mul, SubmonoidClass.coe_pow, sR] at e1 e2 ⊢
    rw [← e1, ← e2, pow_add]; ring
  | smul a x _ hx =>
    refine hx.elim fun N hN => hN.elim fun b hb => ?_
    have ha := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.exists_mul_pow_mem hc hs a.2
    refine ha.elim fun M hM => ?_
    refine ⟨M + N, ⟨_, hM M le_rfl⟩ * b, (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R).mul_mem_left _ hb.1, ?_⟩
    have e := hb.2
    simp only [smul_eq_mul, Subalgebra.coe_mul] at e ⊢
    rw [← e, pow_add]; ring

end

section

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal_descends_from_localization : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceIdealDescendsFromLocalization.{u} := by
  intro k K _ _ _ r R D c m _ hfg hc hs
  exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.traceIdeal_descends_of_fg hc hs D hfg

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.TraceLocalizationFiniteness
