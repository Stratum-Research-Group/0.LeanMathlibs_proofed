import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.RootNearTheta
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open Polynomial Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.RootsNearChartPoints

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω} {C : ValuationChart w K} {θ : Ω} {G : Polynomial Ω}
  {F : Type u} [Field F] [Algebra k F]

variable (C θ) in
abbrev adjoinThetaCoords : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω :=
  Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (insert θ (insert C.x0 (Set.range C.coord)))

variable (C θ) in
def generatorsInAdjoin (o : Option C.CoordinateIndex) : adjoinThetaCoords C θ :=
  ⟨o.elim C.x0 C.coord, by
    rcases o with _ | i
    · exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩))⟩

variable (C θ) in
def thetaInAdjoin : adjoinThetaCoords C θ := ⟨θ, Algebra.subset_adjoin (Set.mem_insert _ _)⟩

variable (C θ) in
noncomputable def evalToAdjoin : (MvPolynomial (Option C.CoordinateIndex) (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w))[X] →+* adjoinThetaCoords C θ :=
  Polynomial.eval₂RingHom (MvPolynomial.aeval (R := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (generatorsInAdjoin C θ)).toRingHom (thetaInAdjoin C θ)

theorem coe_evalToAdjoin (p : (MvPolynomial (Option C.CoordinateIndex) (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w))[X]) :
    ((evalToAdjoin C θ p : adjoinThetaCoords C θ) : Ω) =
      (p.map (MvPolynomial.aeval (R := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) fun o : Option C.CoordinateIndex => o.elim C.x0 C.coord).toRingHom).eval θ := by
  change (adjoinThetaCoords C θ).val.toRingHom (Polynomial.eval₂ _ _ p) = _
  rw [Polynomial.hom_eval₂, eval_map]
  have e : (adjoinThetaCoords C θ).val.toRingHom.comp (MvPolynomial.aeval (R := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (generatorsInAdjoin C θ)).toRingHom =
      (MvPolynomial.aeval (R := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) fun o : Option C.CoordinateIndex => o.elim C.x0 C.coord).toRingHom := by
    refine RingHom.ext fun q => ?_
    change (adjoinThetaCoords C θ).val (MvPolynomial.aeval (generatorsInAdjoin C θ) q) = _
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 1
  rw [e]; rfl

theorem evalToAdjoin_surjective : Function.Surjective (evalToAdjoin C θ) := by
  rintro ⟨s, hs⟩
  induction hs using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | ⟨i, rfl⟩
    · exact ⟨X, Subtype.ext (by rw [coe_evalToAdjoin]; simp)⟩
    · exact ⟨Polynomial.C (MvPolynomial.X none), Subtype.ext (by rw [coe_evalToAdjoin]; simp)⟩
    · exact ⟨Polynomial.C (MvPolynomial.X (some i)), Subtype.ext (by rw [coe_evalToAdjoin]; simp)⟩
  | algebraMap r => exact ⟨Polynomial.C (MvPolynomial.C r), Subtype.ext (by rw [coe_evalToAdjoin]; simp)⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨p, hp⟩ := ihx
    obtain ⟨q, hq⟩ := ihy
    exact ⟨p + q, by rw [map_add, hp, hq]; rfl⟩
  | mul x y hx hy ihx ihy =>
    obtain ⟨p, hp⟩ := ihx
    obtain ⟨q, hq⟩ := ihy
    exact ⟨p * q, by rw [map_mul, hp, hq]; rfl⟩

theorem adjoinThetaCoords_le_ring (h : C.IsStandardEtalePresentation θ G) : adjoinThetaCoords C θ ≤ C.R := by
  rw [h.2.2.2.2.2, baseAlgebra_sup_adjoin_eq C θ]; exact le_centerSubalgebra _

variable (v : Valuation F ℝ≥0) (P : C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w] F) (T : Option C.CoordinateIndex → F) (Θ : F)

variable (C θ) in
noncomputable def evalRingHom : (MvPolynomial (Option C.CoordinateIndex) (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w))[X] →+* F :=
  Polynomial.eval₂RingHom (MvPolynomial.aeval (R := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) T).toRingHom Θ

theorem evalRingHom_apply (p : (MvPolynomial (Option C.CoordinateIndex) (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w))[X]) :
    evalRingHom C T Θ p = (p.map (MvPolynomial.aeval (R := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) T).toRingHom).eval Θ := by
  rw [eval_map]; rfl

theorem aeval_eq_zero_of_mul_eq_pi (hind : AlgebraicIndependent k C.coord) (T : Option C.CoordinateIndex → F)
    (hx0 : T none * ∏ i, T (some (Sum.inl i)) = algebraMap k F C.π)
    {c : MvPolynomial (Option C.CoordinateIndex) (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w)}
    (hc : MvPolynomial.aeval (R := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (fun o : Option C.CoordinateIndex => o.elim C.x0 C.coord) c = 0) :
    MvPolynomial.aeval (R := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) T c = 0 := by
  classical
  let m : MvPolynomial C.CoordinateIndex k := ∏ i, MvPolynomial.X (Sum.inl i)
  let L := Localization.Away m
  have hmΩ' : MvPolynomial.aeval C.coord m = ∏ i, C.x i := by
    simp only [m, map_prod, MvPolynomial.aeval_X]; rfl
  have hmT' : MvPolynomial.aeval (fun i => T (some i)) m = ∏ i, T (some (Sum.inl i)) := by
    simp only [m, map_prod, MvPolynomial.aeval_X]
  have hπΩ : algebraMap k Ω C.π ≠ 0 := fun h0 => C.pi_ne ((map_eq_zero _).1 h0)
  have hπF : algebraMap k F C.π ≠ 0 := fun h0 => C.pi_ne ((map_eq_zero _).1 h0)
  have hmΩ : IsUnit ((MvPolynomial.aeval C.coord).toRingHom m) := by
    refine isUnit_iff_ne_zero.2 ?_
    change MvPolynomial.aeval C.coord m ≠ 0
    rw [hmΩ']; intro h0; apply hπΩ; rw [← C.prod_eq, h0, mul_zero]
  have hmT : IsUnit ((MvPolynomial.aeval (fun i => T (some i))).toRingHom m) := by
    refine isUnit_iff_ne_zero.2 ?_
    change MvPolynomial.aeval (fun i => T (some i)) m ≠ 0
    rw [hmT']; intro h0; apply hπF; rw [← hx0, h0, mul_zero]
  let gΩ : L →+* Ω := IsLocalization.Away.lift m hmΩ
  let gT : L →+* F := IsLocalization.Away.lift m hmT
  have hlΩ : ∀ a, gΩ (algebraMap _ L a) = MvPolynomial.aeval C.coord a := fun a => IsLocalization.Away.lift_eq m hmΩ a
  have hlT : ∀ a, gT (algebraMap _ L a) = MvPolynomial.aeval (fun i => T (some i)) a := fun a =>
    IsLocalization.Away.lift_eq m hmT a
  have hiΩ : (∏ i, C.x i) * gΩ (IsLocalization.Away.invSelf m) = 1 := by
    rw [← hmΩ', ← hlΩ, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  have hiT : (∏ i, T (some (Sum.inl i))) * gT (IsLocalization.Away.invSelf m) = 1 := by
    rw [← hmT', ← hlT, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  let ψ : MvPolynomial (Option C.CoordinateIndex) (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) →+* L :=
    MvPolynomial.eval₂Hom ((algebraMap (MvPolynomial C.CoordinateIndex k) L).comp
      (MvPolynomial.C.comp (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w).subtype))
      (fun o => o.elim (algebraMap (MvPolynomial C.CoordinateIndex k) L (MvPolynomial.C C.π) * IsLocalization.Away.invSelf m)
        (fun i => algebraMap (MvPolynomial C.CoordinateIndex k) L (MvPolynomial.X i)))
  have hA : gΩ.comp ψ = (MvPolynomial.aeval (R := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (fun o : Option C.CoordinateIndex => o.elim C.x0 C.coord)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun o => ?_)
    · simp only [ψ, RingHom.comp_apply, MvPolynomial.eval₂Hom_C, hlΩ]
      simp; rfl
    · rcases o with _ | i
      · simp only [ψ, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', Option.elim, map_mul, hlΩ]
        simp only [MvPolynomial.aeval_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
        rw [← C.prod_eq, mul_assoc, hiΩ, mul_one]
      · simp only [ψ, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', Option.elim, hlΩ]
        simp
  have hB : gT.comp ψ = (MvPolynomial.aeval (R := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) T).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun o => ?_)
    · simp only [ψ, RingHom.comp_apply, MvPolynomial.eval₂Hom_C, hlT]
      simp; rfl
    · rcases o with _ | i
      · simp only [ψ, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', Option.elim, map_mul, hlT]
        simp only [MvPolynomial.aeval_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
        rw [← hx0, mul_assoc, hiT, mul_one]
      · simp only [ψ, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', Option.elim, hlT]
        simp
  have hinj : ∀ z : L, gΩ z = 0 → z = 0 := by
    intro z hz
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers m) z
    have e := congrArg gΩ (IsLocalization.mk'_spec L a s)
    rw [map_mul, hz, zero_mul, hlΩ] at e
    have ha : a = 0 := hind (show MvPolynomial.aeval C.coord a = MvPolynomial.aeval C.coord 0 by rw [map_zero]; exact e.symm)
    rw [ha]; exact IsLocalization.mk'_zero _
  have h1 : ψ c = 0 := hinj _ (by rw [← RingHom.comp_apply, hA]; exact hc)
  have h2 := RingHom.congr_fun hB c
  rw [RingHom.comp_apply, h1, map_zero] at h2
  exact h2.symm

theorem ker_evalToAdjoin_le_ker_evalRingHom (hind : AlgebraicIndependent k C.coord) (h : C.IsStandardEtalePresentation θ G)
    {H : (MvPolynomial (Option C.CoordinateIndex) (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w))[X]} (hm : H.Monic)
    (hH : H.map (MvPolynomial.aeval (R := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (generatorsInChartRing C)).toRingHom = polyOverChartRing h)
    (hx0 : T none * ∏ i, T (some (Sum.inl i)) = algebraMap k F C.π)
    (hΘ : (H.map (MvPolynomial.aeval (R := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) T).toRingHom).eval Θ = 0) :
    RingHom.ker (evalToAdjoin C θ) ≤ RingHom.ker (evalRingHom C T Θ) := by
  classical
  intro p hp
  rw [RingHom.mem_ker] at hp ⊢
  set evΩ := (MvPolynomial.aeval (R := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (fun o : Option C.CoordinateIndex => o.elim C.x0 C.coord)).toRingHom with hevΩ
  have hp' : (p.map evΩ).eval θ = 0 := by rw [← coe_evalToAdjoin, hp]; rfl
  have hr : Set.range (fun o : Option C.CoordinateIndex => o.elim C.x0 C.coord) = insert C.x0 (Set.range C.coord) := by
    ext f; constructor
    · rintro ⟨_ | i, rfl⟩
      exacts [Set.mem_insert _ _, Set.mem_insert_of_mem _ ⟨i, rfl⟩]
    · rintro (rfl | ⟨i, rfl⟩)
      exacts [⟨none, rfl⟩, ⟨some i, rfl⟩]
  have hB0 : ∀ f, f ∈ C.baseAlgebra ↔ ∃ q, evΩ q = f := fun f => by
    rw [ValuationChart.baseAlgebra, ← hr, Algebra.adjoin_range_eq_range_aeval, AlgHom.mem_range]; rfl
  have hB : ∀ i, (p.map evΩ).coeff i ∈ C.baseAlgebra := fun i => by
    rw [coeff_map, hB0]; exact ⟨_, rfl⟩
  obtain ⟨Q, hQ, hpQ⟩ := h.2.2.1 (p.map evΩ) hB hp'
  have hQl : Q ∈ Polynomial.lifts evΩ := by
    rw [Polynomial.lifts_iff_coeff_lifts]; intro n; exact (hB0 _).1 (hQ n)
  obtain ⟨Qt, hQt⟩ := hQl
  rw [Polynomial.coe_mapRingHom] at hQt
  have hev : evΩ = C.R.val.toRingHom.comp (MvPolynomial.aeval (R := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (generatorsInChartRing C)).toRingHom := by
    refine RingHom.ext fun q => ?_
    rw [hevΩ]
    change MvPolynomial.aeval _ q = C.R.val (MvPolynomial.aeval (generatorsInChartRing C) q)
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    exact congrArg (fun f => (MvPolynomial.aeval (R := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) f) q) (funext fun o => by rcases o with _ | i <;> rfl)
  have hHG : H.map evΩ = G := by rw [hev, ← Polynomial.map_map, hH, polyOverChartRing_map_val h]
  have hD : ∀ n, evΩ ((p - H * Qt).coeff n) = 0 := fun n => by
    rw [← coeff_map, Polynomial.map_sub, Polynomial.map_mul, hHG, hQt, ← hpQ, sub_self, coeff_zero]
  have hDT : (p - H * Qt).map (MvPolynomial.aeval (R := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) T).toRingHom = 0 := by
    ext n; rw [coeff_map, coeff_zero]; exact aeval_eq_zero_of_mul_eq_pi hind T hx0 (hD n)
  rw [evalRingHom_apply, show p = H * Qt + (p - H * Qt) by ring, Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul,
    hΘ, zero_mul, zero_add, hDT, eval_zero]

theorem exists_algHom_of_root (hind : AlgebraicIndependent k C.coord) (h : C.IsStandardEtalePresentation θ G) (hP1 : ∀ f, v (P f) ≤ 1)
    {H : (MvPolynomial (Option C.CoordinateIndex) (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w))[X]} (hm : H.Monic)
    (hH : H.map (MvPolynomial.aeval (R := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (generatorsInChartRing C)).toRingHom = polyOverChartRing h)
    (hT : ∀ o, v (T o - P (generatorsInChartRing C o)) < 1)
    (hx0 : T none * ∏ i, T (some (Sum.inl i)) = algebraMap k F C.π)
    (hΘ : (H.map (MvPolynomial.aeval (R := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) T).toRingHom).eval Θ = 0) (hΘP : v (Θ - P (thetaInChartRing h)) < 1) :
    ∃ Q : C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w] F, (∀ o, Q (generatorsInChartRing C o) = T o) ∧ Q (thetaInChartRing h) = Θ := by
  have hk := valuation_algebraMap_le_one v P hP1
  let QS0 : adjoinThetaCoords C θ →+* F := (evalToAdjoin C θ).liftOfSurjective evalToAdjoin_surjective ⟨evalRingHom C T Θ, ker_evalToAdjoin_le_ker_evalRingHom T Θ hind h hm hH hx0 hΘ⟩
  have hQS0 : ∀ p, QS0 (evalToAdjoin C θ p) = evalRingHom C T Θ p := fun p =>
    (evalToAdjoin C θ).liftOfSurjective_comp_apply evalToAdjoin_surjective _ p
  have hcomm : ∀ c : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w, QS0 (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (adjoinThetaCoords C θ) c) =
      algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) F c := fun c => by
    have e : algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (adjoinThetaCoords C θ) c = evalToAdjoin C θ (Polynomial.C (MvPolynomial.C c)) :=
      Subtype.ext (by rw [coe_evalToAdjoin]; simp)
    rw [e, hQS0, evalRingHom_apply]; simp
  let QS : adjoinThetaCoords C θ →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w] F := { toRingHom := QS0, commutes' := hcomm }
  have hQt : ∀ o, QS (generatorsInAdjoin C θ o) = T o := fun o => by
    have e : generatorsInAdjoin C θ o = evalToAdjoin C θ (Polynomial.C (MvPolynomial.X o)) :=
      Subtype.ext (by rw [coe_evalToAdjoin]; simp [generatorsInAdjoin])
    change QS0 _ = _
    rw [e, hQS0, evalRingHom_apply]; simp
  have hQθ : QS (thetaInAdjoin C θ) = Θ := by
    have e : thetaInAdjoin C θ = evalToAdjoin C θ X := Subtype.ext (by rw [coe_evalToAdjoin]; simp [thetaInAdjoin])
    change QS0 _ = _
    rw [e, hQS0, evalRingHom_apply]; simp
  let ψ : adjoinThetaCoords C θ →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w] F := P.comp (Subalgebra.inclusion (adjoinThetaCoords_le_ring h))
  have hT1 : ∀ o, v (T o) ≤ 1 := fun o => by
    have e : T o = P (generatorsInChartRing C o) + (T o - P (generatorsInChartRing C o)) := by ring
    rw [e]; exact (v.map_add _ _).trans (max_le (hP1 _) (hT o).le)
  have hΘ1 : v Θ ≤ 1 := by
    have e : Θ = P (thetaInChartRing h) + (Θ - P (thetaInChartRing h)) := by ring
    rw [e]; exact (v.map_add _ _).trans (max_le (hP1 _) hΘP.le)
  have hψ : ∀ o, ψ (generatorsInAdjoin C θ o) = P (generatorsInChartRing C o) := fun o => by
    rcases o with _ | i <;> rfl
  have hgen := valuation_sub_lt_of_mem_adjoin v QS ψ hk 1 one_pos
    (insert (thetaInAdjoin C θ) (insert (generatorsInAdjoin C θ none) (Set.range (fun i => generatorsInAdjoin C θ (some i))))) (by
    rintro _ (rfl | rfl | ⟨j, rfl⟩)
    · rw [hQθ]; exact ⟨hΘ1, hP1 _, hΘP⟩
    · rw [hQt, hψ]; exact ⟨hT1 _, hP1 _, hT _⟩
    · rw [hQt, hψ]; exact ⟨hT1 _, hP1 _, hT _⟩)
  have hcl : ∀ s : adjoinThetaCoords C θ, v (QS s) ≤ 1 ∧ v (ψ s) ≤ 1 ∧ v (QS s - ψ s) < 1 := by
    intro s
    have e : insert θ (insert C.x0 (Set.range C.coord)) = (adjoinThetaCoords C θ).val ''
        (insert (thetaInAdjoin C θ) (insert (generatorsInAdjoin C θ none) (Set.range (fun i => generatorsInAdjoin C θ (some i))))) := by
      rw [Set.image_insert_eq, Set.image_insert_eq, ← Set.range_comp]; rfl
    have hs := s.2
    change (s : Ω) ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (insert θ (insert C.x0 (Set.range C.coord))) at hs
    rw [e, Algebra.adjoin_image] at hs
    obtain ⟨s', hs', hss⟩ := hs
    have : s' = s := Subtype.ext hss
    rw [← this]; exact hgen s' hs'
  have hu : ∀ s : adjoinThetaCoords C θ, w (s : Ω) = 1 → QS s ≠ 0 := fun s hs h0 => by
    have h1 : v (ψ s) = 1 := valuation_apply_eq_one_of_valuation_eq_one v P hP1 _ hs
    have := (hcl s).2.2
    rw [h0, zero_sub, v.map_neg, h1] at this
    exact lt_irrefl _ this
  let _ : Algebra (adjoinThetaCoords C θ) C.R := (Subalgebra.inclusion (adjoinThetaCoords_le_ring h)).toRingHom.toAlgebra
  let M : Submonoid (adjoinThetaCoords C θ) :=
    { carrier := {h | w (h : Ω) = 1}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, Subalgebra.coe_mul, map_mul] at ha hb ⊢
        rw [ha, hb, one_mul]
      one_mem' := by simp }
  have hR : (C.R : Set Ω) = localizationAtCenterSubalgebra w (adjoinThetaCoords C θ) := by rw [h.2.2.2.2.2, baseAlgebra_sup_adjoin_eq C θ]
  have : IsLocalization M C.R := by
    rw [isLocalization_iff]
    refine ⟨fun y => ?_, fun z => ?_, fun {x y} hxy => ⟨1, ?_⟩⟩
    · have hy : w ((y : adjoinThetaCoords C θ) : Ω) = 1 := y.2
      have h0 : ((y : adjoinThetaCoords C θ) : Ω) ≠ 0 := by intro h'; rw [h'] at hy; simp at hy
      refine isUnit_iff_exists_inv.2 ⟨⟨((y : adjoinThetaCoords C θ) : Ω)⁻¹, C.inv_mem_of_valuation_eq_one (adjoinThetaCoords_le_ring h (y : adjoinThetaCoords C θ).2) hy⟩, ?_⟩
      apply Subtype.ext
      change ((y : adjoinThetaCoords C θ) : Ω) * ((y : adjoinThetaCoords C θ) : Ω)⁻¹ = 1
      exact mul_inv_cancel₀ h0
    · have hz : (z : Ω) ∈ localizationAtCenterSubalgebra w (adjoinThetaCoords C θ) := by rw [← SetLike.mem_coe, ← hR]; exact z.2
      obtain ⟨g, hg, h', hh, hh1, hz'⟩ := mem_centerSubalgebra.1 hz
      have h0 : h' ≠ 0 := by intro h''; rw [h''] at hh1; simp at hh1
      refine ⟨(⟨g, hg⟩, ⟨⟨h', hh⟩, hh1⟩), Subtype.ext ?_⟩
      change (z : Ω) * h' = g
      rw [hz', div_mul_cancel₀ _ h0]
    · have hxy' : ((algebraMap (adjoinThetaCoords C θ) C.R x : C.R) : Ω) = algebraMap (adjoinThetaCoords C θ) C.R y :=
        congrArg Subtype.val hxy
      have hxy'' : x = y := Subtype.ext hxy'
      rw [hxy'']
  have hunit : ∀ y : M, IsUnit ((QS : adjoinThetaCoords C θ →+* F) (y : adjoinThetaCoords C θ)) := fun y =>
    isUnit_iff_ne_zero.2 (hu _ y.2)
  let Q0 : C.R →+* F := IsLocalization.lift (M := M) (S := C.R) hunit
  have hQ0 : ∀ s : adjoinThetaCoords C θ, Q0 (Subalgebra.inclusion (adjoinThetaCoords_le_ring h) s) = QS s := fun s =>
    IsLocalization.lift_eq hunit s
  refine ⟨{ toRingHom := Q0, commutes' := fun c => ?_ }, fun o => ?_, ?_⟩
  · have e : algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) C.R c =
        Subalgebra.inclusion (adjoinThetaCoords_le_ring h) (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (adjoinThetaCoords C θ) c) := Subtype.ext rfl
    change Q0 (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) C.R c) = _
    rw [e, hQ0, AlgHom.commutes]
  · change Q0 (generatorsInChartRing C o) = T o
    rw [show generatorsInChartRing C o = Subalgebra.inclusion (adjoinThetaCoords_le_ring h) (generatorsInAdjoin C θ o) from Subtype.ext (by rcases o <;> rfl), hQ0, hQt]
  · change Q0 (thetaInChartRing h) = Θ
    rw [show thetaInChartRing h = Subalgebra.inclusion (adjoinThetaCoords_le_ring h) (thetaInAdjoin C θ) from Subtype.ext rfl, hQ0, hQθ]

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.RootsNearChartPoints
