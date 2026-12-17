import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ApproximationBound
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame

lemma norm_sub_le_one {P : Type u} [NormedField P] [IsUltrametricDist P] {x y : P}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x - y‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx (by rwa [norm_neg]))

noncomputable def truncation {P : Type u} [NormedField P] {C : Subring P} (D : ℕ → C → C) (M : ℕ) (x : C) :
    Polynomial P :=
  ∑ m ∈ Finset.range (M + 1), Polynomial.monomial m (D m x : P)

lemma coeff_truncation {P : Type u} [NormedField P] {C : Subring P} (D : ℕ → C → C) (M : ℕ) (x : C)
    (n : ℕ) : (truncation D M x).coeff n = if n ≤ M then (D n x : P) else 0 := by
  classical
  unfold truncation
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial_apply]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_range, Nat.lt_succ_iff]

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation

namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation

theorem phi_of_tateAlgebra (hT : tateAlgebra.{u}) : phi.{u} := by
  intro P _ _ _ K' N C r a D hK hN hnorm hCN haff hD
  classical
  obtain ⟨ha, hC, hKC, hrep⟩ := haff
  let aC : Fin r → C := fun ν => ⟨a ν, (ha ν).1⟩
  have hfin : ∀ ν, ∃ M, ∀ m, M < m → ‖(D m (aC ν) : P)‖ < 1 := fun ν => hD.fin _ (ha ν).2
  choose Mν hMν using hfin
  set M := Finset.univ.sup Mν
  have hMle : ∀ ν, Mν ν ≤ M := fun ν => Finset.le_sup (f := Mν) (Finset.mem_univ ν)
  set q : Fin r → Polynomial P := fun ν => truncation D M (aC ν)
  have hq : ∀ ν, CoefficientGroup D (aC ν) (q ν) := fun ν => by
    refine ⟨(ha ν).2, fun n => ?_, fun n => ?_⟩
    · simp only [q, coeff_truncation]; split_ifs
      · exact (hD.le n _ (ha ν).2).1
      · simp
    · simp only [q, coeff_truncation]; split_ifs with h
      · simp
      · rw [zero_sub, norm_neg]; exact hMν ν n (by have := hMle ν; omega)
  have hqle : ∀ ν, BoundedDegreePolynomials (q ν) := fun ν => (hq ν).2.1
  have hq0 : (fun ν => (q ν).coeff 0) = a := by
    funext ν; simp only [q, coeff_truncation, if_pos (Nat.zero_le M), hD.zero]; rfl
  have hKN : ∀ x, x ∈ K' → x ∈ N := fun x hx => hCN (hKC hx)
  have hqN : ∀ ν, PolynomialSubmodule N (q ν) := fun ν n => by
    simp only [q, coeff_truncation]; split_ifs
    · exact hCN (D n (aC ν)).2
    · exact N.zero_mem
  obtain ⟨ε, hε0, hε1, hε⟩ := bound_of_approx hT hK hD hKC hnorm hq
  let G : P → MvPowerSeries (Fin r) P := fun y =>
    if h : y ∈ C then Classical.choose (hrep y h) else 0
  have hG : ∀ y ∈ C, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (G y) ∧ (∀ I, coeff I (G y) ∈ K' ∧ ‖coeff I (G y)‖ ≤ ‖y‖) ∧
      evalAt a (G y) = y := fun y h => by
    simp only [G, dif_pos h]; exact Classical.choose_spec (hrep y h)
  have key : ∀ H : MvPowerSeries (Fin r) P, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted H → (∀ I, coeff I H ∈ K' ∧ ‖coeff I H‖ ≤ 1) →
      evalAt a H = 0 → RadiusLe N ε (evaluationMap q H) := fun H hH hHK hH0 =>
    ⟨fun m => ⟨by rw [coeff_psi]; exact map_mem hN hqN (fun I => hKN _ (hHK I).1) m,
      by rw [coeff_psi]; exact hε H hH hHK hH0 m⟩, by simpa only [coeff_psi] using tendsto_map hqle hH⟩
  have hG1 : ∀ y ∈ C, ‖y‖ ≤ 1 → Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (G y) ∧ (∀ I, coeff I (G y) ∈ K' ∧ ‖coeff I (G y)‖ ≤ 1) ∧
      evalAt a (G y) = y := fun y h hy =>
    ⟨(hG y h).1, fun I => ⟨((hG y h).2.1 I).1, ((hG y h).2.1 I).2.trans hy⟩, (hG y h).2.2⟩
  refine ⟨fun y => evaluationMap q (G y), ε, hε1, hε0, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨hr, hK1, hev⟩ := hG1 y y.2 hy
    refine ⟨⟨fun m => ⟨by rw [coeff_psi]; exact map_mem hN hqN (fun I => hKN _ (hK1 I).1) m,
      by rw [coeff_psi]; exact norm_psi_C_le hqle zero_le_one (fun I => (hK1 I).2) m⟩,
      by simpa only [coeff_psi] using tendsto_map hqle hr⟩, ?_, fun m => ?_⟩
    · rw [coeff_psi, Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.map_zero hqle, hq0, hev]
    · rw [coeff_psi]; exact eval_congr hD hKC hq hr hK1 y hev.symm m
  · intro y hy y' hy' hy1 hy1'
    have hs := add_mem hy hy'
    have hs1 : ‖y + y'‖ ≤ 1 :=
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hy1 hy1')
    have hm := mul_mem hy hy'
    have hm1 : ‖y * y'‖ ≤ 1 := by rw [norm_mul]; exact mul_le_one₀ hy1 (norm_nonneg _) hy1'
    obtain ⟨r1, k1, e1⟩ := hG1 y hy hy1
    obtain ⟨r2, k2, e2⟩ := hG1 y' hy' hy1'
    obtain ⟨r3, k3, e3⟩ := hG1 _ hs hs1
    obtain ⟨r4, k4, e4⟩ := hG1 _ hm hm1
    have ha1 : ∀ ν, ‖a ν‖ ≤ 1 := fun ν => (ha ν).2
    constructor
    · have hH := key (G (y + y') - G y - G y') (isRestricted_sub (isRestricted_sub r3 r1) r2)
        (fun I => by
          simp only [_root_.map_sub]
          exact ⟨K'.sub_mem (K'.sub_mem (k3 I).1 (k1 I).1) (k2 I).1,
            norm_sub_le_one (norm_sub_le_one (k3 I).2 (k1 I).2) (k2 I).2⟩)
        (by rw [Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.eval_sub ha1 (isRestricted_sub r3 r1) r2, Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.eval_sub ha1 r3 r1, e1, e2, e3]; ring)
      have e : evaluationMap q (G (y + y') - G y - G y') = evaluationMap q (G (y + y')) - evaluationMap q (G y) - evaluationMap q (G y') := by
        ext m
        simp only [_root_.map_sub, coeff_psi]
        rw [Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.map_sub hqle (isRestricted_sub r3 r1) r2, Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.map_sub hqle r3 r1]
      rwa [e] at hH
    · have hH := key (G (y * y') - G y * G y') (isRestricted_sub r4 (isRestricted_mul r1 r2))
        (fun I => by
          have hmul : ‖coeff I (G y * G y')‖ ≤ 1 := by
            have := norm_coeff_mul_le zero_le_one zero_le_one (fun J => (k1 J).2) (fun J => (k2 J).2) I
            simpa using this
          have hmK : coeff I (G y * G y') ∈ K' := by
            rw [coeff_mul]; exact K'.sum_mem fun x _ => K'.mul_mem (k1 _).1 (k2 _).1
          rw [_root_.map_sub]
          exact ⟨K'.sub_mem (k4 I).1 hmK, norm_sub_le_one (k4 I).2 hmul⟩)
        (by rw [Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.eval_sub ha1 r4 (isRestricted_mul r1 r2), Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.eval_mul ha1 r1 r2, e1, e2, e4]; ring)
      have e : evaluationMap q (G (y * y') - G y * G y') = evaluationMap q (G (y * y')) - evaluationMap q (G y) * evaluationMap q (G y') := by
        ext m
        simp only [_root_.map_sub, coeff_psi]
        rw [Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.map_sub hqle r4 (isRestricted_mul r1 r2), Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.map_mul hqle r1 r2]
      rwa [e] at hH
  · intro c hc hc1
    have hcC : c ∈ C := hKC hc
    obtain ⟨r1, k1, e1⟩ := hG1 c hcC hc1
    have hH := key (G c - MvPowerSeries.C c) (isRestricted_sub r1 (Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.isRestricted_C c))
      (fun I => by
        rw [_root_.map_sub, coeff_C]
        split_ifs
        · exact ⟨K'.sub_mem (k1 I).1 hc, norm_sub_le_one (k1 I).2 hc1⟩
        · rw [sub_zero]; exact k1 I)
      (by rw [Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.eval_sub (fun ν => (ha ν).2) r1 (Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.isRestricted_C c), eval_C, e1, sub_self])
    have e : evaluationMap q (G c - MvPowerSeries.C c) = evaluationMap q (G c) - PowerSeries.C c := by
      ext m
      simp only [_root_.map_sub, coeff_psi]
      rw [Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.map_sub hqle r1 (Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.isRestricted_C c), Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.map_C hqle]
    rwa [e] at hH

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame
