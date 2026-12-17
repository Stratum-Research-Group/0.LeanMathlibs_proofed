import Desingularization.LogResolution.AdditivePolynomials.SubstitutionCoefficientUniformBound
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames

lemma norm_sub_le_one {P : Type u} [NormedField P] [IsUltrametricDist P] {x y : P}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x - y‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx (by rwa [norm_neg]))

noncomputable def truncatedLift {P : Type u} [NormedField P] {C : Subring P} (D : ℕ → C → C) (M : ℕ) (x : C) :
    Polynomial P :=
  ∑ m ∈ Finset.range (M + 1), Polynomial.monomial m (D m x : P)

lemma coeff_truncatedLift {P : Type u} [NormedField P] {C : Subring P} (D : ℕ → C → C) (M : ℕ) (x : C)
    (n : ℕ) : (truncatedLift D M x).coeff n = if n ≤ M then (D n x : P) else 0 := by
  classical
  unfold truncatedLift
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial_apply]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_range, Nat.lt_succ_iff]

end Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction

namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction

theorem existsApproximateLift_of_tateSubmoduleNormedGenerators (hT : TateSubmoduleNormedGenerators.{u}) : ExistsApproximateLift.{u} := by
  intro P _ _ _ K' N C r a D hK hN hnorm hCN haff hD
  classical
  obtain ⟨ha, hC, hKC, hrep⟩ := haff
  let aC : Fin r → C := fun ν => ⟨a ν, (ha ν).1⟩
  have hfin : ∀ ν, ∃ M, ∀ m, M < m → ‖(D m (aC ν) : P)‖ < 1 := fun ν => hD.fin _ (ha ν).2
  choose Mν hMν using hfin
  set M := Finset.univ.sup Mν
  have hMle : ∀ ν, Mν ν ≤ M := fun ν => Finset.le_sup (f := Mν) (Finset.mem_univ ν)
  set q : Fin r → Polynomial P := fun ν => truncatedLift D M (aC ν)
  have hq : ∀ ν, IsCoeffLiftOfAction D (aC ν) (q ν) := fun ν => by
    refine ⟨(ha ν).2, fun n => ?_, fun n => ?_⟩
    · simp only [q, coeff_truncatedLift]; split_ifs
      · exact (hD.le n _ (ha ν).2).1
      · simp
    · simp only [q, coeff_truncatedLift]; split_ifs with h
      · simp
      · rw [zero_sub, norm_neg]; exact hMν ν n (by have := hMle ν; omega)
  have hqle : ∀ ν, CoeffsNormLeOne (q ν) := fun ν => (hq ν).2.1
  have hq0 : (fun ν => (q ν).coeff 0) = a := by
    funext ν; simp only [q, coeff_truncatedLift, if_pos (Nat.zero_le M), hD.zero]; rfl
  have hKN : ∀ x, x ∈ K' → x ∈ N := fun x hx => hCN (hKC hx)
  have hqN : ∀ ν, CoeffsMem N (q ν) := fun ν n => by
    simp only [q, coeff_truncatedLift]; split_ifs
    · exact hCN (D n (aC ν)).2
    · exact N.zero_mem
  obtain ⟨ε, hε0, hε1, hε⟩ := exists_uniform_norm_substPolynomialsCoeff_le_lt_one hT hK hD hKC hnorm hq
  let G : P → MvPowerSeries (Fin r) P := fun y =>
    if h : y ∈ C then Classical.choose (hrep y h) else 0
  have hG : ∀ y ∈ C, Desingularization.NonarchimedeanAnalysis.IsRestricted (G y) ∧ (∀ I, coeff I (G y) ∈ K' ∧ ‖coeff I (G y)‖ ≤ ‖y‖) ∧
      Desingularization.NonarchimedeanAnalysis.evalTsum a (G y) = y := fun y h => by
    simp only [G, dif_pos h]; exact Classical.choose_spec (hrep y h)
  have key : ∀ H : MvPowerSeries (Fin r) P, Desingularization.NonarchimedeanAnalysis.IsRestricted H → (∀ I, coeff I H ∈ K' ∧ ‖coeff I H‖ ≤ 1) →
      Desingularization.NonarchimedeanAnalysis.evalTsum a H = 0 → IsRestrictedSeriesLE N ε (substPolynomials q H) := fun H hH hHK hH0 =>
    ⟨fun m => ⟨by rw [coeff_substPolynomials]; exact substPolynomialsCoeff_mem hN hqN (fun I => hKN _ (hHK I).1) m,
      by rw [coeff_substPolynomials]; exact hε H hH hHK hH0 m⟩, by simpa only [coeff_substPolynomials] using tendsto_norm_substPolynomialsCoeff hqle hH⟩
  have hG1 : ∀ y ∈ C, ‖y‖ ≤ 1 → Desingularization.NonarchimedeanAnalysis.IsRestricted (G y) ∧ (∀ I, coeff I (G y) ∈ K' ∧ ‖coeff I (G y)‖ ≤ 1) ∧
      Desingularization.NonarchimedeanAnalysis.evalTsum a (G y) = y := fun y h hy =>
    ⟨(hG y h).1, fun I => ⟨((hG y h).2.1 I).1, ((hG y h).2.1 I).2.trans hy⟩, (hG y h).2.2⟩
  refine ⟨fun y => substPolynomials q (G y), ε, hε1, hε0, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨hr, hK1, hev⟩ := hG1 y y.2 hy
    refine ⟨⟨fun m => ⟨by rw [coeff_substPolynomials]; exact substPolynomialsCoeff_mem hN hqN (fun I => hKN _ (hK1 I).1) m,
      by rw [coeff_substPolynomials]; exact norm_substPolynomialsCoeff_le hqle zero_le_one (fun I => (hK1 I).2) m⟩,
      by simpa only [coeff_substPolynomials] using tendsto_norm_substPolynomialsCoeff hqle hr⟩, ?_, fun m => ?_⟩
    · rw [coeff_substPolynomials, substPolynomialsCoeff_zero_eq_evalTsum hqle, hq0, hev]
    · rw [coeff_substPolynomials]; exact norm_substPolynomialsCoeff_sub_lt_one hD hKC hq hr hK1 y hev.symm m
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
          simp only [map_sub]
          exact ⟨K'.sub_mem (K'.sub_mem (k3 I).1 (k1 I).1) (k2 I).1,
            norm_sub_le_one (norm_sub_le_one (k3 I).2 (k1 I).2) (k2 I).2⟩)
        (by rw [Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_sub ha1 (isRestricted_sub r3 r1) r2, Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_sub ha1 r3 r1, e1, e2, e3]; ring)
      have e : substPolynomials q (G (y + y') - G y - G y') = substPolynomials q (G (y + y')) - substPolynomials q (G y) - substPolynomials q (G y') := by
        ext m
        simp only [map_sub, coeff_substPolynomials]
        rw [substPolynomialsCoeff_sub hqle (isRestricted_sub r3 r1) r2, substPolynomialsCoeff_sub hqle r3 r1]
      rwa [e] at hH
    · have hH := key (G (y * y') - G y * G y') (isRestricted_sub r4 (isRestricted_mul r1 r2))
        (fun I => by
          have hmul : ‖coeff I (G y * G y')‖ ≤ 1 := by
            have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_le zero_le_one zero_le_one (fun J => (k1 J).2) (fun J => (k2 J).2) I
            simpa using this
          have hmK : coeff I (G y * G y') ∈ K' := by
            rw [coeff_mul]; exact K'.sum_mem fun x _ => K'.mul_mem (k1 _).1 (k2 _).1
          rw [map_sub]
          exact ⟨K'.sub_mem (k4 I).1 hmK, norm_sub_le_one (k4 I).2 hmul⟩)
        (by rw [Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_sub ha1 r4 (isRestricted_mul r1 r2), Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_mul ha1 r1 r2, e1, e2, e4]; ring)
      have e : substPolynomials q (G (y * y') - G y * G y') = substPolynomials q (G (y * y')) - substPolynomials q (G y) * substPolynomials q (G y') := by
        ext m
        simp only [map_sub, coeff_substPolynomials]
        rw [substPolynomialsCoeff_sub hqle r4 (isRestricted_mul r1 r2), substPolynomialsCoeff_mul hqle r1 r2]
      rwa [e] at hH
  · intro c hc hc1
    have hcC : c ∈ C := hKC hc
    obtain ⟨r1, k1, e1⟩ := hG1 c hcC hc1
    have hH := key (G c - MvPowerSeries.C c) (isRestricted_sub r1 (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C c))
      (fun I => by
        rw [map_sub, coeff_C]
        split_ifs
        · exact ⟨K'.sub_mem (k1 I).1 hc, norm_sub_le_one (k1 I).2 hc1⟩
        · rw [sub_zero]; exact k1 I)
      (by rw [Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_sub (fun ν => (ha ν).2) r1 (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C c), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, e1, sub_self])
    have e : substPolynomials q (G c - MvPowerSeries.C c) = substPolynomials q (G c) - PowerSeries.C c := by
      ext m
      simp only [map_sub, coeff_substPolynomials]
      rw [substPolynomialsCoeff_sub hqle r1 (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C c), substPolynomialsCoeff_C hqle]
    rwa [e] at hH

end Desingularization.LogResolution.AnalyticFrames
