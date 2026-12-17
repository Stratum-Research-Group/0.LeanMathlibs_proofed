import Desingularization.LogResolution.AdditivePolynomials.StabilizerCurveLevel
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.LevelDegreeCurves
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames Desingularization.LogResolution.AnalyticFrames.CoefficientRetraction

variable {m : ℕ}

theorem isLevelAtLeast_succ {R : Type u} [CommRing R] {r : ℕ} {c : Matrix (Fin m) (Fin m) R} (hc : IsLevelAtLeast r c)
    (h : ∀ a l : Fin m, (a : ℕ) = l + r → c a l = 0) : IsLevelAtLeast (r + 1) c := by
  intro a l h1 h2
  rcases Nat.lt_or_ge (a : ℕ) (l + r) with h3 | h3
  · exact hc a l h1 h3
  · exact h a l (by omega)

theorem nonempty_stabilizerCurveLevelData {p : ℕ} [Fact p.Prime] (hS : SeparableSpecialization.{u} p) {κ : Type u} [Field κ] [CharP κ p]
    [IsSepClosed κ] {J : Set (MvPolynomial (Fin m) κ)} (hJ : TotalDegreeBounded J)
    (hγ : ∃ γ : Matrix (Fin m) (Fin m) (Polynomial κ), MemUnitriangularStabilizer Polynomial.C J γ ∧
      γ.map (fun f => f.coeff 0) = 1 ∧ γ ≠ 1) : Nonempty (StabilizerCurveLevelData p J) := by
  classical
  let GoodK : ℕ → Prop := fun r => ∃ c : Matrix (Fin m) (Fin m) (Polynomial κ),
    MemUnitriangularStabilizer Polynomial.C J c ∧ c.map (fun f => f.coeff 0) = 1 ∧ IsLevelAtLeast r c ∧ c ≠ 1
  have hg1 : GoodK 1 := by
    obtain ⟨γ, h1, h2, h3⟩ := hγ
    exact ⟨γ, h1, h2, fun a l h h' => by omega, h3⟩
  have hbd : ∀ r, GoodK r → r < m := by
    intro r ⟨c, h1, _, h3, h4⟩
    by_contra hr
    exact h4 (eq_one_of_isLevelAtLeast_of_le (by omega) h1.1 h3)
  let r := Nat.findGreatest GoodK m
  have hgr : GoodK r := Nat.findGreatest_spec (hbd 1 hg1).le hg1
  have hr1 : 1 ≤ r := Nat.le_findGreatest (hbd 1 hg1).le hg1
  have hng : ¬ GoodK (r + 1) := by
    intro h
    have := hbd _ h
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self r) (by omega) h
  have noG : ∀ c : Matrix (Fin m) (Fin m) (Polynomial κ), MemUnitriangularStabilizer Polynomial.C J c →
      c.map (fun f => f.coeff 0) = 1 → IsLevelAtLeast (r + 1) c → c = 1 := by
    intro c h1 h2 h3
    by_contra h4
    exact hng ⟨c, h1, h2, h3, h4⟩
  let DegK : ℕ → Prop := fun d => ∃ c : Matrix (Fin m) (Fin m) (Polynomial κ),
    MemUnitriangularStabilizer Polynomial.C J c ∧ c.map (fun f => f.coeff 0) = 1 ∧ IsLevelAtLeast r c ∧ NatDegreeSubdiagonalLE r d c ∧ c ≠ 1
  have hex : ∃ d, DegK d := by
    obtain ⟨c, h1, h2, h3, h4⟩ := hgr
    exact ⟨Finset.univ.sup fun al : Fin m × Fin m => (c al.1 al.2).natDegree, c, h1, h2, h3,
      fun a l _ => Finset.le_sup (f := fun al : Fin m × Fin m => (c al.1 al.2).natDegree)
        (Finset.mem_univ (a, l)), h4⟩
  let d := Nat.find hex
  have hdK : DegK d := Nat.find_spec hex
  have G1 : ∀ (F : Type u) [Field F] (T : κ →+* F), IsSeparableHom p T →
      ∀ c : Matrix (Fin m) (Fin m) (Polynomial F), MemUnitriangularStabilizer (Polynomial.C.comp T) J c →
      c.map (fun f => f.coeff 0) = 1 → IsLevelAtLeast (r + 1) c → c = 1 := by
    intro F _ T hT c hc h0 hl
    by_contra h1
    obtain ⟨a, l, k, hal, hk⟩ := exists_coeff_ne_zero_of_ne_one hc.1 h1
    obtain ⟨c₀, hst, h00, hnz, _, hlev, _⟩ := exists_memUnitriangularStabilizer_C_preserving_level hS hJ T hT c hc h0 a l k hk
    have := noG c₀ hst h00 (hlev _ hl)
    rw [this, Matrix.one_apply_ne hal, Polynomial.coeff_zero] at hnz
    exact hnz rfl
  have hd1 : 1 ≤ d := by
    by_contra hd0
    have hd0' : d = 0 := by omega
    obtain ⟨c, h1, h2, h3, h4, h5⟩ := hdK
    rw [hd0'] at h4
    apply h5
    apply noG c h1 h2
    apply isLevelAtLeast_succ h3
    intro a l hal
    have hne : a ≠ l := fun e => by rw [e] at hal; omega
    rw [Polynomial.eq_C_of_natDegree_le_zero (h4 a l hal)]
    have := congrFun (congrFun h2 a) l
    simp only [Matrix.map_apply, Matrix.one_apply_ne hne] at this
    rw [this, map_zero]
  refine ⟨⟨r, d, hr1, hd1, G1, ?_, ⟨hdK.choose, hdK.choose_spec.1, hdK.choose_spec.2.1,
    hdK.choose_spec.2.2.1, hdK.choose_spec.2.2.2.1, hdK.choose_spec.2.2.2.2⟩⟩⟩
  intro F _ T hT c hc h0 hl hdeg
  by_cases hz : ∀ a l : Fin m, (a : ℕ) = l + r → c a l = 0
  · exact G1 F T hT c hc h0 (isLevelAtLeast_succ hl hz)
  · push Not at hz
    obtain ⟨a, l, hal, hne⟩ := hz
    obtain ⟨k, hk⟩ : ∃ k, (c a l).coeff k ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (Polynomial.ext fun k => by simpa using h k)
    obtain ⟨c₀, hst, h00, hnz, _, hlev, hdg⟩ := exists_memUnitriangularStabilizer_C_preserving_level hS hJ T hT c hc h0 a l k hk
    have hal' : a ≠ l := fun e => by rw [e] at hal; omega
    have hc1 : c₀ ≠ 1 := by
      intro e
      rw [e, Matrix.one_apply_ne hal', Polynomial.coeff_zero] at hnz
      exact hnz rfl
    have := Nat.find_min' hex ⟨c₀, hst, h00, hlev r hl, hdg r (d - 1) hdeg, hc1⟩
    omega

end Desingularization.LogResolution.AnalyticFrames.LevelDegreeCurves
