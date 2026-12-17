import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrinciple.NormConstancyOnBalls
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.ZerosOnLineBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.FromZerosOnLines
section

open MvPowerSeries

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.quotientNorm_neg (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (x : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (-x) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x := by
  obtain ⟨_, hmul, _, _, _, _, _, _, _, hunit, _⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  rw [neg_eq_neg_one_mul, hmul, hunit _ isUnit_one.neg, one_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.quotientNorm_sub_le (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (x y : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (x - y) ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ y) := by
  obtain ⟨_, _, hadd, _⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  have := hadd x (-y)
  rwa [← sub_eq_add_neg, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.quotientNorm_neg V hξ] at this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.quotientNorm_add_eq_of_lt (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) {x y : WittVector p O}
    (hlt : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ y) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (x + y) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ y := by
  obtain ⟨_, _, hadd, _⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  apply le_antisymm
  · exact (hadd x y).trans (max_le hlt.le le_rfl)
  · have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.quotientNorm_sub_le V hξ (x + y) x
    rw [add_sub_cancel_left] at h1
    rcases le_max_iff.1 h1 with h2 | h2
    · exact h2
    · exact absurd h2 (not_le.2 hlt)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.isDistinguished_apply_perturbation (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} (π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O))
    (hπ : V.v π₀ < 1)
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) := by
  have : ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h) = (p : WittVector p O) - WittVector.teichmuller p π₀ * ψ h := by
    simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries, map_sub, map_mul, AlgHom.commutes]
  rw [this]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isDistinguishedSubTeichmuller V π₀ (ψ h) hπ

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.radius_lt_one (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} (ε : Fin n → O) (hε : ∀ i, V.v (ε i) < 1) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε < 1 :=
  (Finset.sup_lt_iff (by norm_num)).2 fun i _ => hε i

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.lineSubstFamily {n : ℕ} (δ : Fin n → O) : Fin n → MvPowerSeries (Fin 1) (WittVector p O) :=
  fun i => algebraMap (WittVector p O) _ (WittVector.teichmuller p (δ i)) * X 0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.hasSubst_lineSubstFamily {n : ℕ} (δ : Fin n → O) : HasSubst (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.lineSubstFamily (p := p) δ) :=
  hasSubst_of_constantCoeff_zero fun i => by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.lineSubstFamily]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.lineSubst {n : ℕ} (δ : Fin n → O) :
    MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] MvPowerSeries (Fin 1) (WittVector p O) :=
  substAlgHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.hasSubst_lineSubstFamily δ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.lineSubst_X {n : ℕ} (δ : Fin n → O) (i : Fin n) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.lineSubst (p := p) δ (X i) = algebraMap (WittVector p O) _ (WittVector.teichmuller p (δ i)) * X 0 := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.lineSubst, subst_X (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.hasSubst_lineSubstFamily δ), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.lineSubstFamily]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.lineSubst_perturbation {n : ℕ} (δ : Fin n → O) (π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.lineSubst δ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.lineSubst δ h) := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries, map_sub, map_mul, AlgHom.commutes]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.isBallPoint_comp_lineSubst (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} (δ : Fin n → O) (τ : Fin 1 → O)
    (φ : MvPowerSeries (Fin 1) (WittVector p O) →ₐ[WittVector p O] WittVector p O) (hφ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V τ φ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V (fun i => τ 0 * δ i) (φ.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.lineSubst δ)) := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (V.le_one _)) (hφ.1 0)
  · rw [AlgHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.lineSubst_X, map_mul, AlgHom.commutes, hφ.2 0, Algebra.algebraMap_self,
      RingHom.id_apply]
    show _ = WittVector.teichmuller p (τ 0 * δ i)
    rw [mul_comm (τ 0), map_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.norm_le_norm_at_center (hZ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.ExistsZeroOnLineBall.{u}) (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) {n : ℕ} (π₀ : O)
    (h g : MvPowerSeries (Fin n) (WittVector p O)) (hπ : V.v π₀ < 1)
    (hfree : ∀ (ε : Fin n → O) (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V ε ψ → 0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) (ψ g))
    (ε₁ : Fin n → O) (ψ₁ ψ₀ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V ε₁ ψ₁) (h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V 0 ψ₀) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (ψ₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) (ψ₁ g) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (ψ₀ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) (ψ₀ g) := by
  by_contra hlt
  rw [not_le] at hlt
  set r : NNReal := max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε₁) (1 / 2) with hrdef
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hr1 : r < 1 := max_lt (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.radius_lt_one V ε₁ h1.1) (by norm_num)
  obtain ⟨l, hl⟩ := V.exists_val r hr0 hr1.le
  have hδ : ∀ i, ∃ d, ε₁ i = l * d := fun i => V.dvd_of_le (ε₁ i) l (by
    rw [hl]
    exact le_trans (Finset.le_sup (f := fun i => V.v (ε₁ i)) (Finset.mem_univ i)) (le_max_left _ _))
  choose δ hδ using hδ
  obtain ⟨φ₁, hφ₁⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsBallPoint V 1 (fun _ => l) (fun _ => by rw [hl]; exact hr1)
  obtain ⟨φ₀, hφ₀⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsBallPoint V 1 0 (fun _ => by simp)
  have e1 : φ₁.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.lineSubst δ) = ψ₁ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.ballPointUnique V n ε₁ _ _ (by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.isBallPoint_comp_lineSubst V δ _ φ₁ hφ₁
    convert this using 1
    funext i
    exact hδ i) h1
  have e0 : φ₀.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.lineSubst δ) = ψ₀ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.ballPointUnique V n 0 _ _ (by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.isBallPoint_comp_lineSubst V δ _ φ₀ hφ₀
    convert this using 1
    funext i
    simp) h0
  rw [← e1, ← e0, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.lineSubst_perturbation] at hlt
  obtain ⟨τ, φ, hφ, hz⟩ := hZ p O V hAC π₀ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.lineSubst δ h) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.lineSubst δ g) hπ (fun _ => l) φ₁ φ₀ hφ₁ hφ₀ hlt
  have := hfree _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.isBallPoint_comp_lineSubst V δ τ φ hφ)
  rw [AlgHom.comp_apply, AlgHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.lineSubst_perturbation, hz] at this
  exact lt_irrefl _ this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.norm_constant_on_positive_balls_of_exists_zero (hZ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.ExistsZeroOnLineBall.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrinciple.NormConstantOnPositiveBalls.{u} := by
  intro p _ O _ _ _ V hAC n π₀ h g hπ hfree ε ψ ψ₀ hψ hψ₀
  have hd0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.isDistinguished_apply_perturbation V π₀ h hπ ψ₀
  have hd := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.isDistinguished_apply_perturbation V π₀ h hπ ψ
  obtain ⟨c, hc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.sharpSurjectiveOfAlgClosed V hAC _ hd0 (ψ₀ g)
  obtain ⟨hTm0, -, -, -, hzero0, -, hcong0, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hd0
  obtain ⟨hTm, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hd
  have hgc : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (ψ₀ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) (ψ₀ g) = V.v c := by rw [hcong0 _ _ hc, hTm0]
  have hc0 : 0 < V.v c := by rw [← hgc]; exact hfree 0 ψ₀ hψ₀
  set f := g - algebraMap (WittVector p O) _ (WittVector.teichmuller p c) with hfdef
  have hfv : ∀ ψ' : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O,
      ψ' f = ψ' g - WittVector.teichmuller p c := fun ψ' => by
    rw [hfdef, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  have hbound : ∀ (ε' : Fin n → O)
      (ψ' : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V ε' ψ' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε' < 1 → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (ψ' (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) (ψ' f) ≤ V.v c := by
    intro ε' ψ' h' _
    have hd' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.isDistinguished_apply_perturbation V π₀ h hπ ψ'
    have hle := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.norm_le_norm_at_center hZ V hAC π₀ h g hπ hfree ε' ψ' ψ₀ h' hψ₀
    rw [hfv]
    refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.quotientNorm_sub_le V hd' _ _).trans (max_le (hle.trans hgc.le) ?_)
    rw [(_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hd').1]
  have hs := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.schwarzLemma V n π₀ h f 1 (V.v c) hπ one_pos le_rfl hbound ε ψ ψ₀ hψ hψ₀
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.radius_lt_one V ε hψ.1)
  have hf0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (ψ₀ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) (ψ₀ f) = 0 := by
    rw [hzero0, hfv]; exact hc
  rw [hf0, mul_one, mul_one] at hs
  replace hs : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) (ψ f) ≤ V.v c * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε := by simpa using hs
  have hlt : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) (ψ f) < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) (WittVector.teichmuller p c) := by
    rw [hTm]; exact lt_of_le_of_lt hs (mul_lt_of_lt_one_right hc0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.radius_lt_one V ε hψ.1))
  have : ψ g = ψ f + WittVector.teichmuller p c := by rw [hfv]; ring
  rw [this, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.quotientNorm_add_eq_of_lt V hd hlt, hTm, hgc]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.FromZerosOnLines
