import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ClosedColors
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubeRelations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.AlgebraicClosure
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.BoundedSequences
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.CommonExtension
open Filter Topology NNReal

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {O₁ : Type u} [CommRing O₁] [CharP O₁ p] [PerfectRing O₁ p]
  (V₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O₁) {O₂ : Type u} [CommRing O₂] [CharP O₂ p] [PerfectRing O₂ p]
  (V₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O₂)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetEnum (s : Finset O₂) : Fin s.card → O₂ := fun i => (s.equivFin.symm i : O₂)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetIndex (s : Finset O₂) (a : O₂) (h : a ∈ s) : Fin s.card := s.equivFin ⟨a, h⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetEnum_finsetIndex (s : Finset O₂) (a : O₂) (h : a ∈ s) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetEnum s (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetIndex s a h) = a := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetEnum, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetIndex]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetSeminorm (s : Finset O₂) (g : MvPolynomial (Fin s.card) (ZMod p)) : ℝ≥0 :=
  V₂.v (MvPolynomial.eval₂ (ZMod.castHom (dvd_refl p) O₂) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetEnum s) g)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.isMulUltrametricSeminorm_finsetSeminorm (s : Finset O₂) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsMulUltrametricSeminorm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetSeminorm V₂ s) :=
  ⟨by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetSeminorm], by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetSeminorm], fun x y => by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetSeminorm, MvPolynomial.eval₂_mul],
    fun x y => by simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetSeminorm, MvPolynomial.eval₂_add]; exact V₂.v.map_add _ _⟩

variable {V₁}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetLift (hF : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V₁) (s : Finset O₂) : Fin s.card → O₁ :=
  (hF s.card (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetSeminorm V₂ s) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.isMulUltrametricSeminorm_finsetSeminorm V₂ s) fun _ => V₂.le_one _).choose

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.valuation_eval_finsetLift (hF : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V₁) (s : Finset O₂) (g : MvPolynomial (Fin s.card) (ZMod p)) :
    V₂.v (MvPolynomial.eval₂ (ZMod.castHom (dvd_refl p) O₂) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetEnum s) g) =
      V₁.v (MvPolynomial.eval₂ (ZMod.castHom (dvd_refl p) O₁) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetLift V₂ hF s) g) :=
  (hF s.card (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetSeminorm V₂ s) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.isMulUltrametricSeminorm_finsetSeminorm V₂ s) fun _ => V₂.le_one _).choose_spec g

open Classical in
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetValueLift (hF : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V₁) (a : O₂) : Finset O₂ → O₁ :=
  fun s => if h : a ∈ s then _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetLift V₂ hF s (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetIndex s a h) else 0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetValueLift_of_mem (hF : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V₁) {a : O₂} {s : Finset O₂} (h : a ∈ s) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetValueLift V₂ hF a s = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetLift V₂ hF s (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetIndex s a h) := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetValueLift, h]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.eval_finsetLift_eq_zero_of_eval_eq_zero (hF : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V₁) (s : Finset O₂) (g : MvPolynomial (Fin s.card) (ZMod p))
    (hg : MvPolynomial.eval₂ (ZMod.castHom (dvd_refl p) O₂) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetEnum s) g = 0) :
    MvPolynomial.eval₂ (ZMod.castHom (dvd_refl p) O₁) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetLift V₂ hF s) g = 0 :=
  V₁.eq_zero _ (by rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.valuation_eval_finsetLift, hg, map_zero])

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.valuation_finsetValueLift (hF : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V₁) {a : O₂} {s : Finset O₂} (h : a ∈ s) :
    V₁.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetValueLift V₂ hF a s) = V₂.v a := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.valuation_eval_finsetLift V₂ hF s (MvPolynomial.X (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetIndex s a h))
  rw [MvPolynomial.eval₂_X, MvPolynomial.eval₂_X, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetEnum_finsetIndex] at this
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetValueLift_of_mem V₂ hF h, ← this]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetValueLift_add (hF : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V₁) {a b : O₂} {s : Finset O₂} (ha : a ∈ s) (hb : b ∈ s)
    (hab : a + b ∈ s) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetValueLift V₂ hF (a + b) s = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetValueLift V₂ hF a s + _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetValueLift V₂ hF b s := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.eval_finsetLift_eq_zero_of_eval_eq_zero V₂ hF s
    (MvPolynomial.X (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetIndex s (a + b) hab) - MvPolynomial.X (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetIndex s a ha) - MvPolynomial.X (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetIndex s b hb))
    (by simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetEnum_finsetIndex]; ring)
  simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X] at this
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetValueLift_of_mem V₂ hF ha, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetValueLift_of_mem V₂ hF hb, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetValueLift_of_mem V₂ hF hab]
  linear_combination this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetValueLift_mul (hF : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V₁) {a b : O₂} {s : Finset O₂} (ha : a ∈ s) (hb : b ∈ s)
    (hab : a * b ∈ s) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetValueLift V₂ hF (a * b) s = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetValueLift V₂ hF a s * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetValueLift V₂ hF b s := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.eval_finsetLift_eq_zero_of_eval_eq_zero V₂ hF s
    (MvPolynomial.X (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetIndex s (a * b) hab) - MvPolynomial.X (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetIndex s a ha) * MvPolynomial.X (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetIndex s b hb))
    (by simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetEnum_finsetIndex]; ring)
  simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X] at this
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetValueLift_of_mem V₂ hF ha, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetValueLift_of_mem V₂ hF hb, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetValueLift_of_mem V₂ hF hab]
  linear_combination this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetValueLift_one (hF : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V₁) {s : Finset O₂} (h1 : (1 : O₂) ∈ s) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetValueLift V₂ hF 1 s = 1 := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.eval_finsetLift_eq_zero_of_eval_eq_zero V₂ hF s (MvPolynomial.X (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetIndex s 1 h1) - 1)
    (by simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_one, MvPolynomial.eval₂_X, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetEnum_finsetIndex]; ring)
  simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_one, MvPolynomial.eval₂_X] at this
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetValueLift_of_mem V₂ hF h1]
  linear_combination this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetValueLift_zero (hF : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V₁) {s : Finset O₂} (h0 : (0 : O₂) ∈ s) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetValueLift V₂ hF 0 s = 0 :=
  V₁.eq_zero _ (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.valuation_finsetValueLift V₂ hF h0, map_zero])

end

section
variable {p : ℕ} [Fact p.Prime] {O₁ : Type u} [CommRing O₁] [IsDomain O₁] [CharP O₁ p] [PerfectRing O₁ p]
  {V₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O₁}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.sequenceToUltraproduct_eq_zero_of_eventually {ι : Type u} {U : Ultrafilter ι} {a : ι → O₁} (h : ∀ᶠ t in (U : Filter ι), a t = 0) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.sequenceToUltraproduct V₁ U a = 0 :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.eq_zero_of_ultraproductValuation_eq_zero _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation_sequenceToUltraproduct (tendsto_const_nhds.congr' (h.mono fun t ht => by simp only [ht, map_zero])))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.sequenceToUltraproduct_eq_of_eventually_eq {ι : Type u} {U : Ultrafilter ι} {a b : ι → O₁} (h : ∀ᶠ t in (U : Filter ι), a t = b t) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.sequenceToUltraproduct V₁ U a = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.sequenceToUltraproduct V₁ U b :=
  sub_eq_zero.1 (by rw [← map_sub]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.sequenceToUltraproduct_eq_zero_of_eventually (h.mono fun t ht => by simp [ht]))

variable {O₂ : Type u} [CommRing O₂] [CharP O₂ p] [PerfectRing O₂ p] (V₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O₂)
  (hF : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V₁) {U : Ultrafilter (Finset O₂)} (hU : (U : Filter (Finset O₂)) ≤ atTop)

include hU in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.eventually_mem_finset (a : O₂) : ∀ᶠ s in (U : Filter (Finset O₂)), a ∈ s :=
  hU ((eventually_ge_atTop {a}).mono fun _ hs => hs (Finset.mem_singleton_self a))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.secondEmbedding : O₂ →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.UltraproductRing V₁ U where
  toFun a := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.sequenceToUltraproduct V₁ U (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetValueLift V₂ hF a)
  map_one' := by
    rw [← map_one (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.sequenceToUltraproduct V₁ U)]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.sequenceToUltraproduct_eq_of_eventually_eq ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.eventually_mem_finset hU 1).mono fun _ h => by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetValueLift_one V₂ hF h]; rfl)
  map_mul' a b := by
    rw [← map_mul]
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.sequenceToUltraproduct_eq_of_eventually_eq ?_
    filter_upwards [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.eventually_mem_finset hU a, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.eventually_mem_finset hU b, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.eventually_mem_finset hU (a * b)] with s ha hb hab
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetValueLift_mul V₂ hF ha hb hab]; rfl
  map_zero' := by
    rw [← map_zero (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.sequenceToUltraproduct V₁ U)]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.sequenceToUltraproduct_eq_of_eventually_eq ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.eventually_mem_finset hU 0).mono fun _ h => by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetValueLift_zero V₂ hF h]; rfl)
  map_add' a b := by
    rw [← map_add]
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.sequenceToUltraproduct_eq_of_eventually_eq ?_
    filter_upwards [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.eventually_mem_finset hU a, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.eventually_mem_finset hU b, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.eventually_mem_finset hU (a + b)] with s ha hb hab
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.finsetValueLift_add V₂ hF ha hb hab]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation_secondEmbedding (a : O₂) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation V₁ U (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.secondEmbedding V₂ hF hU a) = V₂.v a :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation_sequenceToUltraproduct (tendsto_const_nhds.congr' ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.eventually_mem_finset hU a).mono fun _ h => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.valuation_finsetValueLift V₂ hF h).symm))

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.exists_common_perfect_valuation_extension (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.PerfectValuationAmalgamation.{u} p := by
  intro O₁ _ _ _ V₁ O₂ _ _ _ V₂ hAC1 hF1 _ _
  have : IsDomain O₁ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.isDomain_of_perfectCompleteValuation V₁
  have hinf : Infinite O₂ := ⟨fun hfin => by
    have := Fintype.ofFinite O₂
    obtain ⟨w, hw⟩ := V₂.res_infinite Finset.univ
    have h := hw w (Finset.mem_univ _)
    simp at h⟩
  let U : Ultrafilter (Finset O₂) := Ultrafilter.of atTop
  have hU : (U : Filter (Finset O₂)) ≤ atTop := Ultrafilter.of_le _
  have hc : ∀ n, ∀ᶠ t in (U : Filter (Finset O₂)), n ≤ t.card := fun n => hU (by
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq O₂ n
    exact (eventually_ge_atTop s).mono fun t ht => hs ▸ Finset.card_le_card ht)
  exact ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.UltraproductRing V₁ U, inferInstance, inferInstance, inferInstance, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductPerfectValuation V₁ U _ hc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.monicPolynomialsHaveRoots_ultraproductValuation hAC1 _ hc,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.semiF1_of_isometry V₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductPerfectValuation V₁ U _ hc) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.constEmbedding V₁ U) _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation_constEmbedding hF1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.constEmbedding V₁ U, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.secondEmbedding V₂ hF1 hU, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation_constEmbedding,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation_secondEmbedding V₂ hF1 hU⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.CommonExtension
