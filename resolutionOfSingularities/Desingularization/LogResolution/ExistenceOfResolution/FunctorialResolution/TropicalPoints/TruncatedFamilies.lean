import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.IdealNormProducts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.IdealNormSums
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.PrincipalIdealNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.TruncatedLogRatios
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeterminationConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.TruncatedFamilies
open AlgebraicGeometry CategoryTheory

universe u

section

section

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.limitValue {I : Type*} (b : I × ℕ → ℝ) (J : I) : ENNReal := ⨆ M : ℕ, ENNReal.ofReal (b (J, M))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.eq_of_min_natCast_eq {A B : ENNReal} (h : ∀ M : ℕ, min A (M : ENNReal) = min B M) : A = B := by
  have key : ∀ C : ENNReal, (⨆ M : ℕ, min C (M : ENNReal)) = C := by
    intro C
    have : (⨆ M : ℕ, C ⊓ (M : ENNReal)) = C ⊓ ⨆ M : ℕ, (M : ENNReal) := (inf_iSup_eq _ _).symm
    simpa [ENNReal.iSup_natCast] using this
  rw [← key A, ← key B]
  exact iSup_congr h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.min_add_eq_min_min_add_min (a a' m : ENNReal) : min (a + a') m = min (min a m + min a' m) m := by
  rcases le_total a m with h | h <;> rcases le_total a' m with h' | h'
  · rw [min_eq_left h, min_eq_left h']
  · rw [min_eq_right h', min_eq_right (le_trans h' le_add_self), min_eq_right (le_trans le_rfl le_add_self)]
  · rw [min_eq_right h, min_eq_right (le_trans h le_self_add), min_eq_right (le_trans le_rfl le_self_add)]
  · rw [min_eq_right h, min_eq_right (le_trans h le_self_add), min_eq_right (le_trans le_rfl le_self_add)]

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.IsTruncatedFamily {I : Type*} (b : I × ℕ → ℝ) : Prop where
  mem_Icc : ∀ x, b x ∈ Set.Icc (0 : ℝ) x.2
  eq_min_of_le : ∀ (J : I) (M M' : ℕ), M ≤ M' → b (J, M) = min (b (J, M')) M

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.ofReal_eq_min_limitValue {I : Type*} {b : I × ℕ → ℝ} (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.IsTruncatedFamily b) (J : I) (M : ℕ) :
    ENNReal.ofReal (b (J, M)) = min (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.limitValue b J) (M : ENNReal) := by
  have hmon : ∀ M M' : ℕ, M ≤ M' → b (J, M) ≤ b (J, M') := fun M M' h => by
    rw [hb.eq_min_of_le J M M' h]; exact min_le_left _ _
  have hle : ∀ M : ℕ, ENNReal.ofReal (b (J, M)) ≤ (M : ENNReal) := fun M => by
    rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal (hb.mem_Icc (J, M)).2
  apply le_antisymm
  · exact le_min (le_iSup (fun M => ENNReal.ofReal (b (J, M))) M) (hle M)
  · unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.limitValue
    have e1 : min (⨆ M', ENNReal.ofReal (b (J, M'))) (M : ENNReal) = (M : ENNReal) ⊓ ⨆ M', ENNReal.ofReal (b (J, M')) :=
      min_comm _ _
    rw [e1, inf_iSup_eq]
    refine iSup_le fun M' => ?_
    rcases le_total M M' with h | h
    · rw [hb.eq_min_of_le J M M' h]
      show min (M : ENNReal) (ENNReal.ofReal (b (J, M'))) ≤ ENNReal.ofReal (min (b (J, M')) M)
      rw [min_comm]
      have : ENNReal.ofReal (min (b (J, M')) M) = min (ENNReal.ofReal (b (J, M'))) (ENNReal.ofReal M) :=
        ENNReal.ofReal_min _ _
      rw [this, ENNReal.ofReal_natCast]
    · exact le_trans inf_le_right (ENNReal.ofReal_le_ofReal (hmon M' M h))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.limitValue_sup {I : Type*} [Max I] {b : I × ℕ → ℝ} (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.IsTruncatedFamily b)
    (hs : ∀ (J J' : I) (M : ℕ), b (J ⊔ J', M) = min (b (J, M)) (b (J', M))) (J J' : I) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.limitValue b (J ⊔ J') = min (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.limitValue b J) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.limitValue b J') := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.eq_of_min_natCast_eq
  intro M
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.ofReal_eq_min_limitValue hb, hs, ENNReal.ofReal_min, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.ofReal_eq_min_limitValue hb, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.ofReal_eq_min_limitValue hb, min_min_min_comm, min_self]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.limitValue_mul {I : Type*} [Mul I] {b : I × ℕ → ℝ} (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.IsTruncatedFamily b)
    (hm : ∀ (J J' : I) (M : ℕ), b (J * J', M) = min (b (J, M) + b (J', M)) M) (J J' : I) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.limitValue b (J * J') = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.limitValue b J + _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.limitValue b J' := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.eq_of_min_natCast_eq
  intro M
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.ofReal_eq_min_limitValue hb, hm, ENNReal.ofReal_min, ENNReal.ofReal_add (hb.mem_Icc _).1 (hb.mem_Icc _).1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.ofReal_eq_min_limitValue hb, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.ofReal_eq_min_limitValue hb,
    ENNReal.ofReal_natCast, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.min_add_eq_min_min_add_min]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.eq_of_limitValue_eq {I : Type*} {b b' : I × ℕ → ℝ} (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.IsTruncatedFamily b) (hb' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.IsTruncatedFamily b') (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.limitValue b = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.limitValue b') : b = b' := by
  funext x
  obtain ⟨J, M⟩ := x
  rw [← ENNReal.toReal_ofReal (hb.mem_Icc (J, M)).1, ← ENNReal.toReal_ofReal (hb'.mem_Icc (J, M)).1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.ofReal_eq_min_limitValue hb, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.ofReal_eq_min_limitValue hb', h]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.truncated_and_sup_mul_of_mem_axioms {W : Scheme.{u}} {b : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.SchemeCoordinateIndex W → ℝ} (hb : b ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.schemeAxiomaticCoordinates W) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.IsTruncatedFamily b ∧ (∀ (J J' : W.IdealSheafData) (M : ℕ), b (J ⊔ J', M) = min (b (J, M)) (b (J', M))) ∧
      (∀ (J J' : W.IdealSheafData) (M : ℕ), b (J * J', M) = min (b (J, M) + b (J', M)) M) := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.schemeAxiomaticCoordinates, Set.mem_inter_iff, Set.mem_iInter] at hb
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hb
  exact ⟨⟨h1, fun J M M' h => h2 J M M' h⟩, h3, h4⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.isTropicalHom_limitValue {W : Scheme.{u}} {b : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.SchemeCoordinateIndex W → ℝ} (hb : b ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.schemeAxiomaticCoordinates W) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.IsTropicalHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.limitValue b) :=
  ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.limitValue_sup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.truncated_and_sup_mul_of_mem_axioms hb).1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.truncated_and_sup_mul_of_mem_axioms hb).2.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.limitValue_mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.truncated_and_sup_mul_of_mem_axioms hb).1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.truncated_and_sup_mul_of_mem_axioms hb).2.2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.points_determined_of_hom_determined {p : ℕ} [Fact p.Prime] (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalHomDeterminedByBase.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CompatibleCoordinatesDetermined.{u} p := by
  intro E W ρ hρ z₁ hz₁ z₂ hz₂ he
  obtain ⟨ha1, hb1, hc1⟩ := hz₁
  obtain ⟨-, hb2, hc2⟩ := hz₂
  have hcomp : ∀ J : E.EE.IdealSheafData, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.limitValue z₁.2 (J.comap ρ) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.limitValue z₂.2 (J.comap ρ) := by
    intro J
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.limitValue
    exact iSup_congr fun M => by rw [hc1, hc2, he]
  have hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.limitValue z₁.2 ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.radiusIdeal E).comap ρ) ≠ ⊤ := by
    obtain ⟨⟨P, hP⟩, hPe⟩ := ha1
    have hax := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.log_coordinates_axioms_of_norm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.untilt_ideal_norm_sup p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.untilt_ideal_norm_mul p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.untilt_ideal_norm_principal p) E P hP
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.axiomaticCoordinates, Set.mem_inter_iff, Set.mem_iInter] at hax
    have hT1 := hax.1.2
    refine ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun M => ?_)
    rw [hc1, ← hPe]
    show ENNReal.ofReal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.logCoordinates P (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.radiusIdeal E, M)) ≤ 1
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((hT1 M).symm ▸ min_le_left _ _)
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.eq_of_limitValue_eq (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.truncated_and_sup_mul_of_mem_axioms hb1).1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.truncated_and_sup_mul_of_mem_axioms hb2).1 (h E W ρ hρ _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.isTropicalHom_limitValue hb1) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.isTropicalHom_limitValue hb2) hT hcomp)

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.TruncatedFamilies
